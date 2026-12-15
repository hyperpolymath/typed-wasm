// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
// Intra-function L7+L10 verifier.
//
// Rust port of `Tw_verify.count_uses_range` + `verify_function` +
// `verify_from_module` from hyperpolymath/affinescript/lib/tw_verify.ml.
//
// The OCaml original walks an in-memory instruction tree recursively.
// wasmparser hands us a flat operator stream with structured-control
// delimiters (Block/Loop/If/Else/End), so we run a per-path `(min, max)`
// analysis with an explicit control-flow frame stack.
//
// The analysis follows control transfer, not just nesting (T5a phase 0,
// docs/proposals/0008-t5a-verifier-refinement-plan.adoc):
//   - The current point is reached by a set of paths, summarised as the
//     fewest and most uses on any of them, or by none (after `br`,
//     `br_table`, `return` or `unreachable`, until the next label end).
//   - `br` / `br_if` / `br_table` to a `block`, `if` or the function body
//     send the current paths to that construct's end; `return` sends them
//     to the function's end.  At an `end` the paths that fall through and
//     the paths that branched there are joined.
//   - `if` without `else` has an implicit empty else-arm; `if`/`else`
//     joins both arms.
//   - A branch to a `loop` goes back to its start.  If any path reaches
//     such a back-edge having used the counted operator since entering
//     the loop, the loop can repeat that use without bound, and the
//     maximum becomes unbounded (`u32::MAX`).  A back-edge reached with no
//     use since loop entry adds nothing.
//   - Exceptions, `try`, typed-reference branches and stack switching are
//     not modelled: a body that uses them gets the range (0, unbounded),
//     which no Linear or ExclBorrow parameter passes.
//
// Then verification rules per ownership kind:
//   - Linear:      exactly once on every path
//   - ExclBorrow:  at most once on any path
//   - Unrestricted / SharedBorrow: unconstrained

use wasmparser::{BinaryReaderError, FunctionBody, Operator, Parser, Payload};

use crate::section::{parse_ownership_section_payload, OwnershipEntry};
use crate::{OwnershipError, OwnershipKind, VerifyError, OWNERSHIP_SECTION_NAME};

// ----------------------------------------------------------------------
// Per-path use-range analysis
// ----------------------------------------------------------------------

/// The count reported for a use that a loop can repeat without bound.
const UNBOUNDED: u32 = u32::MAX;

/// The uses counted along the paths that reach one program point.
///
/// `min` and `max` are the fewest and the most counted operators on any
/// such path since function entry. `since_loop[i]` is the most counted
/// operators on any such path since entering the `i`-th enclosing open
/// `loop` (outermost first). All counts saturate at [`UNBOUNDED`].
#[derive(Debug, Clone)]
struct Reach {
    min: u32,
    max: u32,
    since_loop: Vec<u32>,
}

impl Reach {
    /// One more counted operator on every path.
    fn add_use(&mut self) {
        self.min = self.min.saturating_add(1);
        self.max = self.max.saturating_add(1);
        for s in &mut self.since_loop {
            *s = s.saturating_add(1);
        }
    }

    /// Keep the counters of the `n` outermost loops: the ones still open
    /// where a branch lands.
    fn truncated(mut self, n: usize) -> Self {
        self.since_loop.truncate(n);
        self
    }
}

/// Join two sets of paths reaching the same point. `None` is "no path"
/// (dead code), the unit of the join.
fn join(a: Option<Reach>, b: Option<Reach>) -> Option<Reach> {
    match (a, b) {
        (None, r) | (r, None) => r,
        (Some(a), Some(b)) => {
            let n = a.since_loop.len().min(b.since_loop.len());
            Some(Reach {
                min: a.min.min(b.min),
                max: a.max.max(b.max),
                since_loop: (0..n)
                    .map(|i| a.since_loop[i].max(b.since_loop[i]))
                    .collect(),
            })
        }
    }
}

/// What kind of control construct a frame is, which decides where a
/// branch to it goes.
#[derive(Debug)]
enum FrameKind {
    /// The function body. `return` and a branch to it go to its end.
    Body,
    /// `block`. A branch to it goes to its end.
    Block,
    /// `loop`. A branch to it goes back to its start.
    Loop,
    /// `if`. A branch to it goes to its end. `entry` restarts the
    /// else-arm; `then_end` holds the then-arm's paths once `else` is seen.
    If {
        entry: Option<Reach>,
        then_end: Option<Reach>,
        else_seen: bool,
    },
}

/// Frame in the control-flow stack while walking a function body.
#[derive(Debug)]
struct Frame {
    kind: FrameKind,
    /// How many `loop`s are open outside this frame.
    loops_outside: usize,
    /// Paths that branch to this frame's end (every kind but `Loop`).
    exits: Option<Reach>,
    /// For a `Loop`: the most uses since loop entry on any path that
    /// reaches a back-edge, or `None` if no back-edge is reached.
    back_edge_uses: Option<u32>,
}

impl Frame {
    fn new(kind: FrameKind, loops_outside: usize) -> Self {
        Frame {
            kind,
            loops_outside,
            exits: None,
            back_edge_uses: None,
        }
    }
}

/// Send the paths in `cur` along a branch to the frame `depth` levels up.
/// Returns `false` when `depth` names no enclosing frame.
fn branch(stack: &mut [Frame], depth: u32, cur: &Option<Reach>) -> bool {
    let Some(idx) = (depth as usize)
        .checked_add(1)
        .and_then(|d| stack.len().checked_sub(d))
    else {
        return false;
    };
    let Some(r) = cur.clone() else {
        // A branch in dead code sends no paths anywhere.
        return true;
    };
    let f = &mut stack[idx];
    if let FrameKind::Loop = f.kind {
        let since = r.since_loop.get(f.loops_outside).copied().unwrap_or(0);
        f.back_edge_uses = Some(f.back_edge_uses.map_or(since, |b| b.max(since)));
    } else {
        let level = f.loops_outside;
        f.exits = join(f.exits.take(), Some(r.truncated(level)));
    }
    true
}

/// Predicate distinguishing the operator we're counting from everything
/// else. Intra-function L7+L10 (this module) uses `LocalGetOf(local_idx)`;
/// cross-module boundary verification (the `cross` module) uses
/// `CallOf(import_idx)`.
pub(crate) trait OpCounter {
    fn matches(&self, op: &Operator<'_>) -> bool;
}

pub(crate) struct LocalGetOf(pub u32);

impl OpCounter for LocalGetOf {
    fn matches(&self, op: &Operator<'_>) -> bool {
        matches!(op, Operator::LocalGet { local_index } if *local_index == self.0)
    }
}

pub(crate) struct CallOf(pub u32);

impl OpCounter for CallOf {
    fn matches(&self, op: &Operator<'_>) -> bool {
        matches!(op, Operator::Call { function_index } if *function_index == self.0)
    }
}

/// Operators that transfer control in ways the analysis does not follow:
/// exceptions, typed-reference branches and stack switching.
fn is_not_modelled(op: &Operator<'_>) -> bool {
    matches!(
        op,
        Operator::Throw { .. }
            | Operator::ThrowRef
            | Operator::Rethrow { .. }
            | Operator::Try { .. }
            | Operator::TryTable { .. }
            | Operator::Catch { .. }
            | Operator::CatchAll
            | Operator::Delegate { .. }
            | Operator::BrOnNull { .. }
            | Operator::BrOnNonNull { .. }
            | Operator::BrOnCast { .. }
            | Operator::BrOnCastFail { .. }
            | Operator::BrOnCastDescEq { .. }
            | Operator::BrOnCastDescEqFail { .. }
            | Operator::Resume { .. }
            | Operator::ResumeThrow { .. }
            | Operator::ResumeThrowRef { .. }
            | Operator::Switch { .. }
            | Operator::Suspend { .. }
    )
}

/// The state of a walk over one function body.
struct Walk {
    /// Open control constructs, innermost last; `stack[0]` is the body.
    stack: Vec<Frame>,
    /// The paths reaching the current point (`None`: dead code).
    cur: Option<Reach>,
    /// How many `loop`s are open at the current point.
    loops_open: usize,
    /// Set when the body's own `End` closes: the paths reaching the end.
    finished: Option<Option<Reach>>,
}

/// What a step found: keep walking, or a construct the analysis does
/// not model.
enum Step {
    Continue,
    NotModelled,
}

impl Walk {
    fn new() -> Self {
        Walk {
            stack: vec![Frame::new(FrameKind::Body, 0)],
            cur: Some(Reach {
                min: 0,
                max: 0,
                since_loop: Vec::new(),
            }),
            loops_open: 0,
            finished: None,
        }
    }

    fn add_use(&mut self) {
        if let Some(r) = self.cur.as_mut() {
            r.add_use();
        }
    }

    fn open(&mut self, kind: FrameKind) {
        self.stack.push(Frame::new(kind, self.loops_open));
    }

    fn open_loop(&mut self) {
        self.open(FrameKind::Loop);
        self.loops_open += 1;
        if let Some(r) = self.cur.as_mut() {
            r.since_loop.push(0);
        }
    }

    fn open_if(&mut self) {
        let entry = self.cur.clone();
        self.open(FrameKind::If {
            entry,
            then_end: None,
            else_seen: false,
        });
    }

    /// `else` switches the innermost `if` to its else-arm. An `else` with no
    /// open `if` is malformed nesting: `false`, never a panic.
    fn on_else(&mut self) -> bool {
        let Some(top) = self.stack.last_mut() else {
            return false;
        };
        match &mut top.kind {
            FrameKind::If {
                entry,
                then_end,
                else_seen,
            } => {
                *then_end = self.cur.take();
                self.cur = entry.clone();
                *else_seen = true;
                true
            }
            _ => false,
        }
    }

    /// The paths that leave a closing frame by falling through its end.
    fn close(&mut self, f: Frame) -> Option<Reach> {
        let cur = self.cur.take();
        match f.kind {
            FrameKind::Body | FrameKind::Block => join(cur, f.exits),
            FrameKind::If {
                entry,
                then_end,
                else_seen,
            } => {
                // Without `else`, the else-arm is empty: the paths that
                // entered the `if` reach its end unchanged.
                let arms = if else_seen {
                    join(then_end, cur)
                } else {
                    join(cur, entry)
                };
                join(arms, f.exits)
            }
            FrameKind::Loop => {
                self.loops_open -= 1;
                let repeats_a_use = f.back_edge_uses.is_some_and(|u| u > 0);
                cur.map(|r| {
                    let mut r = r.truncated(f.loops_outside);
                    if repeats_a_use {
                        // A back-edge can repeat a use: no upper bound.
                        r.max = UNBOUNDED;
                    }
                    r
                })
            }
        }
    }

    /// `end` closes the innermost frame. An `end` with no open frame is
    /// malformed nesting: `false`, never a panic.
    fn on_end(&mut self) -> bool {
        let Some(f) = self.stack.pop() else {
            return false;
        };
        let after = self.close(f);
        if self.stack.is_empty() {
            // The function body's own End.
            self.finished = Some(after);
        } else {
            self.cur = after;
        }
        true
    }

    /// A branch to the frame `depth` levels up. `false` when no frame is
    /// that deep.
    fn branch_to(&mut self, depth: u32) -> bool {
        branch(&mut self.stack, depth, &self.cur)
    }

    fn on_br_table(
        &mut self,
        targets: &wasmparser::BrTable<'_>,
    ) -> Result<Step, BinaryReaderError> {
        for target in targets.targets() {
            if !self.branch_to(target?) {
                return Ok(Step::NotModelled);
            }
        }
        if !self.branch_to(targets.default()) {
            return Ok(Step::NotModelled);
        }
        self.cur = None;
        Ok(Step::Continue)
    }

    fn on_return(&mut self) {
        if let Some(r) = self.cur.take() {
            let body = &mut self.stack[0];
            body.exits = join(body.exits.take(), Some(r.truncated(0)));
        }
    }

    /// Take one operator that is not the counted one.
    fn step(&mut self, op: &Operator<'_>) -> Result<Step, BinaryReaderError> {
        match op {
            Operator::Block { .. } => self.open(FrameKind::Block),
            Operator::Loop { .. } => self.open_loop(),
            Operator::If { .. } => self.open_if(),
            Operator::Else => {
                if !self.on_else() {
                    return Ok(Step::NotModelled);
                }
            }
            Operator::End => {
                if !self.on_end() {
                    return Ok(Step::NotModelled);
                }
            }
            Operator::Br { relative_depth } => {
                if !self.branch_to(*relative_depth) {
                    return Ok(Step::NotModelled);
                }
                self.cur = None;
            }
            Operator::BrIf { relative_depth } => {
                if !self.branch_to(*relative_depth) {
                    return Ok(Step::NotModelled);
                }
            }
            Operator::BrTable { targets } => return self.on_br_table(targets),
            Operator::Return
            | Operator::ReturnCall { .. }
            | Operator::ReturnCallIndirect { .. }
            | Operator::ReturnCallRef { .. } => self.on_return(),
            // A trap: no path continues past it.
            Operator::Unreachable => self.cur = None,
            op if is_not_modelled(op) => return Ok(Step::NotModelled),
            _ => {}
        }
        Ok(Step::Continue)
    }

    /// `(min, max)` over the paths that reach the function's end.
    fn result(self) -> (u32, u32) {
        // wasmparser emits the function-body terminating End as part of
        // the operator stream, so `finished` is normally set. If a fixture
        // omits that End (synthetic / malformed input), close the body
        // frame here so we still produce a total.
        let paths = match self.finished {
            Some(p) => p,
            None => {
                let body_exits = self.stack.into_iter().next().and_then(|f| f.exits);
                join(self.cur, body_exits)
            }
        };
        paths.map_or((0, 0), |r| (r.min, r.max))
    }
}

/// Compute the per-path `(min_uses, max_uses)` count for the operator
/// described by `counter` across a function body's instruction stream.
///
/// Streaming equivalent of OCaml `Tw_verify.count_uses_range`, extended
/// to follow branches, returns and loop back-edges (see the module
/// header). The body reader must yield every operator in order including
/// the final `End` (which is what
/// `wasmparser::FunctionBody::get_operators_reader` produces).
///
/// The result is `(min, max)` over the paths that reach the function's
/// end; a body no path completes (it always traps) gives `(0, 0)`. A
/// body using a construct the analysis does not model gives
/// `(0, UNBOUNDED)`.
pub(crate) fn count_op_range<C: OpCounter>(
    body: FunctionBody<'_>,
    counter: &C,
) -> Result<(u32, u32), BinaryReaderError> {
    let mut walk = Walk::new();
    for op_result in body.get_operators_reader()? {
        let op = op_result?;
        if counter.matches(&op) {
            walk.add_use();
        } else if let Step::NotModelled = walk.step(&op)? {
            return Ok((0, UNBOUNDED));
        }
    }
    Ok(walk.result())
}

/// Compute the per-path `(min, max)` count for `local_get local_idx`
/// across a function body. Convenience wrapper around `count_op_range`
/// for the L7+L10 intra-function checks.
pub fn count_uses_range(
    body: FunctionBody<'_>,
    local_idx: u32,
) -> Result<(u32, u32), BinaryReaderError> {
    count_op_range(body, &LocalGetOf(local_idx))
}

// ----------------------------------------------------------------------
// Per-function verification
// ----------------------------------------------------------------------

/// Verify the L7+L10 ownership constraints on a single function body.
/// Returns every violation found; an empty result means the function
/// is clean for its declared param kinds.
///
/// Rust port of OCaml `Tw_verify.verify_function`.
pub fn verify_function(
    body: FunctionBody<'_>,
    param_kinds: &[OwnershipKind],
    func_idx: u32,
) -> Result<Vec<OwnershipError>, BinaryReaderError> {
    let mut errors = Vec::new();
    for (param_idx, kind) in param_kinds.iter().enumerate() {
        let param_idx = param_idx as u32;
        // get_operators_reader takes the body by reference internally but
        // FunctionBody is `Copy`, so cloning is cheap.
        let (min_uses, max_uses) = count_uses_range(body.clone(), param_idx)?;
        match kind {
            OwnershipKind::Linear => {
                if max_uses == 0 {
                    errors.push(OwnershipError::LinearNotUsed {
                        func_idx,
                        param_idx,
                    });
                } else if min_uses == 0 {
                    errors.push(OwnershipError::LinearDroppedOnSomePath {
                        func_idx,
                        param_idx,
                    });
                }
                if max_uses > 1 {
                    errors.push(OwnershipError::LinearUsedMultiple {
                        func_idx,
                        param_idx,
                        count: max_uses,
                    });
                }
            }
            OwnershipKind::ExclBorrow => {
                if max_uses > 1 {
                    errors.push(OwnershipError::ExclBorrowAliased {
                        func_idx,
                        param_idx,
                        count: max_uses,
                    });
                }
            }
            OwnershipKind::Unrestricted | OwnershipKind::SharedBorrow => {}
        }
    }
    Ok(errors)
}

// ----------------------------------------------------------------------
// Module-level entry
// ----------------------------------------------------------------------

/// Verify the L7+L10 ownership constraints across an entire wasm
/// module by reading its embedded `typedwasm.ownership` custom
/// section. Modules without the section verify trivially.
///
/// Rust port of OCaml `Tw_verify.verify_from_module`.
///
/// # Errors
///
/// Returns [`VerifyError::Parse`] for module or inspected-body decoding
/// errors, [`VerifyError::MalformedCarrier`] for rejected ownership counts
/// or incomplete function indices, and [`VerifyError::Ownership`] for
/// collected ownership and module-isolation violations.
pub fn verify_from_module(wasm_bytes: &[u8]) -> Result<(), VerifyError> {
    // First pass: locate the ownership section (if any) and collect
    // every function body alongside its global function index.
    let mut ownership_payload: Option<Vec<u8>> = None;
    let mut bodies: Vec<FunctionBody<'_>> = Vec::new();
    let mut import_count: u32 = 0;
    // L13 module-isolation (negative form): a module that owns linear
    // memory yet imports a memory/table has a cross-module shared-state
    // channel outside the declared function-import boundary. Mirrors
    // OCaml `Tw_verify.verify_module_isolation` (affinescript PR #280,
    // issue #35). Carrier-free — standard import/memory sections only.
    let mut imported_shared: Option<String> = None;
    let mut has_own_memory = false;

    let parser = Parser::new(0);
    for payload in parser.parse_all(wasm_bytes) {
        match payload? {
            Payload::ImportSection(reader) => {
                // We need import_count to translate global func indices
                // (used in the ownership section) to body indices.
                // wasmparser yields imports of every kind; filter to functions.
                // `.into_imports()` flattens the 0.250 `Imports` group enum
                // back to individual `Import` values.
                for import in reader.into_imports() {
                    let import = import?;
                    match import.ty {
                        wasmparser::TypeRef::Func(_) => import_count += 1,
                        wasmparser::TypeRef::Memory(_) if imported_shared.is_none() => {
                            imported_shared = Some(format!(
                                "module owns linear memory yet imports \
                                 memory '{}.{}' (cross-module shared memory \
                                 breaks L13 isolation)",
                                import.module, import.name
                            ));
                        }
                        wasmparser::TypeRef::Table(_) if imported_shared.is_none() => {
                            imported_shared = Some(format!(
                                "module owns linear memory yet imports table \
                                 '{}.{}' (externally-backed table breaks L13 \
                                 isolation)",
                                import.module, import.name
                            ));
                        }
                        _ => {}
                    }
                }
            }
            Payload::MemorySection(reader) if reader.count() > 0 => {
                has_own_memory = true;
            }
            Payload::CustomSection(reader) if reader.name() == OWNERSHIP_SECTION_NAME => {
                ownership_payload = Some(reader.data().to_vec());
            }
            Payload::CodeSectionEntry(body) => {
                bodies.push(body);
            }
            _ => {}
        }
    }

    let Some(payload) = ownership_payload else {
        // No ownership section: nothing constrained, verify trivially.
        return Ok(());
    };
    let entries = parse_ownership_section_payload(&payload)?;

    let mut all_errors = Vec::new();

    // L13 module isolation, gated behind the ownership section just
    // like the OCaml port (preserves "no section ⇒ Ok").
    if has_own_memory {
        if let Some(reason) = imported_shared {
            all_errors.push(OwnershipError::ModuleNotIsolated { reason });
        }
    }

    for OwnershipEntry {
        func_idx,
        param_kinds,
        ..
    } in entries
    {
        // Global func index → body index: skip imports.
        let Some(body_idx) = func_idx.checked_sub(import_count) else {
            // Imported function: no body to inspect (the import's host
            // implementation is opaque). Matches OCaml's
            // `local_idx < 0` short-circuit.
            continue;
        };
        let body_idx = body_idx as usize;
        if body_idx >= bodies.len() {
            // Entry refers to a function we never saw (malformed module
            // or section). Skip silently — matches OCaml's
            // `local_idx >= List.length funcs` short-circuit.
            continue;
        }
        let errs = verify_function(bodies[body_idx].clone(), &param_kinds, func_idx)?;
        all_errors.extend(errs);
    }

    if all_errors.is_empty() {
        Ok(())
    } else {
        Err(VerifyError::Ownership(all_errors))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::section::build_ownership_section_payload;
    use crate::OwnershipEntry;
    use wasm_encoder::{
        CodeSection, CustomSection, Function, FunctionSection, ImportSection, Instruction, Module,
        TypeSection, ValType,
    };

    /// Build a single-function wasm module with the given function body
    /// (as a sequence of instructions, NOT including the trailing `End`
    /// — `wasm_encoder::Function` adds it automatically). The function
    /// has `n_params` i32 params, no return value.
    ///
    /// Optionally embeds an `typedwasm.ownership` custom section
    /// claiming the function (at global index 0, since there are no
    /// imports) has the given param kinds.
    fn module_with_body(
        n_params: u32,
        body: &[Instruction<'_>],
        ownership: Option<Vec<OwnershipKind>>,
    ) -> Vec<u8> {
        let mut module = Module::new();

        let mut types = TypeSection::new();
        types
            .ty()
            .function((0..n_params).map(|_| ValType::I32), [ValType::I32]);
        module.section(&types);

        let mut funcs = FunctionSection::new();
        funcs.function(0);
        module.section(&funcs);

        let mut code = CodeSection::new();
        let mut f = Function::new([]);
        for instr in body {
            f.instruction(instr);
        }
        // Must end with the body's trailing End for valid wasm; do not
        // double up here — `wasm_encoder::Function` documents this
        // requirement.
        f.instruction(&Instruction::End);
        code.function(&f);
        module.section(&code);

        if let Some(kinds) = ownership {
            let payload = build_ownership_section_payload(&[OwnershipEntry {
                func_idx: 0,
                param_kinds: kinds,
                ret_kind: OwnershipKind::Unrestricted,
            }]);
            let custom = CustomSection {
                name: OWNERSHIP_SECTION_NAME.into(),
                data: payload.as_slice().into(),
            };
            module.section(&custom);
        }

        module.finish()
    }

    // ------------------------------------------------------------------
    // count_uses_range — the algorithmic core
    // ------------------------------------------------------------------

    /// Return the (min, max) range for `local_idx` across a body built
    /// from `body` (instructions; trailing `End` added by the helper).
    fn range_in(body: &[Instruction<'_>], local_idx: u32) -> (u32, u32) {
        let wasm = module_with_body(2, body, None);
        let parser = Parser::new(0);
        for payload in parser.parse_all(&wasm) {
            if let Payload::CodeSectionEntry(body) = payload.unwrap() {
                return count_uses_range(body, local_idx).unwrap();
            }
        }
        panic!("no code section entry in synthetic module")
    }

    #[test]
    fn no_uses() {
        let body = [Instruction::I32Const(0), Instruction::Return];
        assert_eq!(range_in(&body, 0), (0, 0));
    }

    #[test]
    fn one_use() {
        let body = [Instruction::LocalGet(0), Instruction::Return];
        assert_eq!(range_in(&body, 0), (1, 1));
    }

    #[test]
    fn two_uses_same_path() {
        let body = [
            Instruction::LocalGet(0),
            Instruction::LocalGet(0),
            Instruction::I32Add,
            Instruction::Return,
        ];
        assert_eq!(range_in(&body, 0), (2, 2));
    }

    #[test]
    fn use_in_both_if_branches() {
        // if (lg1) { lg0 } else { lg0 } — used exactly once on every path
        let body = [
            Instruction::LocalGet(1),
            Instruction::If(wasm_encoder::BlockType::Empty),
            Instruction::LocalGet(0),
            Instruction::Drop,
            Instruction::Else,
            Instruction::LocalGet(0),
            Instruction::Drop,
            Instruction::End, // closes If
            Instruction::I32Const(0),
            Instruction::Return,
        ];
        assert_eq!(range_in(&body, 0), (1, 1));
    }

    #[test]
    fn use_in_then_only() {
        // if (lg1) { lg0 } — partial drop: (min=0, max=1)
        let body = [
            Instruction::LocalGet(1),
            Instruction::If(wasm_encoder::BlockType::Empty),
            Instruction::LocalGet(0),
            Instruction::Drop,
            Instruction::End,
            Instruction::I32Const(0),
            Instruction::Return,
        ];
        assert_eq!(range_in(&body, 0), (0, 1));
    }

    #[test]
    fn use_twice_in_then_once_in_else() {
        // if (lg1) { lg0; lg0 } else { lg0 } — (min=1, max=2)
        let body = [
            Instruction::LocalGet(1),
            Instruction::If(wasm_encoder::BlockType::Empty),
            Instruction::LocalGet(0),
            Instruction::Drop,
            Instruction::LocalGet(0),
            Instruction::Drop,
            Instruction::Else,
            Instruction::LocalGet(0),
            Instruction::Drop,
            Instruction::End,
            Instruction::I32Const(0),
            Instruction::Return,
        ];
        assert_eq!(range_in(&body, 0), (1, 2));
    }

    #[test]
    fn use_inside_block_passthrough() {
        // block { lg0 } — Block is a single path, so the inner (1,1)
        // propagates as (1,1).
        let body = [
            Instruction::Block(wasm_encoder::BlockType::Empty),
            Instruction::LocalGet(0),
            Instruction::Drop,
            Instruction::End,
            Instruction::I32Const(0),
            Instruction::Return,
        ];
        assert_eq!(range_in(&body, 0), (1, 1));
    }

    #[test]
    fn use_inside_loop_passthrough() {
        // loop { lg0 } — Loop is also a single path for this static
        // counter (the analysis does not model iteration).
        let body = [
            Instruction::Loop(wasm_encoder::BlockType::Empty),
            Instruction::LocalGet(0),
            Instruction::Drop,
            Instruction::End,
            Instruction::I32Const(0),
            Instruction::Return,
        ];
        assert_eq!(range_in(&body, 0), (1, 1));
    }

    #[test]
    fn nested_if_use_in_inner_then_only() {
        // if (lg1) { if (lg1) { lg0 } } — innermost If is (0, 1), outer
        // also (0, 1) — outer is then-only so the implicit-else rule
        // gives (min(then=0, 0), max(then=1, 0)) = (0, 1).
        let body = [
            Instruction::LocalGet(1),
            Instruction::If(wasm_encoder::BlockType::Empty),
            Instruction::LocalGet(1),
            Instruction::If(wasm_encoder::BlockType::Empty),
            Instruction::LocalGet(0),
            Instruction::Drop,
            Instruction::End, // inner If
            Instruction::End, // outer If
            Instruction::I32Const(0),
            Instruction::Return,
        ];
        assert_eq!(range_in(&body, 0), (0, 1));
    }

    // ------------------------------------------------------------------
    // Branches, returns and loop repetition (T5a phase 0, proposal 0008)
    // ------------------------------------------------------------------
    //
    // Before phase 0 the walk split paths only at if/else: it counted
    // every `local.get` it met as one use on every path, ignored `br`,
    // `br_if`, `br_table`, `return` and `unreachable`, and counted a loop
    // body once however often it could run. Each test below is a valid
    // module that the old walk accepted wrongly, or a control showing the
    // fix keeps what was valid.

    /// Verify a 2-param function whose param 0 is Linear and param 1
    /// Unrestricted; return the ownership errors (empty when accepted).
    fn linear_errors(body: &[Instruction<'_>]) -> Vec<OwnershipError> {
        let wasm = module_with_body(
            2,
            body,
            Some(vec![OwnershipKind::Linear, OwnershipKind::Unrestricted]),
        );
        assert!(
            wasmparser::Validator::new().validate_all(&wasm).is_ok(),
            "fixture must be valid wasm"
        );
        match verify_from_module(&wasm) {
            Ok(()) => Vec::new(),
            Err(VerifyError::Ownership(errs)) => errs,
            Err(other) => panic!("unexpected verifier error: {other:?}"),
        }
    }

    #[test]
    fn range_use_skipped_by_br_is_zero() {
        // block { br 0; lg0 } — the use never runs.
        let body = [
            Instruction::Block(wasm_encoder::BlockType::Empty),
            Instruction::Br(0),
            Instruction::LocalGet(0),
            Instruction::Drop,
            Instruction::End,
            Instruction::I32Const(0),
            Instruction::Return,
        ];
        assert_eq!(range_in(&body, 0), (0, 0));
    }

    #[test]
    fn range_use_after_return_is_zero() {
        let body = [
            Instruction::I32Const(0),
            Instruction::Return,
            Instruction::LocalGet(0),
            Instruction::Drop,
        ];
        assert_eq!(range_in(&body, 0), (0, 0));
    }

    #[test]
    fn range_use_skipped_by_br_if_is_zero_or_one() {
        // block { lg1; br_if 0; lg0 } — one path leaves before the use.
        let body = [
            Instruction::Block(wasm_encoder::BlockType::Empty),
            Instruction::LocalGet(1),
            Instruction::BrIf(0),
            Instruction::LocalGet(0),
            Instruction::Drop,
            Instruction::End,
            Instruction::I32Const(0),
            Instruction::Return,
        ];
        assert_eq!(range_in(&body, 0), (0, 1));
    }

    #[test]
    fn range_use_skipped_by_br_table_is_zero_or_one() {
        // block { block { lg1; br_table [0] 1 } lg0 } — the default
        // target (depth 1) leaves past the use.
        let body = [
            Instruction::Block(wasm_encoder::BlockType::Empty),
            Instruction::Block(wasm_encoder::BlockType::Empty),
            Instruction::LocalGet(1),
            Instruction::BrTable(std::borrow::Cow::Borrowed(&[0]), 1),
            Instruction::End,
            Instruction::LocalGet(0),
            Instruction::Drop,
            Instruction::End,
            Instruction::I32Const(0),
            Instruction::Return,
        ];
        assert_eq!(range_in(&body, 0), (0, 1));
    }

    #[test]
    fn range_use_before_loop_back_edge_is_unbounded() {
        // loop { lg0; lg1; br_if 0 } — the use can repeat.
        let body = [
            Instruction::Loop(wasm_encoder::BlockType::Empty),
            Instruction::LocalGet(0),
            Instruction::Drop,
            Instruction::LocalGet(1),
            Instruction::BrIf(0),
            Instruction::End,
            Instruction::I32Const(0),
            Instruction::Return,
        ];
        assert_eq!(range_in(&body, 0), (1, u32::MAX));
    }

    #[test]
    fn range_use_after_loop_back_edge_is_once() {
        // loop { lg1; br_if 0; lg0 } — iterations that go back read
        // nothing; the last one reads once. Must stay (1, 1).
        let body = [
            Instruction::Loop(wasm_encoder::BlockType::Empty),
            Instruction::LocalGet(1),
            Instruction::BrIf(0),
            Instruction::LocalGet(0),
            Instruction::Drop,
            Instruction::End,
            Instruction::I32Const(0),
            Instruction::Return,
        ];
        assert_eq!(range_in(&body, 0), (1, 1));
    }

    #[test]
    fn range_use_after_unreachable_is_zero() {
        let body = [
            Instruction::Unreachable,
            Instruction::LocalGet(0),
            Instruction::Drop,
        ];
        assert_eq!(range_in(&body, 0), (0, 0));
    }

    #[test]
    fn linear_read_in_repeating_loop_is_rejected() {
        // Probe A of proposal 0008.
        let errs = linear_errors(&[
            Instruction::Loop(wasm_encoder::BlockType::Empty),
            Instruction::LocalGet(0),
            Instruction::Drop,
            Instruction::LocalGet(1),
            Instruction::BrIf(0),
            Instruction::End,
            Instruction::I32Const(0),
            Instruction::Return,
        ]);
        assert!(
            errs.iter()
                .any(|e| matches!(e, OwnershipError::LinearUsedMultiple { param_idx: 0, .. })),
            "got {errs:?}"
        );
    }

    #[test]
    fn linear_read_skipped_by_br_is_rejected() {
        // Probe B of proposal 0008.
        let errs = linear_errors(&[
            Instruction::Block(wasm_encoder::BlockType::Empty),
            Instruction::Br(0),
            Instruction::LocalGet(0),
            Instruction::Drop,
            Instruction::End,
            Instruction::I32Const(0),
            Instruction::Return,
        ]);
        assert!(
            matches!(
                errs.as_slice(),
                [OwnershipError::LinearNotUsed { param_idx: 0, .. }]
            ),
            "got {errs:?}"
        );
    }

    #[test]
    fn linear_read_after_return_is_rejected() {
        // Probe C of proposal 0008.
        let errs = linear_errors(&[
            Instruction::I32Const(0),
            Instruction::Return,
            Instruction::LocalGet(0),
            Instruction::Drop,
        ]);
        assert!(
            matches!(
                errs.as_slice(),
                [OwnershipError::LinearNotUsed { param_idx: 0, .. }]
            ),
            "got {errs:?}"
        );
    }

    #[test]
    fn linear_read_skipped_by_br_if_is_rejected() {
        let errs = linear_errors(&[
            Instruction::Block(wasm_encoder::BlockType::Empty),
            Instruction::LocalGet(1),
            Instruction::BrIf(0),
            Instruction::LocalGet(0),
            Instruction::Drop,
            Instruction::End,
            Instruction::I32Const(0),
            Instruction::Return,
        ]);
        assert!(
            matches!(
                errs.as_slice(),
                [OwnershipError::LinearDroppedOnSomePath { param_idx: 0, .. }]
            ),
            "got {errs:?}"
        );
    }

    #[test]
    fn linear_read_after_loop_back_edge_is_accepted() {
        // Control: exactly once on every completing path.
        let errs = linear_errors(&[
            Instruction::Loop(wasm_encoder::BlockType::Empty),
            Instruction::LocalGet(1),
            Instruction::BrIf(0),
            Instruction::LocalGet(0),
            Instruction::Drop,
            Instruction::End,
            Instruction::I32Const(0),
            Instruction::Return,
        ]);
        assert!(errs.is_empty(), "got {errs:?}");
    }

    #[test]
    fn linear_read_then_early_return_is_accepted() {
        // Control: block { lg0; lg1; br_if 0 } — the use precedes the
        // branch, so every path reads once.
        let errs = linear_errors(&[
            Instruction::Block(wasm_encoder::BlockType::Empty),
            Instruction::LocalGet(0),
            Instruction::Drop,
            Instruction::LocalGet(1),
            Instruction::BrIf(0),
            Instruction::End,
            Instruction::I32Const(0),
            Instruction::Return,
        ]);
        assert!(errs.is_empty(), "got {errs:?}");
    }

    // ------------------------------------------------------------------
    // verify_from_module — end-to-end
    // ------------------------------------------------------------------

    #[test]
    fn linear_used_exactly_once_is_clean() {
        let body = [Instruction::LocalGet(0), Instruction::Return];
        let wasm = module_with_body(1, &body, Some(vec![OwnershipKind::Linear]));
        assert!(verify_from_module(&wasm).is_ok());
    }

    #[test]
    fn linear_not_used_at_all_errors() {
        let body = [Instruction::I32Const(0), Instruction::Return];
        let wasm = module_with_body(1, &body, Some(vec![OwnershipKind::Linear]));
        match verify_from_module(&wasm) {
            Err(VerifyError::Ownership(errs)) => {
                assert!(matches!(
                    errs.as_slice(),
                    [OwnershipError::LinearNotUsed {
                        func_idx: 0,
                        param_idx: 0
                    }]
                ));
            }
            other => panic!("expected LinearNotUsed, got {:?}", other),
        }
    }

    #[test]
    fn linear_dropped_on_some_path_errors() {
        // if (lg1) { lg0 } — Linear used in then-only.
        let body = [
            Instruction::LocalGet(1),
            Instruction::If(wasm_encoder::BlockType::Empty),
            Instruction::LocalGet(0),
            Instruction::Drop,
            Instruction::End,
            Instruction::I32Const(0),
            Instruction::Return,
        ];
        let wasm = module_with_body(
            2,
            &body,
            Some(vec![OwnershipKind::Linear, OwnershipKind::Unrestricted]),
        );
        match verify_from_module(&wasm) {
            Err(VerifyError::Ownership(errs)) => {
                assert!(matches!(
                    errs.as_slice(),
                    [OwnershipError::LinearDroppedOnSomePath {
                        func_idx: 0,
                        param_idx: 0
                    }]
                ));
            }
            other => panic!("expected LinearDroppedOnSomePath, got {:?}", other),
        }
    }

    #[test]
    fn linear_used_twice_errors() {
        let body = [
            Instruction::LocalGet(0),
            Instruction::LocalGet(0),
            Instruction::I32Add,
            Instruction::Return,
        ];
        let wasm = module_with_body(1, &body, Some(vec![OwnershipKind::Linear]));
        match verify_from_module(&wasm) {
            Err(VerifyError::Ownership(errs)) => {
                assert!(matches!(
                    errs.as_slice(),
                    [OwnershipError::LinearUsedMultiple {
                        func_idx: 0,
                        param_idx: 0,
                        count: 2
                    }]
                ));
            }
            other => panic!("expected LinearUsedMultiple, got {:?}", other),
        }
    }

    #[test]
    fn excl_borrow_used_twice_errors() {
        let body = [
            Instruction::LocalGet(0),
            Instruction::LocalGet(0),
            Instruction::I32Add,
            Instruction::Return,
        ];
        let wasm = module_with_body(1, &body, Some(vec![OwnershipKind::ExclBorrow]));
        match verify_from_module(&wasm) {
            Err(VerifyError::Ownership(errs)) => {
                assert!(matches!(
                    errs.as_slice(),
                    [OwnershipError::ExclBorrowAliased {
                        func_idx: 0,
                        param_idx: 0,
                        count: 2
                    }]
                ));
            }
            other => panic!("expected ExclBorrowAliased, got {:?}", other),
        }
    }

    #[test]
    fn excl_borrow_used_once_is_clean() {
        let body = [Instruction::LocalGet(0), Instruction::Return];
        let wasm = module_with_body(1, &body, Some(vec![OwnershipKind::ExclBorrow]));
        assert!(verify_from_module(&wasm).is_ok());
    }

    #[test]
    fn unrestricted_used_arbitrarily_is_clean() {
        let body = [
            Instruction::LocalGet(0),
            Instruction::LocalGet(0),
            Instruction::LocalGet(0),
            Instruction::I32Add,
            Instruction::I32Add,
            Instruction::Return,
        ];
        let wasm = module_with_body(1, &body, Some(vec![OwnershipKind::Unrestricted]));
        assert!(verify_from_module(&wasm).is_ok());
    }

    #[test]
    fn module_without_ownership_section_is_trivially_clean() {
        // No section ⇒ no constraints ⇒ Ok.
        let body = [Instruction::I32Const(0), Instruction::Return];
        let wasm = module_with_body(1, &body, None);
        assert!(verify_from_module(&wasm).is_ok());
    }

    #[test]
    fn empty_module_is_trivially_clean() {
        let module = Module::new().finish();
        assert!(verify_from_module(&module).is_ok());
    }

    #[test]
    fn hostile_ownership_count_is_an_error_not_an_abort() {
        // A valid module whose ownership carrier claims 0xFFFF_FFFF
        // entries and carries none. Before the count bound, the verifier
        // tried to allocate ~137 GB here and the process aborted. It must
        // now return a typed error.
        let body = [Instruction::I32Const(0), Instruction::Return];
        let mut module = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([ValType::I32], [ValType::I32]);
        module.section(&types);
        let mut funcs = FunctionSection::new();
        funcs.function(0);
        module.section(&funcs);
        let mut code = CodeSection::new();
        let mut f = Function::new([]);
        for instr in &body {
            f.instruction(instr);
        }
        f.instruction(&Instruction::End);
        code.function(&f);
        module.section(&code);
        let hostile = u32::MAX.to_le_bytes();
        module.section(&CustomSection {
            name: OWNERSHIP_SECTION_NAME.into(),
            data: (&hostile[..]).into(),
        });
        let wasm = module.finish();
        assert!(wasmparser::Validator::new().validate_all(&wasm).is_ok());

        match verify_from_module(&wasm) {
            Err(VerifyError::MalformedCarrier(crate::CarrierError::CountExceedsPayload {
                section: "typedwasm.ownership",
                count: u32::MAX,
                remaining: 0,
                ..
            })) => {}
            other => panic!("expected MalformedCarrier, got {other:?}"),
        }
        // The cross-module export extractor reads the same carrier.
        assert!(matches!(
            crate::extract_exports(&wasm),
            Err(VerifyError::MalformedCarrier(_))
        ));
    }

    // ------------------------------------------------------------------
    // L13 module isolation (negative form) — parity with OCaml
    // Tw_verify.verify_module_isolation (affinescript PR #280, #35).
    // ------------------------------------------------------------------

    /// Module owning its own memory, optionally also importing a memory.
    /// Always carries an (empty) ownership section so the isolation
    /// check is reached (gated behind it, like the OCaml port).
    fn isolation_module(import_memory: bool) -> Vec<u8> {
        use wasm_encoder::{EntityType, MemorySection, MemoryType};
        let mut module = Module::new();

        if import_memory {
            let mut imports = ImportSection::new();
            imports.import(
                "Host",
                "memory",
                EntityType::Memory(MemoryType {
                    minimum: 1,
                    maximum: None,
                    memory64: false,
                    shared: false,
                    page_size_log2: None,
                }),
            );
            module.section(&imports);
        }

        let mut mems = MemorySection::new();
        mems.memory(MemoryType {
            minimum: 1,
            maximum: None,
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
        module.section(&mems);

        // count=0 ownership payload — present so verify_from_module
        // does not short-circuit on "no ownership section ⇒ Ok".
        let payload = build_ownership_section_payload(&[]);
        module.section(&CustomSection {
            name: OWNERSHIP_SECTION_NAME.into(),
            data: payload.as_slice().into(),
        });
        module.finish()
    }

    #[test]
    fn isolated_own_memory_module_is_ok() {
        assert!(verify_from_module(&isolation_module(false)).is_ok());
    }

    #[test]
    fn own_memory_plus_imported_memory_violates_l13() {
        match verify_from_module(&isolation_module(true)) {
            Err(VerifyError::Ownership(errs)) => assert!(errs
                .iter()
                .any(|e| matches!(e, OwnershipError::ModuleNotIsolated { .. }))),
            other => panic!("expected ModuleNotIsolated, got {other:?}"),
        }
    }

    #[test]
    fn imported_memory_without_ownership_section_is_ok() {
        // Contract: no ownership section ⇒ Ok even if it would violate.
        use wasm_encoder::{EntityType, MemorySection, MemoryType};
        let mut module = Module::new();
        let mut imports = ImportSection::new();
        imports.import(
            "Host",
            "memory",
            EntityType::Memory(MemoryType {
                minimum: 1,
                maximum: None,
                memory64: false,
                shared: false,
                page_size_log2: None,
            }),
        );
        module.section(&imports);
        let mut mems = MemorySection::new();
        mems.memory(MemoryType {
            minimum: 1,
            maximum: None,
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
        module.section(&mems);
        assert!(verify_from_module(&module.finish()).is_ok());
    }
}

// ----------------------------------------------------------------------
// L15 capabilities verifier pass (proposal 0001)
// ----------------------------------------------------------------------

#[cfg(feature = "unstable-l15")]
use crate::section::try_parse_capabilities_section_payload;
#[cfg(feature = "unstable-l15")]
use crate::{CapabilitiesError, CAPABILITIES_SECTION_NAME};

/// Pre-scan the module to discover `(import_count, locally_defined_count)`
/// pairs so cross-section verifiers can compute the total wasm function
/// count without re-parsing the whole module per check.
fn function_count(wasm_bytes: &[u8]) -> Result<u32, VerifyError> {
    let parser = Parser::new(0);
    let mut import_count: u32 = 0;
    let mut local_count: u32 = 0;
    for payload in parser.parse_all(wasm_bytes) {
        match payload? {
            Payload::ImportSection(reader) => {
                for import in reader.into_imports() {
                    let import = import?;
                    if matches!(import.ty, wasmparser::TypeRef::Func(_)) {
                        import_count += 1;
                    }
                }
            }
            Payload::FunctionSection(reader) => {
                local_count = reader.count();
            }
            _ => {}
        }
    }
    Ok(import_count + local_count)
}

/// Check function and capability indices in `typedwasm.capabilities`.
/// Returns all index violations; an absent section or unsupported version
/// yields an empty list. Required capability lists are sorted and
/// deduplicated by the codec before checking.
///
/// # Errors
///
/// Propagates module decoding errors as [`VerifyError::Parse`] and rejected
/// carrier counts or name lengths as [`VerifyError::MalformedCarrier`].
#[cfg(feature = "unstable-l15")]
pub fn verify_capabilities_from_module(
    wasm_bytes: &[u8],
) -> Result<Vec<CapabilitiesError>, VerifyError> {
    // Locate the capabilities custom section.
    let parser = Parser::new(0);
    let mut payload_bytes: Option<Vec<u8>> = None;
    for payload in parser.parse_all(wasm_bytes) {
        if let Payload::CustomSection(reader) = payload? {
            if reader.name() == CAPABILITIES_SECTION_NAME {
                payload_bytes = Some(reader.data().to_vec());
                break;
            }
        }
    }
    let Some(payload) = payload_bytes else {
        // No capabilities section: nothing constrained, verify trivially.
        return Ok(vec![]);
    };
    let Some((capabilities, functions)) = try_parse_capabilities_section_payload(&payload)? else {
        // Unsupported version: lenient — return no errors. Producers
        // emitting a version we don't know are not our problem; they
        // should bump the verifier first.
        return Ok(vec![]);
    };

    let fn_count = function_count(wasm_bytes)?;
    let cap_count = capabilities.len() as u32;
    let mut errors = Vec::new();

    for (entry_idx, fc) in functions.iter().enumerate() {
        let entry_idx = entry_idx as u32;
        if fc.func_idx >= fn_count {
            errors.push(CapabilitiesError::FuncIdxOutOfRange {
                entry_idx,
                func_idx: fc.func_idx,
                function_count: fn_count,
            });
        }
        for &cap_idx in &fc.required {
            if cap_idx >= cap_count {
                errors.push(CapabilitiesError::CapabilityIdxOutOfRange {
                    entry_idx,
                    func_idx: fc.func_idx,
                    cap_idx,
                    capability_count: cap_count,
                });
            }
        }
    }
    Ok(errors)
}

// ----------------------------------------------------------------------
// L2 access-sites verifier pass (proposal 0002)
// ----------------------------------------------------------------------

#[cfg(feature = "unstable-l2")]
use crate::section::{
    try_parse_access_sites_section_payload, try_parse_regions_section_payload, FieldEntry,
    RegionEntry, WasmTy, ACCESS_SITE_UNPINNED,
};
#[cfg(feature = "unstable-l2")]
use crate::{
    AccessSiteError, AccessTypingError, AccessTypingReport, ACCESS_SITES_SECTION_NAME,
    REGIONS_SECTION_NAME,
};

/// Check the function, region and field indices in `typedwasm.access-sites`.
/// Returns all index violations without checking instruction offsets.
/// An absent access-sites section yields an empty list. Missing or
/// unsupported regions yield [`AccessSiteError::MissingDependentRegions`];
/// with supported regions, an unsupported access-sites version yields an
/// empty list.
///
/// # Errors
///
/// Propagates module decoding errors as [`VerifyError::Parse`] and rejected
/// counts or name lengths in decoded carriers as
/// [`VerifyError::MalformedCarrier`].
#[cfg(feature = "unstable-l2")]
pub fn verify_access_sites_from_module(
    wasm_bytes: &[u8],
) -> Result<Vec<AccessSiteError>, VerifyError> {
    // Collect both companion sections in a single pass.
    let parser = Parser::new(0);
    let mut access_sites_payload: Option<Vec<u8>> = None;
    let mut regions_payload: Option<Vec<u8>> = None;
    for payload in parser.parse_all(wasm_bytes) {
        if let Payload::CustomSection(reader) = payload? {
            match reader.name() {
                ACCESS_SITES_SECTION_NAME => {
                    access_sites_payload = Some(reader.data().to_vec());
                }
                REGIONS_SECTION_NAME => {
                    regions_payload = Some(reader.data().to_vec());
                }
                _ => {}
            }
        }
    }
    let Some(access_payload) = access_sites_payload else {
        // No access-sites section: trivially verified. Note that absence
        // of the section means "no claim made about L2 enforcement,"
        // not "claim of compliance" — separate concern.
        return Ok(vec![]);
    };
    // MissingDependentCarrier check (proposal 0002 §"Producer obligations" #2):
    // access-sites without regions is a hard error.
    let Some(regions_bytes) = regions_payload else {
        return Ok(vec![AccessSiteError::MissingDependentRegions]);
    };
    let Some(regions) = try_parse_regions_section_payload(&regions_bytes)? else {
        // Regions section present but unparseable (version mismatch).
        // Treat as missing for MissingDependentCarrier purposes —
        // we can't validate against a table we can't read.
        return Ok(vec![AccessSiteError::MissingDependentRegions]);
    };
    let Some(entries) = try_parse_access_sites_section_payload(&access_payload)? else {
        // Unsupported access-sites version: lenient, no errors.
        return Ok(vec![]);
    };

    let fn_count = function_count(wasm_bytes)?;
    let region_count = regions.len() as u32;
    let mut errors = Vec::new();

    for (entry_idx, e) in entries.iter().enumerate() {
        let entry_idx = entry_idx as u32;
        if e.func_idx >= fn_count {
            errors.push(AccessSiteError::FuncIdxOutOfRange {
                entry_idx,
                func_idx: e.func_idx,
                function_count: fn_count,
            });
        }
        if e.region_id >= region_count {
            errors.push(AccessSiteError::RegionIdOutOfRange {
                entry_idx,
                region_id: e.region_id,
                region_count,
            });
            // If region_id is out of bounds we cannot meaningfully
            // check field_id — skip to next entry.
            continue;
        }
        let field_count = regions[e.region_id as usize].fields.len() as u32;
        if e.field_id >= field_count {
            errors.push(AccessSiteError::FieldIdOutOfRange {
                entry_idx,
                region_id: e.region_id,
                field_id: e.field_id,
                field_count,
            });
        }
    }
    Ok(errors)
}

// ----------------------------------------------------------------------
// L2 access-TYPING verifier pass (proposal 0002 `AccessSiteMisalignment`,
// discharged at decode time)
// ----------------------------------------------------------------------

/// Canonical tag for the typed memory load/store opcodes the producer
/// emits. Lets the typing check compare an instruction against a field
/// type without re-matching every `wasmparser::Operator` variant.
#[cfg(feature = "unstable-l2")]
#[derive(Clone, Copy, PartialEq, Eq)]
enum MemOp {
    I32Load,
    I32Store,
    I32Load8U,
    I32Load8S,
    I32Store8,
    I32Load16U,
    I32Load16S,
    I32Store16,
    I64Load,
    I64Store,
    F32Load,
    F32Store,
    F64Load,
    F64Store,
}

#[cfg(feature = "unstable-l2")]
impl MemOp {
    fn name(self) -> &'static str {
        match self {
            MemOp::I32Load => "i32.load",
            MemOp::I32Store => "i32.store",
            MemOp::I32Load8U => "i32.load8_u",
            MemOp::I32Load8S => "i32.load8_s",
            MemOp::I32Store8 => "i32.store8",
            MemOp::I32Load16U => "i32.load16_u",
            MemOp::I32Load16S => "i32.load16_s",
            MemOp::I32Store16 => "i32.store16",
            MemOp::I64Load => "i64.load",
            MemOp::I64Store => "i64.store",
            MemOp::F32Load => "f32.load",
            MemOp::F32Store => "f32.store",
            MemOp::F64Load => "f64.load",
            MemOp::F64Store => "f64.store",
        }
    }
}

/// Classify an operator as a typed memory op, returning its tag and
/// static memarg offset. `None` for any non-memory operator.
#[cfg(feature = "unstable-l2")]
fn classify_mem_op(op: &Operator<'_>) -> Option<(MemOp, u64)> {
    use wasmparser::Operator as O;
    let pair = match op {
        O::I32Load { memarg } => (MemOp::I32Load, memarg.offset),
        O::I32Store { memarg } => (MemOp::I32Store, memarg.offset),
        O::I32Load8U { memarg } => (MemOp::I32Load8U, memarg.offset),
        O::I32Load8S { memarg } => (MemOp::I32Load8S, memarg.offset),
        O::I32Load16U { memarg } => (MemOp::I32Load16U, memarg.offset),
        O::I32Load16S { memarg } => (MemOp::I32Load16S, memarg.offset),
        O::I32Store8 { memarg } => (MemOp::I32Store8, memarg.offset),
        O::I32Store16 { memarg } => (MemOp::I32Store16, memarg.offset),
        O::I64Load { memarg } => (MemOp::I64Load, memarg.offset),
        O::I64Store { memarg } => (MemOp::I64Store, memarg.offset),
        O::F32Load { memarg } => (MemOp::F32Load, memarg.offset),
        O::F32Store { memarg } => (MemOp::F32Store, memarg.offset),
        O::F64Load { memarg } => (MemOp::F64Load, memarg.offset),
        O::F64Store { memarg } => (MemOp::F64Store, memarg.offset),
        _ => return None,
    };
    Some(pair)
}

/// A short token naming an operator, for error messages. Memory ops use
/// their canonical wasm name; others use the leading word of the Debug
/// form (e.g. `LocalGet`, `I32Const`, `Drop`).
#[cfg(feature = "unstable-l2")]
fn operator_token(op: &Operator<'_>) -> String {
    if let Some((m, _)) = classify_mem_op(op) {
        return m.name().to_string();
    }
    let dbg = format!("{op:?}");
    dbg.split([' ', '(', '{'])
        .next()
        .filter(|s| !s.is_empty())
        .unwrap_or("<op>")
        .to_string()
}

/// Is `m` a legal load OR store for a field of type `wty`? Loads carry
/// signedness (so an `i8` field demands `load8_s`, a `u8` field
/// `load8_u`); stores collapse signedness (only `store8` / `store16`
/// exist). Mirrors the producer's `scalar_load_op` / `scalar_store_op`.
#[cfg(feature = "unstable-l2")]
fn mem_op_matches_field(m: MemOp, wty: WasmTy) -> bool {
    use MemOp::*;
    let allowed: &[MemOp] = match wty {
        WasmTy::U8 | WasmTy::WBool => &[I32Load8U, I32Store8],
        WasmTy::I8 => &[I32Load8S, I32Store8],
        WasmTy::U16 => &[I32Load16U, I32Store16],
        WasmTy::I16 => &[I32Load16S, I32Store16],
        WasmTy::U32 | WasmTy::I32 => &[I32Load, I32Store],
        WasmTy::U64 | WasmTy::I64 => &[I64Load, I64Store],
        WasmTy::F32 => &[F32Load, F32Store],
        WasmTy::F64 => &[F64Load, F64Store],
        WasmTy::NotApplicable => &[],
    };
    allowed.contains(&m)
}

/// Byte size of a field's storage: a scalar's natural width, or a 4-byte
/// handle for a pointer field. Mirrors the producer's `resolve_field`
/// sizing so the two offset computations agree.
#[cfg(feature = "unstable-l2")]
fn field_byte_size(f: &FieldEntry) -> u32 {
    f.wasm_ty.byte_width().unwrap_or(4)
}

/// The byte offset of `field_id` within `region`: the saturating sum of
/// the sizes (× cardinality) of the fields before it. Same arithmetic as
/// the producer's `resolve_field`; the T4 layout-equivalence lemma will
/// prove these two implementations agree.
#[cfg(feature = "unstable-l2")]
fn field_byte_offset(region: &RegionEntry, field_id: usize) -> u32 {
    let mut off: u32 = 0;
    for f in region.fields.iter().take(field_id) {
        off = off.saturating_add(field_byte_size(f).saturating_mul(f.cardinality));
    }
    off
}

/// What the decode found at a pinned byte offset.
#[cfg(feature = "unstable-l2")]
enum OpProbe {
    /// The offset is at or past the end of the function body.
    PastEnd { body_len: u32 },
    /// The offset is inside the body but no operator starts there (it
    /// points into the locals vector or into the middle of an
    /// instruction's immediates).
    NotABoundary,
    /// An operator starts exactly at the offset.
    At {
        /// `Some((tag, memarg_offset))` iff the operator is a memory op.
        mem: Option<(MemOp, u64)>,
        /// Short token naming the operator, for error messages.
        token: String,
    },
}

/// Decode `body` and report the operator that starts at `byte_offset`,
/// where the offset is counted from the first byte after the body's size
/// prefix (the start of the locals vector), exactly as ADR-0003 /
/// proposal 0002 define `instruction_byte_offset`. wasmparser's
/// `FunctionBody::range` starts at that same byte, so the relative
/// position of each operator is `absolute_offset - range.start`.
///
/// An offset at or past the body length returns `PastEnd` without decoding.
/// For an in-range offset, streams the whole body once without allocating
/// the operator list. It records the operator at the offset but keeps
/// decoding to the end and
/// then checks for trailing bytes, so a malformed instruction anywhere in
/// the body is a decode error rather than being hidden behind a
/// well-typed pinned site.
#[cfg(feature = "unstable-l2")]
fn probe_op_at(body: FunctionBody<'_>, byte_offset: u32) -> Result<OpProbe, BinaryReaderError> {
    let range = body.range();
    let body_len = u32::try_from(range.len()).unwrap_or(u32::MAX);
    if byte_offset >= body_len {
        return Ok(OpProbe::PastEnd { body_len });
    }
    let target = range.start + byte_offset as usize;
    let mut reader = body.get_operators_reader()?;
    // If no operator starts at the target, the offset falls before the
    // first operator (inside the locals vector) or strictly inside an
    // instruction.
    let mut found = OpProbe::NotABoundary;
    while !reader.eof() {
        let (op, pos) = reader.read_with_offset()?;
        if pos == target {
            found = OpProbe::At {
                mem: classify_mem_op(&op),
                token: operator_token(&op),
            };
        }
    }
    reader.finish()?;
    Ok(found)
}

/// Check pinned access sites against scalar field types, widths and offsets.
/// Pinned offsets count bytes from the start of the function's locals
/// vector (ADR-0003) and must identify the start of a matching load/store
/// whose static offset and extent agree with the region schema.
/// Returns successful and declared-only counts plus site violations;
/// declared-only sites are counted without validation. An absent companion
/// section yields an empty report. With both sections present, an unsupported
/// version yields an empty report unless either codec returns an error.
/// Run [`verify_access_sites_from_module`] as well to check carrier
/// dependencies and indices.
///
/// # Errors
///
/// Propagates module and inspected-body decoding errors as
/// [`VerifyError::Parse`], and rejected carrier counts or name lengths as
/// [`VerifyError::MalformedCarrier`]. Site violations stay in the report.
#[cfg(feature = "unstable-l2")]
pub fn verify_access_typing_from_module(
    wasm_bytes: &[u8],
) -> Result<AccessTypingReport, VerifyError> {
    // Single pass: both carrier payloads, every function body, and the
    // import count (to map a global func index to a body index).
    let parser = Parser::new(0);
    let mut access_payload: Option<Vec<u8>> = None;
    let mut regions_payload: Option<Vec<u8>> = None;
    let mut bodies: Vec<FunctionBody<'_>> = Vec::new();
    let mut import_count: u32 = 0;
    for payload in parser.parse_all(wasm_bytes) {
        match payload? {
            Payload::ImportSection(reader) => {
                for import in reader.into_imports() {
                    if matches!(import?.ty, wasmparser::TypeRef::Func(_)) {
                        import_count += 1;
                    }
                }
            }
            Payload::CustomSection(reader) => match reader.name() {
                ACCESS_SITES_SECTION_NAME => access_payload = Some(reader.data().to_vec()),
                REGIONS_SECTION_NAME => regions_payload = Some(reader.data().to_vec()),
                _ => {}
            },
            Payload::CodeSectionEntry(body) => bodies.push(body),
            _ => {}
        }
    }

    let mut report = AccessTypingReport::default();

    // No access-sites section ⇒ no claim made ⇒ empty report. Without a
    // regions companion we cannot resolve field types, so there is
    // nothing to type-check (the bounds pass reports the missing-carrier
    // hard error separately).
    let (Some(access_payload), Some(regions_bytes)) = (access_payload, regions_payload) else {
        return Ok(report);
    };
    let (Some(regions), Some(entries)) = (
        try_parse_regions_section_payload(&regions_bytes)?,
        try_parse_access_sites_section_payload(&access_payload)?,
    ) else {
        return Ok(report);
    };

    let region_count = regions.len() as u32;

    for (entry_idx, e) in entries.iter().enumerate() {
        let entry_idx = entry_idx as u32;

        // Declared-only sites are counted, not checked.
        if e.instruction_byte_offset == ACCESS_SITE_UNPINNED {
            report.declared_only += 1;
            continue;
        }
        let byte_offset = e.instruction_byte_offset;

        // Resolve region + field (typing can't proceed without them).
        if e.region_id >= region_count {
            report.errors.push(AccessTypingError::UnresolvableEntry {
                entry_idx,
                reason: format!(
                    "region_id {} out of range (region_count = {region_count})",
                    e.region_id
                ),
            });
            continue;
        }
        let region = &regions[e.region_id as usize];
        let field_count = region.fields.len() as u32;
        if e.field_id >= field_count {
            report.errors.push(AccessTypingError::UnresolvableEntry {
                entry_idx,
                reason: format!(
                    "field_id {} out of range for region {} (field_count = {field_count})",
                    e.field_id, e.region_id
                ),
            });
            continue;
        }
        let field = &region.fields[e.field_id as usize];

        // Resolve the function body (imports are opaque — skip).
        let Some(body_idx) = e.func_idx.checked_sub(import_count) else {
            report.errors.push(AccessTypingError::UnresolvableEntry {
                entry_idx,
                reason: format!(
                    "func_idx {} is an imported function (no body to inspect)",
                    e.func_idx
                ),
            });
            continue;
        };
        let body_idx = body_idx as usize;
        if body_idx >= bodies.len() {
            report.errors.push(AccessTypingError::UnresolvableEntry {
                entry_idx,
                reason: format!("func_idx {} has no local body", e.func_idx),
            });
            continue;
        }

        let expected_wty = field.wasm_ty;
        let field_offset = field_byte_offset(region, e.field_id as usize);

        // A scalar field has a width; a pointer field does not — a pinned
        // scalar access into a pointer field is a producer error.
        let Some(field_width) = expected_wty.byte_width() else {
            report.errors.push(AccessTypingError::AccessTypeMismatch {
                entry_idx,
                region_id: e.region_id,
                field_id: e.field_id,
                expected: format!("{:?} (pointer field — not a scalar access)", field.kind),
                found: "pinned scalar load/store".to_string(),
            });
            continue;
        };

        // Field extent must stay inside the declared region size.
        if field_offset.saturating_add(field_width) > region.region_byte_size {
            report.errors.push(AccessTypingError::AccessOutOfRegionBounds {
                entry_idx,
                region_id: e.region_id,
                field_id: e.field_id,
                field_offset,
                field_width,
                region_byte_size: region.region_byte_size,
            });
            continue;
        }

        // Decode the instruction at the pinned byte offset (ADR-0003).
        let (mem, token) = match probe_op_at(bodies[body_idx].clone(), byte_offset)? {
            OpProbe::PastEnd { body_len } => {
                report
                    .errors
                    .push(AccessTypingError::AccessSiteOffsetOutOfRange {
                        entry_idx,
                        func_idx: e.func_idx,
                        byte_offset,
                        body_len,
                    });
                continue;
            }
            OpProbe::NotABoundary => {
                report
                    .errors
                    .push(AccessTypingError::AccessSiteNotAnInstructionBoundary {
                        entry_idx,
                        func_idx: e.func_idx,
                        byte_offset,
                    });
                continue;
            }
            OpProbe::At { mem, token } => (mem, token),
        };
        let Some((mem_op, memarg_offset)) = mem else {
            report
                .errors
                .push(AccessTypingError::AccessSiteNotAMemoryOp {
                    entry_idx,
                    func_idx: e.func_idx,
                    byte_offset,
                    found: token,
                });
            continue;
        };

        // Width / type agreement.
        if !mem_op_matches_field(mem_op, expected_wty) {
            report.errors.push(AccessTypingError::AccessTypeMismatch {
                entry_idx,
                region_id: e.region_id,
                field_id: e.field_id,
                expected: format!("{expected_wty:?}"),
                found: mem_op.name().to_string(),
            });
            continue;
        }

        // Static offset agreement.
        if memarg_offset != field_offset as u64 {
            report.errors.push(AccessTypingError::AccessOffsetMismatch {
                entry_idx,
                region_id: e.region_id,
                field_id: e.field_id,
                expected_offset: field_offset,
                found_offset: memarg_offset,
            });
            continue;
        }

        report.type_verified += 1;
    }

    Ok(report)
}

// ----------------------------------------------------------------------
// Tests — capabilities + access-sites verifier passes
// ----------------------------------------------------------------------

#[cfg(all(test, feature = "unstable-l15"))]
mod capabilities_verifier_tests {
    use super::*;
    use crate::section::{
        build_capabilities_section_payload, CapabilityEntry, FunctionCapabilities,
    };
    use wasm_encoder::{
        CodeSection, CustomSection, Function, FunctionSection, Instruction, Module, TypeSection,
        ValType,
    };

    /// Build a valid wasm module with `n_locals` empty `() -> ()`
    /// functions. wasm validation requires that FunctionSection and
    /// CodeSection have matching counts; this helper enforces that
    /// invariant so tests can focus on the section we're verifying.
    fn module_with_n_funcs(n_locals: u32) -> Module {
        let mut module = Module::new();
        let mut types = TypeSection::new();
        types
            .ty()
            .function(Vec::<ValType>::new(), Vec::<ValType>::new());
        module.section(&types);
        let mut funcs = FunctionSection::new();
        for _ in 0..n_locals {
            funcs.function(0);
        }
        module.section(&funcs);
        let mut code = CodeSection::new();
        for _ in 0..n_locals {
            let mut f = Function::new([]);
            f.instruction(&Instruction::End);
            code.function(&f);
        }
        module.section(&code);
        module
    }

    fn empty_module_with_function_section(n_locals: u32) -> Vec<u8> {
        module_with_n_funcs(n_locals).finish()
    }

    fn module_with_capabilities(
        n_locals: u32,
        caps: Vec<CapabilityEntry>,
        funs: Vec<FunctionCapabilities>,
    ) -> Vec<u8> {
        let mut module = module_with_n_funcs(n_locals);
        let payload = build_capabilities_section_payload(&caps, &funs);
        module.section(&CustomSection {
            name: CAPABILITIES_SECTION_NAME.into(),
            data: (&payload[..]).into(),
        });
        module.finish()
    }

    #[test]
    fn module_without_section_verifies_trivially() {
        let bytes = empty_module_with_function_section(2);
        assert_eq!(verify_capabilities_from_module(&bytes).unwrap(), vec![]);
    }

    #[test]
    fn well_formed_capabilities_verifies_clean() {
        let bytes = module_with_capabilities(
            3,
            vec![
                CapabilityEntry { name: "net".into() },
                CapabilityEntry { name: "fs".into() },
            ],
            vec![FunctionCapabilities {
                func_idx: 1,
                required: vec![0],
            }],
        );
        assert_eq!(verify_capabilities_from_module(&bytes).unwrap(), vec![]);
    }

    #[test]
    fn out_of_bounds_func_idx_is_flagged() {
        let bytes = module_with_capabilities(
            2,
            vec![CapabilityEntry { name: "net".into() }],
            vec![FunctionCapabilities {
                func_idx: 99, // module has only 2 functions
                required: vec![0],
            }],
        );
        let errors = verify_capabilities_from_module(&bytes).unwrap();
        assert_eq!(errors.len(), 1);
        assert!(matches!(
            errors[0],
            CapabilitiesError::FuncIdxOutOfRange {
                entry_idx: 0,
                func_idx: 99,
                function_count: 2,
            }
        ));
    }

    #[test]
    fn out_of_bounds_capability_index_is_flagged() {
        let bytes = module_with_capabilities(
            2,
            vec![CapabilityEntry { name: "net".into() }], // 1 capability
            vec![FunctionCapabilities {
                func_idx: 0,
                required: vec![0, 5], // 5 is out of bounds
            }],
        );
        let errors = verify_capabilities_from_module(&bytes).unwrap();
        assert_eq!(errors.len(), 1);
        assert!(matches!(
            errors[0],
            CapabilitiesError::CapabilityIdxOutOfRange {
                entry_idx: 0,
                func_idx: 0,
                cap_idx: 5,
                capability_count: 1,
            }
        ));
    }

    #[test]
    fn imports_count_toward_function_count() {
        use wasm_encoder::{EntityType, ImportSection};
        let mut module = Module::new();
        let mut types = TypeSection::new();
        types
            .ty()
            .function(Vec::<ValType>::new(), Vec::<ValType>::new());
        module.section(&types);
        let mut imports = ImportSection::new();
        imports.import("env", "host", EntityType::Function(0));
        module.section(&imports);
        let mut funcs = FunctionSection::new();
        funcs.function(0); // local func at index 1 (after the 1 import)
        module.section(&funcs);
        let mut code = CodeSection::new();
        let mut f = Function::new([]);
        f.instruction(&Instruction::End);
        code.function(&f);
        module.section(&code);
        let caps = vec![CapabilityEntry { name: "x".into() }];
        let funs = vec![FunctionCapabilities {
            func_idx: 1, // valid: imported = 1, local = 1, total = 2
            required: vec![0],
        }];
        let payload = build_capabilities_section_payload(&caps, &funs);
        module.section(&CustomSection {
            name: CAPABILITIES_SECTION_NAME.into(),
            data: (&payload[..]).into(),
        });
        assert_eq!(
            verify_capabilities_from_module(&module.finish()).unwrap(),
            vec![]
        );
    }
}

#[cfg(all(test, feature = "unstable-l2"))]
mod access_sites_verifier_tests {
    use super::*;
    use crate::section::{
        build_access_sites_section_payload, build_regions_section_payload, AccessSiteEntry,
        FieldEntry, FieldKind, Nullability, RegionEntry, WasmTy, NO_TARGET_REGION,
    };
    use wasm_encoder::{
        CodeSection, CustomSection, Function, FunctionSection, Instruction, Module, TypeSection,
        ValType,
    };

    fn scalar_field(name: &str, ty: WasmTy) -> FieldEntry {
        FieldEntry {
            name: name.into(),
            kind: FieldKind::Scalar,
            wasm_ty: ty,
            target_region: NO_TARGET_REGION,
            nullability: Nullability::NonNull,
            cardinality: 1,
        }
    }

    fn module_with_sections(
        n_locals: u32,
        regions: Option<Vec<RegionEntry>>,
        entries: Option<Vec<AccessSiteEntry>>,
    ) -> Vec<u8> {
        let mut module = Module::new();
        let mut types = TypeSection::new();
        types
            .ty()
            .function(Vec::<ValType>::new(), Vec::<ValType>::new());
        module.section(&types);
        let mut funcs = FunctionSection::new();
        for _ in 0..n_locals {
            funcs.function(0);
        }
        module.section(&funcs);
        let mut code = CodeSection::new();
        for _ in 0..n_locals {
            let mut f = Function::new([]);
            f.instruction(&Instruction::End);
            code.function(&f);
        }
        module.section(&code);
        if let Some(regions) = regions {
            let bytes = build_regions_section_payload(&regions);
            module.section(&CustomSection {
                name: REGIONS_SECTION_NAME.into(),
                data: (&bytes[..]).into(),
            });
        }
        if let Some(entries) = entries {
            let bytes = build_access_sites_section_payload(&entries);
            module.section(&CustomSection {
                name: ACCESS_SITES_SECTION_NAME.into(),
                data: (&bytes[..]).into(),
            });
        }
        module.finish()
    }

    #[test]
    fn module_without_access_sites_section_verifies_trivially() {
        let bytes = module_with_sections(2, None, None);
        assert_eq!(verify_access_sites_from_module(&bytes).unwrap(), vec![]);
    }

    #[test]
    fn access_sites_without_regions_is_missing_dependent_carrier() {
        let entries = vec![AccessSiteEntry {
            func_idx: 0,
            instruction_byte_offset: 7,
            region_id: 0,
            field_id: 0,
        }];
        let bytes = module_with_sections(2, None, Some(entries));
        let errors = verify_access_sites_from_module(&bytes).unwrap();
        assert_eq!(errors, vec![AccessSiteError::MissingDependentRegions]);
    }

    #[test]
    fn well_formed_access_sites_verifies_clean() {
        let regions = vec![RegionEntry {
            name: "R".into(),
            fields: vec![scalar_field("f", WasmTy::I32), scalar_field("g", WasmTy::F64)],
            region_byte_size: 12,
        }];
        let entries = vec![AccessSiteEntry {
            func_idx: 0,
            instruction_byte_offset: 7,
            region_id: 0,
            field_id: 1,
        }];
        let bytes = module_with_sections(2, Some(regions), Some(entries));
        assert_eq!(verify_access_sites_from_module(&bytes).unwrap(), vec![]);
    }

    #[test]
    fn out_of_bounds_func_idx_is_flagged() {
        let regions = vec![RegionEntry {
            name: "R".into(),
            fields: vec![scalar_field("f", WasmTy::I32)],
            region_byte_size: 4,
        }];
        let entries = vec![AccessSiteEntry {
            func_idx: 42, // module has 2 funcs
            instruction_byte_offset: 0,
            region_id: 0,
            field_id: 0,
        }];
        let bytes = module_with_sections(2, Some(regions), Some(entries));
        let errors = verify_access_sites_from_module(&bytes).unwrap();
        assert!(matches!(
            errors.as_slice(),
            [AccessSiteError::FuncIdxOutOfRange {
                func_idx: 42,
                function_count: 2,
                ..
            }]
        ));
    }

    #[test]
    fn out_of_bounds_region_id_is_flagged_and_skips_field_check() {
        let regions = vec![RegionEntry {
            name: "R".into(),
            fields: vec![scalar_field("f", WasmTy::I32)],
            region_byte_size: 4,
        }];
        let entries = vec![AccessSiteEntry {
            func_idx: 0,
            instruction_byte_offset: 0,
            region_id: 99, // module has 1 region
            field_id: 99,  // would-be out of bounds, but skipped
        }];
        let bytes = module_with_sections(2, Some(regions), Some(entries));
        let errors = verify_access_sites_from_module(&bytes).unwrap();
        assert_eq!(errors.len(), 1);
        assert!(matches!(
            errors[0],
            AccessSiteError::RegionIdOutOfRange {
                region_id: 99,
                region_count: 1,
                ..
            }
        ));
    }

    #[test]
    fn out_of_bounds_field_id_is_flagged() {
        let regions = vec![RegionEntry {
            name: "R".into(),
            fields: vec![scalar_field("f", WasmTy::I32)],
            region_byte_size: 4,
        }];
        let entries = vec![AccessSiteEntry {
            func_idx: 0,
            instruction_byte_offset: 0,
            region_id: 0,
            field_id: 7, // region R has 1 field
        }];
        let bytes = module_with_sections(2, Some(regions), Some(entries));
        let errors = verify_access_sites_from_module(&bytes).unwrap();
        assert_eq!(errors.len(), 1);
        assert!(matches!(
            errors[0],
            AccessSiteError::FieldIdOutOfRange {
                region_id: 0,
                field_id: 7,
                field_count: 1,
                ..
            }
        ));
    }

    // ---- ADR-0003 byte-offset resolution (access-typing pass) ----------

    /// One `(i32) -> i32` function whose body is `[local.get 0,
    /// i32.load offset=0]` with `n_i32_locals` declared i32 locals, a
    /// memory, a regions carrier (`R { f: i32 }`) and the given raw
    /// access-sites payload. Returns the bytes and the byte offset at
    /// which the `i32.load` starts, read back from the encoder.
    fn typed_load_module_raw(n_i32_locals: u32, access_payload: &[u8]) -> (Vec<u8>, u32) {
        let mut types = TypeSection::new();
        types.ty().function([ValType::I32], [ValType::I32]);
        let mut funcs = FunctionSection::new();
        funcs.function(0);
        let mut mems = wasm_encoder::MemorySection::new();
        mems.memory(wasm_encoder::MemoryType {
            minimum: 1,
            maximum: None,
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
        // No declaration group at all when there are no locals, so the
        // locals vector is the single byte 0x00.
        let locals: Vec<(u32, ValType)> = if n_i32_locals == 0 {
            vec![]
        } else {
            vec![(n_i32_locals, ValType::I32)]
        };
        let mut f = Function::new(locals);
        f.instruction(&Instruction::LocalGet(0));
        let load_at = f.byte_len() as u32;
        f.instruction(&Instruction::I32Load(wasm_encoder::MemArg {
            offset: 0,
            align: 2,
            memory_index: 0,
        }));
        f.instruction(&Instruction::End);
        let mut code = CodeSection::new();
        code.function(&f);

        let mut module = Module::new();
        module.section(&types);
        module.section(&funcs);
        module.section(&mems);
        module.section(&code);
        let regions = vec![RegionEntry {
            name: "R".into(),
            fields: vec![scalar_field("f", WasmTy::I32)],
            region_byte_size: 4,
        }];
        let rb = build_regions_section_payload(&regions);
        module.section(&CustomSection {
            name: REGIONS_SECTION_NAME.into(),
            data: (&rb[..]).into(),
        });
        module.section(&CustomSection {
            name: ACCESS_SITES_SECTION_NAME.into(),
            data: access_payload.into(),
        });
        let bytes = module.finish();
        assert!(wasmparser::Validator::new().validate_all(&bytes).is_ok());
        (bytes, load_at)
    }

    fn typed_load_module(n_i32_locals: u32, entries: &[AccessSiteEntry]) -> (Vec<u8>, u32) {
        typed_load_module_raw(n_i32_locals, &build_access_sites_section_payload(entries))
    }

    fn site(offset: u32) -> AccessSiteEntry {
        AccessSiteEntry {
            func_idx: 0,
            instruction_byte_offset: offset,
            region_id: 0,
            field_id: 0,
        }
    }

    #[test]
    fn byte_offset_of_the_load_type_verifies() {
        // With 1 declared local the locals vector is 3 bytes and
        // local.get 0 is 2, so the load is at byte 5 — not at index 1.
        let (_, load_at) = typed_load_module(1, &[]);
        assert_eq!(load_at, 5);
        let (bytes, _) = typed_load_module(1, &[site(load_at)]);
        let report = verify_access_typing_from_module(&bytes).unwrap();
        assert_eq!(report.type_verified, 1, "{:?}", report.errors);
        assert!(report.errors.is_empty());
    }

    #[test]
    fn operator_index_is_not_accepted_as_a_byte_offset() {
        // The pre-fix convention: operator index 1. With a non-empty
        // locals vector, byte 1 is inside the locals declaration, so it is
        // not an instruction boundary.
        let (bytes, _) = typed_load_module(1, &[site(1)]);
        let report = verify_access_typing_from_module(&bytes).unwrap();
        assert_eq!(report.type_verified, 0);
        assert!(
            matches!(
                report.errors.as_slice(),
                [AccessTypingError::AccessSiteNotAnInstructionBoundary { byte_offset: 1, .. }]
            ),
            "got {:?}",
            report.errors
        );
    }

    #[test]
    fn offset_inside_an_instruction_is_not_a_boundary() {
        // load_at + 1 is the i32.load's alignment immediate.
        let (_, load_at) = typed_load_module(0, &[]);
        let (bytes, _) = typed_load_module(0, &[site(load_at + 1)]);
        let report = verify_access_typing_from_module(&bytes).unwrap();
        assert!(
            matches!(
                report.errors.as_slice(),
                [AccessTypingError::AccessSiteNotAnInstructionBoundary { .. }]
            ),
            "got {:?}",
            report.errors
        );
    }

    #[test]
    fn offset_of_a_non_memory_op_is_rejected() {
        // With no locals, byte 0 is the empty locals vector and byte 1 is
        // local.get 0.
        let (bytes, _) = typed_load_module(0, &[site(1)]);
        let report = verify_access_typing_from_module(&bytes).unwrap();
        assert!(
            matches!(
                report.errors.as_slice(),
                [AccessTypingError::AccessSiteNotAMemoryOp { byte_offset: 1, .. }]
            ),
            "got {:?}",
            report.errors
        );
    }

    #[test]
    fn offset_past_the_body_is_out_of_range() {
        // Body: locals(1) + local.get(2) + i32.load(3) + end(1) = 7 bytes.
        let (bytes, _) = typed_load_module(0, &[site(7)]);
        let report = verify_access_typing_from_module(&bytes).unwrap();
        assert!(
            matches!(
                report.errors.as_slice(),
                [AccessTypingError::AccessSiteOffsetOutOfRange {
                    byte_offset: 7,
                    body_len: 7,
                    ..
                }]
            ),
            "got {:?}",
            report.errors
        );
    }

    #[test]
    fn malformed_operator_after_the_pinned_load_is_a_decode_error() {
        // A well-typed i32.load at the pinned offset, followed by an
        // illegal opcode (0xFF). Stopping the decode at the pinned site
        // would report the site as type-verified and let the gate admit
        // an undecodable body; the rest of the body must be decoded.
        let mut types = TypeSection::new();
        types.ty().function([ValType::I32], [ValType::I32]);
        let mut funcs = FunctionSection::new();
        funcs.function(0);
        let mut mems = wasm_encoder::MemorySection::new();
        mems.memory(wasm_encoder::MemoryType {
            minimum: 1,
            maximum: None,
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
        let mut f = Function::new(Vec::<(u32, ValType)>::new());
        f.instruction(&Instruction::LocalGet(0));
        let load_at = f.byte_len() as u32;
        f.instruction(&Instruction::I32Load(wasm_encoder::MemArg {
            offset: 0,
            align: 2,
            memory_index: 0,
        }));
        f.raw([0xFF]);
        f.instruction(&Instruction::End);
        let mut code = CodeSection::new();
        code.function(&f);
        let mut module = Module::new();
        module.section(&types);
        module.section(&funcs);
        module.section(&mems);
        module.section(&code);
        let regions = vec![RegionEntry {
            name: "R".into(),
            fields: vec![scalar_field("f", WasmTy::I32)],
            region_byte_size: 4,
        }];
        let rb = build_regions_section_payload(&regions);
        module.section(&CustomSection {
            name: REGIONS_SECTION_NAME.into(),
            data: (&rb[..]).into(),
        });
        let ab = build_access_sites_section_payload(&[site(load_at)]);
        module.section(&CustomSection {
            name: ACCESS_SITES_SECTION_NAME.into(),
            data: (&ab[..]).into(),
        });
        let bytes = module.finish();
        let result = verify_access_typing_from_module(&bytes);
        assert!(
            result.is_err(),
            "a body that does not decode must not type-verify, got {result:?}"
        );
    }

    #[test]
    fn hostile_access_sites_count_is_an_error_in_both_passes() {
        // A valid module whose access-sites carrier claims 0xFFFF_FFFF
        // entries and carries none. Both L2 passes must return
        // MalformedCarrier rather than allocate or silently accept.
        let mut hostile = crate::section::ACCESS_SITES_SECTION_VERSION
            .to_le_bytes()
            .to_vec();
        hostile.extend_from_slice(&[0xFF, 0xFF, 0xFF, 0xFF, 0x0F]); // LEB128 u32::MAX
        let (bytes, _) = typed_load_module_raw(0, &hostile);
        assert!(matches!(
            verify_access_sites_from_module(&bytes),
            Err(VerifyError::MalformedCarrier(_))
        ));
        assert!(matches!(
            verify_access_typing_from_module(&bytes),
            Err(VerifyError::MalformedCarrier(_))
        ));
    }
}

// ----------------------------------------------------------------------
// L13 positive-form region imports (proposal 0003 / ADR-0007)
// ----------------------------------------------------------------------

#[cfg(feature = "unstable-l13-imports")]
use crate::section::{try_parse_region_imports_section_payload, FieldKind, RegionImportEntry};
#[cfg(feature = "unstable-l13-imports")]
use crate::{
    CompatCertificate, LinkGraphReport, RegionImportsError, REGION_IMPORTS_SECTION_NAME,
};

/// High bit of `target_region`: set = the low 31 bits index the
/// import table rather than the local region table (proposal 0003
/// §Cross-section foreign-key extension).
#[cfg(feature = "unstable-l13-imports")]
pub const TARGET_REGION_IMPORT_BIT: u32 = 0x8000_0000;

/// Per-module internal-consistency pass over
/// `typedwasm.region-imports`. Returns the parsed import table (empty
/// when the section is absent) plus every violation found; cross-module
/// agreement is `verify_link_graph`'s job.
/// An unsupported imports version returns an empty table with
/// [`RegionImportsError::UnparseableSection`]. Missing or unsupported
/// regions are reported as [`RegionImportsError::MissingDependentRegions`].
///
/// # Errors
///
/// Propagates module decoding errors as [`VerifyError::Parse`] and rejected
/// counts or name lengths in decoded carriers as
/// [`VerifyError::MalformedCarrier`]. Consistency violations stay in the
/// returned list.
#[cfg(feature = "unstable-l13-imports")]
pub fn verify_region_imports_from_module(
    wasm_bytes: &[u8],
) -> Result<(Vec<RegionImportEntry>, Vec<RegionImportsError>), VerifyError> {
    let parser = Parser::new(0);
    let mut imports_payload: Option<Vec<u8>> = None;
    let mut regions_payload: Option<Vec<u8>> = None;
    for payload in parser.parse_all(wasm_bytes) {
        if let Payload::CustomSection(reader) = payload? {
            match reader.name() {
                REGION_IMPORTS_SECTION_NAME => {
                    imports_payload = Some(reader.data().to_vec());
                }
                REGIONS_SECTION_NAME => {
                    regions_payload = Some(reader.data().to_vec());
                }
                _ => {}
            }
        }
    }
    let Some(imports_bytes) = imports_payload else {
        // Absent = "no cross-module regions imported" — trivially clean.
        return Ok((vec![], vec![]));
    };
    let Some(imports) = try_parse_region_imports_section_payload(&imports_bytes)? else {
        return Ok((vec![], vec![RegionImportsError::UnparseableSection]));
    };

    let mut errors = Vec::new();

    // MissingDependentCarrier (proposal 0003 §Producer obligations #1).
    let regions = regions_payload
        .as_deref()
        .map(try_parse_regions_section_payload)
        .transpose()?
        .flatten();
    if regions.is_none() {
        errors.push(RegionImportsError::MissingDependentRegions);
    }

    // Unique (producer_module, region_name) pairs.
    let mut seen: std::collections::HashSet<(&str, &str)> = std::collections::HashSet::new();
    for imp in &imports {
        if !seen.insert((imp.producer_module.as_str(), imp.region_name.as_str())) {
            errors.push(RegionImportsError::DuplicateImport {
                producer_module: imp.producer_module.clone(),
                region_name: imp.region_name.clone(),
            });
        }
    }

    // v1 scalar-only expected schemas.
    for (import_idx, imp) in imports.iter().enumerate() {
        for f in &imp.expected_fields {
            if f.kind != FieldKind::Scalar {
                errors.push(RegionImportsError::PointerInImportNotSupportedInV1 {
                    import_idx: import_idx as u32,
                    field_name: f.name.clone(),
                });
            }
        }
    }

    // High-bit target_region foreign keys in typedwasm.regions must land
    // within the import table.
    if let Some(regions) = &regions {
        let import_count = imports.len() as u32;
        for (ri, region) in regions.iter().enumerate() {
            for (fi, f) in region.fields.iter().enumerate() {
                if f.target_region != crate::section::NO_TARGET_REGION
                    && f.target_region & TARGET_REGION_IMPORT_BIT != 0
                {
                    let import_idx = f.target_region & !TARGET_REGION_IMPORT_BIT;
                    if import_idx >= import_count {
                        errors.push(RegionImportsError::ImportTargetOutOfRange {
                            local_region_idx: ri as u32,
                            field_idx: fi as u32,
                            import_idx,
                            import_count,
                        });
                    }
                }
            }
        }
    }

    Ok((imports, errors))
}

/// Whole-link-graph L13 pass: per-module internal consistency, then
/// `SchemaSub expected actual` for every import against the named
/// producer's `typedwasm.regions` export. Subset imports are agreement.
/// Each input pairs a module name used for producer lookup with its bytes.
/// Returns compatibility certificates and collected consistency or schema
/// violations. An absent or unsupported producer regions section cannot
/// resolve imports and produces `UnresolvedProducerModule` violations.
///
/// # Errors
///
/// Propagates module decoding errors as [`VerifyError::Parse`] and rejected
/// carrier counts or name lengths as [`VerifyError::MalformedCarrier`],
/// including errors from [`verify_region_imports_from_module`].
#[cfg(feature = "unstable-l13-imports")]
pub fn verify_link_graph(modules: &[(&str, &[u8])]) -> Result<LinkGraphReport, VerifyError> {
    let mut report = LinkGraphReport::default();

    // Producer lookup: module name -> parsed regions table (None until
    // needed; a producer without a regions section resolves no regions).
    let mut producer_regions: std::collections::HashMap<&str, Option<Vec<RegionEntry>>> =
        std::collections::HashMap::new();
    for (name, bytes) in modules {
        let parser = Parser::new(0);
        let mut regions_payload: Option<Vec<u8>> = None;
        for payload in parser.parse_all(bytes) {
            if let Payload::CustomSection(reader) = payload? {
                if reader.name() == REGIONS_SECTION_NAME {
                    regions_payload = Some(reader.data().to_vec());
                }
            }
        }
        producer_regions.insert(
            name,
            regions_payload
                .as_deref()
                .map(try_parse_regions_section_payload)
                .transpose()?
                .flatten(),
        );
    }

    for (consumer, bytes) in modules {
        let (imports, errs) = verify_region_imports_from_module(bytes)?;
        report.errors.extend(errs);

        for imp in &imports {
            let Some(regions) = producer_regions
                .get(imp.producer_module.as_str())
                .and_then(|r| r.as_ref())
            else {
                report.errors.push(RegionImportsError::UnresolvedProducerModule {
                    consumer: consumer.to_string(),
                    producer_module: imp.producer_module.clone(),
                });
                continue;
            };
            let Some(actual) = regions.iter().find(|r| r.name == imp.region_name) else {
                report.errors.push(RegionImportsError::UnresolvedExportedRegion {
                    consumer: consumer.to_string(),
                    producer_module: imp.producer_module.clone(),
                    region_name: imp.region_name.clone(),
                });
                continue;
            };

            // SchemaSub expected actual: every expected field appears in
            // the actual schema with matching name/kind/type/nullability/
            // cardinality (noSpoofing, MultiModule.idr:374).
            let mut missing_fields = Vec::new();
            let mut type_mismatches = Vec::new();
            for exp in &imp.expected_fields {
                match actual.fields.iter().find(|a| a.name == exp.name) {
                    None => missing_fields.push(exp.name.clone()),
                    Some(act) => {
                        if act.kind != exp.kind
                            || act.wasm_ty != exp.wasm_ty
                            || act.nullability != exp.nullability
                            || act.cardinality != exp.cardinality
                        {
                            type_mismatches.push(format!(
                                "{}: expected {:?}/{:?}/{:?}/x{}, actual {:?}/{:?}/{:?}/x{}",
                                exp.name,
                                exp.kind,
                                exp.wasm_ty,
                                exp.nullability,
                                exp.cardinality,
                                act.kind,
                                act.wasm_ty,
                                act.nullability,
                                act.cardinality
                            ));
                        }
                    }
                }
            }
            if missing_fields.is_empty() && type_mismatches.is_empty() {
                report.certificates.push(CompatCertificate {
                    consumer: consumer.to_string(),
                    producer: imp.producer_module.clone(),
                    region_name: imp.region_name.clone(),
                });
            } else {
                report.errors.push(RegionImportsError::SchemaImportMismatch {
                    consumer: consumer.to_string(),
                    producer_module: imp.producer_module.clone(),
                    region_name: imp.region_name.clone(),
                    missing_fields,
                    type_mismatches,
                });
            }
        }
    }

    Ok(report)
}
