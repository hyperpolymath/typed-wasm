-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
--
-- ChoreographyBinding.idr — L16: the graded protocol is the choreography's own.
--
-- Choreography.idr grades an L16 choreography's protocol (`GradedChoreography`)
-- and discharges K-CUT-LOSS for it, but records as OPEN that the graded
-- protocol is the choreography's own: `PartiesDeclared` only checks that each
-- party index names a declared role, not that each step is a declared
-- message, nor that the protocol's runs are the choreography's `LegalTrace`s.
-- This module states and proves that link.
--
-- THE BINDING.  Party i is the i-th declared role (`RoleAt`).  A protocol
-- `Realises` a choreography when every message step, and each branch of
-- every binary choice, is carried by a declared message (`Elem` in
-- `messages`) whose sender and receiver roles are the step's parties.  A run
-- picks one branch at each choice; `RunTrace` is the trace of declared
-- messages it sends.
--
-- WHAT IS PROVED (PROVEN, Idris2).
--   * runsLegal: every run of a realising protocol is a `LegalTrace`.
--   * someRun: every realising protocol has a run (so runsLegal is not
--     vacuous).
--   * realisesDeclared: realising implies `PartiesDeclared`, so the binding
--     subsumes the existing check; `realisedGraded` builds the
--     `GradedChoreography` from it.
--   * realisedSoundness: for every run, Choreography.traceSoundness applies:
--     L13, L14 and L15 hold role-wise.  K-CUT-LOSS holds for the realised
--     graded choreography by Choreography.l16KCutLoss, unchanged.
--
-- WHAT STAYS OPEN.  The fragment is the K-CUT one: finite, binary choice,
-- plain merge, synchronous.  Asynchronous runs (KCutAsync, KCutAsyncQueue)
-- are bound to the choreography in ChoreographyAsyncBinding.idr.  Payload
-- types are not related to grades.  No surface checker emits `Realises`.
-- The correspondence of KCut.idr to choreographic-types stays ASSUMED
-- (port-and-reprove).
--
-- This module is typed-wasm's own; it is not ported from choreographic-types.
--
-- NO believe_me, NO postulate, NO assert_total.  %default total.

module TypedWasm.ABI.ChoreographyBinding

import Data.List
import Data.List.Elem
import Data.Nat

import TypedWasm.ABI.Choreography

%default total

-- ============================================================================
-- Parties are declared roles
-- ============================================================================

||| Party `i` names `r`, the `i`-th declared role.
public export
data RoleAt : List AgentRole -> Party -> AgentRole -> Type where
  RoleZ : RoleAt (r :: rs) Z r
  RoleS : RoleAt rs i r -> RoleAt (q :: rs) (S i) r

||| A party that names a role is a declared index.
public export
roleAtBound : RoleAt rs i r -> LT i (length rs)
roleAtBound RoleZ     = LTESucc LTEZero
roleAtBound (RoleS p) = LTESucc (roleAtBound p)

-- ============================================================================
-- Steps carried by declared messages
-- ============================================================================

||| An interaction `s → r` carried by a declared message from `s`'s role to
||| `r`'s role.
public export
record StepDeclared (c : Choreography) (s : Party) (r : Party) where
  constructor MkStepDeclared
  ||| The message the step sends.
  decl       : MessageDecl
  ||| It is one of the choreography's messages.
  isDeclared : Elem decl c.messages
  ||| Its sender is party `s`'s role.
  sender     : RoleAt c.roles s decl.fromRole
  ||| Its receiver is party `r`'s role.
  receiver   : RoleAt c.roles r decl.toRole

||| The protocol is the choreography's own: every message step, and each
||| branch of every choice, is carried by a declared message between the
||| step's parties.
public export
data Realises : {g : Type} -> (c : Choreography) -> Global g -> Type where
  ||| Nothing to send.
  REnd    : Realises c End
  ||| A message step, then the rest.
  RMsg    : {s, r : Party} -> {x : g} -> {gl : Global g} ->
            StepDeclared c s r -> Realises c gl -> Realises c (Msg s r x gl)
  ||| A choice: the message that selects each branch, then the branches.
  RChoice : {s, r : Party} -> {x : g} -> {l, k : Global g} ->
            (left : StepDeclared c s r) -> (right : StepDeclared c s r) ->
            Realises c l -> Realises c k -> Realises c (Choice s r x l k)

-- ============================================================================
-- Runs and their traces
-- ============================================================================

||| A run of a realising protocol, choosing one branch at each choice, and
||| the trace of declared messages it sends.
public export
data RunTrace : {g : Type} -> {c : Choreography} -> {gl : Global g} ->
                Realises c gl -> Trace -> Type where
  TEnd   : RunTrace REnd []
  TMsg   : {s, r : Party} -> {x : g} -> {gl : Global g} ->
           {st : StepDeclared c s r} -> {rest : Realises c gl} ->
           RunTrace rest tr ->
           RunTrace (RMsg {x} st rest) (TraceMessage st.decl :: tr)
  TLeft  : {s, r : Party} -> {x : g} -> {l, k : Global g} ->
           {sl, sr : StepDeclared c s r} ->
           {rl : Realises c l} -> {rk : Realises c k} ->
           RunTrace rl tr ->
           RunTrace (RChoice {x} sl sr rl rk) (TraceMessage sl.decl :: tr)
  TRight : {s, r : Party} -> {x : g} -> {l, k : Global g} ->
           {sl, sr : StepDeclared c s r} ->
           {rl : Realises c l} -> {rk : Realises c k} ->
           RunTrace rk tr ->
           RunTrace (RChoice {x} sl sr rl rk) (TraceMessage sr.decl :: tr)

||| Every run of a realising protocol is a legal trace of the choreography.
public export
runsLegal : {g : Type} -> {c : Choreography} -> {gl : Global g} ->
            {rz : Realises c gl} -> RunTrace rz tr -> LegalTrace c tr
runsLegal TEnd                = LegalTraceNil
runsLegal (TMsg {st} t)       = LegalTraceCons st.isDeclared (runsLegal t)
runsLegal (TLeft {sl} t)      = LegalTraceCons sl.isDeclared (runsLegal t)
runsLegal (TRight {sr} t)     = LegalTraceCons sr.isDeclared (runsLegal t)

||| Every realising protocol has a run (the leftmost), so `runsLegal` is
||| never vacuous.
public export
someRun : {g : Type} -> {c : Choreography} -> {gl : Global g} ->
          (rz : Realises c gl) -> (tr : Trace ** RunTrace rz tr)
someRun REnd                  = ([] ** TEnd)
someRun (RMsg st rest)        =
  let (tr ** t) = someRun rest in (TraceMessage st.decl :: tr ** TMsg t)
someRun (RChoice sl sr rl rk) =
  let (tr ** t) = someRun rl in (TraceMessage sl.decl :: tr ** TLeft t)

-- ============================================================================
-- The binding subsumes PartiesDeclared, and composes with L16 soundness
-- ============================================================================

||| A realising protocol only names declared roles.
public export
realisesDeclared : {g : Type} -> {c : Choreography} -> {gl : Global g} ->
                   Realises c gl -> PartiesDeclared (length c.roles) gl
realisesDeclared REnd                 = DEnd
realisesDeclared (RMsg st rest)       =
  DMsg (roleAtBound st.sender) (roleAtBound st.receiver) (realisesDeclared rest)
realisesDeclared (RChoice sl _ rl rk) =
  DChoice (roleAtBound sl.sender) (roleAtBound sl.receiver)
          (realisesDeclared rl) (realisesDeclared rk)

||| The graded choreography of a realising protocol.
public export
realisedGraded : {g : Type} -> (c : Choreography) -> (gl : Global g) ->
                 Realises c gl -> GradedChoreography g
realisedGraded c gl rz = MkGradedChoreography c gl (realisesDeclared rz)

||| L16 soundness along any run of a realising protocol: the run is a legal
||| trace, so L13, L14 and L15 hold role-wise (Choreography.traceSoundness).
public export
realisedSoundness : {g : Type} -> {c : Choreography} -> {gl : Global g} ->
                    {tr : Trace} -> {rz : Realises c gl} ->
                    RunTrace rz tr -> ChoreographySoundness c
realisedSoundness t = traceSoundness c tr (runsLegal t)
