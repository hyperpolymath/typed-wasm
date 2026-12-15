-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
--
-- KCutAsync.idr — asynchronous K-CUT-LOSS for graded choreographies,
-- parametric in the grade kernel's resource algebra.
--
-- A cut is still a prefix of the global protocol, but each message and each
-- selection in it is either delivered or in flight: sent, not yet received.
-- The receiver of an interaction in flight does nothing later in the prefix
-- (`Causal`).  The sender pays an interaction's grade when it sends and the
-- receiver when it receives (`gradeAtA`).
--
--   akcutLoss       gradeAtA p gl c = lgrade (aview p gl c), for every causal
--                   cut consistent for p: K-CUT-LOSS for asynchronous cuts,
--                   from the same two laws as K-1 (⊗ left unit, ⊕ idempotence)
--   embed/complete  synchronous cuts are exactly the cuts with nothing in
--                   flight; completion delivers everything in flight
--   flightInvisible delivering an interaction changes only its receiver's
--                   local cut
--
-- PROVENANCE.  Ported and re-proved from hyperpolymath/choreographic-types
--   src/Choreographic/{Async,Instances}.agda
--   @ f1ac4adea2c94a2f897c4a2ce20fdab494dcb1ed
-- (fetched by scripts/fetch-siblings.sh), parametric there in
-- resource-algebra's record and here in TypedWasm.ABI.ResourceAlgebra's
-- interface.  Agda is the proof kernel; these Idris2 proofs are the ABI
-- layer's own.  Statement correspondence: ASSUMED (port-and-reprove).
-- Upstream claim map: Y-1 completeEmbed / embedComplete / embedSettled /
-- embedCausal / acutprojEmbed / embedConsistent / gradeAtAEmbed; Y-2
-- akcutLoss and akcutLossLoss / akcutLossMaxPlus / akcutLossHWM; Y-3
-- flightInvisible / flightInvisibleChoice.  Y-4 to Y-8 (asynchronous
-- knowledge and bounds) need epistemic-types and are not ported.  Y-9 to
-- Y-14 (queues) are in KCutAsyncQueue.idr and tests/reject.
--
-- Renaming: stop -> AStop; dlv-msg / flt-msg -> DlvMsg / FltMsg;
-- dlv-choice / flt-choice -> DlvChoice / FltChoice; grade↾ₐ -> gradeAtA;
-- atₐ -> atA; gradeₛ -> gradeSent; Causal, AConsistent, Settled keep their
-- names with constructor prefixes Ca / Ac / Se.
--
-- FRAGMENT (as upstream): finite global types with messages and binary
-- choice, plain merge.  A cut is a prefix of the global type, so two
-- independent interactions cannot be cut out of order (upstream Y-13).
--
-- NO believe_me, NO postulate, NO assert_total.  %default total.

module TypedWasm.ABI.KCutAsync

import Data.Nat

import public TypedWasm.ABI.ResourceAlgebra
import TypedWasm.ABI.ResourceAlgebra.Loss
import TypedWasm.ABI.ResourceAlgebra.MaxPlus
import TypedWasm.ABI.ResourceAlgebra.HWM
import public TypedWasm.ABI.KCut

%default total

-- ============================================================================
-- Asynchronous cuts — Async.agda
-- ============================================================================

||| A frontier through a global protocol whose interactions are delivered or
||| in flight.
public export
data ACut : {g : Type} -> Global g -> Type where
  ||| Cut everything below here.
  AStop     : {gl : Global g} -> ACut gl
  ||| The message was delivered; continue.
  DlvMsg    : {s, r : Party} -> {x : g} -> {gl : Global g} ->
              ACut gl -> ACut (Msg s r x gl)
  ||| The message was sent and is not yet received; continue.
  FltMsg    : {s, r : Party} -> {x : g} -> {gl : Global g} ->
              ACut gl -> ACut (Msg s r x gl)
  ||| The selection was delivered; continue into both branches.
  DlvChoice : {s, r : Party} -> {x : g} -> {l, k : Global g} ->
              ACut l -> ACut k -> ACut (Choice s r x l k)
  ||| The selection was sent and is not yet received.
  FltChoice : {s, r : Party} -> {x : g} -> {l, k : Global g} ->
              ACut l -> ACut k -> ACut (Choice s r x l k)

||| A message in flight, projected: the sender has acted, the receiver's
||| local cut stops before its receive, an outsider's passes through.
public export
fltprojMsg : {s, r : Party} -> {x : g} -> {l : Local g} ->
             (rho : Role p s r) -> LCut l -> LCut (projMsg rho x l)
fltprojMsg (Sender _)     c = ContSend c
fltprojMsg (Receiver _ _) _ = LStop
fltprojMsg (Outside _ _)  c = c

||| A selection in flight, projected.
public export
fltprojChoice : {s, r : Party} -> {x : g} -> {l, k : Local g} ->
                (rho : Role p s r) -> LCut l -> LCut k -> LCut (projChoice rho x l k)
fltprojChoice (Sender _)     a b = ContSelect a b
fltprojChoice (Receiver _ _) _ _ = LStop
fltprojChoice (Outside _ _)  a _ = a

||| p's local cut at an asynchronous cut; a delivered interaction projects as
||| in the synchronous case.
public export
acutproj : {gl : Global g} -> (p : Party) -> ACut gl -> LCut (proj p gl)
acutproj                          p AStop           = LStop
acutproj {gl = Msg s r x gl'}     p (DlvMsg c)      = cutprojMsg (role p s r) (acutproj p c)
acutproj {gl = Msg s r x gl'}     p (FltMsg c)      = fltprojMsg (role p s r) (acutproj p c)
acutproj {gl = Choice s r x l k}  p (DlvChoice a b) =
  cutprojChoice (role p s r) (acutproj p a) (acutproj p b)
acutproj {gl = Choice s r x l k}  p (FltChoice a b) =
  fltprojChoice (role p s r) (acutproj p a) (acutproj p b)

||| p's standpoint at an asynchronous cut.
public export
aview : (p : Party) -> (gl : Global g) -> ACut gl -> Local g
aview p gl c = cutLocal (proj p gl) (acutproj p c)

||| p has done nothing in the cut.
public export
Quiet : {gl : Global g} -> Party -> ACut gl -> Type
Quiet p c = acutproj p c = LStop

||| Causality: the receiver of an interaction in flight does nothing later.
public export
data Causal : {g : Type} -> {gl : Global g} -> ACut gl -> Type where
  CaStop      : {gl : Global g} -> Causal (AStop {gl})
  CaDlvMsg    : {s, r : Party} -> {x : g} -> {gl : Global g} -> {c : ACut gl} ->
                Causal c -> Causal (DlvMsg {s} {r} {x} c)
  CaFltMsg    : {s, r : Party} -> {x : g} -> {gl : Global g} -> {c : ACut gl} ->
                Causal c -> Quiet r c -> Causal (FltMsg {s} {r} {x} c)
  CaDlvChoice : {s, r : Party} -> {x : g} -> {l, k : Global g} ->
                {a : ACut l} -> {b : ACut k} ->
                Causal a -> Causal b -> Causal (DlvChoice {s} {r} {x} a b)
  CaFltChoice : {s, r : Party} -> {x : g} -> {l, k : Global g} ->
                {a : ACut l} -> {b : ACut k} ->
                Causal a -> Causal b -> Quiet r a -> Quiet r b ->
                Causal (FltChoice {s} {r} {x} a b)

||| Plain merge on views, at a choice p is outside of.
public export
AMerge : (p : Party) -> Role p s r -> {l, k : Global g} -> ACut l -> ACut k -> Type
AMerge p (Sender _)                 _ _ = ()
AMerge p (Receiver _ _)             _ _ = ()
AMerge p (Outside _ _)  {l} {k} a b = aview p l a = aview p k b

||| An asynchronous cut is consistent for p when plain merge holds on views
||| at every choice p does not take part in.
public export
data AConsistent : (p : Party) -> {gl : Global g} -> ACut gl -> Type where
  AcStop      : {gl : Global g} -> AConsistent p (AStop {gl})
  AcDlvMsg    : {s, r : Party} -> {x : g} -> {gl : Global g} -> {c : ACut gl} ->
                AConsistent p c -> AConsistent p (DlvMsg {s} {r} {x} c)
  AcFltMsg    : {s, r : Party} -> {x : g} -> {gl : Global g} -> {c : ACut gl} ->
                AConsistent p c -> AConsistent p (FltMsg {s} {r} {x} c)
  AcDlvChoice : {s, r : Party} -> {x : g} -> {l, k : Global g} ->
                {a : ACut l} -> {b : ACut k} ->
                AConsistent p a -> AConsistent p b -> AMerge p (role p s r) a b ->
                AConsistent p (DlvChoice {s} {r} {x} a b)
  AcFltChoice : {s, r : Party} -> {x : g} -> {l, k : Global g} ->
                {a : ACut l} -> {b : ACut k} ->
                AConsistent p a -> AConsistent p b -> AMerge p (role p s r) a b ->
                AConsistent p (FltChoice {s} {r} {x} a b)

-- ============================================================================
-- Synchronous cuts inside asynchronous ones, and back
-- ============================================================================

||| A synchronous cut is an asynchronous one with nothing in flight.
public export
embed : {gl : Global g} -> Cut gl -> ACut gl
embed Stop             = AStop
embed (ContMsg c)      = DlvMsg (embed c)
embed (ContChoice a b) = DlvChoice (embed a) (embed b)

||| Nothing in flight.
public export
data Settled : {g : Type} -> {gl : Global g} -> ACut gl -> Type where
  SeStop      : {gl : Global g} -> Settled (AStop {gl})
  SeDlvMsg    : {s, r : Party} -> {x : g} -> {gl : Global g} -> {c : ACut gl} ->
                Settled c -> Settled (DlvMsg {s} {r} {x} c)
  SeDlvChoice : {s, r : Party} -> {x : g} -> {l, k : Global g} ->
                {a : ACut l} -> {b : ACut k} ->
                Settled a -> Settled b -> Settled (DlvChoice {s} {r} {x} a b)

||| Deliver everything in flight.
public export
complete : {gl : Global g} -> ACut gl -> Cut gl
complete AStop           = Stop
complete (DlvMsg c)      = ContMsg (complete c)
complete (FltMsg c)      = ContMsg (complete c)
complete (DlvChoice a b) = ContChoice (complete a) (complete b)
complete (FltChoice a b) = ContChoice (complete a) (complete b)

-- ============================================================================
-- Grades
-- ============================================================================

||| What p has paid for an interaction in flight: the sender its grade,
||| everyone else nothing yet.
public export
atA : ResourceAlgebra g => Role p s r -> g -> g
atA (Sender _)     x = x
atA (Receiver _ _) _ = oneG
atA (Outside _ _)  _ = oneG

||| p's restricted grade at an asynchronous cut: the sender pays at send,
||| the receiver at receipt.  Agda `grade↾ₐ`.
public export
gradeAtA : ResourceAlgebra g => Party -> (gl : Global g) -> ACut gl -> g
gradeAtA p _                  AStop           = oneG
gradeAtA p (Msg s r x gl)     (DlvMsg c)      = otimes (at (role p s r) x) (gradeAtA p gl c)
gradeAtA p (Msg s r x gl)     (FltMsg c)      = otimes (atA (role p s r) x) (gradeAtA p gl c)
gradeAtA p (Choice s r x l k) (DlvChoice a b) =
  otimes (at (role p s r) x) (oplus (gradeAtA p l a) (gradeAtA p k b))
gradeAtA p (Choice s r x l k) (FltChoice a b) =
  otimes (atA (role p s r) x) (oplus (gradeAtA p l a) (gradeAtA p k b))

||| The global grade of everything sent so far: the completion's.
||| Agda `gradeₛ`.
public export
gradeSent : ResourceAlgebra g => (gl : Global g) -> ACut gl -> g
gradeSent gl c = grade (cutGlobal gl (complete c))

-- ============================================================================
-- Y-1  Conservativity
-- ============================================================================

||| Completing an embedded cut gives it back.  Agda `complete-embed`.
public export
completeEmbed : {gl : Global g} -> (c : Cut gl) -> complete (embed c) = c
completeEmbed Stop             = Refl
completeEmbed (ContMsg c)      = cong ContMsg (completeEmbed c)
completeEmbed (ContChoice a b) = cong2 ContChoice (completeEmbed a) (completeEmbed b)

||| A cut with nothing in flight is an embedded synchronous cut.
||| Agda `embed-complete`.
public export
embedComplete : {gl : Global g} -> {c : ACut gl} -> Settled c -> embed (complete c) = c
embedComplete SeStop            = Refl
embedComplete (SeDlvMsg s)      = cong DlvMsg (embedComplete s)
embedComplete (SeDlvChoice a b) = cong2 DlvChoice (embedComplete a) (embedComplete b)

||| An embedded cut has nothing in flight.  Agda `embed-settled`.
public export
embedSettled : {gl : Global g} -> (c : Cut gl) -> Settled (embed c)
embedSettled Stop             = SeStop
embedSettled (ContMsg c)      = SeDlvMsg (embedSettled c)
embedSettled (ContChoice a b) = SeDlvChoice (embedSettled a) (embedSettled b)

||| An embedded cut is causal.  Agda `embed-causal`.
public export
embedCausal : {gl : Global g} -> (c : Cut gl) -> Causal (embed c)
embedCausal Stop             = CaStop
embedCausal (ContMsg c)      = CaDlvMsg (embedCausal c)
embedCausal (ContChoice a b) = CaDlvChoice (embedCausal a) (embedCausal b)

||| Embedding preserves projection.  Agda `acutproj-embed`.
public export
acutprojEmbed : {gl : Global g} -> (p : Party) -> (c : Cut gl) ->
                acutproj p (embed c) = cutproj p c
acutprojEmbed                         p Stop             = Refl
acutprojEmbed {gl = Msg s r x gl'}    p (ContMsg c)      =
  cong (cutprojMsg {x} (role p s r)) (acutprojEmbed p c)
acutprojEmbed {gl = Choice s r x l k} p (ContChoice a b) =
  cong2 (cutprojChoice {x} (role p s r)) (acutprojEmbed p a) (acutprojEmbed p b)

||| An embedded cut's view is the projection of the truncated protocol.
public export
aviewEmbed : (p : Party) -> (gl : Global g) -> (c : Cut gl) ->
             aview p gl (embed c) = proj p (cutGlobal gl c)
aviewEmbed p gl c =
  trans (cong (cutLocal (proj p gl)) (acutprojEmbed p c)) (sym (projCut p gl c))

amergeEmbed : {p, s, r : Party} -> (rho : Role p s r) -> {l, k : Global g} ->
              (a : Cut l) -> (b : Cut k) ->
              Merge p rho (cutGlobal l a) (cutGlobal k b) -> AMerge p rho (embed a) (embed b)
amergeEmbed (Sender _)     _ _ _ = ()
amergeEmbed (Receiver _ _) _ _ _ = ()
amergeEmbed {p} (Outside _ _) {l} {k} a b m =
  trans (aviewEmbed p l a) (trans m (sym (aviewEmbed p k b)))

||| Embedding preserves consistency.  Agda `embed-consistent`.
public export
embedConsistent : {p : Party} -> {gl : Global g} -> (c : Cut gl) ->
                  Consistent p c -> AConsistent p (embed c)
embedConsistent         Stop                         CStop           = AcStop
embedConsistent         (ContMsg c)                  (CMsg k)        = AcDlvMsg (embedConsistent c k)
embedConsistent {p} (ContChoice {s} {r} a b) (CChoice ka kb m) =
  AcDlvChoice (embedConsistent a ka) (embedConsistent b kb) (amergeEmbed (role p s r) a b m)

||| Embedding preserves the restricted grade.  Agda `grade↾ₐ-embed`.
public export
gradeAtAEmbed : ResourceAlgebra g => (p : Party) -> (gl : Global g) -> (c : Cut gl) ->
                gradeAtA p gl (embed c) = gradeAt p (cutGlobal gl c)
gradeAtAEmbed p _                  Stop             = Refl
gradeAtAEmbed p (Msg s r x gl)     (ContMsg c)      =
  cong (otimes (at (role p s r) x)) (gradeAtAEmbed p gl c)
gradeAtAEmbed p (Choice s r x l k) (ContChoice a b) =
  cong (otimes (at (role p s r) x)) (cong2 oplus (gradeAtAEmbed p l a) (gradeAtAEmbed p k b))

-- ============================================================================
-- Y-2  Asynchronous K-CUT-LOSS
-- ============================================================================
--
-- One helper per node shape, each taking the continuation's equation; the
-- receiver of an interaction in flight is quiet, so its continuation
-- contributes oneG.

alossDlvMsg : ResourceAlgebra g => {p, s, r : Party} -> (rho : Role p s r) -> (x : g) ->
              {l : Local g} -> (k : LCut l) -> {y : g} ->
              y = lgrade (cutLocal l k) ->
              otimes (at rho x) y = lgrade (cutLocal (projMsg rho x l) (cutprojMsg {x} rho k))
alossDlvMsg rho x {l} k e = trans (gradeProjMsg rho x e) (cong lgrade (projCutMsg rho x l k))

alossFltMsg : ResourceAlgebra g => {p, s, r : Party} -> (rho : Role p s r) -> (x : g) ->
              {l : Local g} -> (k : LCut l) -> {y : g} ->
              y = lgrade (cutLocal l k) -> (p = r -> k = LStop) ->
              otimes (atA rho x) y = lgrade (cutLocal (projMsg rho x l) (fltprojMsg {x} rho k))
alossFltMsg (Sender _)         x     _ e _ = cong (otimes x) e
alossFltMsg (Receiver _ pr)    _ {l} k e q =
  trans (cong (otimes oneG) (trans e (cong (\k' => lgrade (cutLocal l k')) (q pr))))
        (seqUnitL oneG)
alossFltMsg (Outside _ _)      _     _ {y} e _ = trans (seqUnitL y) e

||| Plain merge on views collapses an outsider's two branches.
mergeViews : ResourceAlgebra g => {l1, l2 : Local g} -> {x1, x2 : g} ->
             x1 = lgrade l1 -> x2 = lgrade l2 -> l1 = l2 -> oplus x1 x2 = lgrade l1
mergeViews {l1} e1 e2 m =
  trans (cong2 oplus e1 (trans e2 (cong lgrade (sym m)))) (altIdem (lgrade l1))

alossDlvChoice : ResourceAlgebra g => {p, s, r : Party} -> (rho : Role p s r) -> (x : g) ->
                 {l, k : Global g} -> (a : ACut l) -> (b : ACut k) -> {x1, x2 : g} ->
                 x1 = lgrade (aview p l a) -> x2 = lgrade (aview p k b) -> AMerge p rho a b ->
                 otimes (at rho x) (oplus x1 x2)
               = lgrade (cutLocal (projChoice rho x (proj p l) (proj p k))
                                  (cutprojChoice {x} rho (acutproj p a) (acutproj p b)))
alossDlvChoice (Sender _)     x _ _ e1 e2 _ = cong (otimes x) (cong2 oplus e1 e2)
alossDlvChoice (Receiver _ _) x _ _ e1 e2 _ = cong (otimes x) (cong2 oplus e1 e2)
alossDlvChoice (Outside _ _)  _ _ _ {x1} {x2} e1 e2 m =
  trans (seqUnitL (oplus x1 x2)) (mergeViews e1 e2 m)

alossFltChoice : ResourceAlgebra g => {p, s, r : Party} -> (rho : Role p s r) -> (x : g) ->
                 {l, k : Global g} -> (a : ACut l) -> (b : ACut k) -> {x1, x2 : g} ->
                 x1 = lgrade (aview p l a) -> x2 = lgrade (aview p k b) -> AMerge p rho a b ->
                 (p = r -> acutproj p a = LStop) -> (p = r -> acutproj p b = LStop) ->
                 otimes (atA rho x) (oplus x1 x2)
               = lgrade (cutLocal (projChoice rho x (proj p l) (proj p k))
                                  (fltprojChoice {x} rho (acutproj p a) (acutproj p b)))
alossFltChoice (Sender _)      x _ _ e1 e2 _ _ _ = cong (otimes x) (cong2 oplus e1 e2)
alossFltChoice {p} (Receiver _ pr) _ {l} {k} a b e1 e2 _ qa qb =
  trans (cong (otimes oneG)
              (cong2 oplus (trans e1 (cong (\c => lgrade (cutLocal (proj p l) c)) (qa pr)))
                           (trans e2 (cong (\c => lgrade (cutLocal (proj p k) c)) (qb pr)))))
        (trans (seqUnitL (oplus oneG oneG)) (altIdem oneG))
alossFltChoice (Outside _ _)   _ _ _ {x1} {x2} e1 e2 m _ _ =
  trans (seqUnitL (oplus x1 x2)) (mergeViews e1 e2 m)

||| The receiver of an interaction in flight is quiet in what follows.
||| Exported for KCutAsyncQueue.
public export
quietAt : {gl : Global g} -> {p, r : Party} -> (c : ACut gl) -> Quiet r c ->
          p = r -> acutproj p c = LStop
quietAt _ q Refl = q

||| K-CUT-LOSS at asynchronous cuts (Y-2): for every causal cut consistent
||| for p, p's restricted grade is the grade of its own local timeline up to
||| its local cut.  Agda `akcut-loss`.
public export
akcutLoss : ResourceAlgebra g => (p : Party) -> (gl : Global g) -> (c : ACut gl) ->
            Causal c -> AConsistent p c -> gradeAtA p gl c = lgrade (aview p gl c)
akcutLoss p _ AStop CaStop AcStop = Refl
akcutLoss p (Msg s r x gl) (DlvMsg c) (CaDlvMsg ca) (AcDlvMsg k) =
  alossDlvMsg (role p s r) x (acutproj p c) (akcutLoss p gl c ca k)
akcutLoss p (Msg s r x gl) (FltMsg c) (CaFltMsg ca q) (AcFltMsg k) =
  alossFltMsg (role p s r) x (acutproj p c) (akcutLoss p gl c ca k) (quietAt c q)
akcutLoss p (Choice s r x l k) (DlvChoice a b) (CaDlvChoice ca cb) (AcDlvChoice ka kb m) =
  alossDlvChoice (role p s r) x a b (akcutLoss p l a ca ka) (akcutLoss p k b cb kb) m
akcutLoss p (Choice s r x l k) (FltChoice a b) (CaFltChoice ca cb qa qb) (AcFltChoice ka kb m) =
  alossFltChoice (role p s r) x a b (akcutLoss p l a ca ka) (akcutLoss p k b cb kb) m
                 (quietAt a qa) (quietAt b qb)

-- ============================================================================
-- Y-3  Delivering an interaction in flight changes only its receiver's cut
-- ============================================================================

invisibleMsg : {p, s, r : Party} -> {x : g} -> {l : Local g} ->
               (rho : Role p s r) -> (k : LCut l) -> Not (p = r) ->
               fltprojMsg {x} rho k = cutprojMsg {x} rho k
invisibleMsg (Sender _)     _ _  = Refl
invisibleMsg (Receiver _ e) _ ne = void (ne e)
invisibleMsg (Outside _ _)  _ _  = Refl

invisibleChoice : {p, s, r : Party} -> {x : g} -> {l, k : Local g} ->
                  (rho : Role p s r) -> (a : LCut l) -> (b : LCut k) -> Not (p = r) ->
                  fltprojChoice {x} rho a b = cutprojChoice {x} rho a b
invisibleChoice (Sender _)     _ _ _  = Refl
invisibleChoice (Receiver _ e) _ _ ne = void (ne e)
invisibleChoice (Outside _ _)  _ _ _  = Refl

||| Agda `flight-invisible`.
public export
flightInvisible : (p : Party) -> {s, r : Party} -> {x : g} -> {gl : Global g} ->
                  (c : ACut gl) -> Not (p = r) ->
                  acutproj p (FltMsg {s} {r} {x} c) = acutproj p (DlvMsg {s} {r} {x} c)
flightInvisible p {s} {r} c ne = invisibleMsg (role p s r) (acutproj p c) ne

||| Agda `flight-invisible-choice`.
public export
flightInvisibleChoice : (p : Party) -> {s, r : Party} -> {x : g} -> {l, k : Global g} ->
                        (a : ACut l) -> (b : ACut k) -> Not (p = r) ->
                        acutproj p (FltChoice {s} {r} {x} a b)
                      = acutproj p (DlvChoice {s} {r} {x} a b)
flightInvisibleChoice p {s} {r} a b ne =
  invisibleChoice (role p s r) (acutproj p a) (acutproj p b) ne

-- ============================================================================
-- Y-2 at the three kernel instances — Instances.agda
-- ============================================================================

||| Asynchronous K-CUT-LOSS for echo loss (min-plus).
public export
akcutLossLoss : (p : Party) -> (gl : Global LossGrade) -> (c : ACut gl) ->
                Causal c -> AConsistent p c -> gradeAtA p gl c = lgrade (aview p gl c)
akcutLossLoss = akcutLoss

||| Asynchronous K-CUT-LOSS for worst-case cost (max-plus).
public export
akcutLossMaxPlus : (p : Party) -> (gl : Global MaxPlusGrade) -> (c : ACut gl) ->
                   Causal c -> AConsistent p c -> gradeAtA p gl c = lgrade (aview p gl c)
akcutLossMaxPlus = akcutLoss

||| Asynchronous K-CUT-LOSS for occupancy (high-water mark).
public export
akcutLossHWM : (p : Party) -> (gl : Global HWMGrade) -> (c : ACut gl) ->
               Causal c -> AConsistent p c -> gradeAtA p gl c = lgrade (aview p gl c)
akcutLossHWM = akcutLoss
