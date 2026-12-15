-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
--
-- KCutAsyncQueue.idr — queues as data over asynchronous cuts.
--
-- An asynchronous cut (KCutAsync) covers both branches of every choice; a
-- run picks one.  Along a run, the log of the ordered channel (s, r) lists
-- the interactions from s to r in the cut, each delivered or in flight with
-- its grade.  From that log:
--
--   fifo           every channel into a causal cut's party is delivered*
--                  then in-flight*: no message overtakes another (Y-9)
--   channelSplit   sent = received ++ queue on every channel: every receive
--                  has its send, in order, and the queue is the in-flight
--                  suffix of what was sent (Y-10)
--   noqueue*       a cut is settled exactly when every queue is empty, and
--                  there Y-2 is K-1 at the completion (Y-11)
--   ChargeForced   the in-flight charging rule is the only one of the three
--                  readings that satisfies Y-2 (Y-12)
--   PrefixGap      a cut is a prefix of the global type, so a family of
--                  local cuts that runs two independent interactions out of
--                  the global order is not the projection of any cut; it is
--                  after the two are swapped (Y-13)
--
-- PROVENANCE.  Ported and re-proved from hyperpolymath/choreographic-types
--   src/Choreographic/AsyncQueue.agda
--   @ f1ac4adea2c94a2f897c4a2ce20fdab494dcb1ed
-- (fetched by scripts/fetch-siblings.sh).  Agda is the proof kernel; these
-- Idris2 proofs are the ABI layer's own.  Statement correspondence:
-- ASSUMED (port-and-reprove).  Upstream claim map: Y-9 fifo; Y-10
-- fifoSplit / channelSplit; Y-11 settledNoQueue / noQueueSettled /
-- noQueueView / noQueueGrade; Y-12 chargeInUse / atSendBreaks /
-- atReceiptBreaks; Y-13 notACut / sameProjections / realised /
-- swappedWorld.  Y-14 is tests/reject/FifoOvertake.idr and
-- tests/reject/ReceiveWithoutSend.idr.
--
-- Y-13 is a limit, not a theorem about the general form: upstream does not
-- claim that every FIFO, send-matched family of local cuts is the
-- projection of a cut of some reordering, and neither does this port.
--
-- Renaming: run constructors stop / dlv-* / flt-* -> RStop / RDlv* / RFlt*;
-- dlv / flt -> Dlv / Flt; log -> chanLog; AllFlt / FIFO keep their names
-- (constructors AfNil / AfFlt, FfNil / FfDlv / FfFlt); grade↾-at-send /
-- grade↾-at-receipt -> gradeAtSend / gradeAtReceipt.  onChan is defined
-- through onChanD, which takes the two decisions as arguments so that each
-- lemma can be proved once for every decision.
--
-- NO believe_me, NO postulate, NO assert_total.  %default total.

module TypedWasm.ABI.KCutAsyncQueue

import Data.Nat

import public TypedWasm.ABI.KCutAsync

%default total

-- ============================================================================
-- Runs: one branch at each choice inside the cut
-- ============================================================================

||| A run through an asynchronous cut picks one branch at each choice.
public export
data Run : {g : Type} -> {gl : Global g} -> ACut gl -> Type where
  RStop     : {gl : Global g} -> Run (AStop {gl})
  RDlvMsg   : {s, r : Party} -> {x : g} -> {gl : Global g} -> {c : ACut gl} ->
              Run c -> Run (DlvMsg {s} {r} {x} c)
  RFltMsg   : {s, r : Party} -> {x : g} -> {gl : Global g} -> {c : ACut gl} ->
              Run c -> Run (FltMsg {s} {r} {x} c)
  RDlvLeft  : {s, r : Party} -> {x : g} -> {l, k : Global g} ->
              {a : ACut l} -> {b : ACut k} ->
              Run a -> Run (DlvChoice {s} {r} {x} a b)
  RDlvRight : {s, r : Party} -> {x : g} -> {l, k : Global g} ->
              {a : ACut l} -> {b : ACut k} ->
              Run b -> Run (DlvChoice {s} {r} {x} a b)
  RFltLeft  : {s, r : Party} -> {x : g} -> {l, k : Global g} ->
              {a : ACut l} -> {b : ACut k} ->
              Run a -> Run (FltChoice {s} {r} {x} a b)
  RFltRight : {s, r : Party} -> {x : g} -> {l, k : Global g} ->
              {a : ACut l} -> {b : ACut k} ->
              Run b -> Run (FltChoice {s} {r} {x} a b)

||| One interaction on a channel: delivered or in flight, with its grade.
public export
data Ev : Type -> Type where
  Dlv : g -> Ev g
  Flt : g -> Ev g

||| Record an event given the two decisions x = s and y = r.
public export
onChanD : {0 x, s, y, r : Party} -> Dec (x = s) -> Dec (y = r) -> Ev g -> List (Ev g) -> List (Ev g)
onChanD (Yes _) (Yes _) e es = e :: es
onChanD (Yes _) (No _)  _ es = es
onChanD (No _)  _       _ es = es

||| Record an interaction x → y on the channel (s, r) if it is that channel.
public export
onChan : (s, r, x, y : Party) -> Ev g -> List (Ev g) -> List (Ev g)
onChan s r x y e es = onChanD (decEq x s) (decEq y r) e es

||| The log of channel (s, r) along a run, in protocol order.  Agda `log`.
public export
chanLog : {g : Type} -> {gl : Global g} -> {c : ACut gl} ->
          (s, r : Party) -> Run c -> List (Ev g)
chanLog s r RStop                                   = []
chanLog s r (RDlvMsg   {s = x} {r = y} {x = v} pi) = onChan s r x y (Dlv v) (chanLog s r pi)
chanLog s r (RFltMsg   {s = x} {r = y} {x = v} pi) = onChan s r x y (Flt v) (chanLog s r pi)
chanLog s r (RDlvLeft  {s = x} {r = y} {x = v} pi) = onChan s r x y (Dlv v) (chanLog s r pi)
chanLog s r (RDlvRight {s = x} {r = y} {x = v} pi) = onChan s r x y (Dlv v) (chanLog s r pi)
chanLog s r (RFltLeft  {s = x} {r = y} {x = v} pi) = onChan s r x y (Flt v) (chanLog s r pi)
chanLog s r (RFltRight {s = x} {r = y} {x = v} pi) = onChan s r x y (Flt v) (chanLog s r pi)

-- Queues as data.

||| Everything sent on the channel.
public export
sent : List (Ev g) -> List g
sent []             = []
sent (Dlv v :: es)  = v :: sent es
sent (Flt v :: es)  = v :: sent es

||| Everything received on the channel.
public export
received : List (Ev g) -> List g
received []            = []
received (Dlv v :: es) = v :: received es
received (Flt _ :: es) = received es

||| Everything still in flight on the channel.
public export
queue : List (Ev g) -> List g
queue []            = []
queue (Dlv _ :: es) = queue es
queue (Flt v :: es) = v :: queue es

||| Everything in flight.
public export
data AllFlt : List (Ev g) -> Type where
  AfNil : AllFlt []
  AfFlt : {v : g} -> {es : List (Ev g)} -> AllFlt es -> AllFlt (Flt v :: es)

||| Delivered* then in-flight*.
public export
data FIFO : List (Ev g) -> Type where
  FfNil : FIFO []
  FfDlv : {v : g} -> {es : List (Ev g)} -> FIFO es -> FIFO (Dlv v :: es)
  FfFlt : {v : g} -> {es : List (Ev g)} -> AllFlt es -> FIFO (Flt v :: es)

-- ============================================================================
-- Channel bookkeeping
-- ============================================================================

onChanDSkip : {0 x, s, y, r : Party} -> (d1 : Dec (x = s)) -> (d2 : Dec (y = r)) ->
              (e : Ev g) -> (es : List (Ev g)) -> Not (y = r) -> onChanD d1 d2 e es = es
onChanDSkip (Yes _) (Yes q) _ _ ne = void (ne q)
onChanDSkip (Yes _) (No _)  _ _ _  = Refl
onChanDSkip (No _)  _       _ _ _  = Refl

||| A message not addressed to r is not on any channel into r.
public export
onChanSkip : (s, r, x, y : Party) -> (e : Ev g) -> (es : List (Ev g)) ->
             Not (y = r) -> onChan s r x y e es = es
onChanSkip s r x y e es ne = onChanDSkip (decEq x s) (decEq y r) e es ne

onChanDDlv : {0 x, s, y, r : Party} -> (d1 : Dec (x = s)) -> (d2 : Dec (y = r)) ->
             (v : g) -> {es : List (Ev g)} -> FIFO es -> FIFO (onChanD d1 d2 (Dlv v) es)
onChanDDlv (Yes _) (Yes _) _ f = FfDlv f
onChanDDlv (Yes _) (No _)  _ f = f
onChanDDlv (No _)  _       _ f = f

onChanDlv : (s, r, x, y : Party) -> (v : g) -> {es : List (Ev g)} ->
            FIFO es -> FIFO (onChan s r x y (Dlv v) es)
onChanDlv s r x y v f = onChanDDlv (decEq x s) (decEq y r) v f

onChanDFlt : {0 x, s, y, r : Party} -> (d1 : Dec (x = s)) -> (d2 : Dec (y = r)) ->
             (v : g) -> {es : List (Ev g)} ->
             (y = r -> AllFlt es) -> FIFO es -> FIFO (onChanD d1 d2 (Flt v) es)
onChanDFlt (Yes _) (Yes q) _ a _ = FfFlt (a q)
onChanDFlt (Yes _) (No _)  _ _ f = f
onChanDFlt (No _)  _       _ _ f = f

onChanFlt : (s, r, x, y : Party) -> (v : g) -> {es : List (Ev g)} ->
            (y = r -> AllFlt es) -> FIFO es -> FIFO (onChan s r x y (Flt v) es)
onChanFlt s r x y v a f = onChanDFlt (decEq x s) (decEq y r) v a f

onChanDAllFlt : {0 x, s, y, r : Party} -> (d1 : Dec (x = s)) -> (d2 : Dec (y = r)) ->
                (v : g) -> {es : List (Ev g)} -> AllFlt es -> AllFlt (onChanD d1 d2 (Flt v) es)
onChanDAllFlt (Yes _) (Yes _) _ a = AfFlt a
onChanDAllFlt (Yes _) (No _)  _ a = a
onChanDAllFlt (No _)  _       _ a = a

onChanAllFlt : (s, r, x, y : Party) -> (v : g) -> {es : List (Ev g)} ->
               AllFlt es -> AllFlt (onChan s r x y (Flt v) es)
onChanAllFlt s r x y v a = onChanDAllFlt (decEq x s) (decEq y r) v a

||| A restriction is empty only at the empty cut.  Agda `restrict-end`.
restrictEnd : {l : Local g} -> (k : LCut l) -> cutLocal l k = LEnd -> k = LStop
restrictEnd LStop            _ = Refl
restrictEnd (ContSend _)     Refl impossible
restrictEnd (ContRecv _)     Refl impossible
restrictEnd (ContSelect _ _) Refl impossible
restrictEnd (ContBranch _ _) Refl impossible

-- ============================================================================
-- A quiet party receives nothing along any run
-- ============================================================================
--
-- At a choice it is outside of, its local cut shows the left branch only;
-- plain merge (AConsistent) carries quietness to the right branch.

quietDlvMsg : {r, x, y : Party} -> {v : g} -> {l : Local g} ->
              (rho : Role r x y) -> (k : LCut l) ->
              cutprojMsg {x = v} rho k = LStop -> (Not (r = y), k = LStop)
quietDlvMsg (Sender _)     _ Refl impossible
quietDlvMsg (Receiver _ _) _ Refl impossible
quietDlvMsg (Outside _ ne) _ q = (ne, q)

quietFltMsg : {r, x, y : Party} -> {v : g} -> {l : Local g} ->
              (rho : Role r x y) -> (k : LCut l) ->
              fltprojMsg {x = v} rho k = LStop -> (r = y -> k = LStop) -> k = LStop
quietFltMsg (Sender _)     _ Refl _ impossible
quietFltMsg (Receiver _ e) _ _    w = w e
quietFltMsg (Outside _ _)  _ q    _ = q

||| Plain merge on views carries an empty left view to the right.
mergeQuiet : (r : Party) -> {l1, l2 : Global g} -> (c1 : ACut l1) -> (c2 : ACut l2) ->
             aview r l1 c1 = aview r l2 c2 -> Quiet r c1 -> Quiet r c2
mergeQuiet r {l1} c1 c2 m q =
  restrictEnd (acutproj r c2) (trans (sym m) (cong (cutLocal (proj r l1)) q))

quietDlvChoice : {r, x, y : Party} -> {v : g} -> {l1, l2 : Global g} ->
                 (rho : Role r x y) -> (c1 : ACut l1) -> (c2 : ACut l2) ->
                 cutprojChoice {x = v} rho (acutproj r c1) (acutproj r c2) = LStop ->
                 AMerge r rho c1 c2 ->
                 (Not (r = y), Quiet r c1, Quiet r c2)
quietDlvChoice (Sender _)     _  _  Refl _ impossible
quietDlvChoice (Receiver _ _) _  _  Refl _ impossible
quietDlvChoice {r} (Outside _ ne) c1 c2 q m = (ne, q, mergeQuiet r c1 c2 m q)

quietFltChoice : {r, x, y : Party} -> {v : g} -> {l1, l2 : Global g} ->
                 (rho : Role r x y) -> (c1 : ACut l1) -> (c2 : ACut l2) ->
                 fltprojChoice {x = v} rho (acutproj r c1) (acutproj r c2) = LStop ->
                 AMerge r rho c1 c2 ->
                 (r = y -> Quiet r c1) -> (r = y -> Quiet r c2) ->
                 (Quiet r c1, Quiet r c2)
quietFltChoice (Sender _)     _  _  Refl _ _ _ impossible
quietFltChoice (Receiver _ e) _  _  _ _ w1 w2 = (w1 e, w2 e)
quietFltChoice {r} (Outside _ _) c1 c2 q m _ _ = (q, mergeQuiet r c1 c2 m q)

||| A quiet, causal, consistent party has nothing delivered to it on any
||| channel along any run.  Agda `quiet-log`.
quietLog : {g : Type} -> (r, s : Party) -> {gl : Global g} -> (c : ACut gl) ->
           Causal c -> AConsistent r c -> Quiet r c -> (pi : Run c) ->
           AllFlt (chanLog s r pi)
quietLog r s AStop CaStop AcStop _ RStop = AfNil
quietLog r s (DlvMsg {s = x} {r = y} {x = v} c) (CaDlvMsg a) (AcDlvMsg k) q (RDlvMsg pi) =
  let qq = quietDlvMsg (role r x y) (acutproj r c) q in
  replace {p = AllFlt} (sym (onChanSkip s r x y (Dlv v) (chanLog s r pi) (\e => fst qq (sym e))))
          (quietLog r s c a k (snd qq) pi)
quietLog r s (FltMsg {s = x} {r = y} {x = v} c) (CaFltMsg a qy) (AcFltMsg k) q (RFltMsg pi) =
  onChanAllFlt s r x y v
    (quietLog r s c a k (quietFltMsg (role r x y) (acutproj r c) q (quietAt c qy)) pi)
quietLog r s (DlvChoice {s = x} {r = y} {x = v} c1 c2) (CaDlvChoice a1 a2)
         (AcDlvChoice k1 k2 m) q (RDlvLeft pi) =
  let qq = quietDlvChoice (role r x y) c1 c2 q m in
  replace {p = AllFlt} (sym (onChanSkip s r x y (Dlv v) (chanLog s r pi) (\e => fst qq (sym e))))
          (quietLog r s c1 a1 k1 (fst (snd qq)) pi)
quietLog r s (DlvChoice {s = x} {r = y} {x = v} c1 c2) (CaDlvChoice a1 a2)
         (AcDlvChoice k1 k2 m) q (RDlvRight pi) =
  let qq = quietDlvChoice (role r x y) c1 c2 q m in
  replace {p = AllFlt} (sym (onChanSkip s r x y (Dlv v) (chanLog s r pi) (\e => fst qq (sym e))))
          (quietLog r s c2 a2 k2 (snd (snd qq)) pi)
quietLog r s (FltChoice {s = x} {r = y} {x = v} c1 c2) (CaFltChoice a1 a2 qy1 qy2)
         (AcFltChoice k1 k2 m) q (RFltLeft pi) =
  onChanAllFlt s r x y v
    (quietLog r s c1 a1 k1
      (fst (quietFltChoice (role r x y) c1 c2 q m (quietAt c1 qy1) (quietAt c2 qy2))) pi)
quietLog r s (FltChoice {s = x} {r = y} {x = v} c1 c2) (CaFltChoice a1 a2 qy1 qy2)
         (AcFltChoice k1 k2 m) q (RFltRight pi) =
  onChanAllFlt s r x y v
    (quietLog r s c2 a2 k2
      (snd (quietFltChoice (role r x y) c1 c2 q m (quietAt c1 qy1) (quietAt c2 qy2))) pi)

-- ============================================================================
-- Y-9  FIFO
-- ============================================================================

||| For every causal cut consistent for r, along every run, every channel
||| into r is delivered* then in-flight*.  Agda `fifo`.
public export
fifo : {g : Type} -> (s, r : Party) -> {gl : Global g} -> (c : ACut gl) ->
       Causal c -> AConsistent r c -> (pi : Run c) -> FIFO (chanLog s r pi)
fifo s r AStop CaStop AcStop RStop = FfNil
fifo s r (DlvMsg {s = x} {r = y} {x = v} c) (CaDlvMsg a) (AcDlvMsg k) (RDlvMsg pi) =
  onChanDlv s r x y v (fifo s r c a k pi)
fifo s r (FltMsg {s = x} {r = y} {x = v} c) (CaFltMsg a qy) (AcFltMsg k) (RFltMsg pi) =
  onChanFlt s r x y v (\e => quietLog r s c a k (quietAt c qy (sym e)) pi) (fifo s r c a k pi)
fifo s r (DlvChoice {s = x} {r = y} {x = v} c1 c2) (CaDlvChoice a1 a2)
     (AcDlvChoice k1 k2 m) (RDlvLeft pi) =
  onChanDlv s r x y v (fifo s r c1 a1 k1 pi)
fifo s r (DlvChoice {s = x} {r = y} {x = v} c1 c2) (CaDlvChoice a1 a2)
     (AcDlvChoice k1 k2 m) (RDlvRight pi) =
  onChanDlv s r x y v (fifo s r c2 a2 k2 pi)
fifo s r (FltChoice {s = x} {r = y} {x = v} c1 c2) (CaFltChoice a1 a2 qy1 qy2)
     (AcFltChoice k1 k2 m) (RFltLeft pi) =
  onChanFlt s r x y v (\e => quietLog r s c1 a1 k1 (quietAt c1 qy1 (sym e)) pi)
                      (fifo s r c1 a1 k1 pi)
fifo s r (FltChoice {s = x} {r = y} {x = v} c1 c2) (CaFltChoice a1 a2 qy1 qy2)
     (AcFltChoice k1 k2 m) (RFltRight pi) =
  onChanFlt s r x y v (\e => quietLog r s c2 a2 k2 (quietAt c2 qy2 (sym e)) pi)
                      (fifo s r c2 a2 k2 pi)

-- ============================================================================
-- Y-10  Receipts match sends, in order: sent = received ++ queue
-- ============================================================================

allFltReceived : {es : List (Ev g)} -> AllFlt es -> received es = []
allFltReceived AfNil     = Refl
allFltReceived (AfFlt a) = allFltReceived a

allFltSent : {es : List (Ev g)} -> AllFlt es -> sent es = queue es
allFltSent AfNil           = Refl
allFltSent (AfFlt {v} a)   = cong (v ::) (allFltSent a)

||| Agda `fifo-split`.
public export
fifoSplit : {es : List (Ev g)} -> FIFO es -> sent es = received es ++ queue es
fifoSplit FfNil                = Refl
fifoSplit (FfDlv {v} f)        = cong (v ::) (fifoSplit f)
fifoSplit (FfFlt {v} {es} a)   =
  trans (cong (v ::) (allFltSent a))
        (cong (\xs => xs ++ (v :: queue es)) (sym (allFltReceived a)))

||| Every receive has its send, in order, and the queue is the in-flight
||| suffix of what was sent.  Agda `channel-split`.
public export
channelSplit : {g : Type} -> (s, r : Party) -> {gl : Global g} -> (c : ACut gl) ->
               Causal c -> AConsistent r c -> (pi : Run c) ->
               sent (chanLog s r pi) = received (chanLog s r pi) ++ queue (chanLog s r pi)
channelSplit s r c a k pi = fifoSplit (fifo s r c a k pi)

-- ============================================================================
-- Y-11  Empty queues are synchronous
-- ============================================================================

||| Every cut has a run: take the left branch at each choice.
public export
someRun : {gl : Global g} -> (c : ACut gl) -> Run c
someRun AStop           = RStop
someRun (DlvMsg c)      = RDlvMsg (someRun c)
someRun (FltMsg c)      = RFltMsg (someRun c)
someRun (DlvChoice a _) = RDlvLeft (someRun a)
someRun (FltChoice a _) = RFltLeft (someRun a)

||| No channel holds anything in flight, along any run.
public export
NoQueue : {g : Type} -> {gl : Global g} -> ACut gl -> Type
NoQueue c = (s, r : Party) -> (pi : Run c) -> queue (chanLog s r pi) = []

queueOnChanDDlv : {0 x, s, y, r : Party} -> (d1 : Dec (x = s)) -> (d2 : Dec (y = r)) ->
                  (v : g) -> (es : List (Ev g)) -> queue (onChanD d1 d2 (Dlv v) es) = queue es
queueOnChanDDlv (Yes _) (Yes _) _ _ = Refl
queueOnChanDDlv (Yes _) (No _)  _ _ = Refl
queueOnChanDDlv (No _)  _       _ _ = Refl

queueOnChanDlv : (s, r, x, y : Party) -> (v : g) -> (es : List (Ev g)) ->
                 queue (onChan s r x y (Dlv v) es) = queue es
queueOnChanDlv s r x y v es = queueOnChanDDlv (decEq x s) (decEq y r) v es

onChanDHit : {0 x, y : Party} -> (d1 : Dec (x = x)) -> (d2 : Dec (y = y)) ->
             (e : Ev g) -> (es : List (Ev g)) -> onChanD d1 d2 e es = e :: es
onChanDHit (Yes _)  (Yes _)  _ _ = Refl
onChanDHit (Yes _)  (No ne)  _ _ = void (ne Refl)
onChanDHit (No ne)  _        _ _ = void (ne Refl)

||| An interaction is on its own channel.
onChanHit : (x, y : Party) -> (e : Ev g) -> (es : List (Ev g)) -> onChan x y x y e es = e :: es
onChanHit x y e es = onChanDHit (decEq x x) (decEq y y) e es

consNotNil : {0 v : a} -> {0 xs : List a} -> Not (v :: xs = [])
consNotNil Refl impossible

fltQueued : (x, y : Party) -> (v : g) -> (es : List (Ev g)) ->
            Not (queue (onChan x y x y (Flt v) es) = [])
fltQueued x y v es e = consNotNil (trans (sym (cong queue (onChanHit x y (Flt v) es))) e)

||| Agda `settled-noqueue`.
public export
settledNoQueue : {gl : Global g} -> {c : ACut gl} -> Settled c -> NoQueue c
settledNoQueue SeStop s r RStop = Refl
settledNoQueue (SeDlvMsg {s = x} {r = y} {x = v} t) s r (RDlvMsg pi) =
  trans (queueOnChanDlv s r x y v (chanLog s r pi)) (settledNoQueue t s r pi)
settledNoQueue (SeDlvChoice {s = x} {r = y} {x = v} t1 t2) s r (RDlvLeft pi) =
  trans (queueOnChanDlv s r x y v (chanLog s r pi)) (settledNoQueue t1 s r pi)
settledNoQueue (SeDlvChoice {s = x} {r = y} {x = v} t1 t2) s r (RDlvRight pi) =
  trans (queueOnChanDlv s r x y v (chanLog s r pi)) (settledNoQueue t2 s r pi)

||| Agda `noqueue-settled`.
public export
noQueueSettled : {gl : Global g} -> (c : ACut gl) -> NoQueue c -> Settled c
noQueueSettled AStop _ = SeStop
noQueueSettled (DlvMsg {s = x} {r = y} {x = v} c) n =
  SeDlvMsg (noQueueSettled c (\s, r, pi =>
    trans (sym (queueOnChanDlv s r x y v (chanLog s r pi))) (n s r (RDlvMsg pi))))
noQueueSettled (FltMsg {s = x} {r = y} {x = v} c) n =
  void (fltQueued x y v (chanLog x y (someRun c)) (n x y (RFltMsg (someRun c))))
noQueueSettled (DlvChoice {s = x} {r = y} {x = v} c1 c2) n =
  SeDlvChoice
    (noQueueSettled c1 (\s, r, pi =>
      trans (sym (queueOnChanDlv s r x y v (chanLog s r pi))) (n s r (RDlvLeft pi))))
    (noQueueSettled c2 (\s, r, pi =>
      trans (sym (queueOnChanDlv s r x y v (chanLog s r pi))) (n s r (RDlvRight pi))))
noQueueSettled (FltChoice {s = x} {r = y} {x = v} c1 c2) n =
  void (fltQueued x y v (chanLog x y (someRun c1)) (n x y (RFltLeft (someRun c1))))

||| With every queue empty, p's view is the synchronous one of the
||| completion.  Agda `noqueue-view`.
public export
noQueueView : (p : Party) -> (gl : Global g) -> (c : ACut gl) -> NoQueue c ->
              aview p gl c = proj p (cutGlobal gl (complete c))
noQueueView p gl c n =
  trans (cong (aview p gl) (sym (embedComplete (noQueueSettled c n))))
        (aviewEmbed p gl (complete c))

||| With every queue empty, p's restricted grade is the synchronous one of
||| the completion: Y-2's equation is K-1's.  Agda `noqueue-grade`.
public export
noQueueGrade : ResourceAlgebra g => (p : Party) -> (gl : Global g) -> (c : ACut gl) ->
               NoQueue c -> gradeAtA p gl c = gradeAt p (cutGlobal gl (complete c))
noQueueGrade p gl c n =
  trans (cong (gradeAtA p gl) (sym (embedComplete (noQueueSettled c n))))
        (gradeAtAEmbed p gl (complete c))

-- ============================================================================
-- Y-12  The charging rule is forced
-- ============================================================================
--
-- gradeAtA charges an interaction in flight to its sender, at send, and to
-- nobody else.  The two other readings each break Y-2 at the smallest
-- in-flight cut, for any grade v /= oneG:
--
--   at send     everyone pays at send, the receiver too: the completion's
--               synchronous grade.  The waiting receiver is overcharged.
--   at receipt  nobody pays until delivery.  The sender, whose local cut
--               already holds the send, is undercharged.

||| Charge at send: the completion's restricted grade.
public export
gradeAtSend : ResourceAlgebra g => Party -> (gl : Global g) -> ACut gl -> g
gradeAtSend p gl c = gradeAt p (cutGlobal gl (complete c))

||| Charge at receipt: an interaction in flight costs nobody anything yet.
public export
gradeAtReceipt : ResourceAlgebra g => Party -> (gl : Global g) -> ACut gl -> g
gradeAtReceipt p _                  AStop           = oneG
gradeAtReceipt p (Msg s r x gl)     (DlvMsg c)      = otimes (at (role p s r) x) (gradeAtReceipt p gl c)
gradeAtReceipt p (Msg s r x gl)     (FltMsg c)      = otimes oneG (gradeAtReceipt p gl c)
gradeAtReceipt p (Choice s r x l k) (DlvChoice a b) =
  otimes (at (role p s r) x) (oplus (gradeAtReceipt p l a) (gradeAtReceipt p k b))
gradeAtReceipt p (Choice s r x l k) (FltChoice a b) =
  otimes oneG (oplus (gradeAtReceipt p l a) (gradeAtReceipt p k b))

||| 0 → 1 : v.
public export
chargeG : g -> Global g
chargeG v = Msg 0 1 v End

||| 0 has sent, 1 has not received.
public export
chargeCut : {v : g} -> ACut (chargeG v)
chargeCut = FltMsg AStop

public export
chargeWorld : {v : g} ->
              (Causal (chargeCut {v}), AConsistent 0 (chargeCut {v}), AConsistent 1 (chargeCut {v}))
chargeWorld = (CaFltMsg CaStop Refl, AcFltMsg AcStop, AcFltMsg AcStop)

||| The rule in use holds here, for both parties (an instance of Y-2).
||| Agda `ChargeForced.in-use`.
public export
chargeInUse : ResourceAlgebra g => {v : g} ->
              ( gradeAtA 0 (chargeG v) (chargeCut {v}) = lgrade (aview 0 (chargeG v) (chargeCut {v}))
              , gradeAtA 1 (chargeG v) (chargeCut {v}) = lgrade (aview 1 (chargeG v) (chargeCut {v})) )
chargeInUse =
  ( akcutLoss 0 (chargeG v) chargeCut (CaFltMsg CaStop Refl) (AcFltMsg AcStop)
  , akcutLoss 1 (chargeG v) chargeCut (CaFltMsg CaStop Refl) (AcFltMsg AcStop) )

||| Charging at send overcharges the waiting receiver.
||| Agda `ChargeForced.at-send-breaks`.
public export
atSendBreaks : ResourceAlgebra g => {v : g} -> Not (v = oneG {g}) ->
               Not (gradeAtSend 1 (chargeG v) (chargeCut {v}) = lgrade (aview 1 (chargeG v) (chargeCut {v})))
atSendBreaks ne e = ne (trans (sym (seqUnitR v)) e)

||| Charging at receipt undercharges the sender.
||| Agda `ChargeForced.at-receipt-breaks`.
public export
atReceiptBreaks : ResourceAlgebra g => {v : g} -> Not (v = oneG {g}) ->
                  Not (gradeAtReceipt 0 (chargeG v) (chargeCut {v}) = lgrade (aview 0 (chargeG v) (chargeCut {v})))
atReceiptBreaks ne e =
  ne (sym (trans (sym (seqUnitL oneG)) (trans e (seqUnitR v))))

-- ============================================================================
-- Y-13  The prefix model does not cover independent timelines
-- ============================================================================
--
-- In 0 → 1 : a . 2 → 3 : b, let 2 have sent and 3 have received while 0 and
-- 1 have done nothing.  Every receive has its send and every channel is
-- FIFO, but no asynchronous cut projects to it: every cut that reaches 2's
-- send passes 0's first.  Swapping the two independent interactions makes
-- it a cut.

||| 0 → 1 : a . 2 → 3 : b
public export
gapG : g -> g -> Global g
gapG a b = Msg 0 1 a (Msg 2 3 b End)

||| 2 → 3 : b . 0 → 1 : a
public export
gapG' : g -> g -> Global g
gapG' a b = Msg 2 3 b (Msg 0 1 a End)

||| No asynchronous cut gives 0 nothing and 2 its send.
||| Agda `PrefixGap.not-a-cut`.
public export
notACut : {a, b : g} ->
          Not (c : ACut (gapG a b) ** (acutproj 0 c = LStop, acutproj 2 c = ContSend LStop))
notACut (AStop    ** (_, prf)) = case prf of Refl impossible
notACut (DlvMsg _ ** (prf, _)) = case prf of Refl impossible
notACut (FltMsg _ ** (prf, _)) = case prf of Refl impossible

||| The same family after the swap.
public export
swapped : {a, b : g} -> ACut (gapG' a b)
swapped = DlvMsg AStop

||| Every party's projection is unchanged by the swap.
||| Agda `PrefixGap.same-projections`.
public export
sameProjections : {a, b : g} ->
                  ( proj 0 (gapG a b) = proj 0 (gapG' a b)
                  , proj 1 (gapG a b) = proj 1 (gapG' a b)
                  , proj 2 (gapG a b) = proj 2 (gapG' a b)
                  , proj 3 (gapG a b) = proj 3 (gapG' a b) )
sameProjections = (Refl, Refl, Refl, Refl)

||| The swapped cut realises the family.  Agda `PrefixGap.realised`.
public export
realised : {a, b : g} ->
           ( acutproj 0 (swapped {a} {b}) = LStop
           , acutproj 1 (swapped {a} {b}) = LStop
           , acutproj 2 (swapped {a} {b}) = ContSend LStop
           , acutproj 3 (swapped {a} {b}) = ContRecv LStop )
realised = (Refl, Refl, Refl, Refl)

||| The swapped cut is causal and consistent for all four parties.
||| Agda `PrefixGap.swapped-world`.
public export
swappedWorld : {a, b : g} ->
               ( Causal (swapped {a} {b})
               , AConsistent 0 (swapped {a} {b}), AConsistent 1 (swapped {a} {b})
               , AConsistent 2 (swapped {a} {b}), AConsistent 3 (swapped {a} {b}) )
swappedWorld = (CaDlvMsg CaStop, AcDlvMsg AcStop, AcDlvMsg AcStop, AcDlvMsg AcStop, AcDlvMsg AcStop)
