-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
--
-- ChoreographyAsyncBinding.idr — L16: asynchronous runs of a realising
-- protocol are the choreography's own.
--
-- ChoreographyBinding.idr binds a graded protocol to its choreography
-- (`Realises`) and proves every synchronous run (`RunTrace`) is a
-- `LegalTrace`.  KCutAsync.idr and KCutAsyncQueue.idr port asynchronous cuts,
-- where each interaction is delivered or in flight, and runs through them
-- (`Run`), with FIFO and `sent = received ++ queue` on every channel
-- (choreographic-types Y-9, Y-10).  Binding.idr recorded binding those
-- asynchronous runs to the choreography's traces as OPEN.  This module
-- states and proves that binding.
--
-- THE ASYNCHRONOUS TRACE.  Along a run through an asynchronous cut of a
-- realising protocol, `aRunTrace` lists the declared message that carries
-- each interaction, in protocol order, delivered (`Dlv`) or in flight
-- (`Flt`).  `aChanLog s r` is the same, restricted to the channel s → r.
-- Both reuse KCutAsyncQueue's `Ev`, `sent`, `received` and `queue`.
--
-- WHAT IS PROVED (PROVEN, Idris2).
--   * asyncDeclared: every message an asynchronous run sends is declared;
--     so what it sent, what it received and what is still in flight are
--     each a `LegalTrace` (sentLegal, receivedLegal, queueLegal).
--   * asyncExtends: what an asynchronous run sent is a prefix of the trace
--     of some synchronous run (`RunTrace`) of the same protocol.
--   * settledQueue / settledReceived: at a settled cut nothing is in
--     flight and everything sent was received; embedQueue: so at every
--     synchronous cut, by KCutAsync.embedSettled.
--   * asyncRouted: every message on channel s → r is declared from s's
--     role to r's role (`StepDeclared c s r`).
--   * asyncFifo / asyncChannelSplit: at a causal cut consistent for r, the
--     declared messages on every channel into r are delivered* then
--     in-flight*, and sent = received ++ queue (Y-9 and Y-10 on declared
--     messages, transported from KCutAsyncQueue.fifo by `chanShape`).
--   * asyncRealisedSoundness: L13–L15 hold role-wise along every
--     asynchronous run (Choreography.traceSoundness).  As for synchronous
--     runs, that conclusion does not depend on the trace itself.
-- Non-vacuity: every asynchronous cut has a run (KCutAsyncQueue.someRun)
-- and every realising protocol has a synchronous run
-- (ChoreographyBinding.someRun).
--
-- WHAT STAYS OPEN.  The fragment is KCutAsync's: finite, binary choice,
-- plain merge, and a cut is a prefix of the global type (Y-13), so
-- independent interactions cannot be cut out of order.  Y-4 to Y-8 need
-- epistemic-types and are not ported.  Payload types are not related to
-- grades.  No surface checker emits `Realises`.  The correspondence of
-- KCutAsync.idr and KCutAsyncQueue.idr to choreographic-types stays
-- ASSUMED (port-and-reprove).
--
-- This module is typed-wasm's own; it is not ported from choreographic-types.
--
-- NO believe_me, NO postulate, NO assert_total.  %default total.

module TypedWasm.ABI.ChoreographyAsyncBinding

import Data.List
import Data.List.Elem
import Data.Nat

import TypedWasm.ABI.Choreography
import TypedWasm.ABI.ChoreographyBinding
import TypedWasm.ABI.KCutAsyncQueue

%default total

-- ============================================================================
-- The asynchronous trace of a run
-- ============================================================================

||| The declared messages an asynchronous run sends, in protocol order,
||| each delivered or in flight.
public export
aRunTrace : {g : Type} -> {c : Choreography} -> {gl : Global g} ->
            Realises c gl -> {ac : ACut gl} -> Run ac -> List (Ev MessageDecl)
aRunTrace REnd                 RStop          = []
aRunTrace (RMsg _ _)           RStop          = []
aRunTrace (RChoice _ _ _ _)    RStop          = []
aRunTrace (RMsg st rest)       (RDlvMsg pi)   = Dlv st.decl :: aRunTrace rest pi
aRunTrace (RMsg st rest)       (RFltMsg pi)   = Flt st.decl :: aRunTrace rest pi
aRunTrace (RChoice sl _ rl _)  (RDlvLeft pi)  = Dlv sl.decl :: aRunTrace rl pi
aRunTrace (RChoice _ sr _ rk)  (RDlvRight pi) = Dlv sr.decl :: aRunTrace rk pi
aRunTrace (RChoice sl _ rl _)  (RFltLeft pi)  = Flt sl.decl :: aRunTrace rl pi
aRunTrace (RChoice _ sr _ rk)  (RFltRight pi) = Flt sr.decl :: aRunTrace rk pi

||| The messages of a list as a trace.
public export
asTrace : List MessageDecl -> Trace
asTrace = map TraceMessage

-- ============================================================================
-- Every message sent is declared
-- ============================================================================

||| Every event carries one of the choreography's messages.
public export
data AllDeclared : Choreography -> List (Ev MessageDecl) -> Type where
  AdNil : AllDeclared c []
  AdDlv : {d : MessageDecl} -> Elem d c.messages -> AllDeclared c es ->
          AllDeclared c (Dlv d :: es)
  AdFlt : {d : MessageDecl} -> Elem d c.messages -> AllDeclared c es ->
          AllDeclared c (Flt d :: es)

||| Every message an asynchronous run of a realising protocol sends is
||| declared.
public export
asyncDeclared : {g : Type} -> {c : Choreography} -> {gl : Global g} ->
                (rz : Realises c gl) -> {ac : ACut gl} -> (pi : Run ac) ->
                AllDeclared c (aRunTrace rz pi)
asyncDeclared REnd                RStop          = AdNil
asyncDeclared (RMsg _ _)          RStop          = AdNil
asyncDeclared (RChoice _ _ _ _)   RStop          = AdNil
asyncDeclared (RMsg st rest)      (RDlvMsg pi)   = AdDlv st.isDeclared (asyncDeclared rest pi)
asyncDeclared (RMsg st rest)      (RFltMsg pi)   = AdFlt st.isDeclared (asyncDeclared rest pi)
asyncDeclared (RChoice sl _ rl _) (RDlvLeft pi)  = AdDlv sl.isDeclared (asyncDeclared rl pi)
asyncDeclared (RChoice _ sr _ rk) (RDlvRight pi) = AdDlv sr.isDeclared (asyncDeclared rk pi)
asyncDeclared (RChoice sl _ rl _) (RFltLeft pi)  = AdFlt sl.isDeclared (asyncDeclared rl pi)
asyncDeclared (RChoice _ sr _ rk) (RFltRight pi) = AdFlt sr.isDeclared (asyncDeclared rk pi)

||| What was sent is a legal trace.
public export
sentLegal : {es : List (Ev MessageDecl)} -> AllDeclared c es ->
            LegalTrace c (asTrace (sent es))
sentLegal AdNil       = LegalTraceNil
sentLegal (AdDlv e a) = LegalTraceCons e (sentLegal a)
sentLegal (AdFlt e a) = LegalTraceCons e (sentLegal a)

||| What was received is a legal trace.
public export
receivedLegal : {es : List (Ev MessageDecl)} -> AllDeclared c es ->
                LegalTrace c (asTrace (received es))
receivedLegal AdNil       = LegalTraceNil
receivedLegal (AdDlv e a) = LegalTraceCons e (receivedLegal a)
receivedLegal (AdFlt _ a) = receivedLegal a

||| What is still in flight is a legal trace.
public export
queueLegal : {es : List (Ev MessageDecl)} -> AllDeclared c es ->
             LegalTrace c (asTrace (queue es))
queueLegal AdNil       = LegalTraceNil
queueLegal (AdDlv _ a) = queueLegal a
queueLegal (AdFlt e a) = LegalTraceCons e (queueLegal a)

-- ============================================================================
-- An asynchronous run is a prefix of a synchronous one
-- ============================================================================

||| What an asynchronous run sent is a prefix of the trace of a synchronous
||| run of the same protocol: continue with the leftmost run where the cut
||| stops.
public export
asyncExtends : {g : Type} -> {c : Choreography} -> {gl : Global g} ->
               (rz : Realises c gl) -> {ac : ACut gl} -> (pi : Run ac) ->
               (tr : Trace ** (RunTrace rz tr,
                               (rest : Trace ** asTrace (sent (aRunTrace rz pi)) ++ rest = tr)))
asyncExtends REnd RStop =
  let (tr ** t) = ChoreographyBinding.someRun REnd in (tr ** (t, (tr ** Refl)))
asyncExtends rz@(RMsg _ _) RStop =
  let (tr ** t) = ChoreographyBinding.someRun rz in (tr ** (t, (tr ** Refl)))
asyncExtends rz@(RChoice _ _ _ _) RStop =
  let (tr ** t) = ChoreographyBinding.someRun rz in (tr ** (t, (tr ** Refl)))
asyncExtends (RMsg st rest) (RDlvMsg pi) =
  let (tr ** (t, (rs ** eq))) = asyncExtends rest pi in
  (TraceMessage st.decl :: tr ** (TMsg t, (rs ** cong (TraceMessage st.decl ::) eq)))
asyncExtends (RMsg st rest) (RFltMsg pi) =
  let (tr ** (t, (rs ** eq))) = asyncExtends rest pi in
  (TraceMessage st.decl :: tr ** (TMsg t, (rs ** cong (TraceMessage st.decl ::) eq)))
asyncExtends (RChoice sl _ rl _) (RDlvLeft pi) =
  let (tr ** (t, (rs ** eq))) = asyncExtends rl pi in
  (TraceMessage sl.decl :: tr ** (TLeft t, (rs ** cong (TraceMessage sl.decl ::) eq)))
asyncExtends (RChoice _ sr _ rk) (RDlvRight pi) =
  let (tr ** (t, (rs ** eq))) = asyncExtends rk pi in
  (TraceMessage sr.decl :: tr ** (TRight t, (rs ** cong (TraceMessage sr.decl ::) eq)))
asyncExtends (RChoice sl _ rl _) (RFltLeft pi) =
  let (tr ** (t, (rs ** eq))) = asyncExtends rl pi in
  (TraceMessage sl.decl :: tr ** (TLeft t, (rs ** cong (TraceMessage sl.decl ::) eq)))
asyncExtends (RChoice _ sr _ rk) (RFltRight pi) =
  let (tr ** (t, (rs ** eq))) = asyncExtends rk pi in
  (TraceMessage sr.decl :: tr ** (TRight t, (rs ** cong (TraceMessage sr.decl ::) eq)))

-- ============================================================================
-- Settled cuts: nothing in flight
-- ============================================================================

||| At a settled cut nothing is in flight.
public export
settledQueue : {g : Type} -> {c : Choreography} -> {gl : Global g} ->
               (rz : Realises c gl) -> {ac : ACut gl} -> Settled ac ->
               (pi : Run ac) -> queue (aRunTrace rz pi) = []
settledQueue REnd                SeStop            RStop          = Refl
settledQueue (RMsg _ _)          SeStop            RStop          = Refl
settledQueue (RChoice _ _ _ _)   SeStop            RStop          = Refl
settledQueue (RMsg _ rest)       (SeDlvMsg s)      (RDlvMsg pi)   = settledQueue rest s pi
settledQueue (RChoice _ _ rl _)  (SeDlvChoice a _) (RDlvLeft pi)  = settledQueue rl a pi
settledQueue (RChoice _ _ _ rk)  (SeDlvChoice _ b) (RDlvRight pi) = settledQueue rk b pi

||| At a settled cut everything sent was received.
public export
settledReceived : {g : Type} -> {c : Choreography} -> {gl : Global g} ->
                  (rz : Realises c gl) -> {ac : ACut gl} -> Settled ac ->
                  (pi : Run ac) -> received (aRunTrace rz pi) = sent (aRunTrace rz pi)
settledReceived REnd                 SeStop            RStop          = Refl
settledReceived (RMsg _ _)           SeStop            RStop          = Refl
settledReceived (RChoice _ _ _ _)    SeStop            RStop          = Refl
settledReceived (RMsg st rest)       (SeDlvMsg s)      (RDlvMsg pi)   =
  cong (st.decl ::) (settledReceived rest s pi)
settledReceived (RChoice sl _ rl _)  (SeDlvChoice a _) (RDlvLeft pi)  =
  cong (sl.decl ::) (settledReceived rl a pi)
settledReceived (RChoice _ sr _ rk)  (SeDlvChoice _ b) (RDlvRight pi) =
  cong (sr.decl ::) (settledReceived rk b pi)

||| Along any run of a synchronous cut, nothing is in flight.
public export
embedQueue : {g : Type} -> {c : Choreography} -> {gl : Global g} ->
             (rz : Realises c gl) -> (cut : Cut gl) -> (pi : Run (embed cut)) ->
             queue (aRunTrace rz pi) = []
embedQueue rz cut pi = settledQueue rz (embedSettled cut) pi

-- ============================================================================
-- Channels
-- ============================================================================

||| The declared messages on channel s → r along an asynchronous run, in
||| protocol order, each delivered or in flight.
public export
aChanLog : {g : Type} -> {c : Choreography} -> {gl : Global g} ->
           (s, r : Party) -> Realises c gl -> {ac : ACut gl} -> Run ac ->
           List (Ev MessageDecl)
aChanLog s r REnd              RStop = []
aChanLog s r (RMsg _ _)        RStop = []
aChanLog s r (RChoice _ _ _ _) RStop = []
aChanLog s r (RMsg {s = x} {r = y} st rest) (RDlvMsg pi) =
  onChan s r x y (Dlv st.decl) (aChanLog s r rest pi)
aChanLog s r (RMsg {s = x} {r = y} st rest) (RFltMsg pi) =
  onChan s r x y (Flt st.decl) (aChanLog s r rest pi)
aChanLog s r (RChoice {s = x} {r = y} sl _ rl _) (RDlvLeft pi) =
  onChan s r x y (Dlv sl.decl) (aChanLog s r rl pi)
aChanLog s r (RChoice {s = x} {r = y} _ sr _ rk) (RDlvRight pi) =
  onChan s r x y (Dlv sr.decl) (aChanLog s r rk pi)
aChanLog s r (RChoice {s = x} {r = y} sl _ rl _) (RFltLeft pi) =
  onChan s r x y (Flt sl.decl) (aChanLog s r rl pi)
aChanLog s r (RChoice {s = x} {r = y} _ sr _ rk) (RFltRight pi) =
  onChan s r x y (Flt sr.decl) (aChanLog s r rk pi)

||| Every event on the channel is carried by a message declared from s's
||| role to r's role.
public export
data Routed : Choreography -> Party -> Party -> List (Ev MessageDecl) -> Type where
  RoNil : Routed c s r []
  RoDlv : (st : StepDeclared c s r) -> Routed c s r es ->
          Routed c s r (Dlv st.decl :: es)
  RoFlt : (st : StepDeclared c s r) -> Routed c s r es ->
          Routed c s r (Flt st.decl :: es)

routedDlvD : {0 x, s, y, r : Party} -> (d1 : Dec (x = s)) -> (d2 : Dec (y = r)) ->
             (st : StepDeclared c x y) -> {es : List (Ev MessageDecl)} ->
             Routed c s r es -> Routed c s r (onChanD d1 d2 (Dlv st.decl) es)
routedDlvD (Yes Refl) (Yes Refl) st ro = RoDlv st ro
routedDlvD (Yes _)    (No _)     _  ro = ro
routedDlvD (No _)     _          _  ro = ro

routedFltD : {0 x, s, y, r : Party} -> (d1 : Dec (x = s)) -> (d2 : Dec (y = r)) ->
             (st : StepDeclared c x y) -> {es : List (Ev MessageDecl)} ->
             Routed c s r es -> Routed c s r (onChanD d1 d2 (Flt st.decl) es)
routedFltD (Yes Refl) (Yes Refl) st ro = RoFlt st ro
routedFltD (Yes _)    (No _)     _  ro = ro
routedFltD (No _)     _          _  ro = ro

||| Every message on channel s → r is declared from s's role to r's role.
public export
asyncRouted : {g : Type} -> {c : Choreography} -> {gl : Global g} ->
              (s, r : Party) -> (rz : Realises c gl) -> {ac : ACut gl} ->
              (pi : Run ac) -> Routed c s r (aChanLog s r rz pi)
asyncRouted s r REnd              RStop = RoNil
asyncRouted s r (RMsg _ _)        RStop = RoNil
asyncRouted s r (RChoice _ _ _ _) RStop = RoNil
asyncRouted s r (RMsg {s = x} {r = y} st rest) (RDlvMsg pi) =
  routedDlvD (decEq x s) (decEq y r) st (asyncRouted s r rest pi)
asyncRouted s r (RMsg {s = x} {r = y} st rest) (RFltMsg pi) =
  routedFltD (decEq x s) (decEq y r) st (asyncRouted s r rest pi)
asyncRouted s r (RChoice {s = x} {r = y} sl _ rl _) (RDlvLeft pi) =
  routedDlvD (decEq x s) (decEq y r) sl (asyncRouted s r rl pi)
asyncRouted s r (RChoice {s = x} {r = y} _ sr _ rk) (RDlvRight pi) =
  routedDlvD (decEq x s) (decEq y r) sr (asyncRouted s r rk pi)
asyncRouted s r (RChoice {s = x} {r = y} sl _ rl _) (RFltLeft pi) =
  routedFltD (decEq x s) (decEq y r) sl (asyncRouted s r rl pi)
asyncRouted s r (RChoice {s = x} {r = y} _ sr _ rk) (RFltRight pi) =
  routedFltD (decEq x s) (decEq y r) sr (asyncRouted s r rk pi)

-- ============================================================================
-- FIFO on declared messages, transported from the graded channel log
-- ============================================================================

||| Two event lists with the same delivered / in-flight pattern.
public export
data SameShape : List (Ev a) -> List (Ev b) -> Type where
  ShNil : SameShape [] []
  ShDlv : {v : a} -> {w : b} -> SameShape es fs -> SameShape (Dlv v :: es) (Dlv w :: fs)
  ShFlt : {v : a} -> {w : b} -> SameShape es fs -> SameShape (Flt v :: es) (Flt w :: fs)

shapeDlvD : {0 x, s, y, r : Party} -> (d1 : Dec (x = s)) -> (d2 : Dec (y = r)) ->
            {v : a} -> {w : b} -> {es : List (Ev a)} -> {fs : List (Ev b)} ->
            SameShape es fs ->
            SameShape (onChanD d1 d2 (Dlv v) es) (onChanD d1 d2 (Dlv w) fs)
shapeDlvD (Yes _) (Yes _) sh = ShDlv sh
shapeDlvD (Yes _) (No _)  sh = sh
shapeDlvD (No _)  _       sh = sh

shapeFltD : {0 x, s, y, r : Party} -> (d1 : Dec (x = s)) -> (d2 : Dec (y = r)) ->
            {v : a} -> {w : b} -> {es : List (Ev a)} -> {fs : List (Ev b)} ->
            SameShape es fs ->
            SameShape (onChanD d1 d2 (Flt v) es) (onChanD d1 d2 (Flt w) fs)
shapeFltD (Yes _) (Yes _) sh = ShFlt sh
shapeFltD (Yes _) (No _)  sh = sh
shapeFltD (No _)  _       sh = sh

||| The declared-message log of a channel has the pattern of its graded log
||| (KCutAsyncQueue.chanLog).
public export
chanShape : {g : Type} -> {c : Choreography} -> {gl : Global g} ->
            (s, r : Party) -> (rz : Realises c gl) -> {ac : ACut gl} ->
            (pi : Run ac) -> SameShape (chanLog s r pi) (aChanLog s r rz pi)
chanShape s r REnd              RStop = ShNil
chanShape s r (RMsg _ _)        RStop = ShNil
chanShape s r (RChoice _ _ _ _) RStop = ShNil
chanShape s r (RMsg {s = x} {r = y} _ rest) (RDlvMsg pi) =
  shapeDlvD (decEq x s) (decEq y r) (chanShape s r rest pi)
chanShape s r (RMsg {s = x} {r = y} _ rest) (RFltMsg pi) =
  shapeFltD (decEq x s) (decEq y r) (chanShape s r rest pi)
chanShape s r (RChoice {s = x} {r = y} _ _ rl _) (RDlvLeft pi) =
  shapeDlvD (decEq x s) (decEq y r) (chanShape s r rl pi)
chanShape s r (RChoice {s = x} {r = y} _ _ _ rk) (RDlvRight pi) =
  shapeDlvD (decEq x s) (decEq y r) (chanShape s r rk pi)
chanShape s r (RChoice {s = x} {r = y} _ _ rl _) (RFltLeft pi) =
  shapeFltD (decEq x s) (decEq y r) (chanShape s r rl pi)
chanShape s r (RChoice {s = x} {r = y} _ _ _ rk) (RFltRight pi) =
  shapeFltD (decEq x s) (decEq y r) (chanShape s r rk pi)

allFltShape : {es : List (Ev a)} -> {fs : List (Ev b)} ->
              SameShape es fs -> AllFlt es -> AllFlt fs
allFltShape ShNil     AfNil     = AfNil
allFltShape (ShFlt s) (AfFlt f) = AfFlt (allFltShape s f)

||| FIFO depends only on the delivered / in-flight pattern.
public export
fifoShape : {es : List (Ev a)} -> {fs : List (Ev b)} ->
            SameShape es fs -> FIFO es -> FIFO fs
fifoShape ShNil     FfNil     = FfNil
fifoShape (ShDlv s) (FfDlv f) = FfDlv (fifoShape s f)
fifoShape (ShFlt s) (FfFlt f) = FfFlt (allFltShape s f)

||| At a causal cut consistent for r, along every run of a realising
||| protocol, the declared messages on every channel into r are delivered*
||| then in-flight* (Y-9 on declared messages).
public export
asyncFifo : {g : Type} -> {c : Choreography} -> {gl : Global g} ->
            (s, r : Party) -> (rz : Realises c gl) -> (ac : ACut gl) ->
            Causal ac -> AConsistent r ac -> (pi : Run ac) ->
            FIFO (aChanLog s r rz pi)
asyncFifo s r rz ac ca co pi = fifoShape (chanShape s r rz pi) (fifo s r ac ca co pi)

||| Every declared message received on the channel was sent, in order, and
||| what is in flight is the rest (Y-10 on declared messages).
public export
asyncChannelSplit : {g : Type} -> {c : Choreography} -> {gl : Global g} ->
                    (s, r : Party) -> (rz : Realises c gl) -> (ac : ACut gl) ->
                    Causal ac -> AConsistent r ac -> (pi : Run ac) ->
                    sent (aChanLog s r rz pi) =
                      received (aChanLog s r rz pi) ++ queue (aChanLog s r rz pi)
asyncChannelSplit s r rz ac ca co pi = fifoSplit (asyncFifo s r rz ac ca co pi)

-- ============================================================================
-- L16 soundness along asynchronous runs
-- ============================================================================

||| L13, L14 and L15 hold role-wise along every asynchronous run of a
||| realising protocol: what it sent is a legal trace.
public export
asyncRealisedSoundness : {g : Type} -> {c : Choreography} -> {gl : Global g} ->
                         (rz : Realises c gl) -> {ac : ACut gl} -> (pi : Run ac) ->
                         ChoreographySoundness c
asyncRealisedSoundness rz pi =
  traceSoundness c (asTrace (sent (aRunTrace rz pi))) (sentLegal (asyncDeclared rz pi))
