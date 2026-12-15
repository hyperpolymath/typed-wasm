-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
--
-- EchoLossVariance.idr — the variance of the echo grade over Loss (V1–V4).
--
-- *** PENDING ***  Ported from hyperpolymath/echo-types
--   proofs/agda/EchoLossVariance.agda @ 7193d33
-- (commit "proofs: variance of the echo grade over Loss (V1–V4)"), which is
-- on the branches of echo-types #393 and #394 and NOT on echo-types main.
-- Do not merge this module until both have merged; then re-pin to the merge
-- commit and drop this banner.  Correspondence status: ASSUMED
-- (port-and-reprove; nothing here re-checks the Agda).
--
-- Grade: the kernel's Loss instance (TypedWasm.ABI.ResourceAlgebra.Loss),
-- with lossSeq (= kernel `otimes`, Agda _⊗_) as the grading monoid and
-- Finite 0 (= kernel `oneG`, Agda 0L) as its unit.  No grade operation is
-- defined here.
--
-- The one translation that is not a renaming: the ORDER.  Agda's _≤L_ puts
-- more loss higher (fin 0 bottom, inf top).  The kernel's LeG is the semiring
-- natural order (a ≼ b iff a ⊕ b = b), which runs the other way: Infinity is
-- bottom, Finite 0 top (Loss.idr, "Separation S-3").  So
--     Agda  r ≤L s     is     kernel  LeG s r,
-- named `Forgets r s` below ("s forgets at least as much as r").  Every law
-- is stated with Forgets, so it reads as the Agda one does.
--
-- V1  The modality D : LossGrade -> Type -> Type, the retained-residue
--     carrier: D (Finite n) a = a, D Infinity a = ().  Functor laws.
-- V2  The home: a graded MONAD over (Loss, lossSeq, Finite 0) — eta, mu,
--     both unit laws and associativity (grades transported along the kernel's
--     seqUnitL / seqUnitR / seqAssoc), naturality, and subeffecting along the
--     loss order (degrade), functorial and compatible with mu.
-- V3  Refuted for ANY carrier with total erasure: (a) a counit at Finite 0
--     with recovery-direction approximation; (b) an all-grade counit;
--     (c) for D, a left inverse of erasure.  NOT refuted, proved as a
--     BOUNDARY: D also carries a bare graded comonad (epsilon, delta),
--     compatible with forget-direction degrade.  So "no graded comonad over
--     Loss" is false for this carrier; the discriminator is the DIRECTION of
--     approximation, not the monoid.
-- V4  Recovery on the finite fragment, compatible with eta, mu and degrade;
--     with the exact fibre section/retraction it is the identity.
--
-- typed-wasm addition (not in the Agda): the residue measure of
-- TypedWasm.ABI.Tropical accumulates by tropMul = lossSeq, which is exactly
-- the grade mu produces (residueJoin / residueEta below type-check only
-- because of that).
--
-- NO believe_me, NO postulate, NO assert_total.  %default total.

module TypedWasm.ABI.EchoLossVariance

import TypedWasm.ABI.ResourceAlgebra
import TypedWasm.ABI.ResourceAlgebra.Loss
import TypedWasm.ABI.Echo
import TypedWasm.ABI.Tropical

%default total

-- ============================================================================
-- The order, read in the Agda direction
-- ============================================================================

||| Agda `r ≤L s`: `s` loses at least as much as `r`.  The kernel order
||| reversed (see the header).
public export
Forgets : LossGrade -> LossGrade -> Type
Forgets r s = LeG s r

||| Agda `≤L-refl`.
public export
forgetsRefl : (r : LossGrade) -> Forgets r r
forgetsRefl r = leRefl r

||| Agda `≤L-trans`.
public export
forgetsTrans : {r, s, t : LossGrade} -> Forgets r s -> Forgets s t -> Forgets r t
forgetsTrans p q = leTrans q p

||| Agda `⊗-mono`.  Kernel `otimesMono` (IsOrdered LossGrade).
public export
forgetsSeq : {r, r', s, s' : LossGrade} ->
             Forgets r r' -> Forgets s s' ->
             Forgets (lossSeq r s) (lossSeq r' s')
forgetsSeq p q = otimesMono p q

-- ============================================================================
-- V1 — the modality D and its functor laws
-- ============================================================================

||| The retained residue after loss `r`.  Agda `D`.
public export
D : LossGrade -> Type -> Type
D (Finite _) a = a
D Infinity   _ = ()

||| Agda `mapD`.
public export
mapD : (r : LossGrade) -> {0 a, b : Type} -> (a -> b) -> D r a -> D r b
mapD (Finite _) f x = f x
mapD Infinity   _ _ = ()

||| Agda `mapD-id`.
public export
mapDId : (r : LossGrade) -> {0 a : Type} -> (x : D r a) -> mapD r {a} {b = a} (\v => v) x = x
mapDId (Finite _) x  = Refl
mapDId Infinity   () = Refl

||| Agda `mapD-∘`.
public export
mapDComp : (r : LossGrade) -> {0 a, b, c : Type} -> (g : b -> c) -> (f : a -> b) -> (x : D r a) ->
           mapD r {a} {b = c} (\v => g (f v)) x = mapD r g (mapD r f x)
mapDComp (Finite _) g f x = Refl
mapDComp Infinity   g f x = Refl

||| Agda `mapD-cong`.
public export
mapDCong : (r : LossGrade) -> {f, g : a -> b} -> ((v : a) -> f v = g v) ->
           (x : D r a) -> mapD r f x = mapD r g x
mapDCong (Finite _) e x = e x
mapDCong Infinity   e x = Refl

-- ============================================================================
-- Grade transport.  Laws are stated with `replace` (Agda `subst`) and proved
-- through coeD, which recurses on the grades.
-- ============================================================================

||| Agda `coeD`.
public export
coeD : (r, s : LossGrade) -> {0 a : Type} -> r = s -> D r a -> D s a
coeD (Finite _) (Finite _) _ x = x
coeD (Finite _) Infinity   e _ = void (finiteNotInfinity e)
coeD Infinity   (Finite _) e _ = void (finiteNotInfinity (sym e))
coeD Infinity   Infinity   _ x = x

||| Agda `coeD-refl`.
public export
coeDRefl : (r : LossGrade) -> {0 a : Type} -> (x : D r a) -> coeD r r {a} Refl x = x
coeDRefl (Finite _) x = Refl
coeDRefl Infinity   x = Refl

||| Agda `subst≡coeD`.
public export
substCoeD : (r, s : LossGrade) -> {0 a : Type} -> (e : r = s) -> (x : D r a) ->
            replace {p = \k => D k a} e x = coeD r s {a} e x
substCoeD r _ Refl x = sym (coeDRefl r x)

-- ============================================================================
-- V2 — the graded monad
-- ============================================================================

||| Agda `η`: the lossless embedding, at the unit grade.
public export
eta : {0 a : Type} -> a -> D (Finite 0) a
eta x = x

||| Agda `μ`: nested losses accumulate by lossSeq.
public export
mu : (r, s : LossGrade) -> {0 a : Type} -> D r (D s a) -> D (lossSeq r s) a
mu (Finite _) (Finite _) x = x
mu (Finite _) Infinity   _ = ()
mu Infinity   _          _ = ()

||| Agda `μ-unitˡ`, transported along kernel `seqUnitL` (lossSeqUnitL).
public export
muUnitL : (r : LossGrade) -> {0 a : Type} -> (x : D r a) ->
          replace {p = \k => D k a} (lossSeqUnitL r) (mu (Finite 0) r {a} (EchoLossVariance.eta {a = D r a} x)) = x
muUnitL (Finite _) x  = Refl
muUnitL Infinity   () = Refl

||| Agda `μ-unitʳ`, transported along kernel `seqUnitR` (lossSeqUnitR).
public export
muUnitR : (r : LossGrade) -> {0 a : Type} -> (x : D r a) ->
          replace {p = \k => D k a} (lossSeqUnitR r)
                  (mu r (Finite 0) {a} (mapD r (EchoLossVariance.eta {a}) x)) = x
muUnitR (Finite n) x  = substCoeD (Finite (n + 0)) (Finite n) (lossSeqUnitR (Finite n)) x
muUnitR Infinity   () = Refl

||| Agda `μ-assoc`, transported along kernel `seqAssoc` (lossSeqAssoc).
public export
muAssoc : (r, s, t : LossGrade) -> {0 a : Type} -> (x : D r (D s (D t a))) ->
          replace {p = \k => D k a} (lossSeqAssoc r s t)
                  (mu (lossSeq r s) t {a} (mu r s {a = D t a} x))
            = mu r (lossSeq s t) {a} (mapD r (mu s t {a}) x)
muAssoc (Finite m) (Finite n) (Finite k) x =
  substCoeD (Finite ((m + n) + k)) (Finite (m + (n + k)))
            (lossSeqAssoc (Finite m) (Finite n) (Finite k)) x
muAssoc (Finite _) (Finite _) Infinity   x = Refl
muAssoc (Finite _) Infinity   _          x = Refl
muAssoc Infinity   _          _          x = Refl

||| Agda `η-natural`.
public export
etaNatural : {0 a, b : Type} -> (f : a -> b) -> (x : a) ->
             mapD (Finite 0) f (EchoLossVariance.eta {a} x) = EchoLossVariance.eta {a = b} (f x)
etaNatural f x = Refl

||| Agda `μ-natural`.
public export
muNatural : (r, s : LossGrade) -> {0 a, b : Type} -> (f : a -> b) -> (x : D r (D s a)) ->
            mu r s {a = b} (mapD r (mapD s f) x) = mapD (lossSeq r s) f (mu r s {a} x)
muNatural (Finite _) (Finite _) f x = Refl
muNatural (Finite _) Infinity   f x = Refl
muNatural Infinity   _          f x = Refl

||| Agda `degrade`: subeffecting, forget more.
public export
degrade : (r, s : LossGrade) -> {0 a : Type} -> Forgets r s -> D r a -> D s a
degrade (Finite _) (Finite _) _ x = x
degrade (Finite _) Infinity   _ _ = ()
degrade Infinity   (Finite _) p _ = void (finiteNotLeInfinity p)
degrade Infinity   Infinity   _ _ = ()

||| Agda `degrade-refl`.
public export
degradeRefl : (r : LossGrade) -> {0 a : Type} -> (x : D r a) -> degrade r r {a} (forgetsRefl r) x = x
degradeRefl (Finite _) x  = Refl
degradeRefl Infinity   () = Refl

||| Agda `degrade-trans`.
public export
degradeTrans : (r, s, t : LossGrade) -> {0 a : Type} -> (p : Forgets r s) -> (q : Forgets s t) ->
               (x : D r a) ->
               degrade s t {a} q (degrade r s {a} p x) = degrade r t {a} (forgetsTrans {r} {s} {t} p q) x
degradeTrans (Finite _) (Finite _) (Finite _) p q x = Refl
degradeTrans (Finite _) (Finite _) Infinity   p q x = Refl
degradeTrans (Finite _) Infinity   (Finite _) p q x = void (finiteNotLeInfinity q)
degradeTrans (Finite _) Infinity   Infinity   p q x = Refl
degradeTrans Infinity   (Finite _) _          p q x = void (finiteNotLeInfinity p)
degradeTrans Infinity   Infinity   (Finite _) p q x = void (finiteNotLeInfinity q)
degradeTrans Infinity   Infinity   Infinity   p q x = Refl

||| Agda `degrade-natural`.
public export
degradeNatural : (r, s : LossGrade) -> {0 a, b : Type} -> (p : Forgets r s) -> (f : a -> b) ->
                 (x : D r a) ->
                 degrade r s {a = b} p (mapD r f x) = mapD s f (degrade r s {a} p x)
degradeNatural (Finite _) (Finite _) p f x = Refl
degradeNatural (Finite _) Infinity   p f x = Refl
degradeNatural Infinity   (Finite _) p f x = void (finiteNotLeInfinity p)
degradeNatural Infinity   Infinity   p f x = Refl

||| Agda `μ-degrade`: degrading both grades then multiplying is multiplying
||| then degrading along forgetsSeq (Agda ⊗-mono).
public export
muDegrade : (r, r', s, s' : LossGrade) -> {0 a : Type} ->
            (p : Forgets r r') -> (q : Forgets s s') -> (x : D r (D s a)) ->
            mu r' s' {a} (degrade r r' {a = D s' a} p (mapD r (degrade s s' {a} q) x))
              = degrade (lossSeq r s) (lossSeq r' s') {a} (forgetsSeq {r} {r'} {s} {s'} p q) (mu r s {a} x)
muDegrade (Finite _) (Finite _) (Finite _) (Finite _) p q x = Refl
muDegrade (Finite _) (Finite _) (Finite _) Infinity   p q x = Refl
muDegrade (Finite _) (Finite _) Infinity   (Finite _) p q x = void (finiteNotLeInfinity q)
muDegrade (Finite _) (Finite _) Infinity   Infinity   p q x = Refl
muDegrade (Finite _) Infinity   (Finite _) _          p q x = Refl
muDegrade (Finite _) Infinity   Infinity   _          p q x = Refl
muDegrade Infinity   (Finite _) _          _          p q x = void (finiteNotLeInfinity p)
muDegrade Infinity   Infinity   _          _          p q x = Refl

||| Agda `LossGradedMonad`: the packaged home (V2).
public export
record LossGradedMonad where
  constructor MkLossGradedMonad
  carrier   : LossGrade -> Type -> Type
  mapG      : (r : LossGrade) -> {a, b : Type} -> (a -> b) -> carrier r a -> carrier r b
  unitG     : {a : Type} -> a -> carrier (Finite 0) a
  joinG     : (r, s : LossGrade) -> {a : Type} ->
              carrier r (carrier s a) -> carrier (lossSeq r s) a
  joinUnitL : (r : LossGrade) -> {a : Type} -> (x : carrier r a) ->
              replace {p = \k => carrier k a} (lossSeqUnitL r)
                      (joinG (Finite 0) r {a} (unitG {a = carrier r a} x)) = x
  joinUnitR : (r : LossGrade) -> {a : Type} -> (x : carrier r a) ->
              replace {p = \k => carrier k a} (lossSeqUnitR r)
                      (joinG r (Finite 0) {a} (mapG r (unitG {a}) x)) = x
  joinAssoc : (r, s, t : LossGrade) -> {a : Type} ->
              (x : carrier r (carrier s (carrier t a))) ->
              replace {p = \k => carrier k a} (lossSeqAssoc r s t)
                      (joinG (lossSeq r s) t {a} (joinG r s {a = carrier t a} x))
                = joinG r (lossSeq s t) {a} (mapG r (joinG s t {a}) x)
  weakenG   : (r, s : LossGrade) -> {a : Type} -> Forgets r s ->
              carrier r a -> carrier s a

||| Agda `loss-graded-monad`.
public export
lossGradedMonad : LossGradedMonad
lossGradedMonad = MkLossGradedMonad
  D
  (\r, f, x => mapD r f x)
  (\x => eta x)
  (\r, s, x => mu r s x)
  (\r, x => muUnitL r x)
  (\r, x => muUnitR r x)
  (\r, s, t, x => muAssoc r s t x)
  (\r, s, p, x => degrade r s p x)

-- ============================================================================
-- V3 — refutations, for any carrier with total erasure
-- ============================================================================

||| Agda `TotalErasure`: the fully lossy grade is inhabited even over Void.
public export
TotalErasure : (LossGrade -> Type -> Type) -> Type
TotalErasure e = e Infinity Void

||| Agda `D-total-erasure`.
public export
dTotalErasure : TotalErasure D
dTotalErasure = ()

||| Agda `RecoveryOrdered`: a counit at the unit grade together with
||| recovery-direction approximation (lower the loss).  No laws: refuting the
||| bare data refutes every structure containing it.
public export
record RecoveryOrdered (e : LossGrade -> Type -> Type) where
  constructor MkRecoveryOrdered
  counit   : {0 a : Type} -> e (Finite 0) a -> a
  recoverG : (r, s : LossGrade) -> {0 a : Type} -> Forgets r s -> e s a -> e r a

||| Agda `no-recovery-ordered` (V3 a).
public export
noRecoveryOrdered : (e : LossGrade -> Type -> Type) -> TotalErasure e ->
                    Not (RecoveryOrdered e)
noRecoveryOrdered e erased ro =
  counit ro (recoverG ro (Finite 0) Infinity (forgetsInf (Finite 0)) erased)
  where
    forgetsInf : (r : LossGrade) -> Forgets r Infinity
    forgetsInf r = zeroLeast r

||| Agda `no-all-grade-counit` (V3 b): no adjunction F_r -| U_r with U_r = Id
||| at every grade, since its counit at Infinity is this map.
public export
noAllGradeCounit : (e : LossGrade -> Type -> Type) -> TotalErasure e ->
                   Not ((r : LossGrade) -> {0 a : Type} -> e r a -> a)
noAllGradeCounit e erased eps = eps Infinity erased

||| Agda `erase`: total loss.
public export
erase : a -> D Infinity a
erase _ = ()

||| Agda `no-erase-retraction` (V3 c).
public export
noEraseRetraction : Not ({0 a : Type} ->
                         (r : (D Infinity a -> a) ** ((x : a) -> r (erase x) = x)))
noEraseRetraction h = fst (h {a = Void}) ()

||| Agda `D-no-recovery-ordered`.
public export
dNoRecoveryOrdered : Not (RecoveryOrdered D)
dNoRecoveryOrdered = noRecoveryOrdered D dTotalErasure

||| Agda `D-no-all-grade-counit`.
public export
dNoAllGradeCounit : Not ((r : LossGrade) -> {0 a : Type} -> D r a -> a)
dNoAllGradeCounit = noAllGradeCounit D dTotalErasure

-- ============================================================================
-- V3 BOUNDARY — what is NOT refuted: D's bare graded comonad
-- ============================================================================

||| Agda `ε`.
public export
epsilon : {0 a : Type} -> D (Finite 0) a -> a
epsilon x = x

||| Agda `δ`.
public export
delta : (r, s : LossGrade) -> {0 a : Type} -> D (lossSeq r s) a -> D r (D s a)
delta (Finite _) (Finite _) x = x
delta (Finite _) Infinity   _ = ()
delta Infinity   _          _ = ()

||| Agda `δ-counitˡ`.
public export
deltaCounitL : (r : LossGrade) -> {0 a : Type} -> (x : D (lossSeq (Finite 0) r) a) ->
               EchoLossVariance.epsilon (delta (Finite 0) r {a} x)
                 = replace {p = \k => D k a} (lossSeqUnitL r) x
deltaCounitL (Finite _) x  = Refl
deltaCounitL Infinity   () = Refl

||| Agda `δ-counitʳ`.
public export
deltaCounitR : (r : LossGrade) -> {0 a : Type} -> (x : D (lossSeq r (Finite 0)) a) ->
               mapD r (EchoLossVariance.epsilon {a}) (delta r (Finite 0) {a} x)
                 = replace {p = \k => D k a} (lossSeqUnitR r) x
deltaCounitR (Finite n) x  =
  sym (substCoeD (Finite (n + 0)) (Finite n) (lossSeqUnitR (Finite n)) x)
deltaCounitR Infinity   () = Refl

||| Agda `δ-coassoc`.
public export
deltaCoassoc : (r, s, t : LossGrade) -> {0 a : Type} -> (x : D (lossSeq (lossSeq r s) t) a) ->
               mapD r (delta s t {a})
                    (delta r (lossSeq s t) {a}
                           (replace {p = \k => D k a} (lossSeqAssoc r s t) x))
                 = delta r s {a = D t a} (delta (lossSeq r s) t {a} x)
deltaCoassoc (Finite m) (Finite n) (Finite k) x =
  substCoeD (Finite ((m + n) + k)) (Finite (m + (n + k)))
            (lossSeqAssoc (Finite m) (Finite n) (Finite k)) x
deltaCoassoc (Finite _) (Finite _) Infinity   x = Refl
deltaCoassoc (Finite _) Infinity   _          x = Refl
deltaCoassoc Infinity   _          _          x = Refl

||| Agda `δ-degrade`: the boundary comonad is compatible with FORGET-direction
||| degrade.
public export
deltaDegrade : (r, r', s, s' : LossGrade) -> {0 a : Type} ->
               (p : Forgets r r') -> (q : Forgets s s') -> (x : D (lossSeq r s) a) ->
               degrade r r' {a = D s' a} p (mapD r (degrade s s' {a} q) (delta r s {a} x))
                 = delta r' s' {a} (degrade (lossSeq r s) (lossSeq r' s') {a} (forgetsSeq {r} {r'} {s} {s'} p q) x)
deltaDegrade (Finite _) (Finite _) (Finite _) (Finite _) p q x = Refl
deltaDegrade (Finite _) (Finite _) (Finite _) Infinity   p q x = Refl
deltaDegrade (Finite _) (Finite _) Infinity   (Finite _) p q x = void (finiteNotLeInfinity q)
deltaDegrade (Finite _) (Finite _) Infinity   Infinity   p q x = Refl
deltaDegrade (Finite _) Infinity   _          _          p q x = Refl
deltaDegrade Infinity   (Finite _) _          _          p q x = void (finiteNotLeInfinity p)
deltaDegrade Infinity   Infinity   _          _          p q x = Refl

-- ============================================================================
-- V4 — recoverability on the finite fragment
-- ============================================================================

||| Agda `recover`: recovery exists exactly on finite grades.
public export
recover : (n : Nat) -> {0 a : Type} -> D (Finite n) a -> a
recover _ x = x

||| Agda `recover-η`.
public export
recoverEta : (x : a) -> recover 0 (eta x) = x
recoverEta x = Refl

||| Agda `recover-μ-map`.
public export
recoverMuMap : (m, n : Nat) -> {0 a : Type} -> (x : D (Finite m) (D (Finite n) a)) ->
               recover (m + n) {a} (mu (Finite m) (Finite n) {a} x)
                 = recover m {a} (mapD (Finite m) (recover n {a}) x)
recoverMuMap m n x = Refl

||| Agda `recover-degrade`.
public export
recoverDegrade : (m, n : Nat) -> {0 a : Type} -> (p : Forgets (Finite m) (Finite n)) ->
                 (x : D (Finite m) a) ->
                 recover n {a} (degrade (Finite m) (Finite n) {a} p x) = recover m {a} x
recoverDegrade m n p x = Refl

||| EchoTotalCompletion `encode`: a point with its echo at its image.
public export
echoEncode : (f : a -> b) -> a -> (y : b ** Echo f y)
echoEncode f x = (f x ** echoIntro f x)

||| EchoTotalCompletion `decode`: forget the image, keep the preimage.
public export
echoDecode : (f : a -> b) -> (y : b ** Echo f y) -> a
echoDecode f (_ ** MkEcho x _) = x

||| EchoTotalCompletion `decode-encode`.
public export
echoDecodeEncode : (f : a -> b) -> (x : a) -> echoDecode f (echoEncode f x) = x
echoDecodeEncode f x = Refl

||| Agda `recover-fibre-exact`.
public export
recoverFibreExact : (n : Nat) -> (f : a -> b) -> (x : D (Finite n) a) ->
                    recover n (mapD (Finite n) (echoDecode f)
                                    (mapD (Finite n) (echoEncode f) x))
                      = recover n x
recoverFibreExact n f x = echoDecodeEncode f x

||| Agda `fibre-μ`.
public export
fibreMu : (m, n : Nat) -> {0 a, b : Type} -> (f : a -> b) -> (x : D (Finite m) (D (Finite n) a)) ->
          mu (Finite m) (Finite n) {a}
             (mapD (Finite m) (mapD (Finite n) (echoDecode f))
                   (mapD (Finite m) (mapD (Finite n) (echoEncode f)) x))
            = mapD (Finite (m + n)) (echoDecode f)
                   (mapD (Finite (m + n)) (echoEncode f) (mu (Finite m) (Finite n) {a} x))
fibreMu m n f x = Refl

-- ============================================================================
-- typed-wasm addition: the residue measure accumulates as mu does
-- ============================================================================

||| A residue's null measure is eta's grade.
public export
residueEta : {0 a : Type} -> (rm : ResidueMeasure e) -> a -> D (rm.measure rm.empty) a
residueEta rm x = replace {p = \k => D k a} (sym rm.measureEmpty) (eta x)

||| Accumulating two residues (Tropical.ResidueMeasure.combine) carries the
||| grade mu produces: measureCombine is tropMul = lossSeq, the grade of mu.
public export
residueJoin : {0 a : Type} -> (rm : ResidueMeasure e) -> (e1, e2 : e) ->
              D (rm.measure e1) (D (rm.measure e2) a) ->
              D (rm.measure (rm.combine e1 e2)) a
residueJoin rm e1 e2 x =
  replace {p = \k => D k a} (sym (rm.measureCombine e1 e2))
          (mu (rm.measure e1) (rm.measure e2) {a} x)
