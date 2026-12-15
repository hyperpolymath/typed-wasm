-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
--
-- OccupancyGrow.idr — L13 occupancy bound to `memory.grow`.
--
-- Occupancy.idr grades a private memory's run in the kernel's HWM instance
-- and states the L13 binding (WithinMaximum, OccupancyGradedMemory,
-- BoundaryCut), but its header records as OPEN that nothing links the grade
-- to `memory.grow`.  This module is that link, for the page level.
--
-- THE MODEL.  A WebAssembly memory has a size in pages.  `memory.grow d`
-- takes it from `sz` to `sz + d`, and the limit check refuses the grow when
-- `sz + d` exceeds the memory's maximum, or the 65536-page cap of a 32-bit
-- memory when no maximum is declared (WebAssembly 2.0, §4.4.7
-- "memory.grow").  No instruction gives pages back, so every page acquired is
-- still held at the end of the run: a grow by `d` is the HWM phase with
-- peak d and drift d (`held d`).  A memory's page run is its initial
-- allocation followed by its grows (`pageRun`).
--
-- WHAT IS PROVED (PROVEN, Idris2).
--   * growsGrade / pageRunGrade: the grade of a page run holds exactly the
--     pages it acquired, so its peak is the final page count.
--   * pageRunReclaimsNothing / boundaryFreesNoPages: a grow-only run
--     reclaims nothing.  At the page level an L13 boundary frees 0 pages;
--     the peak − drift that Occupancy.boundaryFrees names can only be
--     realised below the page level (an allocator inside the memory), never
--     by `memory.grow`.
--   * fitsAllowed / allowedFits: a grow trace passes every limit check iff
--     the initial size plus its total growth fits the limit.
--   * growsSound / growsComplete: for a memory declared with maximum m
--     (m within the page cap, as validation requires), its graded page run
--     satisfies Occupancy.WithinMaximum iff every grow in the run passes the
--     limit check.  The static bound is exact: it neither refuses a run the
--     limit allows nor accepts one it refuses.
--
-- WHAT STAYS OPEN.  The specification lets a host fail any `memory.grow`,
-- even within limits, so this models the limit check only, not success.
-- No surface checker emits these grades, and the link between an emitted
-- module's grow instructions and a `pageRun` is not established: that is a
-- front-end (Rust) obligation.  Reclamation below the page level, and
-- `striated` occupancy, stay OPEN as Occupancy.idr records.
--
-- This module is typed-wasm's own; it is not ported from occupancy-types.
--
-- NO believe_me, NO postulate, NO assert_total.  %default total.

module TypedWasm.ABI.OccupancyGrow

import Data.List
import Data.Nat

import TypedWasm.ABI.ResourceAlgebra
import TypedWasm.ABI.ResourceAlgebra.HWM
import TypedWasm.ABI.ModuleIsolation
import TypedWasm.ABI.Occupancy

%default total

-- ============================================================================
-- Pages held: a grow is a phase that keeps everything it acquires
-- ============================================================================

||| A phase that acquires `d` pages and still holds all of them at its end.
public export
held : Nat -> HWMGrade
held d = MkHWM d d (lteRefl d)

||| Total pages acquired by a list of grows.
public export
pages : List Nat -> Nat
pages []        = 0
pages (d :: ds) = d + pages ds

||| Two held phases in sequence hold their sum.
public export
heldSeq : (a, b : Nat) -> hwmSeq (held a) (held b) = held (a + b)
heldSeq a b = hwmEq (maximumOfLTE (lteAddRight a)) Refl

||| The grade of a run of grows holds every page acquired.
public export
growsGrade : (ds : List Nat) -> timelineGrade (map OccupancyGrow.held ds) = held (pages ds)
growsGrade []        = hwmEq Refl Refl
growsGrade (d :: ds) =
  trans (cong (hwmSeq (held d)) (growsGrade ds)) (heldSeq d (pages ds))

||| A memory's page run: its initial allocation, then each `memory.grow`.
public export
pageRun : (initial : Nat) -> (grows : List Nat) -> List HWMGrade
pageRun i ds = map held (i :: ds)

||| A page run peaks at, and ends holding, its final page count.
public export
pageRunGrade : (i : Nat) -> (ds : List Nat) ->
               timelineGrade (pageRun i ds) = held (i + pages ds)
pageRunGrade i ds = growsGrade (i :: ds)

-- ============================================================================
-- No reclamation at the page level
-- ============================================================================

||| A run of held phases reclaims nothing.
public export
heldRunReclaimsNothing : (xs : List Nat) ->
                         reclaimedAt (timelineGrade (map OccupancyGrow.held xs)) = 0
heldRunReclaimsNothing xs =
  trans (cong reclaimedAt (growsGrade xs)) (sym (minusZeroN (pages xs)))

||| A page run reclaims nothing: WebAssembly gives no page back.
public export
pageRunReclaimsNothing : (i : Nat) -> (ds : List Nat) ->
                         reclaimedAt (timelineGrade (pageRun i ds)) = 0
pageRunReclaimsNothing i ds = heldRunReclaimsNothing (i :: ds)

||| An L13 boundary after a grow-only run frees no pages.
public export
boundaryFreesNoPages : (c : BoundaryCut m) -> (xs : List Nat) ->
                       c.before = map OccupancyGrow.held xs -> boundaryFrees c = 0
boundaryFreesNoPages c xs prf =
  trans (cong (\b => reclaimedAt (timelineGrade b)) prf) (heldRunReclaimsNothing xs)

-- ============================================================================
-- memory.grow and its limit check
-- ============================================================================

||| The page cap of a 32-bit memory: 2^16 pages of 64 KiB.
public export
pageCap : Nat
pageCap = 65536

||| The limit `memory.grow` checks: the declared maximum, capped at the page
||| cap; the page cap alone when no maximum is declared.
public export
growLimit : Maybe Nat -> Nat
growLimit Nothing  = pageCap
growLimit (Just m) = minimum m pageCap

||| Every grow in a trace passes the limit check: growing from `sz` pages by
||| `d` is allowed when `sz + d` is within the limit, and the next grow
||| starts from `sz + d`.  The host may still fail a grow the limit allows
||| (the specification makes `memory.grow` nondeterministic); this is the
||| limit check only.
public export
data GrowsAllowed : (limit : Nat) -> (sz : Nat) -> List Nat -> Type where
  ||| No grows: nothing to check.
  NoGrow : GrowsAllowed limit sz []
  ||| This grow fits, and so do the ones after it.
  GrowOk : {d : Nat} -> LTE (sz + d) limit ->
           GrowsAllowed limit (sz + d) ds -> GrowsAllowed limit sz (d :: ds)

||| A trace whose total growth fits passes every limit check.
public export
fitsAllowed : {limit : Nat} -> (sz : Nat) -> (ds : List Nat) ->
              LTE (sz + pages ds) limit -> GrowsAllowed limit sz ds
fitsAllowed sz []        _ = NoGrow
fitsAllowed sz (d :: ds) h =
  let h' : LTE ((sz + d) + pages ds) limit
         = rewrite sym (plusAssociative sz d (pages ds)) in h
  in GrowOk (lteTrans (lteAddRight (sz + d)) h') (fitsAllowed (sz + d) ds h')

||| A trace that passes every limit check, from a size within the limit,
||| ends within the limit.
public export
allowedFits : {limit : Nat} -> (sz : Nat) -> (ds : List Nat) ->
              GrowsAllowed limit sz ds -> LTE sz limit -> LTE (sz + pages ds) limit
allowedFits sz []        NoGrow          h = rewrite plusZeroRightNeutral sz in h
allowedFits sz (d :: ds) (GrowOk ok rest) _ =
  rewrite plusAssociative sz d (pages ds) in allowedFits (sz + d) ds rest ok

-- ============================================================================
-- The L13 bound is exact for memory.grow
-- ============================================================================

||| Soundness: if a memory's graded page run fits its declared maximum, every
||| `memory.grow` in the run passes the limit check.
public export
growsSound : {o : IsolatedModuleId} -> {n : String} ->
             (i, m : Nat) -> LTE m OccupancyGrow.pageCap -> (ds : List Nat) ->
             WithinMaximum (MkPrivateMemory o n i (Just m)) (timelineGrade (pageRun i ds)) ->
             GrowsAllowed (growLimit (Just m)) i ds
growsSound i m cap ds (NoMaximum p) = absurd p
growsSound i m cap ds (UnderMaximum Refl _ pk) =
  rewrite minOfLTE cap in
    fitsAllowed i ds (replace {p = \g => LTE (peak g) m} (pageRunGrade i ds) pk)

||| Completeness: if the initial allocation fits and every `memory.grow` in
||| the run passes the limit check, the graded page run fits the declared
||| maximum.
public export
growsComplete : {o : IsolatedModuleId} -> {n : String} ->
                (i, m : Nat) -> LTE m OccupancyGrow.pageCap -> (ds : List Nat) ->
                LTE i m -> GrowsAllowed (growLimit (Just m)) i ds ->
                WithinMaximum (MkPrivateMemory o n i (Just m)) (timelineGrade (pageRun i ds))
growsComplete i m cap ds ini ok =
  let ok' : GrowsAllowed m i ds = rewrite sym (minOfLTE cap) in ok
  in UnderMaximum Refl ini
       (replace {p = \g => LTE (peak g) m} (sym (pageRunGrade i ds))
                (allowedFits i ds ok' ini))
