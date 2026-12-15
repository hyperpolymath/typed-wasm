-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
--
-- MUST FAIL (tools/check-kernel-proofs.sh).  L13 occupancy bound to
-- memory.grow.
--
-- WebAssembly gives no page back, so a page run reclaims nothing: a memory
-- of 2 pages that grows by 1 still holds all 3 at the end.  Claiming the
-- run frees a page at a boundary must be refused.
-- EXPECT: Mismatch between: S .* and 0\.
module PagesReclaimed

import TypedWasm.ABI.ResourceAlgebra
import TypedWasm.ABI.Occupancy
import TypedWasm.ABI.OccupancyGrow

%default total

invalid : reclaimedAt (timelineGrade (pageRun 2 [1])) = 1
invalid = Refl
