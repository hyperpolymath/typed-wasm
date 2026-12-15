-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
--
-- MUST FAIL (tools/check-kernel-proofs.sh).  L13 occupancy bound to
-- memory.grow.
--
-- A memory of 1 page with maximum 2 cannot grow by 2: the limit check needs
-- 1 + 2 <= 2.  If GrowsAllowed accepted this trace, growsSound would let a
-- run past its declared maximum pass as within it.
-- EXPECT: Mismatch between: 0 and 1\.
module GrowPastMaximum

import Data.Nat
import TypedWasm.ABI.OccupancyGrow

%default total

invalid : GrowsAllowed 2 1 [2]
invalid = GrowOk (LTESucc (LTESucc LTEZero)) NoGrow
