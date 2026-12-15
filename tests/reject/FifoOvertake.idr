-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
--
-- MUST FAIL (tools/check-kernel-proofs.sh).  Mirrors choreographic-types
-- tests/reject/FifoOvertake.agda @ f1ac4ad (Y-14).
--
-- 0 sends 1 two messages; the first is still in flight while the second
-- has been received.  The second overtook the first on channel (0, 1), so
-- the cut is not causal: its receiver is not quiet after the pending
-- receive (KCutAsyncQueue.fifo is the positive statement).
-- EXPECT: Mismatch between: LStop and ContRecv
module FifoOvertake

import TypedWasm.ABI.KCutAsync
import TypedWasm.ABI.ResourceAlgebra.MaxPlus

%default total

gl : Global MaxPlusGrade
gl = Msg 0 1 (Val 1) (Msg 0 1 (Val 2) End)

overtaking : ACut FifoOvertake.gl
overtaking = FltMsg (DlvMsg AStop)

invalid : Causal FifoOvertake.overtaking
invalid = CaFltMsg (CaDlvMsg CaStop) Refl
