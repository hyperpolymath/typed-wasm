-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
--
-- MUST FAIL (tools/check-kernel-proofs.sh).  Mirrors choreographic-types
-- tests/reject/ReceiveWithoutSend.agda @ f1ac4ad (Y-14).
--
-- A cut where 1 has received 0's message but 0 has not sent it.  The only
-- cut that gives 1 the receive is the delivered one, and there 0's local
-- cut holds the send (KCutAsyncQueue.channelSplit is the positive
-- statement: every receive has its send).
-- EXPECT: Mismatch between: LStop and ContSend
module ReceiveWithoutSend

import TypedWasm.ABI.KCutAsync
import TypedWasm.ABI.ResourceAlgebra.MaxPlus

%default total

gl : Global MaxPlusGrade
gl = Msg 0 1 (Val 1) End

invalid : (c : ACut ReceiveWithoutSend.gl ** (acutproj 0 c = LStop, acutproj 1 c = ContRecv LStop))
invalid = (DlvMsg AStop ** (Refl, Refl))
