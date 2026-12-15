-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
--
-- MUST FAIL (tools/check-kernel-proofs.sh).  L16: asynchronous runs of a
-- realising protocol (ChoreographyAsyncBinding.idr).
--
-- The protocol sends one declared message, from party 0 to party 1, and the
-- cut leaves it in flight.  The asynchronous trace records it as sent and
-- still in the queue; it must not count as received.
-- EXPECT: Mismatch between: \[ab\] and \[\]\.
module InFlightReceived

import Data.List.Elem
import TypedWasm.ABI.Choreography
import TypedWasm.ABI.ChoreographyBinding
import TypedWasm.ABI.ChoreographyAsyncBinding
import TypedWasm.ABI.KCutAsyncQueue

%default total

a : AgentRole
a = MkAgentRole "a"

b : AgentRole
b = MkAgentRole "b"

ab : MessageDecl
ab = MkMessageDecl a b () (MkMessage "ping")

chor : Choreography
chor = MkChoreography [a, b] [ab] [] AllWFNil

rz : Realises InFlightReceived.chor (Msg 0 1 (the Nat 1) End)
rz = RMsg (MkStepDeclared ab Here RoleZ (RoleS RoleZ)) REnd

invalid : received (aRunTrace InFlightReceived.rz (RFltMsg RStop)) = [InFlightReceived.ab]
invalid = Refl
