-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
--
-- MUST FAIL (tools/check-kernel-proofs.sh).  L16: the graded protocol is the
-- choreography's own.
--
-- The choreography declares one message, from role a (party 0) to role b
-- (party 1).  A protocol step from party 1 to party 0 cannot be carried by
-- it: its sender would have to be party 1's role, which is b, not a.
-- PartiesDeclared alone accepts this step (both parties are declared roles);
-- Realises refuses it.
-- EXPECT: Mismatch between: 1 and 0\.
module MisroutedMessage

import Data.List.Elem
import TypedWasm.ABI.Choreography
import TypedWasm.ABI.ChoreographyBinding

%default total

a : AgentRole
a = MkAgentRole "a"

b : AgentRole
b = MkAgentRole "b"

ab : MessageDecl
ab = MkMessageDecl a b () (MkMessage "ping")

chor : Choreography
chor = MkChoreography [a, b] [ab] [] AllWFNil

invalid : Realises MisroutedMessage.chor (Msg 1 0 (the Nat 1) End)
invalid = RMsg (MkStepDeclared ab Here RoleZ (RoleS RoleZ)) REnd
