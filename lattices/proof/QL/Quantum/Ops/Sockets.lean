/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Act

/-! # Gates whose inverses are not used

A socket is a foreign gate that a long circuit may apply, though not its inverse. -/

public section

namespace QL

/-- What long circuits may apply. -/
class Sockets [Extra] : Type where
  allowed : Allowed
  of_allows {f b} : Extra.allows f → allowed.ok f b

attribute [instance_reducible] Sockets.allowed

/-- No socket. -/
instance (priority := low) Sockets.none [Extra] : Sockets := ⟨Extra.allowed, id⟩

variable [Extra] [Sockets] {ι : Type}

/-- All gates are well formed; sockets are allowed. -/
abbrev Circ.Ok (C : Circ ι) : Prop := C.WF (al := Sockets.allowed)

theorem Circ.WF.ok {C : Circ ι} (h : C.WF) : C.Ok := h.le fun _ _ => Sockets.of_allows

end QL
