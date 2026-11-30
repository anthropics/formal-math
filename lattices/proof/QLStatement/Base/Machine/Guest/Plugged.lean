/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QLStatement.Base.Machine.Run
public import CryptoDefs.HostProgram

/-! TRUSTED. Programs with a subroutine: one text for all guests. -/

public section

namespace QL

open Crypto

/-- For classical programs `A`, `F A` is a host with the guest `A`: it runs `A` in frames of its own, or is `A`, and
cannot read its text. -/
@[expose] def Plugged {Ω' Ω : Type} (F : Prog Ω' Empty → Prog Ω Empty) : Prop :=
  ∃ H : HostProgram Ω' Empty Ω Empty, ∀ A : Prog Ω' Empty, A.classical → F A = H.plug A

end QL
