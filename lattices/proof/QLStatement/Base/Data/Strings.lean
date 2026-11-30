/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Batteries.Data.BitVec.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.TakeDrop

/-! TRUSTED. Sums of bit strings modulo two, beyond `PaperDefs/Common/Encodings` and `PaperDetails/Common/Strings`. -/

public section

namespace QL

/-- `u ⊕ v` in `{0,1}^n`. -/
@[expose] def xorBits {n : ℕ} (u v : Fin n → Bool) : Fin n → Bool := fun i => u i ^^ v i

end QL
