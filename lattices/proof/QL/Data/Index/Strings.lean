/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Data.Index.Choices
public import QL.Data.Number.Gcd
import QL.Num.Bits.Basic
public import PaperDetails.Common.Strings

/-! # Polynomial time: bit strings -/

public section

namespace QL

variable {Γ : Ctx} {u : Γ.ι → List Bool} {n : Γ.ι → ℕ} {a : ∀ i, Fin (n i) → Bool}

@[poly] theorem poly_natOfBits (h : Poly Γ u) : Poly Γ fun i => natOfBits (u i) := h.nat_ofBits

@[poly] theorem poly_natOfFun (h : Poly Γ a) : Poly Γ fun i => Nat.ofBits (a i) := by
  have same {n : ℕ} (f : Fin n → Bool) : (List.ofFn f).foldr Nat.bit 0 = Nat.ofBits f := by
    induction n with
    | zero => rfl
    | succ n ih => simp [Nat.ofBits_succ, ih, Nat.bit_val, Function.comp_def]
  exact h.ofFn_fun.nat_ofBits.congr fun _ => same _

derive_poly binVec

end QL
