/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.States.Prep

/-! TRUSTED; no machine here. Paper 1: the objects of Examples 3.6 and 4.5, where `κ = 3`. -/

public section

namespace QL.Part1.RankOne

open Matrix Ket Sieve F2 Staged

/-- The Gram matrix of `J = ℤ e` with `b(e, e) = 1`. -/
abbrev G : Matrix (Fin 1) (Fin 1) ℤ := !![1]

/-- `x ↦ 1 + 2x`, from `Γ` to the residues modulo `8`. -/
@[expose] def unit (x : Gamma G 2) : ZMod 8 := 1 + 2 * (x.mat 0 0).val

/-- The multiplication by `1 + 2x` on the register of a residue. -/
@[expose] def times (x : Gamma G 2) : Matrix (ZMod 8) (ZMod 8) ℂ := of fun a b => if a = unit x * b then 1 else 0

/-- `(|1⟩ + |7⟩) / √2` -/
@[expose] noncomputable def Θ : ZMod 8 → ℂ := (√2 : ℂ)⁻¹ • (ket 1 + ket 7)

/-- The string in the register of the class state with the residue `a` and the entries `M`, `T`. -/
@[expose] def string {ν : ℕ} (x : ZMod 8 × Matrix (Fin 1) (Fin 1) ℚ × Matrix (Fin 1) (Fin ν) ℤ) :
    Option (Pair.Str 1 ν) :=
  some (fun _ _ => x.1.val, x.2.1, [], x.2.2)

/-- `Θ_η = P_η Θ` for `i = 1`. -/
@[expose] noncomputable def part (η : V (1 * 1)) : ZMod 8 → ℂ :=
  (2 : ℂ)⁻¹ • ∑ z, (-1 : ℂ) ^ (η ⬝ᵥ z).val • times (Gamma.digit G 2 1 z) *ᵥ Θ

/-- The action on each of the `w = 2` registers. -/
@[expose] def actions (_ : Fin (1 * 1 + 1)) : Stab.Action (Gamma G 2) (ZMod 8) := fun x => step (times x)

/-- The state that Construction 4.3 for `i = 1` makes of two copies of `Θ`. -/
@[expose] noncomputable def converted : Node 1 (ZMod 8) → ℂ :=
  (map (Stab.fresh (1 * 1)) ⨾ Stab.central (Gamma.digit G 2 1) actions).mat *ᵥ fun y => ∏ j, Θ (y j)

end QL.Part1.RankOne
