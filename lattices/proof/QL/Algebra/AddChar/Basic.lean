/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Perp
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.LinearAlgebra.Matrix.DotProduct
public import QL.Tactic.Small

/-! # Additive characters: values at sums, orthogonality -/

public section

theorem AddChar.map_sum {ι A M : Type*} [AddCommMonoid A] [CommMonoid M] (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) :=
  map_prod ψ.toMonoidHom (fun i => Multiplicative.ofAdd (f i)) s

namespace AddChar

variable {A R ι : Type} [CommRing A] [CommRing R] [IsDomain R] {ψ : AddChar A R} (faithful : ∀ a, ψ a = 1 → a = 0)
include faithful

/-- The sum of `ψ ∘ f` for a faithful character `ψ` vanishes unless `f = 0`. -/
theorem sum_comp {G : Type} [AddGroup G] [Fintype G] (f : G →+ A) [Decidable (∀ x, f x = 0)] :
    ∑ x, ψ (f x) = if ∀ x, f x = 0 then (Fintype.card G : R) else 0 := by
  classical
  refine (ψ.compAddMonoidHom f).sum_eq_ite.trans (if_congr (DFunLike.ext_iff.trans (forall_congr' fun x => ?_)) rfl rfl)
  exact ⟨faithful _, fun zero => (congrArg ψ zero).trans ψ.map_zero_eq_one⟩

variable [Fintype ι] [DecidableEq ι] [Fintype A]

/-- The orthogonality relation for the characters `w ↦ ψ ⟨ξ, w⟩` of `W`. -/
theorem sum_dotProduct (W : Submodule A (ι → A)) [DecidablePred (· ∈ W)] (ξ : ι → A) [Decidable (ξ ∈ W.perp)] :
    ∑ w with w ∈ W, ψ (ξ ⬝ᵥ w) = if ξ ∈ W.perp then (Nat.card W : R) else 0 := by
  classical
  rw [Finset.sum_subtype (p := (· ∈ W)) _ (by simp), Nat.card_eq_fintype_card]
  exact (sum_comp faithful (.mk' (fun w : W => ξ ⬝ᵥ w.1) fun _ _ => dotProduct_add ..)).trans
    (if_congr (by simp [Submodule.perp, dotProduct_comm ξ]) rfl rfl)

end AddChar
