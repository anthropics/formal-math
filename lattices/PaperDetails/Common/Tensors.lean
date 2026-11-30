/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Exterior

/-! # Exterior products and tensor products, beyond `PaperDetails.Common.Exterior` (paper 1) -/

@[expose] public section

namespace QL

section

open Set.powersetCard

variable {δ c : ℕ}

/-- `ε_S`, the sum of the unit vectors at the members of `S`. -/
def indicatorVector (S : Finset (Fin δ)) : Fin δ → ℕ := fun a => if a ∈ S then 1 else 0

/-- The initial segment `{0, …, c - 1}`. -/
def head (h : c ≤ δ) : IndexSubset δ c := ofFinEmbEquiv (Fin.castLEOrderEmb h)

/-- The coefficient of `e_W` in `e_S ∧ e_T`: `±1` if `W` is the disjoint union of `S` and `T`, else 0. -/
def shuffle (S T W : Finset (Fin δ)) : ℤ :=
  if Disjoint S T ∧ S ∪ T = W then ∏ s ∈ S, ∏ t ∈ T, if s < t then 1 else -1 else 0

/-- The coefficient of `e_W` in the exterior product of the `e_S` over a list of sets `S`. -/
def shuffleList : List (Finset (Fin δ)) → Finset (Fin δ) → ℤ
  | [], W => if W = ∅ then 1 else 0
  | S :: L, W => shuffle S (W \ S) W * shuffleList L (W \ S)

end

variable {R : Type*} [CommRing R]

/-- The module `X ⊗ Y` that the products `t x y` generate. -/
def tensorBy {S F G H : Type*} [Semiring S] [AddCommMonoid F] [AddCommMonoid G] [AddCommMonoid H] [Module R F]
    [Module R G] [Module R H] [Module S F] [Module S G] [Module S H] (t : F →ₗ[R] G →ₗ[R] H) (X : Submodule S F)
    (Y : Submodule S G) : Submodule S H := .span S {z | ∃ x ∈ X, ∃ y ∈ Y, z = t x y}

/-- The tensor `x ⊗ y` in coordinates. -/
def tensorOfTwo {ι κ : Type*} : (ι → R) →ₗ[R] (κ → R) →ₗ[R] ι × κ → R :=
  .mk₂ R (fun x y p => x p.1 * y p.2) (fun _ _ _ => funext fun _ => add_mul ..)
    (fun _ _ _ => funext fun _ => mul_assoc ..) (fun _ _ _ => funext fun _ => mul_add ..)
    fun _ _ _ => funext fun _ => mul_left_comm ..

/-- The module `X ⊗ Y`, spanned by the `x ⊗ y`. -/
abbrev tensorSpan {S : Type*} [CommRing S] [Algebra S R] {ι κ : Type*} (X : Submodule S (ι → R))
    (Y : Submodule S (κ → R)) : Submodule S (ι × κ → R) := tensorBy (R := R) tensorOfTwo X Y

/-- The tensor power `y^(⊗ j)` of a vector. -/
abbrev tensorPowerVector {ι : Type*} (y : ι → R) (j : ℕ) : (Fin j → ι) → R := tensorOfFamily fun _ => y

/-- The tensor power `X^(⊗ j)` of a module. -/
abbrev tensorPowerSpan {S : Type*} [CommRing S] [Algebra S R] {ι : Type*} (X : Submodule S (ι → R)) (j : ℕ) :
    Submodule S ((Fin j → ι) → R) := tensorSpanOfFamily fun _ => X

end QL
