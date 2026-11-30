/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Three.Word

/-! TRUSTED. Tensor representations and their isotypic components (Definition 20.1 and Fact 20.2 of paper 1). -/

public section

namespace QL

open Matrix

variable {δ : ℕ} {R : Type*} [CommRing R] {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Rep

variable (ρ : Rep δ ι)

theorem mat_one : ρ.mat (1 : Matrix (Fin δ) (Fin δ) R) = 1 := by
  rw [← diagonal_one, mat_diagonal]
  simp

/-- The component of weight `σ` of a vector. -/
@[expose] def part (σ : Fin δ → ℕ) (x : ι → R) : ι → R := fun i => if ρ.wt i = σ then x i else 0

/-- A subrepresentation: a subspace that `GL_δ(F)` preserves. -/
@[expose] def Invariant (W : Submodule F (ι → F)) : Prop :=
  ∀ γ : Matrix (Fin δ) (Fin δ) F, IsUnit γ → ∀ x ∈ W, ρ.mat γ *ᵥ x ∈ W

end Rep

section Families

variable {J : Type} [Fintype J] [DecidableEq J] {σ : J → Type} [∀ j, Fintype (σ j)] [∀ j, DecidableEq (σ j)]

/-- The tensor product of a family of representations. -/
@[expose] noncomputable def Rep.pi (ρ : ∀ j, Rep δ (σ j)) : Rep δ (∀ j, σ j) where
  coef := tensorMatrixOfFamily fun j => (ρ j).coef
  wt a := ∑ j, (ρ j).wt (a j)
  map_mul γ γ' := by simp only [tensorMatrixOfFamily_map, Rep.map_mul, tensorMatrixOfFamily_mul]
  map_diagonal z := by
    simp only [tensorMatrixOfFamily_map, Rep.map_diagonal, tensorMatrixOfFamily_diagonal, Finset.sum_apply,
      ← Finset.prod_pow_eq_pow_sum]
    exact congrArg _ (funext fun a => (tensorOfFamily_apply ..).trans Finset.prod_comm)
  map_transpose γ := by simp only [tensorMatrixOfFamily_map, Rep.map_transpose, tensorMatrixOfFamily_transpose]

/-- The tensor power `ρ^(⊗ j)`. -/
noncomputable abbrev Rep.pow (ρ : Rep δ ι) (j : ℕ) : Rep δ (Fin j → ι) := .pi fun _ => ρ

omit [Fintype J] in
theorem Rep.sigma_map (ρ : ∀ j, Rep δ (σ j)) (γ : Matrix (Fin δ) (Fin δ) R) :
    (blockDiagonal' fun j => (ρ j).coef).map (evalAt γ) = blockDiagonal' fun j => (ρ j).mat γ :=
  blockDiagonal'_map _ _ (map_zero _)

/-- The direct sum of a family of representations. -/
@[expose] noncomputable def Rep.sigma (ρ : ∀ j, Rep δ (σ j)) : Rep δ (Σ j, σ j) where
  coef := blockDiagonal' fun j => (ρ j).coef
  wt p := (ρ p.1).wt p.2
  map_mul γ γ' := by simp only [Rep.sigma_map, Rep.mat_mul, blockDiagonal'_mul]
  map_diagonal z := by simp only [Rep.sigma_map, Rep.mat_diagonal, blockDiagonal'_diagonal]
  map_transpose γ := by simp only [Rep.sigma_map, Rep.mat_transpose, blockDiagonal'_transpose]

/-- The finite direct sum `⨁_k ⨂_j 𝒯_(μ k j)` of tensor products of spaces `𝒯_μ`. -/
@[expose] noncomputable def tensorRep (μ : ∀ k, σ k → Shape δ) : Rep δ (Σ k, ∀ j, Tab (μ k j)) :=
  .sigma fun k => .pi fun j => tabRep (μ k j)

/-- Definition 20.1: a tensor representation is a subspace, defined over `ℚ` and invariant under `GL_δ`, of a finite
direct sum of tensor products of spaces `𝒯_μ`; over `F` it is `extQ F X`. The statements of Section 20 are proved for
the invariant subspaces of any `Rep`. -/
@[expose] def IsTensorRep (μ : ∀ k, σ k → Shape δ) (X : Submodule ℚ ((Σ k, ∀ j, Tab (μ k j)) → ℚ)) : Prop :=
  (tensorRep μ).Invariant X

end Families

variable (F) in
/-- `X(F) = X ⊗_ℚ F`. -/
@[expose] def extQ {ι : Type} (X : Submodule ℚ (ι → ℚ)) : Submodule F (ι → F) :=
  Submodule.span F ((fun x i => (x i : F)) '' (X : Set (ι → ℚ)))

/-- `B` maps `V_λ(𝔽)` isomorphically onto a subrepresentation of `W`. -/
structure IsCopy (ρ : Rep δ ι) (W : Submodule F (ι → F)) (lam : Shape δ) (B : Matrix ι (Tab lam) F) : Prop where
  equivariant : IsEquivariant (tabRep lam) ρ B
  injOn : Set.InjOn B.mulVec (V lam F)
  mem : ∀ v ∈ V lam F, B *ᵥ v ∈ W

/-- Fact 20.2 (Isotypic components): the `λ`-isotypic component of `W`, the sum of the copies of `V_λ(𝔽)` in `W`. -/
@[expose] def isotypic (ρ : Rep δ ι) (W : Submodule F (ι → F)) (lam : Shape δ) : Submodule F (ι → F) :=
  ⨆ (B) (_ : IsCopy ρ W lam B), (V lam F).map B.mulVecLin

/-- The `λ`-isotypic component of a vector `x` of `X(F)` (Fact 20.2): its orthogonal projection onto the `λ`-isotypic
component of `X`. -/
@[expose] noncomputable def isoPart (ρ : Rep δ ι) (X : Submodule ℚ (ι → ℚ)) (lam : Shape δ) (x : ι → F) : ι → F :=
  (projOf (isotypic ρ X lam)).map Rat.cast *ᵥ x

end QL
