/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Data.Integral
public import QLStatement.P01.Text.One.Decoder
public import Mathlib.Algebra.Module.ZLattice.Basic

/-! TRUSTED; no machine here. The notions of Lemmas 6.1, 7.1, 7.2, A.5 of paper 1. A lattice with the basis `(e_i)` is
`ℤ^m` with the Gram matrix `G` of `b`; in Section 7, `H` is the Gram matrix of `⟨·,·⟩`, so that `A = H⁻¹ G`. -/

public section

namespace QL

open Matrix Real

namespace Sampler

variable {ι : Type} [Fintype ι]

/-- Section 7.1: `A` is the operator with `b(y, y') = ⟨y, A y'⟩`. -/
@[expose] def IsQuot (G H A : Matrix ι ι ℝ) : Prop := ∀ y y', G.bilin y y' = H.bilin y (A *ᵥ y')

/-- The dual of `Λ` with respect to the form with the Gram matrix `H`. -/
@[expose] def sharp (H : Matrix ι ι ℝ) : AddSubgroup (ι → ℝ) where
  carrier := {y | ∃ η : ι → ℤ, H *ᵥ y = fun i => (η i : ℝ)}
  add_mem' := fun ⟨η, h⟩ ⟨η', h'⟩ => ⟨η + η', by rw [mulVec_add, h, h']; ext; simp⟩
  zero_mem' := ⟨0, by ext; simp⟩
  neg_mem' := fun ⟨η, h⟩ => ⟨-η, by rw [mulVec_neg, h]; ext; simp⟩

/-- `D_{Λ*,s,c}` for the inner product with the Gram matrix `H` (Section A.2). -/
@[expose] noncomputable def widthLaw (H : Matrix ι ι ℝ) (s : ℝ) (c : ι → ℝ) : PMF (sharp H) :=
  gaussianLaw fun y => quad H (y.1 - c) / s ^ 2

/-- Definition 1.3: `D_{Λ♯,√Σ,c}`, where `Sg` is the matrix of `Σ`. -/
@[expose] noncomputable def sharpLaw [DecidableEq ι] (G Sg : Matrix ι ι ℝ) (c : ι → ℝ) : PMF (sharp G) :=
  gaussianLaw fun y => G.bilin (y.1 - c) (Sg⁻¹ *ᵥ (y.1 - c))

end Sampler

/-- The hypotheses of Lemma 6.1, with `p i = b(e_i, x₀)` and `n = b(x₀, x₀) + ϑ`. In the basis `(e₀, e_1, …, e_m)` the
extended form has the Gram matrix `border ϑ 0 0 G`, and the rows of `border 1 x₀ 0 1` are the basis
`(x₀ + e₀, e_1, …, e_m)` of `J`. -/
structure Decoder.Glue {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (x₀ : Fin m → ℚ) (ϑ : ℚ) (p : Fin m → ℤ)
    (n : ℤ) : Prop where
  form : Matrix.PosDef G
  dual : ratM G *ᵥ x₀ = ratV p
  pos : 0 < ϑ
  int : quad (ratM G) x₀ + ϑ = n

/-- Section 6: `Λ' = {y ∈ Λ : b(y, t') ∈ ℤ}`. -/
@[expose] def Decoder.integralOn {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (t' : Fin m → ℚ) : Submodule ℤ (Fin m → ℤ) where
  carrier := {y | ∃ n : ℤ, (ratM G).bilin (ratV y) t' = n}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨n, h⟩ ⟨n', h'⟩ => ⟨n + n', by simp [h, h']⟩
  smul_mem' := fun c _ ⟨n, h⟩ => ⟨c * n, by rw [map_smul, LinearMap.map_smul_of_tower, LinearMap.smul_apply, h]; simp⟩

/-- After Lemma 6.1: `Λ' + ℤ (x + c e₀)` in `Λ'_ℚ ⊕ ℚ e₀`. -/
@[expose] def Decoder.adjoin {m : ℕ} (c : ℚ) (x : Fin m → ℚ) : AddSubgroup (Fin (m + 1) → ℚ) where
  carrier := {z | ∃ a : ℤ, z 0 = a * c ∧ vecTail z - a • x ∈ integerVectors _}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, first, mem⟩ ⟨a', first', mem'⟩ => ⟨a + a', by simp [first, first', add_mul],
    by simpa only [tail_add, add_smul, add_sub_add_comm] using add_mem mem mem'⟩
  neg_mem' := fun ⟨a, first, mem⟩ => ⟨-a, by simp [first],
    by simpa only [tail_neg, neg_smul, neg_sub'] using neg_mem mem⟩

end QL

/-! ## Lemma A.5 -/

namespace QL.Part1.AppA

open Euclid InnerProductSpace Module Real

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `ρ_S(Z) = ∑_{z ∈ Z} exp(-π S(z, z))`. For a multiple of the inner product this is `gaussianMass` (`rhoForm_smul`),
for a lattice in coordinates `formMass` (`rhoForm_lat`). -/
@[expose] noncomputable def rhoForm (S : LinearMap.BilinForm ℝ F) (Z : Set F) : ℝ := gaussianSum fun z : Z => S z z

/-- `τ = Tr(S⁻¹b)` and `α = ‖S⁻¹b‖`: the trace and the largest eigenvalue of the Gram matrix of `b` in an
`S`-orthonormal basis. -/
@[expose] def IsTraceNorm (S : LinearMap.BilinForm ℝ F) (τ α : ℝ) : Prop :=
  ∃ u : Basis (Fin (finrank ℝ F)) ℝ F, LinearMap.BilinForm.toMatrix u S = 1 ∧
    (Matrix.gram ℝ u).trace = τ ∧ IsGreatest (spectrum ℝ (Matrix.gram ℝ u)) α

end QL.Part1.AppA
