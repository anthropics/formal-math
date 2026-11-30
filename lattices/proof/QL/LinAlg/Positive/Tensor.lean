/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Tensor.Family
public import QL.LinAlg.Tensor.Exterior
public import Mathlib.Analysis.Matrix.Order
import QL.LinAlg.Positive.SimDiag

/-! # Tensor products and exterior powers of positive matrices -/

public section

namespace QL

open Matrix
open scoped ComplexOrder MatrixOrder

variable {𝕜 J : Type} [RCLike 𝕜] [Fintype J] {σ : J → Type} [∀ j, Fintype (σ j)]

theorem posSemidef_tensorMatrixOfFamily {H : ∀ j, Matrix (σ j) (σ j) 𝕜} (h : ∀ j, (H j).PosSemidef) :
    (tensorMatrixOfFamily H).PosSemidef := by
  classical
  choose R e using fun j => (h j).exists_conjTranspose_mul
  exact posSemidef_map_of_eq_star_mul (tensorMatrixHom 𝕜 σ) (fun A => (tensorMatrixOfFamily_conjTranspose A).symm)
    ⟨R, funext e⟩

theorem posDef_tensorMatrixOfFamily {H : ∀ j, Matrix (σ j) (σ j) 𝕜} (h : ∀ j, (H j).PosDef) :
    (tensorMatrixOfFamily H).PosDef := by
  classical
  exact (posSemidef_tensorMatrixOfFamily fun j => (h j).posSemidef).posDef_iff_isUnit.2
    ((Pi.isUnit_iff.2 fun j => (h j).isUnit).map (tensorMatrixHom 𝕜 σ))

/-- The tensor product of positive semidefinite matrices is monotone. -/
theorem tensorMatrixOfFamily_mono {F K : ∀ j, Matrix (σ j) (σ j) 𝕜} (hF : ∀ j, (F j).PosSemidef)
    (h : ∀ j, F j ≤ K j) : tensorMatrixOfFamily F ≤ tensorMatrixOfFamily K := by
  classical
  let B (j) (b : Bool) : Matrix (σ j) (σ j) 𝕜 := cond b (F j) (K j - F j)
  have expand : tensorMatrixOfFamily K = ∑ b : J → Bool, tensorMatrixOfFamily fun j => B j (b j) := by
    ext a a'
    simp only [tensorMatrixOfFamily, of_apply, Matrix.sum_apply]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (f := fun j b => B j b (a j) (a' j))]
    simp [B]
  rw [le_iff, expand, ← Finset.add_sum_erase _ _ (Finset.mem_univ fun _ => true), ← sub_add_eq_add_sub,
    sub_eq_zero.2 (by rfl), zero_add]
  exact posSemidef_sum _ fun b _ => posSemidef_tensorMatrixOfFamily fun j => by cases b j; exacts [h j, hF j]

variable {δ g : ℕ}

theorem posDef_compound {H : Matrix (Fin δ) (Fin δ) 𝕜} (hH : H.PosDef) (g : ℕ) : (compound g H).PosDef :=
  posDef_map_of_eq_star_mul (compoundHom 𝕜 δ g) compound_conjTranspose hH.posSemidef.exists_conjTranspose_mul hH.isUnit

/-- The determinant of a compound matrix (Sylvester and Franke), for Hermitian matrices. -/
theorem det_compound {H : Matrix (Fin δ) (Fin δ) 𝕜} (hH : H.IsHermitian) (hg : 1 ≤ g) :
    (compound g H).det = H.det ^ (δ - 1).choose (g - 1) := by
  obtain ⟨P, t, d⟩ := exists_simDiag .one hH
  obtain ⟨left, right⟩ := isFrame_one_iff.1 d.toIsFrame
  have units {U V : Matrix (Fin δ) (Fin δ) 𝕜} (h : U * V = 1) : compound g U * compound g V = 1 := by
    rw [← compound_mul, h, compound_one]
  obtain rfl : H = P * diagonal (RCLike.ofReal ∘ t) * Pᴴ := by simpa using d.eq_conj
  rw [compound_mul, compound_mul, det_conj_of_mul_eq_one (units right) (units left), det_conj_of_mul_eq_one right left,
    compound_diagonal, det_diagonal, det_diagonal, IndexSubset.prod_prod _ hg]

end QL
