/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Forms
public import QL.LinAlg.Positive.Order
public import PaperDetails.Common.Tensors
import QL.LinAlg.Tensor.Two
import QL.LinAlg.Positive.Factor

/-! # Real forms at complex vectors

Forms are real matrices, functionals real vectors. For a complex vector `p`, `complexValue u p` is `u(p)` and
`hermitianProduct G p` is `G(p, p̄)` (P01 Definition 17.1). -/

public section

namespace QL

open Matrix
open scoped MatrixOrder Kronecker

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {𝕜 : Type*} [RCLike 𝕜] [Algebra 𝕜 ℂ]

/-! ## The Hermitian form -/

section Herm

open scoped ComplexOrder

variable (F G : Matrix ι ι 𝕜) (p : ι → ℂ)

theorem hermitianProduct_apply :
    hermitianProduct G p = ((G.map (algebraMap 𝕜 ℂ)).sesq (starRingEnd ℂ) p p).re := rfl

@[simp] theorem hermitianProduct_smul [IsScalarTower ℝ 𝕜 ℂ] (c : ℝ) (G : Matrix ι ι 𝕜) (p : ι → ℂ) :
    hermitianProduct (c • G) p = c * hermitianProduct G p := by
  simp [hermitianProduct_apply,
    Matrix.map_smul (algebraMap 𝕜 ℂ) c ((IsScalarTower.toAlgHom ℝ 𝕜 ℂ).toLinearMap.map_smul c), sesq_apply]

theorem hermitianProduct_one [DecidableEq ι] : hermitianProduct (1 : Matrix ι ι 𝕜) p = ∑ i, ‖p i‖ ^ 2 := by
  simp [hermitianProduct_apply, sesq_apply, dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]

theorem hermitianProduct_smul_right (z : ℂ) (p : ι → ℂ) :
    hermitianProduct G (z • p) = ‖z‖ ^ 2 * hermitianProduct G p := by
  rw [hermitianProduct_apply, map_smul, LinearMap.map_smulₛₗ₂, smul_smul, Complex.mul_conj', ← Complex.ofReal_pow,
    smul_eq_mul, Complex.re_ofReal_mul, hermitianProduct_apply]

theorem hermitianProduct_submatrix (e : κ ≃ ι) : hermitianProduct (G.submatrix e e) (p ∘ e) = hermitianProduct G p := by
  rw [hermitianProduct_apply, sesq_apply, ← submatrix_map, submatrix_mulVec_equiv, Function.comp_assoc,
    e.self_comp_symm, Function.comp_id]
  exact congrArg _ (comp_equiv_dotProduct_comp_equiv (star p) _ e)

@[fun_prop] theorem continuous_hermitianProduct : Continuous (hermitianProduct G) := by
  change Continuous fun p : ι → ℂ => (∑ i, star (p i) * ∑ j, algebraMap 𝕜 ℂ (G i j) * p j).re
  fun_prop

variable [StarModule 𝕜 ℂ] {F G}

omit [Fintype ι] [Fintype κ] in
private theorem conjTranspose_map_algebraMap (A : Matrix ι κ 𝕜) :
    Aᴴ.map (algebraMap 𝕜 ℂ) = (A.map (algebraMap 𝕜 ℂ))ᴴ := conjTranspose_map _ (algebraMap_star_comm ·)

theorem hermitianProduct_conjTranspose_mul_mul (A : Matrix ι κ 𝕜) (G : Matrix ι ι 𝕜) (q : κ → ℂ) :
    hermitianProduct (Aᴴ * G * A) q = hermitianProduct G (A.map (algebraMap 𝕜 ℂ) *ᵥ q) := by
  simp only [hermitianProduct_apply, Matrix.map_mul, conjTranspose_map_algebraMap, sesq_mulVec]
  rfl

theorem _root_.Matrix.IsHermitian.ofReal_hermitianProduct (hG : G.IsHermitian) :
    (hermitianProduct G p : ℂ) = (G.map (algebraMap 𝕜 ℂ)).sesq (starRingEnd ℂ) p p :=
  Complex.ext rfl ((hG.map _ (algebraMap_star_comm ·)).im_star_dotProduct_mulVec_self p).symm

/-- `(G ⊗ G')(p ⊗ p', conj) = G(p, p̄) G'(p', p̄')` for a Hermitian form `G`. -/
theorem hermitianProduct_kronecker {G' : Matrix κ κ 𝕜} (hG : G.IsHermitian) (p : ι → ℂ) (p' : κ → ℂ) :
    hermitianProduct (G ⊗ₖ G') (tensorOfTwo p p') = hermitianProduct G p * hermitianProduct G' p' := by
  rw [hermitianProduct_apply G', ← Complex.re_ofReal_mul, hG.ofReal_hermitianProduct, hermitianProduct_apply,
    kronecker_map, sesq_kronecker_tensorOfTwo]

theorem _root_.Matrix.PosSemidef.map_algebraMap (hG : G.PosSemidef) : (G.map (algebraMap 𝕜 ℂ)).PosSemidef := by
  classical
  exact posSemidef_map_of_eq_star_mul (algebraMap 𝕜 ℂ).mapMatrix conjTranspose_map_algebraMap
    hG.exists_conjTranspose_mul

theorem _root_.Matrix.PosDef.map_algebraMap (hG : G.PosDef) : (G.map (algebraMap 𝕜 ℂ)).PosDef := by
  classical
  exact posDef_map_of_eq_star_mul (algebraMap 𝕜 ℂ).mapMatrix conjTranspose_map_algebraMap
    hG.posSemidef.exists_conjTranspose_mul hG.isUnit

theorem hermitianProduct_nonneg (hG : G.PosSemidef) (p : ι → ℂ) : 0 ≤ hermitianProduct G p :=
  hG.map_algebraMap.re_dotProduct_nonneg p

theorem hermitianProduct_pos (hG : G.PosDef) {p : ι → ℂ} (hp : p ≠ 0) : 0 < hermitianProduct G p :=
  hG.map_algebraMap.re_dotProduct_pos hp

theorem hermitianProduct_mono (h : F ≤ G) (p : ι → ℂ) : hermitianProduct F p ≤ hermitianProduct G p := by
  simpa using hermitianProduct_nonneg (le_iff.1 h) p

end Herm

/-! ## Real functionals and bilinear forms -/

section Values

variable (F G : Matrix ι ι ℝ) (u w : ι → ℝ) (p p' : ι → ℂ)

theorem complexValue_apply : complexValue u p = castVec (algebraMap ℝ ℂ) u ⬝ᵥ p := rfl

theorem complexBilin_apply : complexBilin F p p' = (F.map (algebraMap ℝ ℂ)).bilin p p' := rfl

theorem hermitianProduct_eq : hermitianProduct G p = quad G (fun i => (p i).re) + quad G fun i => (p i).im := by
  simp [hermitianProduct_apply, sesq_apply, quad_apply, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]

@[simp] theorem hermitianProduct_ofReal (x : ι → ℝ) : hermitianProduct G (castVec (algebraMap ℝ ℂ) x) = quad G x := by
  simp [hermitianProduct_eq, quad_apply, dotProduct]

@[simp] theorem complexValue_ofReal (x : ι → ℝ) : complexValue u (castVec (algebraMap ℝ ℂ) x) = (u ⬝ᵥ x : ℝ) :=
  castVec_dotProduct ..

theorem complexValue_pull (A : Matrix ι κ ℝ) (u : ι → ℝ) (q : κ → ℂ) :
    complexValue (Aᵀ *ᵥ u) q = complexValue u (A.map (algebraMap ℝ ℂ) *ᵥ q) := by
  rw [complexValue_apply, complexValue_apply, dotProduct_mulVec, mulVec_transpose, castVec_vecMul]

theorem normSq_complexValue : ‖complexValue u p‖ ^ 2 = (u ⬝ᵥ fun i => (p i).re) ^ 2 + (u ⬝ᵥ fun i => (p i).im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [complexValue_apply, dotProduct, sq]

theorem complexBilin_eq_sum : complexBilin F p p' = ∑ i, ∑ j, (F i j : ℂ) * p i * p' j := by
  simp only [complexBilin_apply, bilin_apply, dotProduct, mulVec, Finset.mul_sum, map_apply, mul_assoc,
    mul_left_comm (p _), Complex.coe_algebraMap]

@[simp] theorem complexBilin_vecMulVec : complexBilin (vecMulVec u w) p p' = complexValue u p * complexValue w p' := by
  simp only [complexBilin_eq_sum, complexValue_apply, dotProduct, vecMulVec_apply, Finset.sum_mul_sum,
    Complex.ofReal_mul, mul_assoc, mul_left_comm (p _), castVec_apply, Complex.coe_algebraMap]

@[simp] theorem complexBilin_ofReal (x y : ι → ℝ) :
    complexBilin F (castVec (algebraMap ℝ ℂ) x) (castVec (algebraMap ℝ ℂ) y) = (F.bilin x y : ℝ) :=
  bilin_map ..

theorem complexBilin_smul_smul (z z' : ℂ) : complexBilin F (z • p) (z' • p') = z * z' * complexBilin F p p' := by
  simp [complexBilin_apply, mul_assoc, mul_left_comm]

theorem complexBilin_pull (A : Matrix ι κ ℝ) (q q' : κ → ℂ) :
    complexBilin (Aᵀ * F * A) q q' =
      complexBilin F (A.map (algebraMap ℝ ℂ) *ᵥ q) (A.map (algebraMap ℝ ℂ) *ᵥ q') := by
  rw [complexBilin_apply, Matrix.map_mul, Matrix.map_mul]
  exact (sesq_mulVec ..).symm

theorem complexBilin_kronecker (F' : Matrix κ κ ℝ) (q q' : κ → ℂ) :
    complexBilin (F ⊗ₖ F') (tensorOfTwo p q) (tensorOfTwo p' q') = complexBilin F p p' * complexBilin F' q q' :=
  (congrArg (bilin · _ _) (kronecker_map _ F F')).trans (sesq_kronecker_tensorOfTwo ..)

@[simp] theorem hermitianProduct_star : hermitianProduct G (star p) = hermitianProduct G p := by
  simp [hermitianProduct_eq, show (fun i => -(p i).im) = -fun i => (p i).im from rfl, quad_neg]

theorem hermitianProduct_eq_re : hermitianProduct G p = (complexBilin G p (star p)).re := by
  rw [← hermitianProduct_star]
  exact congrArg (fun q => (complexBilin G q (star p)).re) (star_star p)

/-- The form `y²` at `(p, p̄)` is `|y(p)|²`. -/
@[simp] theorem hermitianProduct_vecMulVec : hermitianProduct (vecMulVec u u) p = ‖complexValue u p‖ ^ 2 := by
  rw [hermitianProduct_eq_re, complexBilin_vecMulVec,
    show complexValue u (star p) = star (complexValue u p) by simp [complexValue_apply, dotProduct],
    Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

@[fun_prop] theorem continuous_complexValue : Continuous (complexValue u) := by
  change Continuous fun p : ι → ℂ => ∑ i, (u i : ℂ) * p i
  fun_prop

theorem hermitianProduct_pull (A : Matrix ι κ ℝ) (G : Matrix ι ι ℝ) (q : κ → ℂ) :
    hermitianProduct (Aᵀ * G * A) q = hermitianProduct G (A.map (algebraMap ℝ ℂ) *ᵥ q) :=
  hermitianProduct_conjTranspose_mul_mul A G q

variable {F G}

/-- The Cauchy-Schwarz inequality `|G(p, p')|² ≤ G(p, p̄) G(p', p̄')`. -/
theorem normSq_complexBilin_le (hG : G.PosSemidef) :
    ‖complexBilin G p p'‖ ^ 2 ≤ hermitianProduct G p * hermitianProduct G p' := by
  classical
  obtain ⟨B, rfl⟩ : ∃ B : Matrix ι ι ℝ, G = Bᵀ * B := hG.exists_conjTranspose_mul
  rw [← Matrix.mul_one Bᵀ, hermitianProduct_pull, hermitianProduct_pull, complexBilin_pull, hermitianProduct_one,
    hermitianProduct_one]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  simpa [complexBilin_apply, bilin_apply, dotProduct] using
    norm_sum_le Finset.univ fun i =>
      (B.map (algebraMap ℝ ℂ) *ᵥ p) i * (B.map (algebraMap ℝ ℂ) *ᵥ p') i

/-- Cauchy-Schwarz for the functional `G(·, z)`: `|G(p, z)|² ≤ G(z, z) G(p, p̄)`. -/
theorem normSq_complexValue_mulVec_le (hG : G.PosSemidef) (z : ι → ℝ) (p : ι → ℂ) :
    ‖complexValue (G *ᵥ z) p‖ ^ 2 ≤ quad G z * hermitianProduct G p := by
  rw [← hermitianProduct_ofReal, mul_comm]
  convert normSq_complexBilin_le p (castVec (algebraMap ℝ ℂ) z) hG using 3
  simp [complexValue_apply, complexBilin_apply, bilin_apply, dotProduct, mulVec, mul_comm]

/-- Cauchy-Schwarz: `|u(p)|² ≤ G⁻¹(u, u) G(p, p̄)`. -/
theorem normSq_complexValue_le [DecidableEq ι] (hG : G.PosDef) (u : ι → ℝ) (p : ι → ℂ) :
    ‖complexValue u p‖ ^ 2 ≤ quad G⁻¹ u * hermitianProduct G p := by
  simpa [mul_nonsing_inv G hG.isUnit_det, quad_inv_mulVec_self hG] using
    normSq_complexValue_mulVec_le hG.posSemidef (G⁻¹ *ᵥ u) p

/-- `|F(p, p)| ≤ G(p, p̄)` if `±F ≤ G`. -/
theorem norm_complexBilin_le (h : F ≤ G) (h' : -F ≤ G) : ‖complexBilin F p p‖ ≤ hermitianProduct G p := by
  have semidef {H : Matrix ι ι ℝ} (hH : H.PosSemidef) : ‖complexBilin H p p‖ ≤ hermitianProduct H p :=
    abs_le_of_sq_le_sq' ((normSq_complexBilin_le p p hH).trans_eq (sq _).symm) (hermitianProduct_nonneg hH p) |>.2
  have triangle := (norm_sub_le ..).trans (add_le_add (semidef (le_iff.1 h')) (semidef (le_iff.1 h)))
  simp only [sub_neg_eq_add, map_add, map_sub, Pi.add_apply, Pi.sub_apply, add_sub_sub_cancel, ← two_mul, norm_mul,
    Complex.norm_two] at triangle
  linarith

end Values

end QL
