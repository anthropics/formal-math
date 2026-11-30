/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Lattice.Hermitian.Module.Adapted
import QL.Lattice.Hermitian.Degree.TopPower
public import QL.Lattice.Hermitian.Module.PseudoBasis
public import QL.Lattice.Hermitian.Euclid.Basic
import QL.NumberField.Ideal.Basis
import QL.NumberField.Place.Above

/-! # The determinant of the Euclidean lattice through a pseudo-basis -/

public section

namespace QL

open NumberField Module Matrix
open scoped ComplexOrder

variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] {ι κ : Type} [Fintype ι] [Fintype κ]
  [DecidableEq κ] {X : Submodule (𝓞 E) (ι → E)} {𝔞 : κ → FractionalIdealOf E} {e : κ → ι → E} (h : Metric E ι 𝕜)

/-- An entry of `(⊕ A_i)ᵀ (⊕ H_v) (⊕ B_i)`, the middle factor with its two indices exchanged. -/
private theorem sandwich_apply {V o : Type} [Fintype V] [DecidableEq V] [Fintype o] [DecidableEq o]
    (A B : o → Matrix V V 𝕜) (H : V → Matrix o o 𝕜) (w w' : V) (i j : o) :
    ((blockDiagonal A)ᵀ * (blockDiagonal H).submatrix Prod.swap Prod.swap * blockDiagonal B) (w, i) (w', j) =
      ∑ v, A i v w * H v i j * B j v w' := by
  simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type, blockDiagonal_apply, submatrix_apply,
    Prod.swap_prod_mk, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single v (fun x _ hx => Finset.sum_eq_zero fun _ _ => ite_eq_right hx) (by simp),
    Finset.sum_eq_single i (fun a _ ha => by simp [ha]) (by simp)]
  simp

/-- `|det (σ ω_w)|² = Nm(𝔞)² |disc E|` for a `ℤ`-basis `ω` of `𝔞`. -/
private theorem det_mul_star [DecidableEq (Place E 𝕜)] {𝔞 : FractionalIdealOf E} (ω : Basis (Place E 𝕜) ℤ 𝔞) :
    (of fun σ w : Place E 𝕜 => σ (ω w)).det * star (of fun σ w : Place E 𝕜 => σ (ω w)).det =
      (((FractionalIdeal.absNorm 𝔞 : ℝ) * intCovol E) ^ 2 * finrank ℚ E ^ finrank ℚ E : ℝ) := by
  have trace_eq : (of fun σ w : Place E 𝕜 => σ (ω w))ᵀ * (of fun σ w : Place E 𝕜 => σ (ω w)) =
      (Algebra.traceMatrix ℚ fun w => (ω w : E)).map (algebraMap ℚ 𝕜) := by
    ext w w'
    simp only [Matrix.mul_apply, transpose_apply, of_apply, map_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply, eq_ratCast, trace_eq_sum, map_mul]
  have norms := congrArg (fun M => ‖det M‖) trace_eq
  simp only [det_mul, det_transpose, norm_mul] at norms
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← Algebra.discr_def, NumberFields.discr_idealBasis
    ((finBasisOfFinrankEq ℤ (𝓞 E)
    (by rw [card_place, RingOfIntegers.rank])).reindex (Fintype.equivFin _).symm) ω] at norms
  rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, sq, norms, mul_pow, intCovol,
    Real.sq_sqrt (by positivity), mul_assoc, div_mul_cancel₀ _ (pow_pos degree_pos _).ne', eq_ratCast,
    ← RCLike.ofReal_ratCast, RCLike.norm_ofReal]
  simp [abs_mul]

omit [AllPlaces E 𝕜] in
private theorem Metric.coe_inner (x y : ι → E) : (h.inner x y : 𝕜) = (finrank ℚ E : 𝕜)⁻¹ * ∑ v, h.bilinearAt v x y := by
  have real : star (∑ v, h.bilinearAt v x y) = ∑ v, h.bilinearAt v x y := by
    rw [star_sum]
    exact Fintype.sum_equiv star_involutive.toPerm _ _ fun v => (h.bilinearAt_star ..).symm
  rw [inner, mean, ← map_sum, ← RCLike.conj_eq_iff_re.1 real, div_eq_inv_mul]
  simp

/-- The determinant through a pseudo-basis. -/
theorem IsPseudoBasis.covol_sq (b : IsPseudoBasis X 𝔞 e) :
    h.covol X ^ 2 = (∏ i, ((FractionalIdeal.absNorm (𝔞 i) : ℝ) * intCovol E) ^ 2) * ∏ v, h.gramDeterminant v e := by
  classical
  obtain ⟨ψ, hψ⟩ := b.exists_equiv
  let ω (i : κ) : Basis (Place E 𝕜) ℤ (𝔞 i) := (finBasisOfFinrankEq ℤ (𝔞 i) (by
    rw [card_place, ← RingOfIntegers.rank]; exact fractionalIdeal_rank E (Units.mk0 _ (b.ne i)))).reindex
    (Fintype.equivFin _).symm
  let β : Basis ((Place E 𝕜) × κ) ℤ X := ((Pi.basis ω).map (ψ.restrictScalars ℤ)).reindex
    ((Equiv.sigmaEquivProd κ (Place E 𝕜)).trans (Equiv.prodComm _ _))
  have hβ (w : Place E 𝕜) (i : κ) : (β (w, i) : ι → E) = (ω i w : E) • e i := by
    have single : β (w, i) = ψ (Pi.single i (ω i w)) := by simp [β, Pi.basis_apply]
    rw [single, hψ,
      Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, ZeroMemClass.coe_zero, zero_smul])
      fun h => absurd (Finset.mem_univ i) h, Pi.single_eq_same]
  let A (i : κ) : Matrix (Place E 𝕜) (Place E 𝕜) 𝕜 := of fun σ w => σ (ω i w)
  have gram_eq : (algebraMap ℝ 𝕜).mapMatrix (of fun p q => h.inner (β p) (β q)) = (finrank ℚ E : 𝕜)⁻¹ •
      ((blockDiagonal A)ᵀ * (blockDiagonal fun v => h.gramOf v e).submatrix (Equiv.prodComm _ _)
        (Equiv.prodComm _ _) * blockDiagonal fun i => (starRingEnd 𝕜).mapMatrix (A i)) := by
    ext ⟨w, i⟩ ⟨w', j⟩
    rw [Matrix.smul_apply, Equiv.coe_prodComm, sandwich_apply]
    exact (h.coe_inner ..).trans (congrArg _ (Finset.sum_congr rfl fun v _ => by
      rw [hβ, hβ, h.bilinearAt_smul_left, h.bilinearAt_smul_right, mul_comm (star _), ← mul_assoc]; rfl))
  apply (algebraMap ℝ 𝕜).injective
  rw [h.covol_sq β, RingHom.map_det, gram_eq, det_smul, det_mul, det_mul, det_transpose, det_blockDiagonal,
    det_submatrix_equiv_self, det_blockDiagonal, det_blockDiagonal, mul_right_comm, ← Finset.prod_mul_distrib]
  simp only [← RingHom.map_det, starRingEnd_apply, A, det_mul_star, ← h.coe_gramDeterminant]
  have degree_ne : (finrank ℚ E : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  simp [Finset.prod_mul_distrib, card_place, ← pow_mul]
  field_simp
  simp only [mul_comm]

/-- The right side of P01 (10.2) in terms of the determinant of the Euclidean lattice. -/
private theorem IsPseudoBasis.covol_formula (b : IsPseudoBasis X 𝔞 e) :
    (moduleRank X * Real.log (intCovol E) - Real.log (h.covol X)) / finrank ℚ E =
      -(∑ i, Real.log (FractionalIdeal.absNorm (𝔞 i))) / finrank ℚ E -
        (mean fun v => Real.log (h.gramDeterminant v e)) / 2 := by
  have norm_ne i := (absNorm_pos (b.ne i)).ne'
  have covol_ne := (intCovol_pos (E := E)).ne'
  have det_ne v := (h.gramDeterminant_pos v b.indep).ne'
  have log_covol := congrArg Real.log (b.covol_sq h)
  rw [Real.log_pow, Real.log_mul (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (mul_ne_zero (norm_ne i) covol_ne))
    (Finset.prod_ne_zero_iff.2 fun v _ => det_ne v),
      Real.log_prod fun i _ => pow_ne_zero _ (mul_ne_zero (norm_ne i) covol_ne),
    Real.log_prod fun v _ => det_ne v] at log_covol
  simp only [Real.log_pow, Real.log_mul (norm_ne _) covol_ne, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_ofNat] at log_covol
  rw [b.rk_eq, mean]
  field_simp
  linarith

/-- The degree through the determinant of the Euclidean lattice. -/
theorem Metric.deg_eq_covol (hX : X.FG) :
    h.degree X = (moduleRank X * Real.log (intCovol E) - Real.log (h.covol X)) / finrank ℚ E := by
  obtain ⟨𝔞, e, b⟩ := exists_isPseudoBasis hX
  exact (b.deg_eq h).trans (b.covol_formula h).symm

/-- The determinant for the Euclidean norm `mean_v |x|_v²` in terms of the degree and the discriminant. -/
theorem Metric.covol_eq (hX : X.FG) :
    h.covol X = intCovol E ^ moduleRank X * Real.exp (-(finrank ℚ E * h.degree X)) := by
  rw [h.deg_eq_covol hX, mul_div_cancel₀ _ degree_pos.ne', neg_sub, Real.exp_sub, Real.exp_log (h.covol_pos hX),
    Real.exp_nat_mul, Real.exp_log intCovol_pos, mul_div_cancel₀ _ (pow_pos intCovol_pos _).ne']

end QL
