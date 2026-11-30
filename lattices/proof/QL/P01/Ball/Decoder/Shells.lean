/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Sampler.Width
import QL.LinAlg.Matrix.Inverse
public import Crypto.Util.Omega

/-! # Shells of an integral lattice (Lemma 28.1)

`G` is the Gram matrix of the integral form `b` and `H` that of the inner product `⟨·,·⟩`, which need not be rational;
`A = H⁻¹ G`. Vectors are written in an orthonormal basis, families of vectors as the rows of a matrix. For `(Λ_ℝ, b)` we
take an orthonormal basis of eigenvectors of `A`, and its products for the tensor powers. -/

public section

namespace QL.Ball

open Matrix QL.Sampler Polynomial

/-! ## Step 1: a general inequality -/

section General

variable {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ]

private theorem le_iff_spectrum {M : Matrix I I ℝ} (hM : M.IsHermitian) (c : ℝ) :
    (c • (1 : Matrix I I ℝ) - M).PosSemidef ↔ ∀ μ ∈ spectrum ℝ M, μ ≤ c := by
  rw [posSemidef_iff_isHermitian_and_spectrum_nonneg, ← Algebra.algebraMap_eq_smul_one, ← spectrum.singleton_sub_eq,
    Algebra.algebraMap_eq_smul_one, and_iff_right ((isHermitian_one.smul (k := c) rfl).sub hM)]
  simp [Set.subset_def]

/-- Proof of 28.1, Step 1: the nonzero eigenvalues of `∑ ψ_i ⟨ψ_i, ·⟩` are those of the Gram matrix of the `ψ_i`. -/
private theorem mem_spectrum_gram (Ψ : Matrix I κ ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    μ ∈ spectrum ℝ (Ψᵀ * Ψ) ↔ μ ∈ spectrum ℝ (Ψ * Ψᵀ) := by
  have := congrArg (eval μ) (charpoly_mul_comm' Ψ Ψᵀ)
  simp only [eval_mul, eval_pow, eval_X] at this
  simp only [mem_spectrum_iff_isRoot_charpoly, IsRoot]
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simpa [h, hμ] using this

/-- Proof of 28.1, Step 1: the rows of `Φ`, `Ψ` are the `φ_i`, `ψ_i`, and `Ψᵀ Ψ` is the operator `∑ ψ_i ⟨ψ_i, ·⟩`. -/
private theorem sum_inv_le (Φ : Matrix I κ ℝ) {γ : ℝ} (hγ : 0 < γ) (hG : (Φ * Φᵀ - γ • 1).PosSemidef)
    {S : Matrix κ κ ℝ} (hS : S.PosDef) : ∑ i, (quad S⁻¹ (Φ i))⁻¹ ≤ S.trace / γ := by
  have scalar_pos : (γ • (1 : Matrix I I ℝ)).PosDef := PosDef.one.smul hγ
  have gram_pos : (Φ * Φᵀ).PosDef := by simpa using scalar_pos.add_posSemidef hG
  have hu := gram_pos.isUnit_det
  set Ψ := (Φ * Φᵀ)⁻¹ * Φ with hΨ
  have dual : Ψ * Φᵀ = 1 := by rw [hΨ, Matrix.mul_assoc, nonsing_inv_mul _ hu]
  have dual_diag i : Φ i ⬝ᵥ Ψ i = 1 := by simpa [mul_apply, dotProduct, mul_comm] using congrFun₂ dual i i
  have gram_dual : Ψ * Ψᵀ = (Φ * Φᵀ)⁻¹ := by
    conv_lhs => rw [show Ψᵀ = Φᵀ * (Φ * Φᵀ)⁻¹ by rw [hΨ, transpose_mul, gram_pos.inv.isSymm.eq]]
    rw [← Matrix.mul_assoc, dual, Matrix.one_mul]
  have gram_le : (γ⁻¹ • (1 : Matrix I I ℝ) - Ψ * Ψᵀ).PosSemidef := by
    simpa only [gram_dual, Matrix.inv_smul_of_ne hγ.ne', inv_one] using! inv_anti scalar_pos hG
  have cauchy_schwarz i : 1 ≤ quad S (Ψ i) * quad S⁻¹ (Φ i) := by
    simpa only [dual_diag, one_pow, mul_comm, quad] using dotProduct_sq_le hS (Φ i) (Ψ i)
  have operator_le : (γ⁻¹ • (1 : Matrix κ κ ℝ) - Ψᵀ * Ψ).PosSemidef := by
    refine (le_iff_spectrum (isHermitian_conjTranspose_mul_self Ψ) _).2 fun μ hμ => ?_
    rcases eq_or_ne μ 0 with rfl | h0
    · positivity
    exact (le_iff_spectrum (isHermitian_mul_conjTranspose_self Ψ) _).1 gram_le μ ((mem_spectrum_gram Ψ h0).1 hμ)
  calc _ ≤ ∑ i, quad S (Ψ i) := Finset.sum_le_sum fun i _ => by
        have h := Matrix.PosSemidef.quad_nonneg hS.inv.posSemidef (Φ i)
        rw [inv_le_iff_one_le_mul₀ (h.lt_of_ne fun h0 => by simpa [← h0, zero_lt_one.not_ge] using cauchy_schwarz i)]
        exact cauchy_schwarz i
    _ = (S * (Ψᵀ * Ψ)).trace := by
        rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, trace_factor_eq_sum]
    _ ≤ _ := by
        have := Matrix.trace_mul_nonneg hS.posSemidef operator_le
        rw [Matrix.mul_sub, trace_sub, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul] at this
        rw [div_eq_inv_mul]
        linarith

end General

/-! ## Step 2: the polynomial -/

section Poly

variable {j : ℕ}

/-- `p(ξ) = ξ ∏_{0<a<j} (ξ² - a²)`. -/
private noncomputable def p (j : ℕ) : ℝ[X] := X * ∏ a ∈ .Ico 1 j, (X ^ 2 - C ((a : ℝ) ^ 2))

/-- `ξ ∏_{0<a<j} (ξ² + a²)`. -/
private noncomputable def pAbs (j : ℕ) : ℝ[X] := X * ∏ a ∈ .Ico 1 j, (X ^ 2 + C ((a : ℝ) ^ 2))

private theorem p_succ (hj : 1 ≤ j) : p (j + 1) = p j * X ^ 2 - C ((j : ℝ) ^ 2) * p j := by
  rw [p, p, Finset.prod_Ico_succ_top hj]; ring

private theorem pAbs_succ (hj : 1 ≤ j) : pAbs (j + 1) = pAbs j * X ^ 2 + C ((j : ℝ) ^ 2) * pAbs j := by
  rw [pAbs, pAbs, Finset.prod_Ico_succ_top hj]; ring

private theorem eval_p (ξ : ℝ) : (p j).eval ξ = ξ * ∏ a ∈ .Ico 1 j, (ξ ^ 2 - (a : ℝ) ^ 2) := by
  simp [p, eval_prod]

/-- Proof of 28.1, Step 2: `p(j) = (2j - 1)!`. -/
private theorem eval_p_self (hj : 1 ≤ j) : (p j).eval (j : ℝ) = (2 * j - 1).factorial := by
  have lower : ∏ a ∈ .Ico 1 j, (j - a) = (j - 1).factorial := by
    rw [Finset.prod_Ico_reflect (fun a => a) 1 (by omega), ← Finset.prod_Ico_id_eq_factorial]
    congr 2 <;> omega
  have upper : (j - 1).factorial * (j * ∏ a ∈ .Ico 1 j, (j + a)) = (2 * j - 1).factorial := by
    rw [← Finset.prod_Ico_id_eq_factorial, ← Finset.prod_Ico_id_eq_factorial, Finset.prod_Ico_add (fun a => a),
      ← Finset.prod_Ico_consecutive _ (by omega : 1 ≤ j) (by omega : j ≤ 2 * j - 1 + 1),
      Finset.prod_eq_prod_Ico_succ_bot (by omega : j < 2 * j - 1 + 1), Nat.sub_add_cancel hj, add_comm 1 j,
      show 2 * j - 1 + 1 = j + j by omega]
  rw [eval_p, ← upper, ← lower, mul_left_comm, ← Finset.prod_mul_distrib]
  push_cast
  refine congrArg _ (Finset.prod_congr rfl fun a ha => ?_)
  rw [Nat.cast_sub (Finset.mem_Ico.1 ha).2.le]
  ring

/-- Proof of 28.1, Step 2: `p` vanishes at the integers of absolute value less than `j`. -/
private theorem eval_p_int {b : ℤ} (hb : |b| < j) : (p j).eval (b : ℝ) = 0 := by
  rw [eval_p]
  rcases eq_or_ne b 0 with rfl | h0
  · simp
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := b.natAbs) (Finset.mem_Ico.2 ?_) ?_)
  · rw [← Int.natCast_natAbs] at hb
    omega
  simp [Nat.cast_natAbs]

private theorem odd_of_coeff (hj : 1 ≤ j) {l : ℕ} (hl : (p j).coeff l ≠ 0) : l % 2 = 1 ∧ l ≤ 2 * j - 1 := by
  induction j, hj using Nat.le_induction generalizing l with
  | base => simp [p, coeff_X] at hl; omega
  | succ j hj ih =>
    rw [p_succ hj, coeff_sub, coeff_mul_X_pow', coeff_C_mul] at hl
    by_cases h : (p j).coeff l = 0
    · have h' : 2 ≤ l ∧ (p j).coeff (l - 2) ≠ 0 := by simpa [h] using hl
      have := ih h'.2
      omega
    · have := ih h
      omega

/-- The set `𝖪` of the `l` with `p_l > 0`. -/
private noncomputable def posSet (j : ℕ) : Finset ℕ := (p j).support.filter fun l => 0 < (p j).coeff l

private theorem mem_posSet {l : ℕ} : l ∈ posSet j ↔ 0 < (p j).coeff l := by
  simp only [posSet, Finset.mem_filter, mem_support_iff]
  exact and_iff_right_of_imp ne_of_gt

/-- Proof of 28.1, Step 2: `𝖪` has at most `j` elements. -/
private theorem card_posSet (hj : 1 ≤ j) : (posSet j).card ≤ j := by
  refine (Finset.card_le_card_of_injOn (t := .range j) (· / 2) (fun l hl => ?_) fun l hl l' hl' h => ?_).trans
    (Finset.card_range j).le
  · have := odd_of_coeff hj (mem_posSet.1 hl).ne'
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  · have := odd_of_coeff hj (mem_posSet.1 hl).ne'
    have := odd_of_coeff hj (mem_posSet.1 hl').ne'
    simp only at h
    omega

/-- Proof of 28.1, Step 3: the `|p_l|` are the coefficients of `ξ ∏ (ξ² + a²)`. -/
private theorem abs_coeff (hj : 1 ≤ j) (l : ℕ) : |(p j).coeff l| = (pAbs j).coeff l := by
  suffices h : 0 ≤ (pAbs j).coeff l ∧ (p j).coeff l = (-1) ^ (j - 1 + l / 2) * (pAbs j).coeff l by
    rw [h.2, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg h.1]
  induction j, hj using Nat.le_induction generalizing l with
  | base =>
    simp only [p, pAbs, Finset.Ico_self, Finset.prod_empty, mul_one, coeff_X]
    split_ifs with h
    · simp [← h]
    · simp
  | succ j hj ih =>
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    simp only [p_succ hj, pAbs_succ hj, coeff_sub, coeff_add, coeff_mul_X_pow', coeff_C_mul, (ih _).2]
    have := (ih l).1
    have := (ih (l - 2)).1
    refine ⟨by positivity, ?_⟩
    split_ifs with h
    · obtain ⟨l, rfl⟩ : ∃ l', l = l' + 2 := ⟨l - 2, by omega⟩
      simp only [Nat.add_sub_cancel, Nat.add_div_right _ two_pos]
      ring
    · simp only [Nat.add_sub_cancel]
      ring

/-- Proof of 28.1, Step 3: `∑_{l ∈ 𝖪} p_l j^l ≤ j ∏ (j² + a²)`. -/
private theorem sum_posSet_le (hj : 1 ≤ j) :
    ∑ l ∈ posSet j, (p j).coeff l * j ^ l ≤ j * ∏ a ∈ .Ico 1 j, ((j : ℝ) ^ 2 + (a : ℝ) ^ 2) := by
  have e : (pAbs j).eval (j : ℝ) = j * ∏ a ∈ .Ico 1 j, ((j : ℝ) ^ 2 + (a : ℝ) ^ 2) := by simp [pAbs, eval_prod]
  rw [← e, eval_eq_sum, sum_def]
  simp only [← abs_coeff hj]
  refine (Finset.sum_le_sum fun l _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => ?_)
    fun _ _ _ => by positivity)
  · gcongr
    exact le_abs_self _
  · rw [mem_support_iff, ← abs_coeff hj, abs_ne_zero]
    exact (mem_posSet.1 hl).ne'

/-- Proof of 28.1, last line: `j 2^(j-1) ≤ (2j - 1)!`. -/
private theorem mul_pow_le_factorial (hj : 1 ≤ j) : (j * 2 ^ (j - 1) : ℝ) ≤ (2 * j - 1).factorial := by
  rw [← eval_p_self hj, eval_p, ← Nat.card_Ico 1 j, ← Finset.prod_const]
  gcongr with a ha
  have ⟨lower, upper⟩ := Finset.mem_Ico.1 ha
  have : 2 + a ^ 2 ≤ j ^ 2 := by nlinarith
  exact le_sub_iff_add_le.2 (mod_cast this)

end Poly

/-! ## Steps 2 and 3: the vectors and the operator -/

section Tensor

variable {ι I : Type} [Fintype ι] {j : ℕ}

/-- The coordinates of `u^{⊗l}`; for `A = diagonal a`, the operator `A^{⊗l}` is `diagonal (tens l a)`. -/
private def tens (l : ℕ) (u : ι → ℝ) : (Fin l → ι) → ℝ := fun f => ∏ i, u (f i)

private theorem sum_tens (l : ℕ) (u : ι → ℝ) : ∑ f, tens l u f = (∑ i, u i) ^ l := (Fintype.sum_pow u l).symm

/-- Proof of 28.1, Step 2: `y^{⊗l}` and `y'^{⊗l}` have inner product `b(y, y')^l`. -/
private theorem tens_dot (l : ℕ) (u v : ι → ℝ) : tens l u ⬝ᵥ tens l v = (u ⬝ᵥ v) ^ l := by
  simp only [dotProduct, ← sum_tens, tens, Finset.prod_mul_distrib]

/-- Proof of 28.1, Step 2: the matrices `(b(y, y')^l)` are positive semidefinite. -/
private theorem posSemidef_pow [Fintype I] (u : I → ι → ℝ) (l : ℕ) :
    (of fun y y' => (u y ⬝ᵥ u y') ^ l).PosSemidef := by
  convert posSemidef_self_mul_conjTranspose (of fun y => tens l (u y)) using 1
  ext y y'
  rw [of_apply, ← tens_dot]
  simp [mul_apply, dotProduct]

/-- The index set of an orthonormal basis of `E = ⨁_{l ∈ 𝖪} Λ_ℝ^{⊗l}`. -/
private abbrev Idx (ι : Type) (j : ℕ) : Type := Σ l : posSet j, Fin l → ι

/-- `φ_y = ⨁_{l ∈ 𝖪} √p_l y^{⊗l}`. -/
private noncomputable def phi (j : ℕ) (u : ι → ℝ) : Idx ι j → ℝ := fun k => √((p j).coeff k.1) * tens k.1 u k.2

/-- Proof of 28.1, Step 2: the Gram matrix of the `φ_y`. -/
private theorem gram_phi (u : I → ι → ℝ) :
    (of fun y => phi j (u y)) * (of fun y => phi j (u y))ᵀ = (of fun y y' => (p j).eval (u y ⬝ᵥ u y')) +
      ∑ l ∈ (p j).support \ posSet j, |(p j).coeff l| • of fun y y' => (u y ⬝ᵥ u y') ^ l := by
  ext y y'
  have e (l : posSet j) : ∑ f, phi j (u y) ⟨l, f⟩ * phi j (u y') ⟨l, f⟩ = (p j).coeff l * (u y ⬝ᵥ u y') ^ l.1 := by
    rw [← tens_dot, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [phi, phi, mul_mul_mul_comm, Real.mul_self_sqrt (mem_posSet.1 l.2).le]
  simp only [mul_apply, transpose_apply, of_apply, Fintype.sum_sigma, e, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, eval_eq_sum, sum_def]
  rw [Finset.sum_coe_sort _ fun l => (p j).coeff l * (u y ⬝ᵥ u y') ^ l,
    ← Finset.sum_sdiff (s₁ := posSet j) (s₂ := (p j).support) (Finset.filter_subset _ _), add_right_comm,
    ← Finset.sum_add_distrib, Finset.sum_eq_zero (s := _ \ _) fun l hl => ?_, zero_add]
  rw [abs_of_nonpos (not_lt.1 (mt mem_posSet.2 (Finset.mem_sdiff.1 hl).2))]
  ring

/-- `S = ⨁_{l ∈ 𝖪} p_l (𝖳/j)^{h-l} A^{⊗l}` for `A = diagonal a`, `𝖳 = Tr A`, `h = 2j - 1`. -/
private noncomputable def opS [DecidableEq ι] (j : ℕ) (a : ι → ℝ) : Matrix (Idx ι j) (Idx ι j) ℝ :=
  diagonal fun k => (p j).coeff k.1 * ((∑ i, a i) / j) ^ (2 * j - 1 - k.1) * tens k.1 a k.2

variable {a : ι → ℝ}

private theorem opS_pos (hj : 1 ≤ j) (ha : ∀ i, 0 < a i) (hT : 0 < ∑ i, a i) (k : Idx ι j) :
    0 < (p j).coeff k.1 * ((∑ i, a i) / j) ^ (2 * j - 1 - k.1) * tens k.1 a k.2 := by
  have := mem_posSet.1 k.1.2
  have : 0 < tens k.1 a k.2 := Finset.prod_pos fun _ _ => ha _
  positivity

private theorem quad_inv_diagonal {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℝ} (hd : ∀ k, 0 < d k) (x : κ → ℝ) :
    quad (diagonal d)⁻¹ x = ∑ k, x k ^ 2 / d k := by
  rw [inv_eq_left_inv (B := diagonal fun k => (d k)⁻¹) (by simp [(hd _).ne'])]
  simp only [quad_apply, dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ => by ring

variable [DecidableEq ι]

/-- Proof of 28.1, Step 3: `⟨φ_y, S⁻¹ φ_y⟩ = ∑_{l ∈ 𝖪} (j/𝖳)^{h-l} ‖y‖^{2l}`, where `‖y‖² = b(y, A⁻¹ y)`. -/
private theorem quad_inv_opS (hj : 1 ≤ j) (ha : ∀ i, 0 < a i) (hT : 0 < ∑ i, a i) (u : ι → ℝ) :
    quad (opS j a)⁻¹ (phi j u) =
      ∑ l ∈ posSet j, (j / ∑ i, a i) ^ (2 * j - 1 - l) * quad (diagonal a)⁻¹ u ^ l := by
  rw [opS, quad_inv_diagonal (opS_pos hj ha hT), quad_inv_diagonal ha, Fintype.sum_sigma,
    ← Finset.sum_coe_sort (posSet j)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← sum_tens, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have := mem_posSet.1 l.2
  simp only [phi, mul_pow, Real.sq_sqrt this.le, tens, Finset.prod_div_distrib, Finset.prod_pow, div_pow]
  field_simp

/-- Proof of 28.1, Step 3: `⟨φ_y, S⁻¹ φ_y⟩ ≤ j ‖y‖^{2h}`. -/
private theorem quad_inv_opS_le (hj : 1 ≤ j) (ha : ∀ i, 0 < a i) (hT : 0 < ∑ i, a i) {u : ι → ℝ}
    (hu : j ≤ (∑ i, a i) * quad (diagonal a)⁻¹ u) :
    quad (opS j a)⁻¹ (phi j u) ≤ j * quad (diagonal a)⁻¹ u ^ (2 * j - 1) := by
  rw [quad_inv_opS hj ha hT, ← div_le_iff₀' hT] at *
  have ratio_nonneg : 0 ≤ j / ∑ i, a i := by positivity
  have norm_nonneg := ratio_nonneg.trans hu
  refine (Finset.sum_le_card_nsmul _ _ (quad (diagonal a)⁻¹ u ^ (2 * j - 1)) fun l hl => ?_).trans ?_
  · rw [← pow_sub_mul_pow _ (odd_of_coeff hj (mem_posSet.1 hl).ne').2]
    gcongr
  · rw [nsmul_eq_mul]
    gcongr
    exact card_posSet hj

/-- Proof of 28.1, Step 3: `Tr S = (𝖳/j)^h ∑_{l ∈ 𝖪} p_l j^l`. -/
private theorem trace_opS (hj : 1 ≤ j) (a : ι → ℝ) :
    (opS j a).trace = ((∑ i, a i) / j) ^ (2 * j - 1) * ∑ l ∈ posSet j, (p j).coeff l * j ^ l := by
  rw [opS, trace_diagonal, Fintype.sum_sigma, Finset.mul_sum (posSet j), ← Finset.sum_coe_sort (posSet j)]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [← Finset.mul_sum, sum_tens]
  rw [← pow_sub_mul_pow _ (odd_of_coeff hj (mem_posSet.1 l.2).ne').2, div_pow _ _ l.1]
  field_simp

/-- Proof of 28.1, Step 3: `Tr S ≤ 2^{j-1} 𝖳^h`. -/
private theorem trace_opS_le (hj : 1 ≤ j) (hT : 0 < ∑ i, a i) :
    (opS j a).trace ≤ 2 ^ (j - 1) * (∑ i, a i) ^ (2 * j - 1) := by
  calc _ ≤ ((∑ i, a i) / j) ^ (2 * j - 1) * (j * ∏ b ∈ .Ico 1 j, ((j : ℝ) ^ 2 + (b : ℝ) ^ 2)) := by
        rw [trace_opS hj]
        exact mul_le_mul_of_nonneg_left (sum_posSet_le hj) (by positivity)
    _ ≤ ((∑ i, a i) / j) ^ (2 * j - 1) * (j * ∏ b ∈ .Ico 1 j, (2 * (j : ℝ) ^ 2)) := by
        gcongr with b hb
        rw [two_mul]
        gcongr
        exact (Finset.mem_Ico.1 hb).2.le
    _ = _ := by
        obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
        rw [Finset.prod_const, Nat.card_Ico, show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Nat.add_sub_cancel, div_pow,
          mul_pow, ← pow_mul, pow_succ (((n + 1 : ℕ) : ℝ))]
        field_simp

end Tensor

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℤ} {H : Matrix ι ι ℝ}

/-- The vectors `y ∈ Λ` with `b(y, y) = j`. -/
abbrev shell (G : Matrix ι ι ℤ) (j : ℕ) : Set (ι → ℤ) := {y | quad G y = j}

/-- PAPER. The shells of Lemma 28.1 are finite. -/
theorem finite_shell {ι : Type} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℤ} (hG : Matrix.PosDef G) (j : ℕ) :
    {y | quad G y = j}.Finite :=
  (finite_quad_le (posDef_realM hG) 0 j).subset fun y (hy : _ = _) => by
    simp [quad_map, hy]

/-- Coordinates `R y` in a basis of eigenvectors of `A` that is orthonormal for `b`. -/
private theorem exists_coords {B : Matrix ι ι ℝ} (hB : B.PosDef) (hH : H.PosDef) :
    ∃ (R : Matrix ι ι ℝ) (a : ι → ℝ), (∀ i, 0 < a i) ∧ B = Rᵀ * R ∧ R * (H⁻¹ * B) = diagonal a * R ∧
      (H⁻¹ * B).trace = ∑ i, a i := by
  have hs := hB.isSymm.eq
  have h : (B * (H⁻¹ * B)).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hs, Matrix.mul_assoc] using
      hH.inv.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hB.isUnit)
  obtain ⟨P, a, d⟩ := exists_simDiag hB h.1
  have e : P * (Pᵀ * B) = 1 := d.complete
  have conj : Pᵀ * (B * (H⁻¹ * B)) * P = diagonal a := d.diagonal
  refine ⟨Pᵀ * B, a, fun i => by simpa using (d.posDef_iff 0 (-1)).1 (by simpa using h) i, ?_, ?_, ?_⟩
  · rw [transpose_mul, transpose_transpose, hs, Matrix.mul_assoc, e, Matrix.mul_one]
  · rw [← conj, Matrix.mul_assoc _ P, e, Matrix.mul_one, Matrix.mul_assoc]
  · exact nonsing_inv_mul_cancel_left _ (H⁻¹ * B) hB.isUnit_det ▸ d.trace_inv_mul

/-- Proof of 28.1, Step 3: `b(y, A⁻¹ y) = ‖y‖²`. -/
private theorem pair_inv_mulVec {B : Matrix ι ι ℝ} (hB : B.PosDef) (hH : H.PosDef) (v : ι → ℝ) :
    B.bilin v ((H⁻¹ * B)⁻¹ *ᵥ v) = quad H v := by
  rw [bilin_apply, mulVec_mulVec, Matrix.mul_inv_rev, mul_nonsing_inv_cancel_left _ _ hB.isUnit_det,
    nonsing_inv_nonsing_inv _ hH.isUnit_det, quad_apply]

/-- `b(y, y) ≤ ‖A‖ ‖y‖²` on a shell. -/
theorem le_topEigen_mul (hG : Matrix.PosDef G) (hH : H.PosDef) {j : ℕ} {y : ι → ℤ} (hy : y ∈ shell G j) :
    j ≤ topEigen (realM G) H * quad H fun i => (y i : ℝ) := by
  have := (posSemidef_topEigen_smul_sub (posDef_realM hG) hH).quad_nonneg (castVec (Int.castRingHom ℝ) y)
  rw [map_sub, map_smul, Pi.sub_apply, quad_map, show quad G y = j from hy] at this
  simpa using! this

/-- Proof of 28.1, Step 2: `|b(y, y')| < j` for `y' ≠ ±y` in the shell. -/
private theorem abs_pair_lt {ι : Type} [Fintype ι] {G : Matrix ι ι ℤ} (hG : Matrix.PosDef G) {j : ℕ} {y y' : ι → ℤ}
    (hy : y ∈ shell G j) (hy' : y' ∈ shell G j) (h : y ≠ y') (h' : -y ≠ y') : |G.bilin y y'| < j := by
  have sum_pos := hG.quad_pos (x := y + y') fun h0 => h' (neg_eq_of_add_eq_zero_right h0)
  have diff_pos := hG.quad_pos (x := y - y') (sub_ne_zero.2 h)
  have parallelogram := quad_add_add_quad_sub G y y'
  have expanded := quad_add hG.isSymm y y'
  rw [show quad G y = j from hy, show quad G y' = j from hy'] at parallelogram expanded
  rw [abs_lt]
  omega

/-- Proof of 28.1, Steps 2 and 3, for a set `𝒴` of vectors of the shell that contains no pair `y, -y`. -/
private theorem sum_le (hG : Matrix.PosDef G) (hH : H.PosDef) {j : ℕ} (hj : 1 ≤ j) (Y : Finset (ι → ℤ))
    (hY : ∀ y ∈ Y, y ∈ shell G j) (hY' : ∀ y ∈ Y, -y ∉ Y) :
    ∑ y ∈ Y, (quad H fun i => (y i : ℝ))⁻¹ ^ (2 * j - 1) ≤ (H⁻¹ * realM G).trace ^ (2 * j - 1) := by
  have hB := posDef_realM hG
  obtain ⟨R, a, ha, hR, hA, hT⟩ := exists_coords hB hH
  set u : Y → ι → ℝ := fun y => R *ᵥ fun i => (y.1 i : ℝ) with hu
  have pair_eq v w : (realM G).bilin v w = R *ᵥ v ⬝ᵥ R *ᵥ w := by
    simpa [hR] using (sesq_mulVec (.id ℝ) 1 R v w).symm
  have inner_eq y y' : u y ⬝ᵥ u y' = (G.bilin y.1 y'.1 : ℤ) :=
    (pair_eq _ _).symm.trans (Matrix.bilin_map (Int.castRingHom ℝ) G y.1 y'.1)
  have norm_eq y : quad (diagonal a)⁻¹ (u y) = quad H fun i => (y.1 i : ℝ) := by
    have diagonal_unit : IsUnit (diagonal a).det := (posDef_diagonal_iff.2 ha).isUnit_det
    have operator_unit : IsUnit (H⁻¹ * realM G).det := (isUnit_iff_isUnit_det _).1 (hH.inv.isUnit.mul hB.isUnit)
    have conj_inv : R * (H⁻¹ * realM G)⁻¹ = (diagonal a)⁻¹ * R := by
      rw [← nonsing_inv_mul_cancel_left _ (R * _) diagonal_unit, ← Matrix.mul_assoc (diagonal a), ← hA,
        mul_nonsing_inv_cancel_right _ _ operator_unit]
    rw [← pair_inv_mulVec hB hH, pair_eq, mulVec_mulVec, conj_inv, ← mulVec_mulVec, quad_apply]
  have norm_nonneg (y : Y) := Matrix.PosSemidef.quad_nonneg hH.posSemidef fun i => (y.1 i : ℝ)
  have le_trace_mul y : j ≤ (∑ i, a i) * quad (diagonal a)⁻¹ (u y) := by
    rw [norm_eq, ← hT]
    exact (le_topEigen_mul hG hH (hY _ y.2)).trans
      (mul_le_mul_of_nonneg_right (topEigen_le_trace hB hH) (norm_nonneg y))
  rw [hT]
  have trace_nonneg : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => (ha i).le
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simpa using pow_nonneg trace_nonneg _
  have j_pos : (0 : ℝ) < j := Nat.cast_pos.2 hj
  have trace_pos : 0 < ∑ i, a i :=
    trace_nonneg.lt_of_ne' (left_ne_zero_of_mul (j_pos.trans_le (le_trace_mul ⟨y₀, hy₀⟩)).ne')
  have factorial_pos : (0 : ℝ) < (2 * j - 1).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have poly_gram : (of fun y y' => (p j).eval (u y ⬝ᵥ u y')) = ((2 * j - 1).factorial : ℝ) • (1 : Matrix Y Y ℝ) := by
    ext y y'
    rw [of_apply, inner_eq, Matrix.smul_apply]
    rcases eq_or_ne y y' with rfl | h
    · simp [bilin_self, show quad G y.1 = j from hY _ y.2, eval_p_self hj]
    · rw [eval_p_int (abs_pair_lt hG (hY _ y.2) (hY _ y'.2) (Subtype.coe_ne_coe.2 h) fun h => hY' _ y.2 (h ▸ y'.2)),
        one_apply_ne h, smul_zero]
  set Φ := of fun y => phi j (u y) with hΦ
  have step_two : (Φ * Φᵀ - ((2 * j - 1).factorial : ℝ) • 1).PosSemidef := by
    rw [gram_phi, poly_gram, add_sub_cancel_left]
    exact posSemidef_sum _ fun l _ => (posSemidef_pow u l).smul (abs_nonneg _)
  have hS : (opS j a).PosDef := posDef_diagonal_iff.2 (opS_pos hj ha trace_pos)
  have quad_pos y : 0 < quad (opS j a)⁻¹ (Φ y) := hS.inv.quad_pos fun h0 => by
    have := step_two.diag_nonneg (i := y)
    simp [mul_apply, h0, factorial_pos.not_ge] at this
  have step_three : ∑ y : Y, (j * (quad H fun i => (y.1 i : ℝ)) ^ (2 * j - 1))⁻¹ ≤
      2 ^ (j - 1) * (∑ i, a i) ^ (2 * j - 1) / (2 * j - 1).factorial :=
    calc _ ≤ ∑ y, (quad (opS j a)⁻¹ (Φ y))⁻¹ := Finset.sum_le_sum fun y _ =>
          inv_anti₀ (quad_pos y) (norm_eq y ▸ quad_inv_opS_le hj ha trace_pos (le_trace_mul y))
      _ ≤ (opS j a).trace / (2 * j - 1).factorial := sum_inv_le Φ factorial_pos step_two hS
      _ ≤ _ := by gcongr; exact trace_opS_le hj trace_pos
  simp only [mul_inv, ← Finset.mul_sum, ← inv_pow] at step_three
  calc _ ≤ j * 2 ^ (j - 1) * (∑ i, a i) ^ (2 * j - 1) / (2 * j - 1).factorial := by
        rwa [← Finset.sum_coe_sort, mul_assoc, mul_div_assoc, ← inv_mul_le_iff₀ j_pos]
    _ ≤ _ := by
        rw [div_le_iff₀' factorial_pos]
        gcongr
        exact mul_pow_le_factorial hj

/-- PAPER. Lemma 28.1; `H` is the Gram matrix of `⟨·,·⟩`, so that `A = H⁻¹ G`. The sum is finite by `finite_shell`. -/
theorem tsum_shell_le {ι : Type} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℤ} {H : Matrix ι ι ℝ}
    (hG : Matrix.PosDef G)
    (hH : H.PosDef) {j : ℕ} (hj : 1 ≤ j) :
    ∑' y : {y | quad G y = j}, (quad H fun i => (y.1 i : ℝ))⁻¹ ^ (2 * j - 1) ≤
      2 * (H⁻¹ * realM G).trace ^ (2 * j - 1) := by
  obtain ⟨f, hf⟩ := exists_injective_nat (ι → ℤ)
  set Z := (finite_shell hG j).toFinset
  have hZ y : y ∈ Z ↔ quad G y = j := Set.Finite.mem_toFinset _
  have hneg (y : ι → ℤ) : quad G (-y) = quad G y := by simp [quad_apply, mulVec_neg]
  set reps := Z.filter fun y => f (-y) < f y with hreps
  have others_eq : Z.filter (fun y => ¬f (-y) < f y) = reps.image Neg.neg := by
    ext y
    simp only [Finset.mem_image, hreps, Finset.mem_filter, hZ, not_lt]
    refine ⟨fun h => ⟨-y, ⟨(hneg y).trans h.1, ?_⟩, neg_neg y⟩, ?_⟩
    · refine (neg_neg y).symm ▸ h.2.lt_of_ne fun h0 => ?_
      have := h.1
      rw [self_eq_neg.1 (hf h0)] at this
      simp [quad_apply] at this
      omega
    · rintro ⟨y, h, rfl⟩
      exact ⟨(hneg y).trans h.1, by simpa using h.2.le⟩
  rw [← (finite_shell hG _).coe_toFinset,
    Finset.tsum_subtype' _ fun y : ι → ℤ => (quad H fun i => (y i : ℝ))⁻¹ ^ (2 * j - 1),
    ← Finset.sum_filter_add_sum_filter_not _ fun y => f (-y) < f y, others_eq, Finset.sum_image neg_injective.injOn]
  have e (y : ι → ℤ) : (quad H fun i => ((-y) i : ℝ)) = quad H fun i => (y i : ℝ) := by
    simpa [Pi.neg_def] using quad_smul_vec H (-1) fun i => (y i : ℝ)
  simp only [e]
  rw [← hreps, ← two_mul]
  gcongr
  exact sum_le hG hH hj _ (fun y hy => (hZ y).1 (Finset.mem_filter.1 hy).1) (by simp +contextual [hreps, le_of_lt])

end QL.Ball
