/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Claims.Lattices.Examples

/-! # The Leech lattice (text after Theorem B)

It is even and unimodular and has no vector of norm `√2`; words of the Golay code are handled as binary numbers. -/

public section

namespace QL.Text

open Euclid

/-- The word whose entries are the binary digits of `w`. -/
private def word (w : ℕ) : Fin 24 → ZMod 2 := fun j => if w.testBit j then 1 else 0

/-- The number that spells `golayRow i`; `3189 = 1 + 2² + 2⁴ + 2⁵ + 2⁶ + 2¹⁰ + 2¹¹`. -/
private def rowNum (i : ℕ) : ℕ := 3189 * 2 ^ i + 2 ^ 23

private theorem word_rowNum (i : Fin 12) : word (rowNum i) = golayRow i := by
  revert i
  decide +kernel

/-- `√8` times the Leech lattice. -/
private def leechInt : Submodule ℤ (Fin 24 → ℤ) where
  carrier := {x | IsLeechWord x}
  add_mem' := by
    rintro x x' ⟨m, y, h₁, h₂, h₃⟩ ⟨m', y', h₁', h₂', h₃'⟩
    refine ⟨m + m', y + y', fun i => by simp only [Pi.add_apply, h₁, h₁']; ring, ?_, ?_⟩
    · simpa [Pi.add_def] using golay.add_mem h₂ h₂'
    · simpa [Finset.sum_add_distrib, mul_add] using h₃.add h₃'
  zero_mem' := ⟨0, 0, by simp, by simp [← Pi.zero_def], by simp⟩
  smul_mem' := by
    rintro c x ⟨m, y, h₁, h₂, h₃⟩
    refine ⟨c * m, c • y, fun i => by simp only [Pi.smul_apply, h₁, smul_eq_mul]; ring, ?_, ?_⟩
    · simpa [Pi.smul_def] using golay.smul_mem (c : ZMod 2) h₂
    · simpa [← Finset.mul_sum, mul_left_comm] using h₃.mul_left c

/-- `x ↦ x / √8`. -/
private noncomputable def scale8 : (Fin 24 → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin 24) where
  toFun x := WithLp.toLp 2 fun i => x i / √8
  map_add' x y := by ext; simp [add_div]
  map_smul' c x := by ext; simp [mul_div_assoc]

/-- The set that spans the Leech lattice is a group. -/
private theorem leech_eq : leech = leechInt.map scale8 := by
  rw [← Submodule.span_eq (leechInt.map scale8), leech]
  exact congrArg _ (Set.ext fun _ => exists_congr fun _ => and_congr_right' eq_comm)

/-- The number of digits `1` among the first `k` binary digits of `w`. -/
private def ones (w : ℕ) : ℕ → ℕ := Nat.rec 0 fun k n => n + w / 2 ^ k % 2

/-- All sums of `w` and members of the list have weight `0` or a multiple of `4` that is at least `8`. -/
private def allGood : List ℕ → ℕ → Bool
  | [], w => strict (ones w 24) fun n => n % 4 == 0 && n != 4
  | r :: l, w => allGood l w && strict (w ^^^ r) (allGood l)

private theorem word_xor (v w : ℕ) : word (v ^^^ w) = word v + word w := by
  ext j
  simp only [word, Nat.testBit_xor, Pi.add_apply]
  cases v.testBit j <;> cases w.testBit j <;> decide

private theorem ones_eq (w k : ℕ) : ones w k = ∑ j ∈ Finset.range k, if w.testBit j then 1 else 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact congrArg (ones w k + ·) ((Nat.toNat_testBit w k).symm.trans (by cases w.testBit k <;> rfl))

private theorem good_of_allGood {l : List ℕ} {w : ℕ} (h : allGood l w) {c : Fin 24 → ZMod 2}
    (hc : c ∈ Submodule.span (ZMod 2) {x | x ∈ l.map word}) :
    (∑ j, ((word w + c) j).val) % 4 = 0 ∧ ∑ j, ((word w + c) j).val ≠ 4 := by
  induction l generalizing w c with
  | nil =>
    obtain rfl : c = 0 := by simpa using hc
    have : ∑ j, (word w j).val = ones w 24 := by
      rw [ones_eq, Finset.sum_range]
      exact Finset.sum_congr rfl fun j _ => by unfold word; split_ifs <;> rfl
    simpa [this, allGood] using h
  | cons r l ih =>
    rw [allGood, Bool.and_eq_true, strict_eq] at h
    rw [show {x | x ∈ (r :: l).map word} = insert (word r) {x | x ∈ l.map word} by ext; simp,
      Submodule.mem_span_insert] at hc
    obtain ⟨a, c, hc, rfl⟩ := hc
    obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
    · simpa only [zero_smul, zero_add] using ih h.1 hc
    · simpa only [one_smul, word_xor, add_assoc] using ih h.2 hc

/-- The weights of the Golay code are multiples of `4` other than `4`. -/
private theorem golay_weight {c : Fin 24 → ZMod 2} (hc : c ∈ golay) :
    (∑ j, (c j).val) % 4 = 0 ∧ ∑ j, (c j).val ≠ 4 := by
  have rows : (Set.range fun i : Fin 12 => golayRow i) ⊆ {x | x ∈ ((List.range 12).map rowNum).map word} := by
    rintro _ ⟨i, rfl⟩
    exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨i, by simp, rfl⟩, word_rowNum i⟩
  have := good_of_allGood (w := 0) (by decide +kernel) (Submodule.span_mono rows hc)
  rwa [show word 0 = 0 by ext; simp [word], zero_add] at this

private theorem word_rowNum_mem (i : Fin 12) : word (rowNum i) ∈ golay :=
  Submodule.subset_span ⟨i, (word_rowNum i).symm⟩

private theorem one_mem_golay : (fun _ => 1) ∈ golay := by
  rw [show (fun _ => 1) = ∑ i ∈ ({0, 1, 5, 6, 7, 9, 11} : Finset (Fin 12)), word (rowNum i) by decide +kernel]
  exact golay.sum_mem fun i _ => word_rowNum_mem i

/-- A vector of `√8 Λ` is `ε + 2 c + 4 z` with `ε ∈ {0, 1}` and a word `c` of the code. -/
private theorem exists_form {x : Fin 24 → ℤ} (hx : x ∈ leechInt) : ∃ (ε : ℤ) (c : Fin 24 → ZMod 2) (z : Fin 24 → ℤ),
    (ε = 0 ∨ ε = 1) ∧ c ∈ golay ∧ (∀ i, x i = ε + 2 * (c i).val + 4 * z i) ∧ ∑ i, z i ≡ ε [ZMOD 2] := by
  obtain ⟨m, y, h₁, h₂, h₃⟩ := hx
  have hc := golay.add_mem h₂ (golay.smul_mem ((m / 2 : ℤ) : ZMod 2) one_mem_golay)
  have e (i) : x i = m % 2 + 2 * (((y i + m / 2 : ℤ) : ZMod 2).val : ℤ) + 4 * ((y i + m / 2) / 2) := by
    rw [ZMod.val_intCast, h₁]
    omega
  have hc' : (fun i => ((y i + m / 2 : ℤ) : ZMod 2)) ∈ golay := by simpa [Pi.add_def, Pi.smul_def] using hc
  refine ⟨m % 2, _, _, by omega, hc', e, ?_⟩
  have h4 := (golay_weight hc').1
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, ← Nat.cast_sum] at h₃
  simp only [Int.ModEq, nsmul_eq_mul] at h₃ ⊢
  omega

/-- The squared norms in `√8 Λ` are multiples of `16`, and at least `32`. -/
private theorem normSq_leechInt {x : Fin 24 → ℤ} (hx : x ∈ leechInt) :
    16 ∣ ∑ i, x i ^ 2 ∧ (x ≠ 0 → 32 ≤ ∑ i, x i ^ 2) := by
  obtain ⟨ε, c, z, hε, hc, e, hz⟩ := exists_form hx
  obtain ⟨h4, h8⟩ := golay_weight hc
  have hv (i) : ((c i).val : ℤ) = 0 ∨ ((c i).val : ℤ) = 1 := by have := (c i).val_lt; omega
  have key : ∑ i, x i ^ 2 = 24 * ε + (4 + 4 * ε) * (∑ i, (c i).val : ℕ) + 8 * ε * ∑ i, z i +
      16 * ∑ i, ((c i).val * z i + z i ^ 2) := by
    have : 24 * ε = ∑ _i : Fin 24, ε := by simp
    simp only [this, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e]
    rcases hε with rfl | rfl <;> rcases hv i with h | h <;> rw [h] <;> ring
  have h16 : 16 ∣ ∑ i, x i ^ 2 := by
    rw [key]
    rcases hε with rfl | rfl <;> simp only [Int.ModEq] at hz <;> omega
  refine ⟨h16, fun h0 => ?_⟩
  have hp (i) : 0 ≤ ((c i).val * z i + z i ^ 2 : ℤ) := by
    rcases hv i with h | h <;> rw [h]
    · nlinarith [sq_nonneg (z i)]
    · nlinarith [sq_nonneg (2 * z i + 1), Int.one_le_abs (show 2 * z i + 1 ≠ 0 by omega), sq_abs (2 * z i + 1)]
  rcases hε with rfl | rfl
  · by_cases hw : ∑ i, (c i).val = 0
    · have hc0 (i) : (c i).val = 0 := Finset.sum_eq_zero_iff.1 hw i (Finset.mem_univ i)
      have h2 : ∑ i, z i ^ 2 ≡ ∑ i, z i [ZMOD 2] := by
        rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun i _ => ?_
        rw [show z i - z i ^ 2 = -(z i * (z i - 1)) by ring]
        exact (Int.even_mul_pred_self _).two_dvd.neg_right
      have h3 : 0 < ∑ i, x i ^ 2 :=
        have ⟨i, hi⟩ := Function.ne_iff.1 h0
        Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
      simp only [hc0, Nat.cast_zero, zero_mul, zero_add, Finset.sum_const_zero, mul_zero, Int.ModEq] at key h2 hz
      omega
    · have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hp i
      omega
  · have : ∑ _i : Fin 24, (1 : ℤ) ≤ ∑ i, x i ^ 2 := Finset.sum_le_sum fun i _ =>
      (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs (by rw [e]; omega))
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this
    omega

/-- A triangular basis of `√8 Λ`, as the rows of a matrix. -/
private def leechBasis : Matrix (Fin 24) (Fin 24) ℤ := .of fun i j =>
  if i = 0 then (if j = 23 then -3 else 1) else if i.1 < 12 then (if (rowNum i).testBit j then 2 else 0)
  else (if j = i then 4 else 0) + if j = 23 then 4 else 0

private theorem leechBasis_mem (i : Fin 24) : leechBasis i ∈ leechInt := by
  by_cases h0 : i = 0
  · subst h0
    exact ⟨1, fun j => if j = 23 then -2 else 0, by decide, by
      convert golay.zero_mem using 1; decide, by decide⟩
  by_cases h : i.1 < 12
  · refine ⟨0, fun j => if (rowNum i).testBit j then 1 else 0, fun j => ?_, ?_, by revert i; decide +kernel⟩
    · simp [leechBasis, h0, h]
    · convert word_rowNum_mem ⟨i, h⟩ using 1
      ext j
      simp [word]
  · refine ⟨0, fun j => 2 * ((if j = i then 1 else 0) + if j = 23 then 1 else 0), fun j => ?_, ?_,
      by revert i; decide +kernel⟩
    · simp only [leechBasis, Matrix.of_apply, h0, h, ite_false]
      split_ifs <;> rfl
    · convert golay.zero_mem using 1
      ext j
      rw [Int.cast_mul]
      exact mul_eq_zero_of_left rfl _

private theorem det_leechBasis : leechBasis.det = 2 ^ 36 := by
  have : ∀ i j : Fin 24, j.1 < i.1 → leechBasis i j = 0 := fun i j h =>
    ((by decide +kernel : ∀ p : Fin 24 × Fin 24, p.1.1 ≤ p.2.1 ∨ leechBasis p.1 p.2 = 0) (i, j)).resolve_left h.not_ge
  rw [Matrix.det_of_isUpperTriangular fun i j h => this i j h]
  decide +kernel

private theorem inner_scale8 (x y : Fin 24 → ℤ) : inner ℝ (scale8 x) (scale8 y) = (∑ i, x i * y i : ℤ) / 8 := by
  simp [scale8, PiLp.inner_apply, div_mul_div_comm, Finset.sum_div, mul_comm]

private theorem norm_scale8 (x : Fin 24 → ℤ) : ‖scale8 x‖ ^ 2 = (∑ i, x i ^ 2 : ℤ) / 8 := by
  rw [← real_inner_self_eq_norm_sq, inner_scale8]
  simp only [sq]

private theorem isLat_leech : IsDiscreteLattice leech := by
  refine (isLat_span ((EuclideanSpace.basisFun (Fin 24) ℝ).toBasis.isUnitSMul (w := fun _ => (√8)⁻¹)
    fun _ => by simp).linearIndependent).mono (leech_eq.trans_le ?_)
  rintro _ ⟨x, -, rfl⟩
  refine (Module.Basis.mem_span_iff_repr_mem ℤ _ _).2 fun j => ⟨x j, ?_⟩
  simp [scale8, Module.Basis.repr_isUnitSMul, Units.smul_def, mul_div_cancel₀]

/-- PAPER. For the example after Theorem B: the Leech lattice is even. -/
theorem even_leech : ∀ x ∈ leech, ∃ z : ℤ, ‖x‖ ^ 2 = 2 * z := by
  rw [leech_eq]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha⟩ := (normSq_leechInt hx).1
  exact ⟨a, by rw [norm_scale8, ha]; push_cast; ring⟩

private theorem integral_leech : ∀ x ∈ leech, ∀ y ∈ leech, ∃ z : ℤ, inner ℝ x y = (z : ℝ) := by
  intro x hx y hy
  obtain ⟨a, ha⟩ := even_leech x hx
  obtain ⟨b, hb⟩ := even_leech y hy
  obtain ⟨c, hc⟩ := even_leech _ (add_mem hx hy)
  refine ⟨c - a - b, ?_⟩
  rw [norm_add_sq_real, ha, hb] at hc
  push_cast
  linarith

private theorem basis_mem (i : Fin 24) : scale8 (leechBasis i) ∈ leech := leech_eq.ge ⟨_, leechBasis_mem i, rfl⟩

private theorem det_gram_basis : (Matrix.gram ℝ fun i => scale8 (leechBasis i)).det = 1 := by
  have gram_eq : (Matrix.gram ℝ fun i => scale8 (leechBasis i)) =
      (8 : ℝ)⁻¹ • (leechBasis * leechBasis.transpose).map Int.cast := by
    ext i j
    simp [Matrix.gram_apply, inner_scale8, Matrix.mul_apply, div_eq_inv_mul]
  rw [gram_eq, Matrix.det_smul, ← Int.cast_det, Matrix.det_mul, Matrix.det_transpose, det_leechBasis]
  norm_num

/-- The rank is `24` and the determinant at most `1`: the rows of `leechBasis`, divided by `√8`, span a sublattice of
rank `24` and determinant `1`. -/
private theorem rk_covol_leech : latticeRank leech = 24 ∧ covolume leech ≤ 1 := by
  have indep := Matrix.linearIndependent_of_det_gram_ne_zero (det_gram_basis ▸ one_ne_zero)
  have le : Submodule.span ℤ (Set.range fun i => scale8 (leechBasis i)) ≤ leech :=
    Submodule.span_le.2 (Set.range_subset_iff.2 basis_mem)
  have covol_span : covolume (Submodule.span ℤ (Set.range fun i => scale8 (leechBasis i))) = 1 :=
    (pow_eq_one_iff_of_nonneg (isLat_span indep).covol_pos.le two_ne_zero).1
      ((covol_sq_span indep).trans det_gram_basis)
  have rank : latticeRank leech = 24 :=
    le_antisymm (isLat_leech.rk_eq_finrank_linearSpan.trans_le ((Submodule.finrank_le _).trans_eq (by simp)))
      (((isBasis_spannedLattice indep).latticeRank_eq).ge.trans (isLat_leech.rk_mono le))
  exact ⟨rank, covol_span ▸
    isLat_leech.covol_le_of_le le (((isBasis_spannedLattice indep).latticeRank_eq).trans rank.symm)⟩

private theorem leech_ne_bot : leech ≠ ⊥ := mt isLat_leech.rk_eq_zero_iff.2 (by rw [rk_covol_leech.1]; omega)

/-- PAPER. Text after Theorem B: the Leech lattice is a module lattice with `n = 1`, `k = 24`. -/
theorem isModLat_leech : IsModLat 1 24 leech (.neg ℝ) ∧ IsRational leech :=
  ⟨isModLat_neg isLat_leech rk_covol_leech.1, fun x hx y hy =>
    (integral_leech x hx y hy).elim fun z e => ⟨z, by simpa using e⟩⟩

/-- PAPER. For the example after Theorem B: the Leech lattice has determinant `1`. -/
theorem covol_leech : covolume leech = 1 := by
  have one_le := (one_le_ndMin isLat_leech integral_leech).1.trans (ndMin_le_nd leech_ne_bot)
  exact rk_covol_leech.2.antisymm (isLat_leech.nd_pow ▸ one_le_pow₀ (ENNReal.one_le_ofReal.1 one_le))

/-- PAPER. Text after Theorem B: the Leech lattice has `nd_min = 1` and `λ₁ = 2`. -/
theorem ndMin_lam_leech : extendedMinNormalizedDet leech = 1 ∧ successiveMinimum leech 1 = 2 := by
  refine ⟨le_antisymm (by simpa [normalizedDet, covol_leech] using ndMin_le_nd leech_ne_bot)
    (one_le_ndMin isLat_leech integral_leech).1, ?_⟩
  have attained : ‖scale8 (leechBasis 12)‖ = 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_two, norm_scale8, show ∑ i, leechBasis 12 i ^ 2 = 32 by decide +kernel]
    norm_num
  refine (isLeast_lam_one isLat_leech leech_ne_bot).unique
    ⟨⟨_, ⟨basis_mem 12, norm_ne_zero_iff.1 (by simp [attained])⟩, attained⟩, ?_⟩
  rintro _ ⟨v, ⟨mem, ne⟩, rfl⟩
  obtain ⟨x, hx, rfl⟩ := leech_eq.le mem
  have long : (32 : ℝ) ≤ (∑ i, x i ^ 2 : ℤ) := by
    exact_mod_cast (normSq_leechInt hx).2 fun e => ne (by simp [e])
  rw [← sq_le_sq₀ zero_le_two (norm_nonneg _), norm_scale8]
  linarith

/-- PAPER. Text after Theorem B: here `nd_min / γ` is less than `λ₁ / 2` for every `γ > 1`. -/
theorem ndMin_div_lt_leech {γ : ℝ} (hγ : 1 < γ) :
    extendedMinNormalizedDet leech / .ofReal γ < .ofReal (successiveMinimum leech 1 / 2) := by
  rw [ndMin_lam_leech.1, ndMin_lam_leech.2, div_self two_ne_zero, ENNReal.ofReal_one, one_div, ENNReal.inv_lt_one]
  exact ENNReal.one_lt_ofReal.2 hγ

end QL.Text
