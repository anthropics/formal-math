/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Flag.Basic
public import QL.Lattice.Euclid.Dual.Basic
public import QLStatement.Base.Routines.Reduce
import QL.Lattice.Reduce.Gram.Profile
import QL.Lattice.Reduce.LLL.Run
import QL.LinAlg.Euclid.Numbers
import QL.Num.Real.Root
public import QL.Lattice.Reduce.Segments
public import QL.LinAlg.Euclid.Norm
import QL.LinAlg.Integer.Flag

/-! # Size-reduced and LLL-reduced bases [LLL82, Section 1] -/

public section

namespace QL.Euclid

open InnerProductSpace Real Submodule Finset

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k j : ℕ} {b : Fin k → F} {X : Submodule ℤ F} {d : ℝ}

theorem SizeReduced.norm_sq_le (size : SizeReduced b) (i : Fin k) :
    ‖b i‖ ^ 2 ≤ ‖gramSchmidt ℝ b i‖ ^ 2 + 1 / 4 * ∑ j ∈ Finset.Iio i, ‖gramSchmidt ℝ b j‖ ^ 2 := by
  have mem := (isGramSchmidt_innerₗ b i).sub_mem
  have pythagoras := norm_add_sq_real (gramSchmidt ℝ b i) (b i - gramSchmidt ℝ b i)
  rw [inner_gramSchmidtVector_eq_zero mem, add_sub_cancel, mul_zero, add_zero] at pythagoras
  refine pythagoras.trans_le
    (add_le_add_right (norm_sq_le_sum_gramSchmidtVector (by simp [isLowerSet_Iio]) (by simpa) ?_) _)
  simpa +contextual [inner_sub_left, gramSchmidt_orthogonal ℝ b (ne_of_gt _)] using size i

theorem SizeReduced.norm_sq_le_maxGramSchmidtNorm (size : SizeReduced b) (i : Fin k) :
    ‖b i‖ ^ 2 ≤ (k + 3) / 4 * maxGramSchmidtNorm b ^ 2 := by
  refine (size.norm_sq_le i).trans ((add_quarter_sum_le (g := (‖gramSchmidt ℝ b ·‖ ^ 2)) fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_gramSchmidtVector_le_maxGramSchmidtNorm b j) 2).trans ?_)
  gcongr
  exact_mod_cast i.2

/-- P02 Fact 2.1 (a); P03 Fact 1.1 (a): `‖b_i‖ ≤ √n ‖B̃‖`. -/
theorem SizeReduced.norm_le (size : SizeReduced b) (i : Fin k) : ‖b i‖ ≤ √k * maxGramSchmidtNorm b := by
  refine le_of_sq_le_sq ((size.norm_sq_le_maxGramSchmidtNorm i).trans ?_)
    (mul_nonneg (sqrt_nonneg _) (maxGramSchmidtNorm_nonneg b))
  rw [mul_pow, sq_sqrt k.cast_nonneg]
  gcongr
  linarith [(Nat.one_le_cast (α := ℝ)).2 i.pos]

theorem sizeReduced_iff_gram (hb : LinearIndependent ℝ b) : SizeReduced b ↔ IsSizeReduced (Matrix.gram ℝ b) := by
  have pos (j) : 0 < ‖gramSchmidt ℝ b j‖ ^ 2 := pow_pos (norm_pos_iff.2 (gramSchmidt_ne_zero j hb)) 2
  refine forall₂_congr fun i j => ⟨fun h => ?_, fun h lt => ?_⟩
  · obtain lt | le := lt_or_ge j i
    · rw [gsMu_gram lt, abs_div, abs_of_pos (pos j), div_le_iff₀ (pos j)]
      exact h lt
    · simp [gsMu_eq_zero _ le]
  · rwa [gsMu_gram lt, abs_div, abs_of_pos (pos j), div_le_iff₀ (pos j)] at h

/-- Lovász's condition implies Siegel's. -/
theorem IsSiegelReduced.of_gram (hb : LinearIndependent ℝ b) (h : IsLLL (Matrix.gram ℝ b)) : IsSiegelReduced b :=
  ⟨(sizeReduced_iff_gram hb).2 h.size, fun i j e => by
    simpa only [gsSq_gram] using h.gsSq_le_two_mul (gsSq_pos (Matrix.posDef_gram_of_linearIndependent hb)) e⟩

theorem IsDiscreteLattice.exists_isSiegelReduced [FiniteDimensional ℝ F] (h : IsDiscreteLattice X) :
    ∃ b : Fin (latticeRank X) → F, IsBasis b X ∧ IsSiegelReduced b := by
  obtain ⟨b, hb⟩ := exists_isBasis h
  obtain ⟨U, hU, red, -⟩ := exists_isLLL hb.posDef_gram fun i => Finite.le_ciSup _ i
  exact ⟨_, hb.comb hU, .of_gram (hb.comb hU).indep (gramOn_comb_int (innerₗ F) b U ▸ red :)⟩

theorem _root_.QL.IsBasis.exists_lam_le_norm [FiniteDimensional ℝ F] (hb : IsBasis b X) (i : Fin k) :
    ∃ l ≤ i, successiveMinimum X (i + 1) ≤ ‖b l‖ :=
  have ⟨l, hl, le⟩ := exists_max_image (Iic i) (fun l => ‖b l‖) ⟨i, by simp⟩
  ⟨l, by simpa using hl, lam_le_of_linearIndependent i.1.succ_pos (Fintype.card_fin _).ge
    (fun _ => hb.mem _) (hb.take i.2).indep fun m => le _ (by simpa [Fin.le_def] using Nat.le_of_lt_succ m.2)⟩

/-- The lattice of the first `j` vectors has determinant at most `2^(j (j - 1)/4) d^j` if `‖ṽ_i‖ ≤ 2^((j - i)/2) d`
[LLL82, proof of Proposition 1.6]. -/
theorem _root_.QL.IsBasis.covol_flag_le [FiniteDimensional ℝ F] (hb : IsBasis b X) (hd : 0 ≤ d) (hj : j ≤ k)
    (h : ∀ i : Fin k, i.1 < j → ‖gramSchmidt ℝ b i‖ ^ 2 ≤ 2 ^ (j - 1 - i) * d ^ 2) :
    covolume (flag b j) ≤ (2 ^ ((j - 1 : ℝ) / 4) * d) ^ j := by
  refine le_of_sq_le_sq ?_ (by positivity)
  simp only [(hb.take hj).covol_eq, gramSchmidtVector_castLE, ← prod_pow]
  refine (prod_le_of_le_two_pow (fun _ => sq_nonneg _) fun i => h _ i.2).trans_eq ?_
  rw [pow_right_comm, mul_pow _ d, ← Real.rpow_mul_natCast zero_le_two]
  ring_nf

namespace IsSiegelReduced

variable (red : IsSiegelReduced b)
include red

theorem sq_gramSchmidtVector_le {i j : Fin k} (le : i ≤ j) :
    ‖gramSchmidt ℝ b i‖ ^ 2 ≤ 2 ^ ((j : ℕ) - i) * ‖gramSchmidt ℝ b j‖ ^ 2 :=
  le_two_pow_mul_of_succ (g := (‖gramSchmidt ℝ b ·‖ ^ 2)) red.siegel le

/-- P02 Fact 2.1 (a); P03 Fact 1.1 (a): Gram-Schmidt norms of a reduced basis. -/
theorem norm_gramSchmidtVector_le {i j : Fin k} (le : i ≤ j) :
    ‖gramSchmidt ℝ b i‖ ≤ √2 ^ ((j : ℕ) - i) * ‖gramSchmidt ℝ b j‖ :=
  le_sqrt_two_pow_mul (norm_nonneg _) (red.sq_gramSchmidtVector_le le)

/-- In a reduced basis the last Gram-Schmidt norm bounds the others. -/
theorem maxGramSchmidtNorm_le_of_last {r : Fin k} (last : r + 1 = k)
    (le : ‖gramSchmidt ℝ b r‖ ≤ d) {n : ℕ} (hn : k ≤ n) :
    maxGramSchmidtNorm b ≤ √2 ^ (n - 1) * d := by
  have d_nonneg : 0 ≤ d := (norm_nonneg _).trans le
  refine maxGramSchmidtNorm_le (by positivity) fun i =>
    (red.norm_gramSchmidtVector_le (j := r) (Fin.le_def.2 (by omega))).trans ?_
  gcongr √2 ^ ?_ * ?_
  exacts [Real.one_le_sqrt.2 one_le_two, by omega]

theorem add_quarter_sum_le (l : Fin k) :
    ‖gramSchmidt ℝ b l‖ ^ 2 + 1 / 4 * ∑ j ∈ Iio l, ‖gramSchmidt ℝ b j‖ ^ 2 ≤
      2 ^ (l : ℕ) * ‖gramSchmidt ℝ b l‖ ^ 2 :=
  add_quarter_sum_le_two_pow (g := (‖gramSchmidt ℝ b ·‖ ^ 2)) (fun _ => red.sq_gramSchmidtVector_le) (sq_nonneg _)

/-- [LLL82, (1.7)]: `‖b_l‖² ≤ 2^(i-1) ‖b̃_i‖²` for `l ≤ i`, from `‖b_l‖² ≤ ‖b̃_l‖² + ¼ ∑ ‖b̃_j‖² ≤ 2^(l-1) ‖b̃_l‖²`
(P02, after Fact 2.1). -/
theorem norm_sq_le_gramSchmidtVector {l i : Fin k} (le : l ≤ i) :
    ‖b l‖ ^ 2 ≤ 2 ^ (i : ℕ) * ‖gramSchmidt ℝ b i‖ ^ 2 :=
  calc ‖b l‖ ^ 2 ≤ 2 ^ (l : ℕ) * ‖gramSchmidt ℝ b l‖ ^ 2 := (red.size.norm_sq_le l).trans (red.add_quarter_sum_le l)
    _ ≤ 2 ^ (l : ℕ) * (2 ^ ((i : ℕ) - l) * ‖gramSchmidt ℝ b i‖ ^ 2) :=
      by gcongr; exact red.sq_gramSchmidtVector_le le
    _ = _ := by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' le]

variable [FiniteDimensional ℝ F] (hb : IsBasis b X)
include hb

/-- [LLL82, (1.8)], the second inequality; the first is Hadamard's. -/
theorem prod_norm_sq_le : ∏ i, ‖b i‖ ^ 2 ≤ 2 ^ (k * (k - 1) / 2) * covolume X ^ 2 := by
  rw [hb.covol_eq, ← prod_pow]
  exact prod_le_two_pow_mul (fun _ => sq_nonneg _) fun i => red.norm_sq_le_gramSchmidtVector le_rfl

theorem gramSchmidtVector_sq_le_lam (i : Fin k) :
    ‖gramSchmidt ℝ b i‖ ^ 2 ≤ 2 ^ (k - (i + 1)) * successiveMinimum X (i + 1) ^ 2 := by
  obtain ⟨j, hj, le⟩ := hb.exists_gramSchmidtVector_le_lam i
  exact (red.sq_gramSchmidtVector_le hj).trans
    (mul_le_mul (pow_le_pow_right₀ one_le_two (by omega)) (by gcongr) (sq_nonneg _) (by positivity))

/-- [LLL82, (1.12)] -/
theorem norm_sq_le_lam {j : Fin k} {l : ℕ} (lt : j < l) (le : l ≤ k) :
    ‖b j‖ ^ 2 ≤ 2 ^ (k - 1) * successiveMinimum X l ^ 2 := by
  obtain ⟨i, hi, gs_le⟩ := hb.exists_gramSchmidtVector_le_lam j
  grw [red.norm_sq_le_gramSchmidtVector hi, gs_le, lam_mono hb.isLat lt (hb.latticeRank_eq ▸ le)]
  gcongr
  exacts [one_le_two, by omega]

theorem norm_le_lam {j : Fin k} {l : ℕ} (lt : j < l) (le : l ≤ k) :
    ‖b j‖ ≤ 2 ^ ((k - 1 : ℝ) / 2) * successiveMinimum X l := by
  refine le_of_sq_le_sq ((red.norm_sq_le_lam hb lt le).trans_eq ?_) (by positivity)
  rw [mul_pow, rpow_half_sq zero_le_two, ← rpow_natCast, Nat.cast_pred j.pos]

theorem lam_sq_le_gramSchmidtVector {l : ℕ} {i : Fin k} (le : l ≤ i + 1) :
    successiveMinimum X l ^ 2 ≤ 2 ^ (i : ℕ) * ‖gramSchmidt ℝ b i‖ ^ 2 := by
  obtain ⟨j, hj, lam_le⟩ := hb.exists_lam_le_norm i
  grw [lam_mono hb.isLat le (hb.latticeRank_eq ▸ i.2), lam_le, red.norm_sq_le_gramSchmidtVector hj]

/-- P02 Fact 2.1 (a); P03 Fact 1.1 (a): the successive minima, for the index `i + 1`. -/
theorem lam_mem (i : Fin k) :
    (√2 ^ (k - (i + 1)))⁻¹ * ‖gramSchmidt ℝ b i‖ ≤ successiveMinimum X (i + 1) ∧
      (∃ l ≤ i, successiveMinimum X (i + 1) ≤ ‖b l‖) ∧ ∀ l ≤ i, ‖b l‖ ≤ √2 ^ (i : ℕ) * ‖gramSchmidt ℝ b i‖ :=
  ⟨(inv_mul_le_iff₀ (by positivity)).2 (le_sqrt_two_pow_mul (by positivity) (red.gramSchmidtVector_sq_le_lam hb i)),
    hb.exists_lam_le_norm i, fun _ le => le_sqrt_two_pow_mul (norm_nonneg _) (red.norm_sq_le_gramSchmidtVector le)⟩

end IsSiegelReduced

end QL.Euclid
