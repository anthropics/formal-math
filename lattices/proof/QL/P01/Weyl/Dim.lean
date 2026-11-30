/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Three.Weyl
import QL.P01.Weyl.Tab
import QL.P01.Weyl.Standard
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.Harmonic.Bounds
import QL.P01.Shape.Dominance
import QL.P01.Weyl.Word
import QL.Num.Logs.Basic

/-! # The dimension of `V_ν`: the numbers `𝖽(ν)`, Schur polynomials, Weyl's formula -/

public section

namespace QL

/-! ## The numbers `𝖽(ν)`, `Π_S(μ)` and `Π(P)` (Fact 20.2, Lemma 20.12, Lemma 20.13) -/

section Potential

open Finset

variable {δ l : ℕ} {c : Fin l → ℕ}

/-- The number of pairs `a < b`. -/
theorem sum_card_Ioi (δ : ℕ) : ∑ a : Fin δ, #(Ioi a) = δ * (δ - 1) / 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (δ - 1 - ·), sum_range_reflect (fun i => i), sum_range_id]

theorem pow_pairs_le_rpow {x : ℝ} (hx : 1 ≤ x) (δ : ℕ) : x ^ (δ * (δ - 1) / 2) ≤ x ^ (δ ^ 2 / 2 : ℝ) := by logs

namespace Shape

theorem sub_le_dd (ν : Shape δ) {a b : Fin δ} (h : a ≤ b) : (b : ℤ) - a ≤ ν.dd a b := by
  have := ν.antitone h
  unfold dd; omega

theorem dd_pos (ν : Shape δ) {a b : Fin δ} (h : a < b) : 0 < ν.dd a b := by
  have := ν.sub_le_dd h.le
  omega

@[sign] theorem ddProd_pos (ν : Shape δ) : 0 < ν.ddProd :=
  prod_pos fun _ _ => prod_pos fun _ hb => ν.dd_pos (mem_Ioi.1 hb)

/-- Fact 20.2 (Dimension), third bound: `𝖽(ν) ≤ (ν_1 + δ - 1)^(δ(δ-1)/2)`. -/
theorem ddProd_le (ν : Shape δ) : ν.ddProd ≤ ((ν.cols : ℤ) + δ - 1) ^ (δ * (δ - 1) / 2) := by
  rw [← sum_card_Ioi, ← prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun a _ => prod_nonneg fun _ hb => (ν.dd_pos (mem_Ioi.1 hb)).le) fun a _ => ?_
  rw [← prod_const]
  refine prod_le_prod₀ (fun _ hb => (ν.dd_pos (mem_Ioi.1 hb)).le) fun b _ => ?_
  have := ν.le_cols a
  have := b.2
  unfold dd; omega

/-- PAPER. After Lemma 20.12: for the pairs `a < b` in the product we have `μ_a > μ_b`, as `μ' = μ + ε_S` is a shape; so
`𝖽_ab(μ) ≥ b - a + 1`. -/
theorem le_dd_of_antitone {μ : Shape δ} {S : Finset (Fin δ)} (h : Antitone (⇑μ + indicatorVector S)) {a b : Fin δ}
    (hab : a < b) (ha : a ∉ S) (hb : b ∈ S) : μ b < μ a ∧ (b : ℤ) - a + 1 ≤ μ.dd a b := by
  have rows : μ b < μ a := by simpa [indicatorVector, ha, hb, Nat.succ_le_iff] using h hab.le
  exact ⟨rows, by unfold dd; omega⟩

private theorem dd_sub_one_pos {μ : Shape δ} {S : Finset (Fin δ)} (h : Antitone (⇑μ + indicatorVector S)) {a b : Fin δ}
    (hab : a < b) (ha : a ∉ S) (hb : b ∈ S) : (0 : ℚ) < μ.dd a b - 1 := by
  have := (le_dd_of_antitone h hab ha hb).2
  exact_mod_cast (by omega : 0 < μ.dd a b - 1)

theorem one_le_pieriNorm {μ : Shape δ} {S : Finset (Fin δ)} (h : Antitone (⇑μ + indicatorVector S)) :
    1 ≤ μ.pieriNorm S :=
  one_le_prod₀ fun _ ha => one_le_prod₀ fun _ hb =>
    (one_le_div (dd_sub_one_pos h (mem_filter.1 hb).2 (mem_compl.1 ha) (mem_filter.1 hb).1)).2 (by linarith)

/-- `𝖽_a(μ) = ∏_(b > a) 𝖽_ab(μ)`. -/
private def ddRow (μ : Shape δ) (a : Fin δ) : ℤ := ∏ b ∈ Ioi a, μ.dd a b

/-- Proof of 20.13: `𝖽_a(μ) ≥ 1`. -/
private theorem one_le_ddRow (μ : Shape δ) (a : Fin δ) : 1 ≤ μ.ddRow a :=
  prod_pos fun _ hb => μ.dd_pos (mem_Ioi.1 hb)

/-- Proof of 20.13: `𝖽_1(μ) ≥ … ≥ 𝖽_δ(μ) = 1`, as `𝖽_ab(μ) ≥ 𝖽_(a+1,b)(μ)` for `b > a + 1`, and `𝖽_(a,a+1)(μ) ≥ 1`. -/
private theorem antitone_ddRow (μ : Shape δ) : Antitone μ.ddRow ∧ ∀ a, IsMax a → μ.ddRow a = 1 := by
  refine ⟨(antitone_iff_forall_covBy _).2 fun a a' next => ?_,
    fun a last => by rw [ddRow, Ioi_eq_empty.2 last, prod_empty]⟩
  have later (b) : μ.dd a' b ≤ μ.dd a b := by
    have rows : μ a' ≤ μ a := μ.antitone next.le
    have order : a < a' := next.lt
    unfold dd; omega
  have first : 1 ≤ μ.dd a a' := μ.dd_pos next.lt
  have split : Ioi a = insert a' (Ioi a') := by rw [Ioi_insert, ← coe_inj, coe_Ioi, coe_Ici, next.Ioi_eq]
  calc μ.ddRow a' ≤ ∏ b ∈ Ioi a', μ.dd a b :=
        prod_le_prod₀ (fun _ hb => (μ.dd_pos (mem_Ioi.1 hb)).le) fun b _ => later b
    _ ≤ μ.dd a a' * ∏ b ∈ Ioi a', μ.dd a b :=
        le_mul_of_one_le_left (prod_nonneg fun _ hb => (μ.dd_pos (next.lt.trans (mem_Ioi.1 hb))).le) first
    _ = μ.ddRow a := by rw [ddRow, split, prod_insert notMem_Ioi_self]

/-- `Ψ_S(μ) = ∏_(a ∉ S) 𝖽_a(μ)`. -/
private def psi (μ : Shape δ) (S : Finset (Fin δ)) : ℤ := ∏ a ∈ Sᶜ, μ.ddRow a

/-- Proof of 20.13: `Ψ ≥ 1`. -/
private theorem one_le_psi (μ : Shape δ) (S : Finset (Fin δ)) : 1 ≤ μ.psi S :=
  one_le_prod₀ fun a _ => μ.one_le_ddRow a

/-- Proof of 20.13: `Π_S(μ) = Ψ_S(μ) / Ψ_S(μ + ε_S)`, because for `a ∉ S` the number `𝖽_ab(μ + ε_S)` is `𝖽_ab(μ) - 1` if
`b ∈ S`, and `𝖽_ab(μ)` otherwise. -/
private theorem pieriNorm_mul_psi {μ : Shape δ} {S : Finset (Fin δ)} (h : Antitone (⇑μ + indicatorVector S)) :
    μ.pieriNorm S * (μ.addVec (indicatorVector S)).psi S = μ.psi S := by
  simp only [pieriNorm, psi, ddRow, Int.cast_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun a ha => ?_
  rw [show S.filter (a < ·) = (Ioi a).filter (· ∈ S) by ext; simp [and_comm], prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun b hb => ?_
  have because : (μ.addVec (indicatorVector S)).dd a b = μ.dd a b - indicatorVector S b := by
    simp only [dd, coe_addVec h, Pi.add_apply, indicatorVector, mem_compl.1 ha]
    push_cast
    ring
  rw [because, indicatorVector]
  split_ifs with hS
  · simpa using div_mul_cancel₀ _ (dd_sub_one_pos h (mem_Ioi.1 hb) (mem_compl.1 ha) hS).ne'
  · simp

/-- Proof of 20.13: if `S' ≤ S`, then `#(S' ∩ [g]) ≥ #(S ∩ [g])` for all `g`; thus the complement of `S'` has at most as
many elements as that of `S`, and its `j`-th element is at least the `j`-th element of the complement of `S`. -/
private theorem colLE_compl {S' S : Finset (Fin δ)} (h : ColLE S' S) : ColLE Sᶜ S'ᶜ := colLE_iff_psum.2 fun g => by
  have total (T : Finset (Fin δ)) : psum (indicatorVector T) g + psum (indicatorVector Tᶜ) g = psum (δ := δ) 1 g := by
    rw [← psum_add]
    exact congrArg (psum · g) (funext fun a => by by_cases ha : a ∈ T <;> simp [indicatorVector, ha])
  have more : psum (indicatorVector S) g ≤ psum (indicatorVector S') g := colLE_iff_psum.1 h g
  have same := (total S).trans (total S').symm
  omega

/-- Proof of 20.13: if `S' ≤ S`, then `Ψ_S'(μ) ≤ Ψ_S(μ)`. -/
private theorem psi_le_psi (μ : Shape δ) {S' S : Finset (Fin δ)} (h : ColLE S' S) : μ.psi S' ≤ μ.psi S := by
  obtain ⟨fewer, later⟩ := colLE_compl h
  have nonneg (a) : 0 ≤ μ.ddRow a := zero_le_one.trans (μ.one_le_ddRow a)
  calc ∏ a ∈ S'ᶜ, μ.ddRow a = ∏ k, μ.ddRow (S'ᶜ.orderEmbOfFin rfl k) := by
        conv_lhs => rw [← S'ᶜ.map_orderEmbOfFin_univ rfl, prod_map]
        rfl
    _ ≤ ∏ a ∈ univ.map ((Fin.castLEEmb fewer).trans (Sᶜ.orderEmbOfFin rfl).toEmbedding), μ.ddRow a := by
        rw [prod_map]
        exact prod_le_prod₀ (fun _ _ => nonneg _) fun k _ => μ.antitone_ddRow.1 (later k)
    _ ≤ _ := prod_le_prod_of_subset_of_one_le₀ (fun a ha => by
          obtain ⟨k, -, rfl⟩ := mem_map.1 ha
          exact Sᶜ.orderEmbOfFin_mem rfl _) (fun _ _ => nonneg _) fun _ _ _ => μ.one_le_ddRow _

/-- Distinct numbers in `[1, δ]` have reciprocals of sum at most `1 + log δ`. -/
private theorem sum_inv_le (T : Finset (Fin δ)) (g : Fin δ → ℕ) (hg : Set.InjOn g T) (h : ∀ a ∈ T, g a ∈ Icc 1 δ) :
    ∑ a ∈ T, ((g a : ℝ))⁻¹ ≤ 1 + Real.log δ := by
  refine le_trans ?_ (harmonic_le_one_add_log δ)
  rw [harmonic_eq_sum_Icc, ← sum_image (f := fun n : ℕ => (n : ℝ)⁻¹) hg]
  push_cast
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 h) fun _ _ _ => by positivity

section
variable {μ : Shape δ} {S : Finset (Fin δ)} (h : Antitone (⇑μ + indicatorVector S))
include h

/-- Proof of 20.13: the logarithm of a factor of `Π_S(μ)` is at most `1 / (𝖽_ab(μ) - 1) ≤ 1 / (b - a)`. -/
private theorem log_factor_le {a b : Fin δ} (hab : a < b) (ha : a ∉ S) (hb : b ∈ S) :
    Real.log (μ.dd a b / (μ.dd a b - 1)) ≤ ((b - a : ℕ) : ℝ)⁻¹ := by
  have gap : (0 : ℝ) < (b - a : ℕ) := mod_cast Nat.sub_pos_of_lt hab
  have le : ((b - a : ℕ) : ℝ) ≤ μ.dd a b - 1 := by
    have := (le_dd_of_antitone h hab ha hb).2
    exact_mod_cast (by omega : ((b - a : ℕ) : ℤ) ≤ μ.dd a b - 1)
  calc Real.log (μ.dd a b / (μ.dd a b - 1)) ≤ μ.dd a b / (μ.dd a b - 1) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
    _ = 1 / (μ.dd a b - 1) := by rw [div_sub_one (gap.trans_le le).ne', sub_sub_cancel]
    _ ≤ _ := (one_div _).trans_le (inv_anti₀ gap le)

/-- Proof of 20.13: `log Π_S(μ) ≤ min {#S, δ - #S} (1 + log δ)`. -/
private theorem log_pieriNorm_le : Real.log (μ.pieriNorm S) ≤ (1 + Real.log δ) * (min #S (δ - #S) : ℕ) := by
  have factors : Real.log (μ.pieriNorm S) ≤ ∑ a ∈ Sᶜ, ∑ b ∈ S with a < b, ((b - a : ℕ) : ℝ)⁻¹ := by
    have pos {a b : Fin δ} (ha : a ∈ Sᶜ) (hb : b ∈ S.filter (a < ·)) : (0 : ℝ) < μ.dd a b / (μ.dd a b - 1) :=
      div_pos (mod_cast μ.dd_pos (mem_filter.1 hb).2)
        (mod_cast dd_sub_one_pos h (mem_filter.1 hb).2 (mem_compl.1 ha) (mem_filter.1 hb).1)
    rw [pieriNorm]
    push_cast
    rw [Real.log_prod fun a ha => (prod_pos fun b hb => pos ha hb).ne']
    refine sum_le_sum fun a ha => ?_
    rw [Real.log_prod fun b hb => (pos ha hb).ne']
    exact sum_le_sum fun b hb => log_factor_le h (mem_filter.1 hb).2 (mem_compl.1 ha) (mem_filter.1 hb).1
  have overA (b : Fin δ) : ∑ a ∈ Sᶜ with a < b, ((b - a : ℕ) : ℝ)⁻¹ ≤ 1 + Real.log δ := by
    refine sum_inv_le _ _ (fun a ha a' ha' e => ?_) fun a ha => ?_ <;>
      simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_Icc, Fin.lt_def, Fin.ext_iff] at * <;> omega
  have overB (a : Fin δ) : ∑ b ∈ S with a < b, ((b - a : ℕ) : ℝ)⁻¹ ≤ 1 + Real.log δ := by
    refine sum_inv_le _ _ (fun b hb b' hb' e => ?_) fun b hb => ?_ <;>
      simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_Icc, Fin.lt_def, Fin.ext_iff] at * <;> omega
  rw [mul_comm, ← nsmul_eq_mul]
  rcases le_total #S (δ - #S) with hm | hm
  · rw [sum_comm' (t' := S) (s' := fun b => Sᶜ.filter (· < b)) (by simp; tauto)] at factors
    rw [min_eq_left hm]
    exact factors.trans (sum_le_card_nsmul _ _ _ fun b _ => overA b)
  · rw [min_eq_right hm, show δ - #S = #Sᶜ by simp [card_compl]]
    exact factors.trans (sum_le_card_nsmul _ _ _ fun a _ => overB a)

end

theorem pathNorm_succ {c : Fin (l + 1) → ℕ} {ν : Shape δ} {P : Word δ c} (h : P.Dominant ν) :
    ν.pathNorm P = ν.pieriNorm (P 0).1 *
      (ν.addVec (indicatorVector (P 0).1)).pathNorm (c := Fin.tail c) fun j => P j.succ := by
  unfold pathNorm
  rw [Fin.prod_univ_succ]
  refine congrArg₂ (· * ·) (congrArg (pieriNorm · _) ?_) ?_
  · ext a
    rw [Fin.val_zero, coe_addVec (h.2 _ (Nat.zero_le _))]
    simp
  · refine prod_congr rfl fun i _ => congrArg (pieriNorm · _) (DFunLike.coe_injective ?_)
    rw [coe_addVec (h.2 _ i.succ.2.le), coe_addVec (h.tail.2.2 _ i.2.le), coe_addVec h.tail.1, Fin.val_succ,
      Word.pwt_succ_tail, add_assoc]

/-- Every step of a `ν`-dominant tableau adds a vertical strip. -/
theorem antitone_addVec_pwt {ν : Shape δ} {P : Word δ c} (h : P.Dominant ν) (i : Fin l) :
    Antitone (⇑(ν.addVec (P.pwt i)) + indicatorVector (P i).1) := by
  rw [coe_addVec (h.2 _ i.2.le), add_assoc, ← Word.pwt_succ]
  exact h.2 _ i.2

theorem one_le_pathNorm {ν : Shape δ} {P : Word δ c} (h : P.Dominant ν) : 1 ≤ ν.pathNorm P :=
  one_le_prod₀ fun i _ => one_le_pieriNorm (antitone_addVec_pwt h i)

/-- Proof of 20.13, the display: `Π(P) = ∏_i Ψ_(P_i)(ν^(i-1)) / Ψ_(P_i)(ν^(i))`, which is
`Ψ_(P_1)(ν) / Ψ_(P_l)(ν^(l)) · ∏_(i < l) Ψ_(P_(i+1))(ν^(i)) / Ψ_(P_i)(ν^(i))`, is at most `Ψ_(P_1)(ν)`. -/
private theorem pathNorm_le_psi {c : Fin (l + 1) → ℕ} (hc : Monotone c) {ν : Shape δ} {P : Word δ c}
    (h : P.Dominant ν) : ν.pathNorm P ≤ ν.psi (P 0).1 := by
  let Ψ (k : ℕ) (i : Fin (l + 1)) : ℚ := (ν.addVec (P.pwt k)).psi (P i).1
  have one_le (k i) : 1 ≤ Ψ k i := Int.cast_one.ge.trans (Int.cast_le.2 (one_le_psi ..))
  have pos (k i) : 0 < Ψ k i := one_pos.trans_le (one_le k i)
  have start : ν.addVec (P.pwt 0) = ν := DFunLike.coe_injective (by rw [coe_addVec (h.2 _ (Nat.zero_le _))]; simp)
  calc ν.pathNorm P = ∏ i : Fin (l + 1), Ψ i i / Ψ (i + 1) i := prod_congr rfl fun i _ => by
        have next : (ν.addVec (P.pwt i)).addVec (indicatorVector (P i).1) = ν.addVec (P.pwt (i + 1)) :=
          DFunLike.coe_injective (by
          rw [coe_addVec (antitone_addVec_pwt h i), coe_addVec (h.2 _ i.2.le), coe_addVec (h.2 _ i.2), add_assoc,
            ← Word.pwt_succ])
        have quotient := pieriNorm_mul_psi (antitone_addVec_pwt h i)
        rw [next] at quotient
        exact eq_div_of_mul_eq (pos _ _).ne' quotient
    _ = Ψ 0 0 / Ψ (l + 1) (Fin.last l) * ∏ i : Fin l, Ψ (i + 1) i.succ / Ψ (i + 1) i.castSucc := by
        rw [prod_div_distrib, prod_div_distrib, Fin.prod_univ_succ, Fin.prod_univ_castSucc fun i => Ψ (i + 1) i,
          div_mul_div_comm, mul_comm (Ψ (l + 1) _)]
        rfl
    _ ≤ Ψ 0 0 := (mul_le_of_le_one_right (div_pos (pos _ _) (pos _ _)).le
        (prod_le_one₀ (fun _ _ => (div_pos (pos _ _) (pos _ _)).le) fun i _ => (div_le_one (pos _ _)).2
          (Int.cast_le.2 (psi_le_psi _ (h.1.colLE hc i.castSucc_le_succ))))).trans
        (div_le_self (pos _ _).le (one_le _ _))
    _ = _ := by simp only [Ψ, start]

/-- Proof of 20.13: the first bound, as `Ψ_(P_1)(ν) ≤ 𝖽(ν)`. -/
private theorem pathNorm_le (hc : Monotone c) {ν : Shape δ} {P : Word δ c} (h : P.Dominant ν) :
    ν.pathNorm P ≤ ν.ddProd := by
  cases l with
  | zero => simpa [pathNorm] using (Int.cast_le (R := ℚ)).2 (Int.add_one_le_of_lt ν.ddProd_pos)
  | succ l => exact (pathNorm_le_psi hc h).trans (Int.cast_le.2 (prod_le_prod_of_subset_of_one_le₀ (subset_univ _)
      (fun a _ => zero_le_one.trans (ν.one_le_ddRow a)) fun a _ _ => ν.one_le_ddRow a))

/-- Proof of 20.13: the second bound follows, as `#P_i = c_i`. -/
private theorem log_pathNorm_le {ν : Shape δ} {P : Word δ c} (h : P.Dominant ν) :
    Real.log (ν.pathNorm P) ≤ (1 + Real.log δ) * ∑ i, (min (c i) (δ - c i) : ℕ) := by
  rw [pathNorm, Rat.cast_prod, Nat.cast_sum, mul_sum, Real.log_prod fun i _ => by
    exact_mod_cast (zero_lt_one.trans_le (one_le_pieriNorm (antitone_addVec_pwt h i))).ne']
  exact sum_le_sum fun i _ => by simpa only [IndexSubset.card] using log_pieriNorm_le (antitone_addVec_pwt h i)

/-- PAPER. Lemma 20.13: `Π(P) ≤ 𝖽(ν)` and `log Π(P) ≤ (1 + log δ) ∑_i min {c_i, δ - c_i}` for a `ν`-dominant tableau `P`
of a shape `ν'` with the column lengths `c_i`. -/
theorem potential {ν ν' : Shape δ} {P : Tab ν'} (h : Word.Dominant ν P) : ν.pathNorm P ≤ ν.ddProd ∧
    Real.log (ν.pathNorm P) ≤ (1 + Real.log δ) * ∑ i, (min (ν'.len i) (δ - ν'.len i) : ℕ) :=
  ⟨pathNorm_le ν'.monotone_len h, log_pathNorm_le h⟩

end Shape

end Potential

/-! ## Schur polynomials and Stembridge's form of the Littlewood-Richardson rule (Fact 20.8)

The proof peels off the rightmost column. `belowSum c C` is the sum of `x^σ(T)` over the tableaux that can stand to the
left of a column `C`; it is symmetric in `x_k`, `x_(k+1)` if `k ∉ C`, which cancels the tableaux that are not
dominant. -/

section Schur

open Matrix Finset

variable {δ l : ℕ} {c : Fin l → ℕ} {R : Type*} [CommRing R]

/-- The monomial `x^σ`. -/
private def mon (σ : Fin δ → ℕ) (x : Fin δ → R) : R := ∏ a, x a ^ σ a

private theorem mon_add (σ τ : Fin δ → ℕ) (x : Fin δ → R) : mon (σ + τ) x = mon σ x * mon τ x := by
  simp only [mon, Pi.add_apply, pow_add, prod_mul_distrib]

private theorem mon_swap (σ : Fin δ → ℕ) (x : Fin δ → R) (k k' : Fin δ) :
    mon σ (x ∘ Equiv.swap k k') = mon (σ ∘ Equiv.swap k k') x :=
  Fintype.prod_equiv (Equiv.swap k k') _ _ fun a => by simp

private theorem mon_swap_of_eq {σ : Fin δ → ℕ} {k k' : Fin δ} (h : σ k = σ k') (x : Fin δ → R) :
    mon σ (x ∘ Equiv.swap k k') = mon σ x := by
  rw [mon_swap, show σ ∘ Equiv.swap k k' = σ from funext (Equiv.apply_swap_eq_self h)]

/-- A word from its first column and the other columns. -/
private def Word.cons {c : Fin (l + 1) → ℕ} (B : IndexSubset δ (c 0)) (T : Word δ (Fin.tail c)) : Word δ c :=
  Fin.cons B T

private theorem sum_cons {c : Fin (l + 1) → ℕ} (f : Word δ c → R) :
    ∑ T, f T = ∑ B, ∑ T, f (Word.cons B T) := by
  rw [← Fintype.sum_prod_type', ← (Word.consEquiv c).symm.sum_comp]
  rfl

private theorem wt_cons {c : Fin (l + 1) → ℕ} (B : IndexSubset δ (c 0)) (T : Word δ (Fin.tail c)) :
    (Word.cons B T).wt = indicatorVector B.1 + T.wt := Fin.sum_univ_succ _

/-- The tableau is semistandard and stays so when the column `C` is put to its right. -/
private def Below (C : Finset (Fin δ)) (T : Word δ c) : Prop :=
  (∀ i j : Fin l, i.1 + 1 = j.1 → ColLE (T j).1 (T i).1) ∧ ∀ i : Fin l, i.1 = 0 → ColLE (T i).1 C

private instance (C : Finset (Fin δ)) : DecidablePred (Below (c := c) C) := fun T => inferInstanceAs (Decidable
  ((∀ i j : Fin l, i.1 + 1 = j.1 → ColLE (T j).1 (T i).1) ∧ ∀ i : Fin l, i.1 = 0 → ColLE (T i).1 C))

private theorem below_empty (hc : Monotone c) {T : Word δ c} : Below ∅ T ↔ T.Semistandard :=
  (and_iff_left fun _ _ => ⟨Nat.zero_le _, fun k => k.elim0⟩).trans (Word.semistandard_iff_colLE hc).symm

private theorem below_cons {c : Fin (l + 1) → ℕ} {C : Finset (Fin δ)} {B : IndexSubset δ (c 0)}
    {T : Word δ (Fin.tail c)} :
    Below C (Word.cons B T) ↔ ColLE B.1 C ∧ Below B.1 T := by
  simp only [Below, Fin.forall_fin_succ, Fin.val_succ, Fin.val_zero, Nat.add_right_cancel_iff,
    Nat.succ_ne_zero, false_imp_iff, implies_true, true_and, and_true, true_imp_iff, eq_comm (a := 0)]
  exact ⟨fun h => ⟨h.2, h.1.2, h.1.1⟩, fun h => ⟨⟨h.2.2, h.2.1⟩, h.1⟩⟩

variable (c) in
/-- The sum of `x^σ(T)` over the tableaux that can stand to the left of the column `C`. -/
private def belowSum (C : Finset (Fin δ)) (x : Fin δ → R) : R := ∑ T : Word δ c with Below C T, mon T.wt x

private theorem belowSum_zero (c : Fin 0 → ℕ) (C : Finset (Fin δ)) (x : Fin δ → R) : belowSum c C x = 1 := by
  simp [belowSum, Below, Word.wt, mon]

private theorem belowSum_succ (c : Fin (l + 1) → ℕ) (C : Finset (Fin δ)) (x : Fin δ → R) :
    belowSum c C x = ∑ B : IndexSubset δ (c 0) with ColLE B.1 C,
      mon (indicatorVector B.1) x * belowSum (Fin.tail c) B.1 x := by
  simp only [belowSum, sum_filter, sum_cons, below_cons, wt_cons, mon_add, mul_sum, ite_and, sum_ite_irrel, mul_ite,
    mul_zero, sum_const_zero]

section Swap

variable {k k' : Fin δ} (hk : k.1 + 1 = k'.1)

/-- The set with `k` and `k'` exchanged. -/
private def swapSet (k k' : Fin δ) (B : Finset (Fin δ)) : Finset (Fin δ) := B.map (Equiv.swap k k').toEmbedding

private theorem mem_swapSet {B : Finset (Fin δ)} {a : Fin δ} : a ∈ swapSet k k' B ↔ Equiv.swap k k' a ∈ B := by
  simp [swapSet, mem_map_equiv]

private theorem eps_swapSet (B : Finset (Fin δ)) :
    indicatorVector (swapSet k k' B) = indicatorVector B ∘ Equiv.swap k k' := by
  ext a
  simp only [indicatorVector, mem_swapSet, Function.comp_apply]

private theorem swapSet_swapSet (B : Finset (Fin δ)) : swapSet k k' (swapSet k k' B) = B := by
  ext a
  simp [mem_swapSet]

private theorem swapSet_eq {B : Finset (Fin δ)} (h : k ∈ B ↔ k' ∈ B) : swapSet k k' B = B := by
  ext a
  rw [mem_swapSet]
  exact (Equiv.apply_swap_eq_self (v := (· ∈ B)) (propext h) a).to_iff

include hk

private theorem psum_swap (σ : Fin δ → ℕ) {g : ℕ} (hg : g ≠ k') : psum (σ ∘ Equiv.swap k k') g = psum σ g :=
  sum_equiv (Equiv.swap k k') (fun a => by grind) fun _ _ => rfl

private theorem psum_steps (σ : Fin δ → ℕ) :
    psum σ k' = psum σ k + σ k ∧ psum σ (k' + 1) = psum σ k + σ k + σ k' := by
  rw [psum_succ, ← hk, psum_succ, hk]
  simp

private theorem colLE_swapSet_left {B C : Finset (Fin δ)} (hC : k ∈ C → k' ∈ C) (h : ColLE B C) :
    ColLE (swapSet k k' B) C := by
  rw [colLE_iff_psum] at h ⊢
  intro g
  rw [eps_swapSet]
  by_cases hg : g = k'
  · have h₁ := h k
    have h₂ := h (k' + 1)
    rw [(psum_steps hk _).2, (psum_steps hk _).2] at h₂
    rw [hg, (psum_steps hk _).1, (psum_steps hk _).1, psum_swap hk _ (by omega)]
    simp only [Function.comp_apply, Equiv.swap_apply_left]
    grind [indicatorVector]
  · exact (h g).trans_eq (psum_swap hk _ hg).symm

private theorem colLE_swapSet {B : Finset (Fin δ)} (hB : k ∈ B) : ColLE B (swapSet k k' B) := by
  rw [colLE_iff_psum, eps_swapSet]
  intro g
  by_cases hg : g = k'
  · rw [hg, (psum_steps hk _).1, (psum_steps hk _).1, psum_swap hk _ (by omega)]
    grind [indicatorVector]
  · exact (psum_swap hk _ hg).le

private theorem mem_of_colLE_swapSet {B D : Finset (Fin δ)} (hB : k ∈ B) (h : ColLE D (swapSet k k' B))
    (h' : ¬ColLE D B) : k ∉ D ∧ k' ∈ D := by
  rw [colLE_iff_psum, eps_swapSet] at h
  obtain ⟨g, hg⟩ := not_forall.1 (mt colLE_iff_psum.2 h')
  obtain rfl : g = k' := by_contra fun e => hg (psum_swap hk _ e ▸ h g)
  have h₁ := h k
  have h₂ := h (k' + 1)
  rw [psum_swap hk _ (by omega)] at h₁ h₂
  rw [(psum_steps hk _).2, (psum_steps hk _).2] at h₂
  rw [(psum_steps hk _).1, (psum_steps hk _).1] at hg
  grind [indicatorVector]

/-- The sum `belowSum c C` is symmetric in `x_k`, `x_(k+1)` unless `k ∈ C` and `k + 1 ∉ C`. For such a set `B`, the
difference from the sum for the exchanged set becomes symmetric after multiplication by `x^B`. -/
private theorem belowSum_swap (c : Fin l → ℕ) (x : Fin δ → R) :
    (∀ C, (k ∈ C → k' ∈ C) → belowSum c C (x ∘ Equiv.swap k k') = belowSum c C x) ∧ ∀ B, k ∈ B → k' ∉ B →
      mon (indicatorVector B) (x ∘ Equiv.swap k k') *
        (belowSum c (swapSet k k' B) (x ∘ Equiv.swap k k') - belowSum c B (x ∘ Equiv.swap k k')) =
      mon (indicatorVector B) x * (belowSum c (swapSet k k' B) x - belowSum c B x) := by
  induction l with
  | zero => simp [belowSum_zero]
  | succ l ih =>
    obtain ⟨h₁, h₂⟩ := ih (Fin.tail c)
    refine ⟨fun C hC => ?_, fun B hB hB' => ?_⟩
    · let u (B : Finset (Fin δ)) : R :=
        mon (indicatorVector B) (x ∘ Equiv.swap k k') * belowSum (Fin.tail c) B (x ∘ Equiv.swap k k') -
          mon (indicatorVector B) x * belowSum (Fin.tail c) B x
      have u₀ {B} (h : k ∈ B ↔ k' ∈ B) : u B = 0 := by
        simp only [u]
        rw [h₁ B h.1, mon_swap_of_eq (by simp [indicatorVector, h]), sub_self]
      have u₁ {B} (h : k ∈ B) (h' : k' ∉ B) : u B + u (swapSet k k' B) = 0 := by
        have e := h₂ B h h'
        have e' := h₁ (swapSet k k' B) (by simp [mem_swapSet, h])
        simp only [u, e', mon_swap, ← eps_swapSet, swapSet_swapSet] at e ⊢
        linear_combination -e
      rw [belowSum_succ, belowSum_succ, ← sub_eq_zero, ← sum_sub_distrib]
      refine sum_involution (f := fun B : IndexSubset δ (c 0) => u B.1)
        (fun B _ => ⟨swapSet k k' B.1, (card_map _).trans B.2⟩) (fun B _ => ?_) (fun B _ h e => h (u₀ ?_))
        (fun B hB => ?_) fun B _ => Subtype.ext (swapSet_swapSet _)
      · by_cases h : k ∈ B.1 ↔ k' ∈ B.1
        · simp only [swapSet_eq h, u₀ h, add_zero]
        · by_cases h' : k ∈ B.1
          · exact u₁ h' (by tauto)
          · have e := u₁ (B := swapSet k k' B.1) (by simp [mem_swapSet]; tauto) (by simpa [mem_swapSet])
            rwa [swapSet_swapSet, add_comm] at e
      · conv_lhs => rw [← e]
        simp [mem_swapSet]
      · exact mem_filter.2 ⟨mem_univ _, colLE_swapSet_left hk hC (mem_filter.1 hB).2⟩
    · have hs : ({D | ColLE D.1 B} : Finset (IndexSubset δ (c 0))) ⊆
          ({D | ColLE D.1 (swapSet k k' B)} : Finset (IndexSubset δ (c 0))) := fun D => by
        simpa using fun h => h.trans (colLE_swapSet hk hB)
      simp only [belowSum_succ, ← sum_sdiff_eq_sub hs, mul_sum, ← mul_assoc, ← mon_add]
      refine sum_congr rfl fun D hD => ?_
      simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hD
      obtain ⟨hD, hD'⟩ := mem_of_colLE_swapSet hk hB hD.1 hD.2
      rw [h₁ _ fun _ => hD', mon_swap_of_eq (by simp [indicatorVector, *])]

end Swap

/-- The antisymmetrization of a function. -/
private def alt (f : (Fin δ → R) → R) (x : Fin δ → R) : R := ∑ w : Equiv.Perm (Fin δ), Equiv.Perm.sign w • f (x ∘ w)

private theorem alt_eq_zero {f : (Fin δ → R) → R} {k k' : Fin δ} (hk : k ≠ k')
    (h : ∀ y, f (y ∘ Equiv.swap k k') = f y) (x : Fin δ → R) : alt f x = 0 := by
  refine sum_involution (fun w _ => w * Equiv.swap k k') (fun w _ => ?_) (fun w _ _ => by simp [hk]) (by simp)
    fun w _ => Equiv.mul_swap_involutive k k' w
  rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, h]
  simp [hk]

/-- The Schur polynomial `∑_T x^σ(T)`, over the semistandard tableaux with the column lengths `c`. -/
@[expose] def schurPoly (c : Fin l → ℕ) (x : Fin δ → R) : R := ∑ T : Word δ c with T.Semistandard, ∏ a, x a ^ T.wt a

/-- The alternant `a_σ = det (x_a ^ σ_b)`. -/
@[expose] def alternant (σ : Fin δ → ℕ) (x : Fin δ → R) : R := (of fun a b => x a ^ σ b).det

/-- `ρ = (δ - 1, …, 1, 0)`. -/
@[expose] def staircase (δ : ℕ) : Fin δ → ℕ := fun a => a.rev

private theorem belowSum_empty (hc : Monotone c) (x : Fin δ → R) : belowSum c ∅ x = schurPoly c x := by
  simp only [belowSum, below_empty hc, schurPoly, mon]

private theorem alt_mon (σ : Fin δ → ℕ) (x : Fin δ → R) : alt (mon σ) x = alternant σ x := by
  rw [alternant, det_apply]
  rfl

theorem schur_perm (hc : Monotone c) (x : Fin δ → R) (w : Equiv.Perm (Fin δ)) :
    schurPoly c (x ∘ w) = schurPoly c x := by
  cases δ with
  | zero => exact congrArg _ (Subsingleton.elim _ _)
  | succ n =>
    have hw : w ∈ Submonoid.closure _ := Equiv.Perm.mclosure_swap_castSucc_succ n ▸ Submonoid.mem_top w
    induction hw using Submonoid.closure_induction generalizing x with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      simpa only [belowSum_empty hc] using (belowSum_swap (k := i.castSucc) (k' := i.succ) rfl c x).1 ∅ (by simp)
    | one => rfl
    | mul _ _ _ _ h h' => rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, h', h]

/-- Stembridge's cancellation, column by column. -/
private theorem alt_mon_mul_belowSum (c : Fin l → ℕ) {ν : Fin δ → ℕ} (hν : Antitone ν) (C : Finset (Fin δ))
    (x : Fin δ → R) : alt (fun y => mon (ν + staircase δ) y * belowSum c C y) x =
      ∑ P : Word δ c with Below C P ∧ ∀ i ≤ l, Antitone (ν + P.pwt i), alternant (ν + P.wt + staircase δ) x := by
  induction l generalizing ν C with
  | zero => simp [belowSum_zero, alt_mon, Below, Word.wt, hν]
  | succ l ih =>
    have e (B : IndexSubset δ (c 0)) (T : Word δ (Fin.tail c)) : (∀ i ≤ l + 1, Antitone (ν + (Word.cons B T).pwt i)) ↔
        ∀ i ≤ l, Antitone (ν + indicatorVector B.1 + T.pwt i) := by
      rw [← Nat.and_forall_add_one]
      simp only [Word.pwt_succ_tail, Word.pwt_zero, add_zero, hν, implies_true, true_and, add_assoc,
        Nat.add_le_add_iff_right]
      rfl
    have e' : alt (fun y => mon (ν + staircase δ) y * belowSum c C y) x = ∑ B : IndexSubset δ (c 0) with ColLE B.1 C,
        alt (fun y => mon (ν + indicatorVector B.1 + staircase δ) y * belowSum (Fin.tail c) B.1 y) x := by
      simp only [alt, belowSum_succ, mul_sum, smul_sum, ← mul_assoc, ← mon_add, add_right_comm ν]
      exact sum_comm
    simp only [e', sum_filter, sum_cons, below_cons, wt_cons, e, and_assoc, ite_and (ColLE _ _), sum_ite_irrel,
      sum_const_zero, ← add_assoc]
    refine sum_congr rfl fun B _ => if_congr Iff.rfl ?_ rfl
    by_cases h : Antitone (ν + indicatorVector B.1)
    · rw [ih _ h, sum_filter]
    · rw [sum_eq_zero fun T _ => ite_eq_right fun h' => h (by simpa using h'.2 0 l.zero_le)]
      simp only [antitone_iff_forall_covBy, not_forall, Fin.covBy_iff, Nat.covBy_iff_add_one_eq] at h
      obtain ⟨k, k', hk, h⟩ := h
      have := hν (show k ≤ k' by omega)
      have hB : k ∉ B.1 ∧ (ν + indicatorVector B.1 + staircase δ) k = (ν + indicatorVector B.1 + staircase δ) k' := by
        simp only [Pi.add_apply, indicatorVector, staircase, Fin.val_rev] at h ⊢
        grind
      refine alt_eq_zero (k := k) (k' := k') (by omega) (fun y => ?_) x
      rw [mon_swap_of_eq hB.2, (belowSum_swap hk _ y).1 _ fun h => (hB.1 h).elim]

/-- Stembridge's theorem: `a_(ν+ρ) s_ν' = ∑_T a_(ν+σ(T)+ρ)`, over the `ν`-dominant tableaux `T`. -/
theorem alternant_mul_schur (hc : Monotone c) (ν : Shape δ) (x : Fin δ → R) :
    alternant (⇑ν + staircase δ) x * schurPoly c x =
      ∑ P : Word δ c with P.Dominant ν, alternant (⇑ν + P.wt + staircase δ) x := by
  have h := alt_mon_mul_belowSum c ν.antitone ∅ x
  simp only [below_empty hc, alt, belowSum_empty hc, schur_perm hc, ← smul_mul_assoc, ← sum_mul] at h
  rw [← alt_mon]
  exact h

/-- The bialternant formula `a_ρ s_ν = a_(ν+ρ)`. -/
theorem alternant_staircase_mul_schur (ν : Shape δ) (x : Fin δ → R) :
    alternant (staircase δ) x * schurPoly ν.len x = alternant (⇑ν + staircase δ) x := by
  simpa [dominant_zero_iff, filter_eq', wt_top] using alternant_mul_schur ν.monotone_len 0 x

theorem alternant_staircase_ne_zero [IsDomain R] {x : Fin δ → R} (hx : Function.Injective x) :
    alternant (staircase δ) x ≠ 0 := by
  rw [alternant, show (of fun a b => x a ^ staircase δ b) = (vandermonde x).submatrix id Fin.revPerm from rfl,
    det_permute']
  exact mul_ne_zero ((Equiv.Perm.sign Fin.revPerm).isUnit.map (Int.castRingHom R)).ne_zero
    (det_vandermonde_ne_zero_iff.2 hx)

theorem map_schurPoly {R' : Type*} [CommRing R'] (f : R →+* R') (x : Fin δ → R) :
    f (schurPoly c x) = schurPoly c (f ∘ x) := by
  simp [schurPoly]

/-- Stembridge's corollary: `s_ν s_ν' = ∑_T s_(ν+σ(T))`, over the `ν`-dominant tableaux `T`. -/
theorem schur_mul_schur (hc : Monotone c) (ν : Shape δ) (x : Fin δ → R) :
    schurPoly ν.len x * schurPoly c x = ∑ P : Word δ c with P.Dominant ν, schurPoly (ν.addVec P.wt).len x := by
  let X : Fin δ → MvPolynomial (Fin δ) ℤ := MvPolynomial.X
  have h : schurPoly ν.len X * schurPoly c X = ∑ P : Word δ c with P.Dominant ν, schurPoly (ν.addVec P.wt).len X := by
    refine mul_left_cancel₀ (alternant_staircase_ne_zero MvPolynomial.X_injective) ?_
    rw [← mul_assoc, alternant_staircase_mul_schur, alternant_mul_schur hc, mul_sum]
    refine sum_congr rfl fun P hP => ?_
    rw [alternant_staircase_mul_schur, Shape.coe_addVec (mem_filter.1 hP).2.antitone_wt]
  simpa only [map_mul, map_sum, map_schurPoly, X, Function.comp_def, MvPolynomial.eval₂Hom_X'] using
    congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) x) h

theorem schur_one (ν : Shape δ) : schurPoly ν.len (1 : Fin δ → R) = Fintype.card (SST ν) := by
  simp [schurPoly, Fintype.card_subtype]

end Schur

/-! ## Weyl's dimension formula (Fact 20.2 (Dimension)) -/

section Dim

open Finset Nat

variable {δ : ℕ}

open Polynomial in
/-- At `x_a = q^a` the alternant is a Vandermonde determinant; `q^m - q^n = (1 - q) ([n]_q - [m]_q)`. -/
private theorem alternant_X_pow (σ : Fin δ → ℕ) : alternant σ (fun a => (X : ℤ[X]) ^ a.1) =
    (∏ a : Fin δ, ∏ _b ∈ Ioi a, (1 - X)) *
      ∏ a, ∏ b ∈ Ioi a, (∑ i ∈ range (σ a), X ^ i - ∑ i ∈ range (σ b), X ^ i) := by
  have : alternant σ (fun a => (X : ℤ[X]) ^ a.1) = (Matrix.vandermonde fun b => (X : ℤ[X]) ^ σ b).det := by
    rw [alternant, ← Matrix.det_transpose]
    congr 1
    ext a b : 2
    simp [← pow_mul, mul_comm]
  simp only [this, Matrix.det_vandermonde, ← prod_mul_distrib, mul_sub, mul_neg_geom_sum, sub_sub_sub_cancel_left]

private theorem prod_sub_eq_prod_factorial {R : Type*} [CommRing R] :
    ∏ a : Fin δ, ∏ b ∈ Ioi a, ((b.1 : R) - a.1) = (∏ k ∈ range δ, k ! : ℕ) := by
  cases δ with
  | zero => simp
  | succ n => rw [prod_range_succ_factorial, ← Matrix.det_vandermonde_id_eq_superFactorial, Matrix.det_vandermonde]

open Polynomial in
theorem card_SST_mul_factorial (ν : Shape δ) : (Fintype.card (SST ν) * ∏ k ∈ range δ, k ! : ℕ) = ν.ddProd := by
  have h := alternant_staircase_mul_schur ν fun a => (X : ℤ[X]) ^ a.1
  have h0 : (1 - X : ℤ[X]) ≠ 0 := fun h => by simpa using congrArg (eval 0) h
  rw [alternant_X_pow, alternant_X_pow, mul_assoc,
    mul_right_inj' (prod_ne_zero_iff.2 fun _ _ => prod_ne_zero_iff.2 fun _ _ => h0)] at h
  have hs : eval 1 (schurPoly ν.len fun a : Fin δ => (X : ℤ[X]) ^ a.1) = schurPoly ν.len (1 : Fin δ → ℤ) := by
    simp [schurPoly, eval_finsetSum, eval_prod]
  replace h := congrArg (eval 1) h
  simp only [eval_mul, hs, schur_one, eval_prod, eval_sub, eval_finsetSum, eval_pow, eval_X, one_pow, sum_const,
    card_range, nsmul_eq_mul, mul_one] at h
  rw [cast_mul, ← prod_sub_eq_prod_factorial, mul_comm, Shape.ddProd]
  convert h using 4 with a _ b _ a _ b _ <;>
    simp only [staircase, Shape.dd, Pi.add_apply, Fin.val_rev] <;> omega

/-- PAPER. Remark 20.17, first line, as in (20.2): `𝖽(ν) = dim V_ν · ∏_(i < δ) i!`. -/
theorem dimV_mul_factorial (ν : Shape δ) : (dimV ν * ∏ k ∈ range δ, k ! : ℕ) = ν.ddProd := by
  rw [dimV_eq_card, card_SST_mul_factorial]

/-- (20.2), second equality: Weyl's dimension formula. -/
theorem dimV_eq_prod (ν : Shape δ) : (dimV ν : ℚ) = ∏ a, ∏ b ∈ Ioi a, (ν.dd a b : ℚ) / ((b : ℚ) - a) := by
  have h := congrArg (Int.cast : ℤ → ℚ) (dimV_mul_factorial ν)
  simp only [prod_div_distrib, prod_sub_eq_prod_factorial]
  rw [eq_div_iff (by positivity)]
  simpa [Shape.ddProd] using h

private theorem one_le_sub {a b : Fin δ} (h : a < b) : (1 : ℚ) ≤ (b : ℚ) - a := by
  have : (a : ℚ) + 1 ≤ b := by exact_mod_cast h
  linarith

/-- (20.2), factor by factor. -/
private theorem dimV_eq_prod_one_add (ν : Shape δ) :
    (dimV ν : ℚ) = ∏ a, ∏ b ∈ Ioi a, (1 + ((ν a : ℚ) - ν b) / ((b : ℚ) - a)) := by
  rw [dimV_eq_prod]
  refine prod_congr rfl fun a _ => prod_congr rfl fun b hb => ?_
  have := one_le_sub (mem_Ioi.1 hb)
  rw [one_add_div (by positivity), Shape.dd]
  congr 1
  push_cast
  ring

/-- (20.2) for `ν = m ω_g`: only the pairs `a < g ≤ b` contribute. -/
theorem dimV_smul_ω (m g : ℕ) : (dimV (m • Shape.ω δ g) : ℚ) =
    ∏ a : Fin δ with a.1 < g, ∏ b : Fin δ with g ≤ b.1, (1 + (m : ℚ) / ((b : ℚ) - a)) := by
  rw [dimV_eq_prod_one_add, prod_filter]
  refine prod_congr rfl fun a _ => ?_
  split_ifs with ha
  · refine (prod_subset_one_on_sdiff (fun b => ?_) (fun b => ?_) fun b => ?_).symm
    · simp only [mem_filter, mem_univ, true_and, mem_Ioi, Fin.lt_def]; omega
    · simp +contextual [ha]
    · simp +contextual [ha, ← not_le]
  · refine prod_eq_one fun b hb => ?_
    have : ¬ b.1 < g := by have := Fin.lt_def.1 (mem_Ioi.1 hb); omega
    simp [ha, this]

/-- Proof of Proposition 24.1: `1 + m` is the factor for `a = g`, `b = g + 1`, and the other factors are at least
`1`. -/
theorem one_add_le_dimV {g : ℕ} (h₀ : 0 < g) (h : g < δ) (m : ℕ) : 1 + m ≤ dimV (m • Shape.ω δ g) := by
  have one (a : Fin δ) (ha : a ∈ ({a | a.1 < g} : Finset _)) (b : Fin δ) (hb : b ∈ ({b | g ≤ b.1} : Finset _)) :
      1 ≤ 1 + (m : ℚ) / (b - a) := by
    have : (a : ℚ) < b := mod_cast (mem_filter.1 ha).2.trans_le (mem_filter.1 hb).2
    exact le_add_of_nonneg_right (div_nonneg m.cast_nonneg (by linarith))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h₀.ne'
  have ha : (⟨j, by omega⟩ : Fin δ) ∈ ({a | a.1 < j + 1} : Finset _) := by simp
  rw [← Nat.cast_le (α := ℚ), dimV_smul_ω]
  refine le_trans ?_
    (prod_mono_of_subset_of_one_le₀ (f := fun _ => (1 + m : ℚ)) (singleton_subset_iff.2 ha)
    (fun _ _ => by positivity) (fun a e => ?_) fun a ha _ => one_le_prod₀ (one a ha))
  · simp
  obtain rfl := mem_singleton.1 e
  refine le_trans ?_ (prod_le_prod_of_subset_of_one_le₀ (s := {⟨j + 1, h⟩}) (by simp)
    (fun b e => zero_le_one.trans (one _ ha b (by simp [mem_singleton.1 e]))) fun b hb _ => one _ ha b hb)
  simp

/-- Fact 20.2 (Dimension), first bound: `dim V_(m,g) ≤ (m+1)^(g(δ-g))`. -/
theorem dimV_smul_ω_le (m g : ℕ) : dimV (m • Shape.ω δ g) ≤ (m + 1) ^ (g * (δ - g)) := by
  have h1 : #{a : Fin δ | a.1 < g} ≤ g := by simp [Fin.card_filter_val_lt]
  have h2 : #{b : Fin δ | g ≤ b.1} ≤ δ - g := by
    have := card_filter_add_card_filter_not (s := univ) fun a : Fin δ => a.1 < g
    simp only [Fin.card_filter_val_lt, not_lt, Finset.card_fin] at this
    omega
  rw [← Nat.cast_le (α := ℚ), dimV_smul_ω]
  calc _ ≤ ∏ a : Fin δ with a.1 < g, ∏ b : Fin δ with g ≤ b.1, ((m : ℚ) + 1) := by
        have (a b : Fin δ) (ha : a ∈ ({a | a.1 < g} : Finset _)) (hb : b ∈ ({b | g ≤ b.1} : Finset _)) :=
          one_le_sub (Fin.lt_def.2 ((mem_filter.1 ha).2.trans_le (mem_filter.1 hb).2))
        refine prod_le_prod₀ (fun a ha => prod_nonneg fun b hb => ?_) fun a ha =>
          prod_le_prod₀ (fun b hb => ?_) fun b hb => ?_ <;> have := this a b ha hb
        · positivity
        · positivity
        · linarith [div_le_self m.cast_nonneg this]
    _ ≤ _ := by
        simp only [prod_const, ← pow_mul, mul_comm g]
        exact_mod_cast Nat.pow_le_pow_right m.succ_pos (Nat.mul_le_mul h2 h1)

/-- Fact 20.2 (Dimension), second bound: `dim V_ν ≤ (1 + ν_1)^(δ(δ-1)/2)`. -/
theorem dimV_le (ν : Shape δ) : dimV ν ≤ (1 + ν.cols) ^ (δ * (δ - 1) / 2) := by
  rw [← Nat.cast_le (α := ℚ), dimV_eq_prod_one_add]
  calc _ ≤ ∏ a : Fin δ, ∏ b ∈ Ioi a, (1 + (ν.cols : ℚ)) := by
        have (a b : Fin δ) (hb : b ∈ Ioi a) : 0 ≤ (ν a : ℚ) - ν b :=
          sub_nonneg.2 (cast_le.2 (ν.antitone (mem_Ioi.1 hb).le))
        refine prod_le_prod₀ (fun a _ => prod_nonneg fun b hb => ?_) fun a _ =>
          prod_le_prod₀ (fun b hb => ?_) fun b hb => ?_ <;>
          have h := this a b hb <;> have h' := one_le_sub (mem_Ioi.1 hb)
        · positivity
        · positivity
        · have : (ν a : ℚ) ≤ ν.cols := cast_le.2 (ν.le_cols a)
          linarith [div_le_self h h', (ν b).cast_nonneg (α := ℚ)]
    _ = _ := by
        simp only [prod_const, prod_pow_eq_pow_sum, sum_card_Ioi]
        norm_cast

end Dim

end QL
