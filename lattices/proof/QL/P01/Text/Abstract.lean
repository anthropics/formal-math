/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.LS15.Main
import QL.P01.Decode.Trusted
import QL.Quantum.Long.Closings.Words
import QL.Num.Round.Log
import QL.P01.SIS.Lattice
import QL.P01.Claims.Numbers.Radii
import QL.Host.Device.Formats
public import QLStatement.P01.Side.NTRU.UniqueSVP
public import QL.Algebra.Negacyclic.Mod

/-! # The abstract: input length, ranks `k ≤ log^O(1) n`, Module-SIS, the worst-case problem of Langlois and Stehlé -/

public section

namespace QL.IntLat

open Machine

variable {r c κ : ℕ}

/-! ## The bit length of the input -/

private theorem exists_matWord (hκ : 1 ≤ κ) {M : Matrix (Fin r) (Fin c) ℤ}
    (fits : ∀ i j, (M i j).natAbs.size < 64 * κ) :
    ∃ x : MatrixInMemory κ r c, x.mat = M := by
  refine ⟨_, Long.mat_written hκ fun i j => ?_⟩
  rw [← Int.natCast_natAbs]
  exact_mod_cast Nat.size_le.1 (Nat.le_sub_one_of_lt (fits i j))

private theorem entry_le_digits (M : Matrix (Fin r) (Fin c) ℚ) (i j) :
    (M i j).num.natAbs.size + (M i j).den.size ≤ digits M :=
  (Finset.single_le_sum (f := fun j => (M i j).num.natAbs.size + (M i j).den.size) (by simp) (by simp)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ((M i j).num.natAbs.size + (M i j).den.size)) (by simp) (by simp))

private theorem card_le_digits (M : Matrix (Fin r) (Fin c) ℚ) : r * c ≤ digits M :=
  calc r * c = ∑ _ : Fin r, ∑ _ : Fin c, 1 := by simp
    _ ≤ _ := by
      unfold digits
      gcongr with i _ j
      exact le_add_left (Nat.size_pos.2 (M i j).den_pos)

private theorem exists_ratWord {M : Matrix (Fin r) (Fin c) ℚ} (hκ : 1 ≤ κ)
    (fits : ∀ i j, (M i j).num.natAbs.size + (M i j).den.size < 64 * κ) : ∃ x : RatWord κ r c, x.mat = M := by
  obtain ⟨x, hx⟩ := exists_matWord hκ (M := M.map Rat.num) fun i j => (Nat.le_add_right ..).trans_lt (fits i j)
  obtain ⟨y, hy⟩ := exists_matWord hκ (M := M.map fun q => q.den) fun i j => (Nat.le_add_left ..).trans_lt (fits i j)
  exact ⟨(x, y), by ext i j; simp [RatWord.mat, hx, hy, Rat.num_div_den]⟩

theorem padding : Padding where
  int r c κ M hκ h := by
    obtain ⟨x, hx⟩ := exists_matWord hκ (M := M) fun i j => by
      have := entry_le_digits (M.map (↑)) i j
      simp at this
      omega
    refine ⟨x, hx, ?_⟩
    rw [bits, length_toWords_mat, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (card_le_digits _)
  rat r c κ M h := by
    obtain ⟨x, hx⟩ := exists_ratWord (by omega) fun i j => (entry_le_digits M i j).trans_lt h
    refine ⟨x, hx, ?_⟩
    calc _ = 128 * κ * (r * c) := by rw [bits, length_words_rat, Crypto.wordBits]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (card_le_digits _)
  total b hb :=
    calc 128 * (b / 64 + 1) * b ≤ 2 ^ 7 * b * b := by gcongr <;> omega
      _ ≤ b ^ 7 * b * b := by gcongr
      _ = b ^ 9 := by ring

private theorem bitSize_le {R : Type} [Enc R] {M : Matrix (Fin r) (Fin c) R} {b : ℕ} (card : r * c ≤ b)
    (entry : ∀ i j, leafCount (M i j) ≤ 2 * b + 4) : bitSize M ≤ 8 * (b + r + c + 1) ^ 2 := by
  have row i : leafCount (M i) ≤ 3 * (c * c) + 1 + c * (2 * b + 4) := by
    simpa using (leafCount_fun_le (M i) (entry i)).trans (Nat.add_le_add_right (leafCount_finRange_le c) _)
  have rows : leafCount M.row ≤ 3 * (r * r) + 1 + r * (3 * (c * c) + 1 + c * (2 * b + 4)) := by
    simpa using (leafCount_fun_le M.row row).trans (Nat.add_le_add_right (leafCount_finRange_le r) _)
  calc bitSize M ≤ 2 * (3 * (r * r) + 1 + r + r * c * (3 * c + 2 * b + 4)) :=
        (length_bitsOf_le M).trans (Nat.mul_le_mul_left 2 (rows.trans_eq (by ring)))
    _ ≤ 2 * (3 * (r * r) + 1 + r + b * (3 * c + 2 * b + 4)) := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (b * r), Nat.zero_le (r * c), Nat.zero_le (c * c)]

/-- PAPER. Section A.1: an input consists of matrices, vectors and numbers. The lengths of their strings add up, and a
vector or a number is no longer than a matrix that contains it. -/
theorem strLen_parts : (∀ {α β : Type} [Enc α] [Enc β] (x : α) (y : β), bitSize (x, y) = bitSize x + bitSize y + 1) ∧
    ∀ (M : Matrix (Fin r) (Fin c) ℚ) i j, bitSize (M i) ≤ bitSize M ∧ bitSize (M i j) ≤ bitSize M := by
  have length {α : Type} [Enc α] (x : α) : bitSize x + 1 = 2 * leafCount x := length_bitsOf x
  refine ⟨fun x y => ?_, fun M i j => ?_⟩
  · have sum : leafCount (x, y) = leafCount x + leafCount y := rfl
    linarith [length x, length y, length (x, y)]
  · have row : leafCount (M i) ≤ leafCount M := leafCount_apply_le M.row i
    have entry : leafCount (M i j) ≤ leafCount (M i) := leafCount_apply_le (M i) j
    constructor <;> linarith [length M, length (M i), length (M i j)]

/-- PAPER. Definition C.2: the string of a written matrix is short in terms of the binary digits of the entries; so a
factor `β^C` in a bound for a written input is polynomial in its bit length. -/
theorem strLen_le_digits : (∀ M : Matrix (Fin r) (Fin c) ℚ, bitSize M ≤ 8 * (digits M + r + c + 1) ^ 2) ∧
    ∀ M : Matrix (Fin r) (Fin c) ℤ, bitSize M ≤ 8 * (digits (M.map (↑)) + r + c + 1) ^ 2 := by
  refine ⟨fun M => bitSize_le (card_le_digits M) fun i j => ?_, fun M => bitSize_le (card_le_digits _) fun i j => ?_⟩
  · have := entry_le_digits M i j
    have := leafCount_int_le_size (M i j).num
    have := leafCount_nat_le (M i j).den
    change leafCount (M i j).num + leafCount (M i j).den ≤ _
    omega
  · have := entry_le_digits (M.map (↑)) i j
    have := leafCount_int_le_size (M i j)
    simp at *
    omega

end QL.IntLat

namespace QL.ModuleLattices

open Crypto Real

/-! ## Ranks `k ≤ log^O(1) n` -/

/-- PAPER. After Proposition 13.5, and the Overview: `2^(C log² m_*)` is quasi-polynomial, also for the rank `k + 1`. -/
theorem steps_le_quasiSteps {C b a k l : ℕ} (κ : ℕ) (ha : 1 ≤ a) (hk : k ≤ a ^ b) (hl : l ≤ k + 1) :
    steps C (2 ^ a) l κ ≤ quasiSteps C b a κ := by
  have one_le : 1 ≤ a ^ b := Nat.one_le_pow _ _ ha
  have fourth_le : l ^ 4 ≤ 16 * (a ^ b) ^ 4 := (Nat.pow_le_pow_left (by omega : l ≤ 2 * a ^ b) 4).trans_eq (by ring)
  have sq_le : l ^ 2 ≤ 4 * (a ^ b) ^ 4 :=
    calc l ^ 2 ≤ (2 * a ^ b) ^ 2 := by gcongr; omega
      _ = 4 * (a ^ b) ^ 2 := by ring
      _ ≤ _ := by gcongr; norm_num
  have exponent_le : (a + 1) * (C * l ^ 2) + C * l ^ 4 ≤ 24 * C * a ^ (4 * b + 1) :=
    calc _ ≤ (a + a) * (C * (4 * (a ^ b) ^ 4)) + C * (16 * (a ^ b) ^ 4 * a) := by
          gcongr
          exact fourth_le.trans (Nat.le_mul_of_pos_right _ ha)
      _ = _ := by ring
  have log_le : log (samplingRank C (2 ^ a) l) ≤ (24 * C * a ^ (4 * b + 1) : ℕ) := by
    rw [samplingRank, ← pow_succ', ← pow_mul, ← pow_add, Nat.cast_pow, log_pow]
    exact (mul_le_of_le_one_right (by positivity) (by num)).trans (mod_cast exponent_le)
  rw [steps, quasiSteps, ← rpow_natCast 2]
  gcongr
  · norm_num
  calc C * log (samplingRank C (2 ^ a) l) ^ 2 ≤ C * (24 * C * a ^ (4 * b + 1) : ℕ) ^ 2 := by gcongr
    _ = _ := by push_cast; ring

theorem ModuleLattice.IsSmall.steps_le {Λ : ModuleLattice} {b a l : ℕ} (h : Λ.IsSmall b a) (hl : l ≤ Λ.k + 1)
    (C κ : ℕ) :
    steps C Λ.n l κ ≤ quasiSteps C b a κ := h.degree ▸ steps_le_quasiSteps κ h.one_le h.rank hl

private theorem ModuleLattice.cast_rank (Λ : ModuleLattice) : (Λ.k * Λ.n : ℝ) = Λ.r := mod_cast Λ.rank.symm

private theorem ModuleLattice.one_le_rank (Λ : ModuleLattice) : 1 ≤ Λ.r := Λ.rank ▸ Nat.mul_pos Λ.one_le Λ.one_le_n

/-- SIVP with the approximation factor `O(kn)`, for every rank. -/
theorem SIVP.factor {P C} (h : SIVP P C) (Λ : ModuleLattice) {κ : ℕ} (hκ : 1 ≤ κ) :
    SolvesWithin P κ Λ.data (steps C Λ.n (Λ.k + 1) κ) fun y : List (Fin Λ.r → ℤ) =>
      Λ.IsFull y ∧ ∀ j : Fin y.length,
        ‖latticePoint Λ.b y[j]‖ ≤ 11 * (Λ.k * Λ.n) * successiveMinimum (spannedLattice Λ.b) (j + 1) := by
  refine (h Λ κ hκ).mono le_rfl fun y ⟨full, short⟩ => ⟨full, fun j => (short j).1.trans ((short j).2.trans ?_)⟩
  rw [Λ.cast_rank]
  gcongr
  linarith [Text.Phi_le Λ.one_le_rank, Λ.r.cast_nonneg (α := ℝ)]

/-- CVP with the approximation factor `O(kn)`, for every rank. -/
theorem CVP.factor {P C} (h : CVP P C) (Λ : ModuleLattice) (τ : Fin Λ.r → ℚ) {κ : ℕ} (hκ : 1 ≤ κ) :
    SolvesWithin P κ (Λ.data, τ) (steps C Λ.n (Λ.k + 1) κ) fun o : (Fin Λ.r → ℤ) × ℚ =>
      ‖rationalPoint Λ.b τ - latticePoint Λ.b o.1‖ ≤ 22 * (Λ.k * Λ.n) * Metric.infDist (rationalPoint Λ.b τ)
        (spannedLattice Λ.b) := by
  refine (h Λ τ κ hκ).mono le_rfl fun o ⟨L, pos, _, le, _, close, _⟩ => ?_
  have factor := Text.cvpFactor_le Λ.one_le_rank
  rw [Λ.cast_rank]
  exact close.trans (by gcongr)

/-- The abstract, from Corollary 9.9 and Theorem B (b), (c). -/
theorem smallRanks {P₀ V P₁ P₂ : Prog Empty Empty} {C₀ C₁ C₂ : ℕ} (h₀ : Filtration P₀ V C₀) (h₁ : SIVP P₁ C₁)
    (h₂ : CVP P₂ C₂) : SmallRanks P₀ P₁ P₂ C₀ C₁ C₂ :=
  ⟨fun _ _ Λ κ small hκ => (h₀ Λ κ hκ).mono (small.steps_le (by omega) ..) fun _ h => h.1.2,
    fun _ _ Λ _ small hκ => (h₁.factor Λ hκ).mono (small.steps_le le_rfl ..) fun _ => id,
    fun _ _ Λ τ _ small hκ => (h₂.factor Λ τ hκ).mono (small.steps_le le_rfl ..) fun _ => id⟩

end QL.ModuleLattices

open Real in
/-- The abstract, from Theorem D (a) and the text after it: `Φ_(kn) = O(√(kn)) √(kn)`. -/
theorem QL.SIS.Solves.nearMinkowski {P C} (h : Solves P C) : NearMinkowski P C := by
  have factor (q d k n : ℕ) : 11 * √(k * n) * minkowskiBound q d k n = 11 * (k * n) * (q : ℝ) ^ ((d : ℝ) / k) := by
    rw [minkowskiBound, ← mul_assoc, mul_assoc 11, mul_self_sqrt (by positivity)]
  refine ⟨fun a d k q A hk hq => ?_, fun b a d k q A κ ha hd lt small hq hκ => ?_, fun d k n q hq large => ?_⟩
  · obtain ⟨y, mem, ne, short⟩ := exists_short (by omega) A hk
    exact ⟨y, ne, mem, short⟩
  · refine (h a d k q A κ hd lt hq hκ).mono (ModuleLattices.steps_le_quasiSteps κ ha small k.le_succ)
      fun y short => ⟨short.ne_zero, short.kernel, short.two_le.trans ?_⟩
    have Phi_le := Text.Phi_le (r := k * 2 ^ a) (Nat.mul_pos lt.pos (by positivity))
    rw [Nat.cast_mul] at Phi_le
    rw [factor]
    exact mul_le_mul_of_nonneg_right (Phi_le.trans (by gcongr; norm_num)) (by positivity)
  · exact (factor ..).trans_lt ((mul_rpow_lt_iff (by omega)).2 large)

namespace QL.LS15

open Crypto Filter ModuleLattices

/-- Text after Definition 13.4, for the trusted inputs. -/
theorem instancesAreLattices : InstancesAreLattices := by
  intro a d m M hd hm index
  obtain ⟨isModLat, rational, norm_eq⟩ := isModLat_canon hm index
  have := isModLat.isLat
  let e := Module.finBasisOfFinrankEq ℤ _ isModLat.rk_eq
  obtain ⟨q, realizes⟩ := Given.exists_realizes isModLat rational e
  have valid := realizes.valid isModLat
  let ψ := (M.restrictScalars ℤ).equivMapOfInjective _
    (embedVec_injective (w := fun _ => √(2 ^ a : ℕ) / m) fun _ => by positivity)
  let φ : (Fin (d * 2 ^ a) → ℤ) ≃+ M := (e.equivFun.symm.trans ψ.symm).toAddEquiv
  have point_eq (x) : latticePoint (fun i => (e i).1) x = embedVec (fun _ => √(2 ^ a : ℕ) / m) (φ x).1 :=
    calc _ = (e.equivFun.symm x).1 := by simp [latticePoint_apply]
      _ = _ := (congrArg Subtype.val (ψ.apply_symm_apply _)).symm
  refine ⟨.ofValid valid hd, φ, rfl, rfl, fun x : Fin (d * 2 ^ a) → ℤ => realizes.pt_injective ?_,
    fun x : Fin (d * 2 ^ a) → ℤ => ?_⟩
  · calc _ = zetaVec _ _ (latticePoint (fun i => (e i).1) x) := (realizes.zeta _).trans (congrArg _ (pt_intCast ..))
      _ = embedVec _ (zeta ℤ (2 ^ a) • φ x).1 := by rw [point_eq, ← embedVec_zeta_smul, Submodule.coe_smul]
      _ = latticePoint (fun i => (e i).1) (φ.symm (zeta ℤ (2 ^ a) • φ x)) := by rw [point_eq, φ.apply_symm_apply]
      _ = _ := (pt_intCast ..).symm
  calc ‖latticePoint (vecsOf q.G) x‖ ^ 2 = ‖latticePoint (fun i => (e i).1) x‖ ^ 2 := by
        rw [← pt_intCast, ← pt_intCast, valid.realizes.norm_pt_sq, realizes.norm_pt_sq]
    _ = _ := by
        rw [point_eq, norm_eq]
        refine Finset.sum_congr rfl fun i _ => congrArg (‖canon ·‖ ^ 2) ?_
        ext j
        exact inv_mul_eq_div ..

/-- Text after Proposition 13.5, first sentence. -/
theorem smallRates {P : Prog Empty Empty} {C : ℕ} (h : Covered P C) : SmallRates P C := by
  intro b a κ Λ f α ε small nine pos rate hε hε' hκ
  exact (h Λ f α ε κ nine pos rate hε hε' hκ).2.2.mono (small.steps_le le_rfl ..) fun _ => id

/-- The abstract, from the two parts of Proposition 13.5. -/
theorem allRates {P : Prog Empty Empty} {C : ℕ} (h : Covered P C) : AllRates P C := fun f hf b c e => by
  filter_upwards [largeRates f hf c e, eventually_ge_atTop 4] with a void ha Λ q κ α ε small range determined hε hε' hκ
  have rate : α ≤ f (2 ^ a) / √(2 ^ a : ℕ) := not_lt.1 fun large => (void Λ.k q α Λ.one_le range large).2.2 determined
  have nine : 9 ≤ Λ.r := by
    have : 2 ^ 4 ≤ Λ.n := small.degree ▸ Nat.pow_le_pow_right two_pos ha
    nlinarith [Λ.rank, Λ.one_le]
  exact smallRates h b a κ Λ _ α ε small nine range.pos (small.degree ▸ rate) hε hε' hκ

end QL.LS15
