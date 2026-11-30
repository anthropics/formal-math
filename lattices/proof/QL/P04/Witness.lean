/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P04.Main
import QL.P04.End.Regev
import QL.Lattice.Smoothing.Smooth
import QL.Close.Short.FP
public import QLStatement.P04.Model
import QL.Lattice.Filtration.Polygon
import QL.Lattice.Lwe.Test
public import QL.Num.Special.Numbers
public import QL.Crypto.Ind

/-! # Paper 4: the hypotheses of the NO clauses of the main theorems and of the corollaries can be satisfied -/

public section

namespace QL.P04

open Matrix Real Common
open Euclid (successiveMinimum smoothingParameter minNormalizedDet)

/-- With enough samples and small noise there is a test with advantage `1/2`. -/
theorem exists_test {N m q : ℕ} [NeZero q] {α : ℝ} (hq : 12 ≤ q) (hm : 4 * q ^ N ≤ 2 ^ m) (hα : 0 < α)
    (h : 200 * m * α ^ 2 ≤ 1) :
    ∃ 𝒪 : RandomFunction (Samples (ZMod q) (ZMod q) m N) fun _ => Bool,
      1 / 2 ≤ 𝒪.signedAdvantage (lweRounded N m q α) (uniformLaw _) := by
  have log_le : log (8 * m) ≤ 2 * m := by logs [2 ≤ m]
  obtain ⟨f, adv⟩ := exists_test_lweRounded (by omega) hm hα (by nlinarith [sq_nonneg α])
  exact ⟨_, adv⟩

/-! ## Theorems 1.2, 1.3, 6.3, 7.15 and Corollary 8.3 -/

private theorem sqrt_inv_pow_four (n : ℕ) : √((1 / n ^ 4 : ℚ) : ℝ) = 1 / n ^ 2 := by logs

namespace End.Numbers

theorem exists_good {x : Numbers} (h : x.Basic) (hp : 2 ≤ x.p) (hq : 12 ≤ x.q) (hm : 4 * x.q ^ (x.k * x.n) ≤ 2 ^ x.m)
    (ha : 200 * x.m * x.a ≤ 1) : ∃ 𝒪 : x.Test, x.Good 𝒪 := by
  obtain ⟨𝒪, adv⟩ := exists_test hq hm h.pos (by rw [← h.sq]; exact_mod_cast ha)
  exact ⟨𝒪, (one_div_le_one_div_of_le two_pos (mod_cast hp)).trans (adv.trans (le_abs_self _))⟩

private theorem largeRank {x : Numbers} (h : x.Basic) (bounded : x.Bounded (3 : ℕ))
    (pow_lt : ∀ j < 10 ^ 6 * (x.k + 1) * C₁, x.n ^ j < 2 ^ x.n) : (x.fine h).LargeRank ∧ (x.coarse h).LargeRank := by
  refine ⟨by_contra fun small => ?_, by_contra fun small => ?_⟩
  · refine (pow_lt (x.k * (C₁ * (1000 * (4 * 3 + 3)))) (by unfold C₁; omega)).not_ge ?_
    exact (two_pow_easy bounded small).trans_eq (pow_mul ..).symm
  · have time : ⌈x.n * log x.n ^ x.k⌉₊ ≤ x.n ^ (x.k + 1) := Nat.ceil_le.2 (by
      grw [log_le_self x.n.cast_nonneg, Nat.cast_pow, pow_succ'])
    refine (pow_lt ((x.k + 1) * (C₁ * (1000 * (160 * 3 + 241)))) (by unfold C₁; omega)).not_ge ?_
    grw [pow_mul, ← time]
    exact two_pow_main bounded small

/-- For every `k ≥ 1` and all `n ≥ (10⁶ (k + 1) C₁)²`, the numbers `q = 2^n`, `m = k n² + 2`, `p = 2`, `α = n⁻²` satisfy
the hypotheses of Theorems 1.2 and 1.3 with `c = 3` and (Large rank) for both values of `ε`, and some test has advantage
at least `1/p`. -/
theorem exists_witness {k n : ℕ} (hk : 1 ≤ k) (big : (10 ^ 6 * (k + 1) * C₁) ^ 2 ≤ n) :
    ∃ (x : Numbers) (h : x.Basic), x.n = n ∧ x.k = k ∧ x.Bounded (3 : ℕ) ∧
      (x.fine h).LargeRank ∧ (x.coarse h).LargeRank ∧ ∃ 𝒪 : x.Test, x.Good 𝒪 := by
  have large : 200 * (k + 1) ≤ n := le_trans (by unfold C₁; omega) ((Nat.le_self_pow two_ne_zero _).trans big)
  have pow_lt (j) (hj : j < 10 ^ 6 * (k + 1) * C₁) : n ^ j < 2 ^ n :=
    (Nat.pow_lt_pow_right (by omega) hj).trans_le (pow_le_two_pow (by omega) big)
  have count : 200 * (k * n ^ 2 + 2) ≤ n ^ 3 := by logs [200 * (k * n ^ 2 + 2) ≤ 200 * (k + 1) * n ^ 2]
  let x : Numbers := ⟨n, 2 ^ n, k, k * n ^ 2 + 2, 2, 1 / n ^ 4, Nat.le_self_pow (by omega) 2⟩
  have rate : x.α = 1 / n ^ 2 := sqrt_inv_pow_four n
  have basic : x.Basic := by
    have pos : 0 < x.α := by rw [rate]; num
    refine ⟨show 3 ≤ n by omega, hk, Nat.le_add_left .., one_le_two, pos, ?_, modulus_of_inv_le pos ?_⟩
    · rw [rate]
      logs
    · rw [rate, one_div_one_div]
      exact pow_le_two_rpow_half (n := n) (pow_lt (2 * 2) (by unfold C₁; omega)).le
  have bounded : x.Bounded (3 : ℕ) := by
    have cube := Nat.le_self_pow three_ne_zero n
    simp only [Bounded, rate, one_div_one_div, rpow_natCast, x]
    norm_cast
    exact ⟨by omega, by omega, by omega, Nat.pow_le_pow_right (by omega) (by norm_num)⟩
  obtain ⟨fine, coarse⟩ := largeRank basic bounded pow_lt
  refine ⟨x, basic, rfl, rfl, bounded, fine, coarse,
    exists_good basic le_rfl (le_trans (show 12 ≤ n by omega) Nat.lt_two_pow_self.le) (le_of_eq ?_) ?_⟩
  · simp only [x]
    ring
  · simp only [x]
    rw [mul_one_div, div_le_one (mod_cast Nat.pow_pos (by omega))]
    exact_mod_cast count.trans (Nat.pow_le_pow_right (by omega) (by norm_num))

end End.Numbers

theorem End.testsExist : End.TestsExist := fun _ hk => (Filter.eventually_ge_atTop _).mono fun _ big =>
  have ⟨x, basic, rank, copies, bounded, large⟩ := End.Numbers.exists_witness hk big
  ⟨x, basic, rank, copies, mod_cast bounded, large⟩

/-- There are NO instances for every approximation factor: `ℤ^n` and a small number `d`. -/
theorem End.exists_no {n : ℕ} (hn : 1 ≤ n) (γ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : RatMatrix n n) (d : ℚ), HasIndependentColumns B ∧ 0 < d ∧
    γ * d < Euclid.minNormalizedDet (latticeOf B) ∧ γ * d < successiveMinimum (latticeOf B) 1 ∧
      γ * d < smoothingParameter ε (latticeOf B) := by
  have hB : HasIndependentColumns (1 : RatMatrix n n) := Matrix.linearIndependent_cols_iff_isUnit.2 isUnit_one
  have lattice := isLat_latP (1 : RatMatrix n n)
  have pos : 0 < min (Euclid.minNormalizedDet (latticeOf (1 : RatMatrix n n))) (smoothingParameter ε (latticeOf 1)) :=
    lt_min (lattice.minNormalizedDet_pos (hB.latP_ne_bot hn)) (Euclid.eta_pos lattice (hB.latP_ne_bot hn) hε)
  obtain ⟨d, hd, lt⟩ := exists_rat_btwn (div_pos pos (by positivity : 0 < |γ| + 1))
  rw [lt_div_iff₀ (by positivity)] at lt
  obtain ⟨lt_dmin, lt_eta⟩ := lt_min_iff.1 (lt_of_le_of_lt (by nlinarith [le_abs_self γ] : γ * d ≤ _) lt)
  exact ⟨1, d, hB, mod_cast hd, lt_dmin, lt_dmin.trans_le (lattice.minNormalizedDet_mem_Icc (hB.latP_ne_bot hn)).2,
    lt_eta⟩

/-- PAPER. Witness: the hypotheses of P04 Theorem 6.3 (b) and Theorem 7.15 (b) can be satisfied. -/
theorem exists_par_no : (∃ P : Par, P.Ok ∧ P.Fine ∧ ∃ O, P.Good O) ∧ (∃ P : Par, P.Ok ∧ P.Coarse ∧ ∃ O, P.Good O) ∧
    ∀ P : Par, ∃ (L : Matrix (Fin P.n) (Fin P.n) ℝ) (d : ℝ),
      IsUnit L.det ∧ 0 < d ∧ P.γ * d < minNormalizedDet (rowLat L) := by
  obtain ⟨x, h, -, -, -, fine, coarse, 𝒪, good⟩ := End.Numbers.exists_witness le_rfl le_rfl
  refine ⟨⟨x.fine h, End.Numbers.ok_fine fine, rfl, _, End.Numbers.good good⟩,
    ⟨x.coarse h, End.Numbers.ok_coarse coarse, rfl, _, End.Numbers.good good⟩, fun P => ?_⟩
  obtain ⟨B, d, hB, hd, lt, -⟩ := End.exists_no (one_le_two.trans P.two_le_n) P.γ one_pos
  exact ⟨re Bᵀ, d, isUnit_det_re (det_transpose B ▸ hB.det_ne_zero).isUnit, mod_cast hd, lt⟩

namespace End

variable {c₀ n : ℕ}

/-- `k log n` is small against `n`. -/
private theorem clog_mul_growing_le (big : 2 ^ (68 * c₀) < n) (h₀ : 1 ≤ c₀) :
    Nat.clog 2 n * (17 * growing c₀ n) ≤ n := by
  have long : 68 * c₀ < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt one_lt_two).2 big
  have four : 4 ≤ n := le_trans (Nat.pow_le_pow_right two_pos (by omega : 2 ≤ 68 * c₀)) big.le
  have level : growing c₀ n ≤ Nat.clog 2 n * c₀ := by logs [pow_growing_le (c₀ := c₀) four, 2 ≤ Nat.clog 2 n]
  have below : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self one_lt_two (by omega)
  obtain ⟨l, hl⟩ : ∃ l, Nat.clog 2 n = l + 1 := ⟨Nat.clog 2 n - 1, by omega⟩
  rw [hl] at long level below ⊢
  calc (l + 1) * (17 * growing c₀ n) ≤ 2 * l * (17 * (2 * l * c₀)) := by grw [level]; gcongr <;> omega
    _ ≤ l ^ 3 := by logs [68 * c₀ ≤ l]
    _ ≤ 2 ^ l := pow_le_two_pow (by omega) (by omega)
    _ ≤ n := below.le

private theorem admissible_pow {q : ℕ} [NeZero q] (hq : q = n ^ 4) (h₀ : 1 ≤ c₀) (big : 2 ^ (68 * c₀) < n) :
    Admissible 2 3 c₀ n q (n ^ 3) (1 / n ^ 4) ∧
      ∃ 𝒪 : RandomFunction (Samples (ZMod q) (ZMod q) (n ^ 3) (dim c₀ n)) fun _ => Bool,
        (n : ℝ) ^ (-3 : ℝ) ≤ |𝒪.signedAdvantage (lweRounded (dim c₀ n) (n ^ 3) q √(1 / n ^ 4 : ℚ)) (uniformLaw _)| := by
  subst hq
  have large : 200 ≤ n := le_trans (by norm_num) ((Nat.pow_le_pow_right two_pos (by omega : 8 ≤ 68 * c₀)).trans big.le)
  have small := clog_mul_growing_le big h₀
  have level_pos := one_le_growing (n := n) (by omega) h₀
  have dim_le := dim_le (n := n) (by omega) h₀
  generalize growing c₀ n = k at small level_pos dim_le
  have secrets : 4 * (n ^ 4) ^ dim c₀ n ≤ 2 ^ n ^ 3 :=
    calc 4 * (n ^ 4) ^ dim c₀ n ≤ n ^ (k * n ^ 2) * (n ^ 4) ^ (4 * k * n ^ 2) := by
          gcongr
          exact le_trans (by omega) (Nat.le_self_pow (by positivity) n)
      _ ≤ 2 ^ n ^ 3 := by logs
  have wide : 4 * (n * dim c₀ n) ≤ (n ^ 2) ^ 2 := by logs [17 * k ≤ n]
  obtain ⟨𝒪, adv⟩ := exists_test (N := dim c₀ n) (α := 1 / n ^ 2) (le_trans (by omega) (Nat.le_self_pow four_ne_zero n))
    secrets (by positivity) (by push_cast; field_simp; num)
  refine ⟨⟨pow_le_two_pow (by omega) (by omega), Nat.pow_pos (by omega), by simp, ?_, ?_, ?_⟩, 𝒪, ?_⟩ <;>
    rw [sqrt_inv_pow_four]
  · simp
  · logs
  · logs
  · exact le_trans (by logs) (adv.trans (le_abs_self _))

/-- PAPER. The hypotheses of P04 Corollary 8.3 can be satisfied for `c = 2`, `c' = 3` and all large `n`, with numbers
that a program computes from `1^n`. The witnesses: `q' = n⁴`, `m' = n³`, `β = n⁻²`, for `n > 2^(68 c₀)`. -/
theorem moduliExist (h₀ : 1 ≤ c₀) : ∃ (q m : ℕ → ℕ) (_ : ∀ n, NeZero (q n)) (b : ℕ → ℚ),
    FP unary (fun n => (q n, m n, b n)) ∧ ∀ᶠ n in .atTop, Admissible 2 3 c₀ n (q n) (m n) (b n) ∧
      ∃ 𝒪 : RandomFunction (Samples (ZMod (q n)) (ZMod (q n)) (m n) (dim c₀ n)) fun _ => Bool,
        (n : ℝ) ^ (-3 : ℝ) ≤ |𝒪.signedAdvantage (lweRounded (dim c₀ n) (m n) (q n) √(b n)) (uniformLaw _)| := by
  have nonzero (n : ℕ) : NeZero (max (n ^ 4) 1) := ⟨by omega⟩
  refine ⟨fun n => max (n ^ 4) 1, (· ^ 3), nonzero, fun n => 1 / n ^ 4, Poly.fp ?_,
    (Filter.eventually_gt_atTop _).mono fun n big =>
      admissible_pow (max_eq_left (Nat.pow_pos (Nat.zero_lt_of_lt big))) h₀ big⟩
  have rank : PolyU (.given unary) fun n => n := .of_unary .given
  poly

end End

/-! ## Corollary 1.4 -/

open End Reg09

/-- An adversary that does as well as decryption. -/
theorem exists_advantage {n m q : ℕ} [NeZero q] (α : ℝ) : ∃ f : View n m q → Bool,
    1 - wrong α n m q false - wrong α n m q true ≤ advantage α fun x => PMF.pure (f x) := by
  refine (Cryptography.exists_test_of_decrypts (keyGen n m (psiBar q α)) encrypt decrypt).imp fun f gap => ?_
  simp only [advantage, cpaAdv, view, PMF.bind_map]
  exact gap.trans ((neg_sub ..).ge.trans (neg_le_abs _))

private theorem exists_adversary_of_wrong_le {n N m : ℕ} {α : ℝ} (hn : 2 ≤ n)
    (h : ∀ μ, wrong α N m (2 ^ n) μ ≤ 2 * exp (-π * Nat.clog 2 n ^ 2)) :
    ∃ 𝒜 : RandomFunction (View N m (2 ^ n)) fun _ => Bool,
      ∀ c : ℝ, 1 ≤ c → (n : ℝ) ^ (-c) ≤ advantage α fun x => (𝒜 x).map (· == some true) := by
  obtain ⟨f, hf⟩ := exists_advantage (n := N) (m := m) (q := 2 ^ n) α
  refine ⟨fun x => .pure (some (f x)), fun c hc => ?_⟩
  have le_half : (n : ℝ) ^ (-c) ≤ 1 / 2 := by logs
  have rare : exp (-π * Nat.clog 2 n ^ 2) ≤ 1 / 23 :=
    exp_neg_pi_mul_le (one_le_pow₀ (Nat.one_le_cast.2 (Nat.clog_pos one_lt_two hn)))
  simp only [PMF.pure_map, show ∀ b : Bool, (some b == some true) = b by decide]
  linarith [h false, h true]

/-- PAPER. For all large `n` there are oracles as the reductions of P04 Table 1.1 ask for: adversaries, not bounded in
time, whose advantage is at least `n^(-c)` for every `c ≥ 1`. -/
theorem adversariesExist {k : ℕ} (hk : 1 ≤ k) : ∀ᶠ n in .atTop, ∀ κ ∈ [k, growing k n],
    ∃ 𝒜 : RandomFunction (View (κ * n) (pairCount κ n) (2 ^ n)) fun _ => Bool,
      ∀ c : ℝ, 1 ≤ c → (n : ℝ) ^ (-c) ≤ advantage (rate n (pairCount κ n)) fun x => (𝒜 x).map (· == some true) := by
  filter_upwards [(wrong_le hk).1.1, (wrong_le hk).2.1, Filter.eventually_ge_atTop 2] with n hFixed hGrowing hn
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨exists_adversary_of_wrong_le hn hFixed, exists_adversary_of_wrong_le hn hGrowing⟩

end QL.P04
