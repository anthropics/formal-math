/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.PRS17.Plain.Main
public import QL.Cited.Reg09.Quantum.Closed
public import QL.Algo.Problems.NonAdaptive
import QL.Prob.Test.Planted
import QL.Num.Logs.Basic
import QL.Lattice.Smoothing.Smooth
public import QL.Prob.Test.Solvers

/-! # PRS17, Theorem 5.1 and Corollary 5.2 on the trusted machine -/

public section

namespace QL.PRS17

open Common Cryptography Process Real Reg09
open Euclid (successiveMinimum smoothingParameter)

attribute [sign] Setting

/-! ## The laws of the outputs, the quantum steps being carried out -/

section
variable {n m q p κ : ℕ} {a w : ℚ} {B : RatMatrix n n} {W : Samples (ZMod q) (ZMod (2 ^ p)) m n → PMF Bool} {ε : ℝ}

/-- `O` gives the laws of the algorithm of Theorem 5.1 with the distinguisher `W`. -/
abbrev DgsLaw [NeZero q] (κ : ℕ) (a : ℚ) (W : Samples (ZMod q) (ZMod (2 ^ p)) m n → PMF Bool) :
    (RatMatrix n n × ℚ → PMF (Coef n)) → Prop :=
  Stepped (fun B ξ y => (decoder m q p κ a B ξ y).call W) (dgs m q κ a)

private theorem growth_sq_pos (n κ j : ℕ) : 0 < OHCP.growth n κ j ^ 2 :=
  pow_pos (one_pos.trans_le (OHCP.one_le_growth ..)) 2

theorem asks_dgs [NeZero q] (hn : 1 ≤ n) (ha : 0 < a) (hw : 0 < w) {ans x} (h : (dgs m q κ a B w).Asked ans x) :
    x.B = B ∧ 0 < x.w :=
  have ⟨e, _, _, _, _, _, _, e', _⟩ := dgs_asked h
  ⟨e, e' ▸ mul_pos (growth_sq_pos ..) (width_pos hn ha hw _)⟩

/-- The output is that of a quantum step at the width `√w`. -/
theorem out_dgs (hn : 1 ≤ n) {c} (h : (dgs m q κ a B w).CanReturn Query.Output c) :
    Query.Output (Ξ := Unit) ⟨B, w, κ, ()⟩ c := by
  obtain ⟨k, e⟩ : ∃ k, 3 * n = k + 1 := ⟨3 * n - 1, by omega⟩
  simp only [dgs_eq, e, descend, iter, bind_eq, pure_eq, out_bind, out_ret] at h
  obtain ⟨_, -, l, ⟨ξ, -, hl⟩, rfl⟩ := h
  have := (out_times (out_pi hl 0)).2
  generalize l 0 = l at this
  cases l with
  | nil => exact fun i => by simp
  | cons c l =>
    have := out_query.1 (this c (by simp))
    rwa [Nat.add_sub_cancel, Nat.sub_self, width, Fin.val_zero, OHCP.growth_zero, pow_zero, one_pow, one_mul,
      mul_one] at this

/-- `dgs_spec` with the quantum steps carried out. -/
theorem DgsLaw.tv_le [NeZero q] {O} (law : DgsLaw κ a W O) (ha : 0 < a) (h1 : a < 1) (hq : 2 * √n ≤ a * q) (hn : 1 ≤ n)
    (hm : 1 ≤ m) (hκ : 100 * n ^ 2 * m ≤ κ) (hW : Distinguishes κ a W) (h : HasIndependentColumns B) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 24) (hw : 0 < w) (hr : √(2 * n) * smoothingParameter ε (latticeOf B) / a ≤ √w) :
    (O (B, w)).totalVariation (Reg09.gauss B √w) ≤ dgsErr n m κ ε := by
  obtain ⟨K, steps, rfl⟩ := law
  exact dgs_spec ha h1 hq hn hm hκ hW h hε hε' hr (steps B h) fun _ _ _ _ _ _ =>
    ⟨rfl, mul_pos (growth_sq_pos ..) (width_pos hn ha hw _)⟩

end

/-! ## The error is polynomial in `κ` -/

open OHCP

section Err

variable {n m κ : ℕ} {ε : ℝ}

variable (hn : 1 ≤ n) (hm : 1 ≤ m) (h : 100 * n ^ 2 * m ≤ κ)
include hn hm h

private theorem imax_calls_le : imax n κ + 1 ≤ κ ^ 35 ∧ calls n κ ≤ κ ^ 95 :=
  imax_calls_le_pow (by nlinarith [Nat.mul_le_mul hn hn]) (by nlinarith)

/-- The number of quantum steps is polynomial in `κ`. -/
private theorem steps_le : steps n m κ ≤ κ ^ 133 := by
  obtain ⟨widths, calls_le⟩ := imax_calls_le hn hm h
  have targets_le : LM09.shiftCount n n ≤ κ := by rw [LM09.shiftCount]; nlinarith
  have rounds_le : 6 * n * m ≤ κ := by nlinarith
  have κ_pos : 0 < κ := by nlinarith
  have pool_le : pool n m κ ≤ κ ^ 2 * (κ ^ 95 * m) + κ ^ 2 * (κ ^ 95 * m) := by
    rw [pool]
    gcongr
    exact Nat.succ_le_of_lt (by positivity)
  calc steps n m κ ≤ 3 * n * (κ ^ 35 * (κ ^ 2 * (κ ^ 95 * m) + κ ^ 2 * (κ ^ 95 * m))) := by rw [steps]; gcongr
    _ = 6 * n * m * κ ^ 132 := by ring
    _ ≤ κ * κ ^ 132 := by gcongr
    _ = κ ^ 133 := by ring

/-- The error of one quantum step that comes from the decoder of Lemma 5.4. -/
private theorem sqrt_bddErr_le (hε : 0 ≤ ε) : √(2 * bddErr n m κ ε) ≤ κ ^ 48 * (√ε + 1 / 2 ^ n) := by
  have samples_le : 8 * (m : ℝ) ≤ κ := mod_cast (by nlinarith [Nat.mul_le_mul hn hn] : 8 * m ≤ κ)
  have rank_le : 2 * (n : ℝ) ≤ κ := mod_cast (by nlinarith : 2 * n ≤ κ)
  have large : (2 : ℝ) ≤ κ := by num
  have search : exp (-κ) ≤ (1 / 2 ^ n) ^ 2 := by logs
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = κ ^ 48 := ⟨_, rfl⟩
  have calls_le : κ * (calls n κ : ℝ) ≤ y ^ 2 := by
    rw [hy, ← pow_mul, pow_succ' _ 95]
    exact mul_le_mul_of_nonneg_left (mod_cast (imax_calls_le hn hm h).2) κ.cast_nonneg
  have two_le : 2 ≤ y ^ 2 := by
    rw [hy, ← pow_mul]
    exact large.trans (le_self_pow₀ (by linarith) (by norm_num))
  rw [← hy]
  refine sqrt_le_iff.2 ⟨by rw [hy]; positivity, ?_⟩
  calc 2 * bddErr n m κ ε = 2 * exp (-κ) + 8 * m * calls n κ * √ε ^ 2 := by rw [bddErr, sq_sqrt hε]; ring
    _ ≤ 2 * (1 / 2 ^ n) ^ 2 + κ * calls n κ * √ε ^ 2 := by gcongr
    _ ≤ y ^ 2 * (1 / 2 ^ n) ^ 2 + y ^ 2 * √ε ^ 2 := by gcongr
    _ ≤ y ^ 2 * (1 / 2 ^ n) ^ 2 + y ^ 2 * √ε ^ 2 + 2 * y ^ 2 * (√ε * (1 / 2 ^ n)) :=
        le_add_of_nonneg_right (by positivity)
    _ = (y * (√ε + 1 / 2 ^ n)) ^ 2 := by ring

/-- With at most `κ^133` steps, the errors add up to `17 κ^133 κ^48 (√ε + 2^(-n))`. -/
theorem dgsErr_add_le (hε : 0 ≤ ε) : dgsErr n m κ ε + 1 / 2 ^ κ ≤ distance n κ ε := by
  have square : 100 * (n : ℝ) ^ 2 ≤ κ := mod_cast (by nlinarith : 100 * n ^ 2 ≤ κ)
  have large : (100 : ℝ) ≤ κ := mod_cast (by nlinarith [Nat.mul_le_mul hn hn] : 100 ≤ κ)
  have rank_le : n ≤ κ := by nlinarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = κ ^ 48 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = κ ^ 133 := ⟨_, rfl⟩
  have le_y : κ ≤ y := hy ▸ le_self_pow₀ (by linarith) (by norm_num)
  have one_le_z : 1 ≤ z := hz ▸ one_le_pow₀ (by linarith)
  have steps_le : steps n m κ ≤ z := hz ▸ mod_cast steps_le hn hm h
  have first_le : (imax n κ + 1 : ℕ) * pool n m κ ≤ z :=
    le_trans (mod_cast Nat.le_mul_of_pos_left _ (by omega)) steps_le
  obtain ⟨E, hE⟩ : ∃ E, E = y * (√ε + 1 / 2 ^ n) := ⟨_, rfl⟩
  have half_le : 1 / 2 ^ n ≤ √ε + 1 / 2 ^ n := le_add_of_nonneg_left (sqrt_nonneg ε)
  have rank_err : 1 / 2 ^ n ≤ E := hE ▸ half_le.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  have prec_err : 1 / 2 ^ κ ≤ E := le_trans (by gcongr; exact one_le_two) rank_err
  have boot_err : bootErr n ≤ E := by
    rw [bootErr, div_eq_mul_one_div, hE]
    gcongr <;> linarith [sq_nonneg (n : ℝ)]
  have decoder_err : √(2 * bddErr n m κ ε) ≤ E := hE ▸ hy ▸ sqrt_bddErr_le hn hm h hε
  calc dgsErr n m κ ε + 1 / 2 ^ κ = (imax n κ + 1 : ℕ) * pool n m κ * (bootErr n + 1 / 2 ^ n) +
        steps n m κ * (√(2 * bddErr n m κ ε) + 11 * (1 / 2 ^ n) + 1 / 2 ^ κ + 1 / 2 ^ n) + 1 * (1 / 2 ^ κ) := by
        rw [dgsErr]; ring
    _ ≤ z * (E + E) + z * (E + 11 * E + E + E) + z * E := by
        gcongr
        rw [bootErr]
        positivity
    _ = 17 * (z * E) := by ring
    _ ≤ κ * (z * E) := by
        have := le_trans (by positivity) rank_err
        gcongr
        linarith
    _ = distance n κ ε := by
        rw [distance, hE, hz, hy, ← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_add]

end Err

/-! ## The real rate; the programs -/

open Filter

section
variable {n m q p κ : ℕ} {α ε : ℝ} {a : ℚ} {B : RatMatrix n n} [NeZero q] {W : Test n m q p}

/-- PAPER. The hypotheses of [PRS17] Theorem 5.1, in the form `Setting` for programs that are given a rational number,
hold for a real rate `α` and its first `lg (κ m q)` binary digits, rounded up, if the advantage is at least `2/κ`. The
source does not say how `α` is given. -/
theorem Setting.of_digits {n m q p κ j : ℕ} [NeZero q] {α : ℝ} {a : ℚ} {W : Test n m q p} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hκ : 100 * n ^ 2 * m ≤ κ) (hq : 2 * √n ≤ α * q) (hj : κ * m * q ≤ 2 ^ j) (le : α ≤ a) (near : a ≤ α + 1 / 2 ^ j)
    (lt : a < 1) (hW : 2 / κ ≤ |W.signedAdvantage (lweTorus n m q p α) (uniformLaw _)|) : Setting κ α a W := by
  have large : 1 ≤ α * q := by linarith [one_le_sqrt.2 (show (1 : ℝ) ≤ n from mod_cast hn)]
  have loss : m * (a / α - 1) ≤ 1 / κ := rate_loss_le (lt_of_lt_of_le (by positivity) hκ) large hj near
  exact ⟨hn, hm, hκ, pos_of_mul_pos_left (one_pos.trans_le large) q.cast_nonneg, le, lt, hq,
    by linarith [show (2 : ℝ) / κ = 1 / κ + 1 / κ by ring]⟩

namespace Setting

variable (h : Setting κ α a W)
include h

theorem pos : 0 < a := mod_cast h.α_pos.trans_le h.le

theorem le_one : α ≤ 1 := h.le.trans (mod_cast h.lt.le)

theorem distinguishes : Distinguishes κ a W.test := by
  have close := (adv_le_tv W.test ..).trans (tv_lweTorus_le h.α_pos h.le)
  have large : 1 / κ + m * (a / α - 1) ≤ Cryptography.testAdvantage W.test (lweTorus n m q p α) (uniformLaw _) := by
    simpa only [Cryptography.testAdvantage, Cryptography.signedAdvantage, RandomFunction.acc_test,
      RandomFunction.signedAdvantage] using h.adv
  exact le_of_add_le_add_right
    (large.trans ((adv_triangle ..).trans ((add_le_add_left close _).trans_eq (add_comm ..))))

theorem div_le {x : ℝ} (hx : 0 ≤ x) : x / a ≤ x / α := div_le_div_of_nonneg_left hx h.α_pos h.le

private theorem sq_le : 100 * (n : ℝ) ^ 2 ≤ κ := mod_cast (Nat.le_mul_of_pos_right _ h.samples).trans h.conf

private theorem hundred_le : (100 : ℝ) ≤ κ :=
  (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (mod_cast h.rank))).trans h.sq_le

theorem two_le_distance (hε : ¬ε ≤ 1 / 24) : 2 ≤ distance n κ ε := by
  have root : 1 / 50 ≤ √ε := le_sqrt_of_sq_le (by linarith)
  have power : (100 : ℝ) ≤ κ ^ 182 := h.hundred_le.trans (le_self_pow₀ (by linarith [h.hundred_le]) (by omega))
  calc (2 : ℝ) = 100 * (1 / 50 + 0) := by norm_num
    _ ≤ _ := by
      unfold distance
      gcongr
      positivity

/-- Theorem 5.1 for the real rate; `2^-κ` is kept for the approximation by a program. -/
theorem tv_le {w : ℚ} {O} (law : DgsLaw κ a W.test O) (hB : HasIndependentColumns B) (hε : 0 < ε)
    (hr : √(2 * n) * smoothingParameter ε (latticeOf B) / α ≤ √w) :
    (O (B, w)).totalVariation (Reg09.gauss B √w) ≤ distance n κ ε - 1 / 2 ^ κ := by
  rw [le_sub_iff_add_le]
  by_cases hε' : ε ≤ 1 / 24
  · exact (add_le_add_left (law.tv_le h.pos h.lt (h.large.trans (by gcongr; exact h.le)) h.rank h.samples h.conf
      h.distinguishes hB hε hε' (pos_of_eta_le h.rank h.α_pos hB hε hr)
      ((h.div_le (by have := Euclid.eta_nonneg ε (latticeOf B); positivity)).trans hr)) _).trans
        (dgsErr_add_le h.rank h.samples h.conf hε.le)
  · have : (1 : ℝ) / 2 ^ κ ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)
    linarith [h.two_le_distance hε', (O (B, w)).tv_le_one (Reg09.gauss B √w)]

/-- `tv_le` in the form that `Carries` reads. -/
theorem accurate : Accurate κ (DgsLaw κ a W.test) (· ≤ ·) α (distance n κ) where
  n_pos := h.rank
  α_pos := h.α_pos
  le_one := h.le_one
  of_lt := le_of_lt
  le := id
  small {ε} small := by_contra fun large => by linarith [h.two_le_distance (ε := ε) (by linarith)]
  near hε law hB wide := h.tv_le law hB hε wide

/-- The choice `ε = 2^(-n)`. -/
private theorem gapFailure_le : gapErr n (distance n κ (2⁻¹ ^ n)) ≤ κ ^ 186 / √2 ^ n := by
  have root : √(2⁻¹ ^ n) = 1 / √2 ^ n := by
    rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), div_mul_div_comm, ← mul_pow, mul_self_sqrt zero_le_two]
    simp
  have half : (1 : ℝ) / 2 ^ n ≤ 1 / √2 ^ n := by gcongr; exact sqrt_le_iff.2 (by norm_num)
  have quarter : (1 : ℝ) / 4 ^ n ≤ 1 / √2 ^ n := le_trans (by gcongr; norm_num) half
  have square := h.sq_le
  have large := h.hundred_le
  have rank : (1 : ℝ) ≤ n := mod_cast h.rank
  have calls : (n : ℝ) * (256 * n ^ 4 + 3) ≤ κ ^ 3 :=
    calc _ ≤ (n : ℝ) ^ 2 * (256 * n ^ 4 + 3 * n ^ 4) := by
          gcongr; exacts [by nlinarith, by linarith [one_le_pow₀ (n := 4) rank]]
      _ ≤ (100 * n ^ 2) ^ 3 := by nlinarith [one_le_pow₀ (n := 6) rank]
      _ ≤ _ := by gcongr
  have power := one_le_pow₀ (n := 182) (show (1 : ℝ) ≤ κ by linarith)
  rw [gapErr, distance, root, show (κ : ℝ) ^ 186 = κ * κ ^ 3 * κ ^ 182 by rw [← pow_succ', ← pow_add],
    div_eq_mul_one_div _ (4 ^ n), div_eq_mul_one_div (_ * _)]
  generalize (κ : ℝ) ^ 182 = y at *
  calc _ ≤ n * ((256 * n ^ 4 + 3) * (y * (1 / √2 ^ n + 1 / √2 ^ n)) + (256 * n ^ 4 + 3) * (y * (1 / √2 ^ n))) := by
        gcongr
        exacts [by linarith, quarter.trans (le_mul_of_one_le_left (by positivity) power)]
    _ = 3 * (n * (256 * n ^ 4 + 3)) * y * (1 / √2 ^ n) := by ring
    _ ≤ _ := by gcongr; linarith

/-- The choice `ε = κ^(-368)`. -/
private theorem failure_le (le : κ ^ 184 ≤ 2 ^ n) : givpErr n (distance n κ (1 / (κ ^ 184) ^ 2)) ≤ 1 / 3 := by
  have square := h.sq_le
  have large := h.hundred_le
  have le : (κ : ℝ) ^ 184 ≤ 2 ^ n := mod_cast le
  have half : (1 : ℝ) / 2 ^ n ≤ 1 / κ ^ 184 := by gcongr
  have power : (1 : ℝ) / κ ^ 184 ≤ (1 / κ ^ 2) ^ 7 := by
    rw [one_div_pow, ← pow_mul]
    gcongr
    exacts [by linarith, by norm_num]
  have span : (9 / 10 : ℝ) ^ n ≤ 1 / κ ^ 2 := nine_tenths_pow_le (by positivity) (half.trans power)
  have quarter : (1 : ℝ) / 4 ^ n ≤ 1 / κ ^ 2 :=
    (one_div_pow ..).ge.trans ((pow_le_pow_left₀ (by norm_num) (by norm_num) n).trans span)
  have hn : (n : ℝ) ≤ κ := by nlinarith
  rw [givpErr, distance, ← one_div_pow, sqrt_sq (by positivity), div_eq_mul_one_div (_ ^ 2)]
  calc _ ≤ (κ : ℝ) * (κ ^ 182 * (1 / κ ^ 184 + 1 / κ ^ 184)) + κ * (1 / κ ^ 2) + κ * (1 / κ ^ 2) := by
        gcongr <;> nlinarith
    _ = 4 / κ := by
      rw [show 184 = 182 + 2 from rfl, pow_add]
      field_simp
      norm_num
    _ ≤ _ := by rw [div_le_iff₀ (by linarith)]; linarith

/-- By Reg09 Lemma 2.12. -/
private theorem mul_eta_le (hB : HasIndependentColumns B) :
    2 * √2 * n / α * smoothingParameter (1 / (κ ^ 184) ^ 2) (latticeOf B) ≤
      factor n κ α * successiveMinimum (latticeOf B) n := by
  have square := h.sq_le
  have large := h.hundred_le
  have log_nonneg := log_nonneg (x := κ) (by linarith)
  have log_le : Real.log (2 * n * (1 + 1 / (1 / (κ ^ 184) ^ 2))) ≤ 369 * Real.log κ := by
    rw [one_div_one_div, show 369 * Real.log κ = Real.log (κ * (κ ^ 184) ^ 2) by
      rw [← pow_mul, ← pow_succ', log_pow]; norm_num]
    have one_le : (1 : ℝ) ≤ (κ ^ 184) ^ 2 := one_le_pow₀ (one_le_pow₀ (by linarith))
    generalize ((κ : ℝ) ^ 184) ^ 2 = y at *
    exact log_le_log (by positivity) (by nlinarith [show 4 * (n : ℝ) ≤ κ by nlinarith])
  have root_le : 2 * √2 * √(Real.log (2 * n * (1 + 1 / (1 / (κ ^ 184) ^ 2))) / π) ≤ 31 * √(Real.log κ) := by
    refine (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (show _ ≤ (10.9 : ℝ) ^ 2 * Real.log κ from
      (div_le_iff₀ pi_pos).2 (by nlinarith [pi_gt_d2]))) (by positivity)).trans ?_
    have root_two : √2 ≤ 17 / 12 := sqrt_le_iff.2 (by norm_num)
    rw [sqrt_mul (by positivity), sqrt_sq (by positivity)]
    nlinarith [sqrt_nonneg (Real.log κ)]
  rw [factor, mul_right_comm 31]
  exact mul_eta_le_of_le hB h.α_pos (by positivity) root_le

end Setting

/-- The programs carry out `dgs`, `givp` and `gapSvp` with the quantum steps of Theorem 5.1. -/
abbrev Runs {M : Type 1} (R : Access M) (P₁ P₂ P₃ : M) {Z : Type} [Enc Z] (u : ℕ) (z : Z) (κ : ℕ) (a : ℚ)
    (W : Test n m q p) : Prop :=
  Carries R P₁ P₂ P₃ u z κ (DgsLaw κ a W.test)

namespace Runs

variable {M : Type 1} {R : Access M} {P₁ P₂ P₃ : M} {Z : Type} [Enc Z] {u : ℕ} {z : Z} {δ r : ℝ}
  (run : Runs R P₁ P₂ P₃ u z κ a W) (h : Setting κ α a W)
include run h

/-- PRS17 Theorem 5.1 -/
theorem samples (hε : 0 < ε) (hδ : distance n κ ε ≤ δ) :
    R.Samples P₁ u z n (√(2 * n) * smoothingParameter ε · / α ≤ ·) δ :=
  Carries.samples run h.accurate hε hδ

/-- PRS17 Corollary 5.2 for `GIVP` -/
theorem givp (hε : 0 < ε) (hr : r ≤ 1 - givpErr n (distance n κ ε)) :
    R.Solves P₂ u z (GIVP n (2 * √2 * n / α) (smoothingParameter ε)) r :=
  Carries.givp run h.accurate hε (.refl _) hr

/-- PRS17 Corollary 5.2 for `SIVP` -/
theorem sivp (le : κ ^ 184 ≤ 2 ^ n) : R.Solves P₂ u z (SIVP n (factor n κ α)) (2 / 3) :=
  have large := h.hundred_le
  Carries.givp run h.accurate (by positivity) (sub_SIVP_GIVP fun _ => h.mul_eta_le)
    (by linarith [h.failure_le le])

/-- PRS17 Corollary 5.2 for `GapSVP` -/
theorem gapSvp (hr : r ≤ 1 - κ ^ 186 / √2 ^ n) : R.Solves P₃ u z (GapSVP n (100 * √2 * n / α)) r :=
  Carries.gapSvp run h.accurate (hr.trans (sub_le_sub_left h.gapFailure_le 1))

end Runs

end

section
variable {Γ : Ctx} {n m q p κ : Γ.ι → ℕ} [∀ i, NeZero (q i)] {a : Γ.ι → ℚ} (hn : PolyU Γ n) (hm : PolyU Γ m)
  (hq : Poly Γ q) (hp : PolyU Γ p) (hκ : PolyU Γ κ) (ha : Poly Γ a)
  {I : Γ.ι → Type} [∀ i, Enc (I i)] {f : ∀ i, Samples (ZMod (q i)) (ZMod (2 ^ p i)) (m i) (n i) → I i}

include hn hm hq hκ ha in
variable (f) in
private theorem sampler_dgs : Sampler Γ n κ (fun i => 1 ≤ n i ∧ 0 < a i)
    (fun i (W : RandomFunction (I i) fun _ => Bool) B ξ y =>
      (decoder (m i) (q i) (p i) (κ i) (a i) B ξ y).call (RandomFunction.test fun y => W (f i y)))
    (fun i => dgs (m i) (q i) (κ i) (a i))
    (fun i x y => (decoderText (m i) (q i) (p i) (κ i) (a i) x.B x.ξ y).answered (S := distSig (n i) (m i) (q i) (p i))
      fun y => putTest (f i y)) fun i => dgsText (m i) (q i) (κ i) (a i) where
  prec := hκ
  rank _ := And.left
  samples := effT_dgs hn.weaken hm.weaken hq.weaken hκ.weaken ha.weaken Poly.var.fst Poly.var.snd fun p => p.2.2.2.1
  party _ _ _ := rfl
  asks _ _ _ _ _ good pos := asks_dgs good.1 good.2 pos
  heads := (small_heads hn.weaken hq.weaken hκ.weaken ha.weaken Poly.var.fst Poly.var.snd).mono
    fun _ _ ⟨_, _, o, e⟩ => have ⟨basis, prec, _, i, lt, j, le, width, _⟩ := dgs_asked o
      ⟨(⟨i⟩, ⟨j⟩), ⟨lt.le, le⟩, by rw [e, Query.head, basis, prec, width]⟩
  out _ _ _ _ good := out_dgs good.1
  decodes _ _ _ _ _ := by
    simp only [party_answered, call_subst]
    rfl

include hn hm hq hp hκ ha in
/-- The samples are put to the circuit in the form `f`. -/
private theorem decoder_test {rd : List Bool → Option Bool} (read : Poly (Γ.all fun _ => List Bool) fun x => rd x.2.1)
    (hf : Poly (Γ.all fun i => Samples (ZMod (q i)) (ZMod (2 ^ p i)) (m i) (n i)) fun x => f x.1 x.2.1)
    (short : Small Γ I ⊤) :
    Decoder Γ (n := n) (fun _ => rd) (fun i => f i 0) fun i x y =>
      (decoderText (m i) (q i) (p i) (κ i) (a i) x.B x.ξ y).answered (S := distSig (n i) (m i) (q i) (p i))
      fun y => putTest (f i y) := by
  have idle := poly_zero_samples hn hm hq ((Poly.const 2).nat_pow hp)
  have put {Δ : Ctx} {φ : Δ.ι → Γ.ι} (le : Δ.Le Γ φ) :
      EffT (Δ.all fun j => Samples (ZMod (q (φ j))) (ZMod (2 ^ p (φ j))) (m (φ j)) (n (φ j))) (fun _ => false)
        (fun _ => ⊤) fun x => putTest (f (φ x.1) x.2.1) :=
    (effT_putTest (P := fun _ _ => True) (ex := fun _ => false)).le
      (Ctx.Le.refl.cut (hf.le le.under) fun _ => trivial)
  exact ⟨read, short, hf.le (Ctx.Le.refl.cut idle fun _ => trivial), fun le hx basis hy valid => .answered
    (fun _ _ => True) (effT_decoder (hn.le le) (hm.le le) (hq.le le) (hp.le le) (hκ.le le) (ha.le le)
      basis (poly_parts hx).2.2.2 hy fun j => (valid j).basis) (fun _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) (put le)⟩

end

/-- The parameters are given; their sum, but for the modulus, bounds the time. -/
private theorem polys_told {ι : Type} (n m q p κ : ι → ℕ) (a : ι → ℚ) :
    let Γ := told (fun i => n i + m i + p i + κ i) fun i => (n i, m i, q i, p i, κ i, a i)
    PolyU Γ n ∧ PolyU Γ m ∧ Poly Γ q ∧ PolyU Γ p ∧ PolyU Γ κ ∧ Poly Γ a := by
  intro Γ
  have given : Poly Γ fun i => (n i, m i, q i, p i, κ i, a i) := poly_told.2
  have modulus : Poly Γ fun i => (q i, p i, κ i, a i) := given.snd.snd
  have rest : Poly Γ fun i => (κ i, a i) := modulus.snd.snd
  exact ⟨polyU_told given.fst (by omega), polyU_told given.snd.fst (by omega), modulus.fst,
    polyU_told modulus.snd.fst (by omega), polyU_told rest.fst (by omega), rest.snd⟩

/-- The printed form: negligible errors. -/
private theorem reaches {m q p κ : ℕ → ℕ} [∀ n, NeZero (q n)] {α : ℕ → ℝ} {a : ℕ → ℚ}
    {W : ∀ n, Test n (m n) (q n) (p n)} {M : Type 1} {R : ℕ → Access M} {Z : Type} [Enc Z] {u : ℕ → ℕ} {z : ℕ → Z}
    {P P' P'' : M} (hκ : PolyBounded κ)
    (run : ∀ n, Setting (κ n) (α n) (a n) (W n) → Runs (R n) P P' P'' (u n) (z n) (κ n) (a n) (W n)) :
    Reaches R u z (fun n => Setting (κ n) (α n) (a n) (W n)) (· ≤ ·) α (fun n => factor n (κ n) (α n)) P P' P'' :=
  have large : ∀ᶠ n in atTop, κ n ^ 184 ≤ 2 ^ n := by asymp
  Carries.reaches run (fun _ h => h.accurate) (fun _ _ => by negl [distance])
    (large.mono fun n large h => (run n h).sivp h large)

/-- The parameters of the statements on circuits. -/
private structure Told : Type where
  (n m q p κ : ℕ)
  a : ℚ
  pos : NeZero q

attribute [local instance] Told.pos

/-- PRS17 Theorem 5.1 and Corollary 5.2, by programs that follow the printed algorithms. -/
theorem exists_asPrinted (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢) :
    ∃ᵈ (s₁ : MadeBoxAfter) (s₂ : MadeBoxAfter) (s₃ : MadeBoxAfter), AsPrinted 𝒢.Gate s₁.prog s₂.prog s₃.prog := by
  have := fits.kitted
  obtain ⟨cnot, _⟩ := Gates.Kitted.exists_cnot (G := 𝒢.Gate)
  obtain ⟨hn, hm, hq, hp, hκ, ha⟩ := polys_told Told.n Told.m Told.q Told.p Told.κ Told.a
  have given : Poly (.given fun x : Told => (x.n, x.m, x.q, x.p, x.κ, x.a)) fun x => (x.n, x.m, x.q, x.p, x.κ, x.a) :=
    .given
  obtain ⟨s₁, s₂, s₃, H⟩ := (sampler_dgs hn hm hq hκ ha fun _ => id).exists_follow (G := 𝒢.Gate)
    (decoder_test hn hm hq hp hκ ha Poly.var.list_head? .var (by size)) (fun _ => reads_test) (by poly)
  have runs {n m q p κ} [pos : NeZero q] {α a} (b : QBox 𝒢.Gate) (h : Setting κ α a (b.test : Test n m q p)) :=
    (H ⟨n, m, q, p, κ, a, pos⟩ ⟨h.rank, h.pos⟩).2 b
  refine ⟨s₁, s₂, s₃, ⟨s₁.untold, s₂.untold, s₃.untold⟩, fun n m q p κ _ α a b h => ?_,
    fun m q p κ _ α a b bounded => reaches bounded fun n => runs (b n),
    cnot, inferInstance, inferInstance, inferInstance, fun n m q p κ pos a hn ha =>
      (H ⟨n, m, q, p, κ, a, pos⟩ ⟨hn, ha⟩).1⟩
  have run : Runs _ _ _ _ _ _ κ a b.test := runs b h
  exact ⟨fun _ hε => run.samples h hε le_rfl, fun _ hε => run.givp h hε le_rfl, run.sivp h, run.gapSvp h le_rfl⟩

/-- PRS17 Theorem 5.1, Corollary 5.2 for an algorithm `W` that gets samples in the form `f`. -/
theorem exists_following {ζ : Type} [Enc ζ] {u m q p κ : ℕ → ℕ} {z : ℕ → ζ} [∀ n, NeZero (q n)] {a : ℕ → ℚ}
    {I : ℕ → Type} [∀ n, Enc (I n)] [∀ n, Enc.Injective (I n)] [∀ n, Dec (I n)]
    {W : ∀ n, RandomFunction (I n) fun _ => Bool} {R : ∀ n, I n → Text outcomeSig (Option Bool)}
    {f : ∀ n, Samples (ZMod (q n)) (ZMod (2 ^ p n)) (m n) n → I n} (hn : PolyU (told u z) fun n => n)
    (hm : PolyU (told u z) m) (hq : Poly (told u z) q) (hp : PolyU (told u z) p) (hκ : PolyU (told u z) κ)
    (ha : Poly (told u z) a)
    (hf : Poly ((told u z).all fun n => Samples (ZMod (q n)) (ZMod (2 ^ p n)) (m n) n) fun y => f y.1 y.2.1)
    (short : Small (told u z) I ⊤) (decode : PolyDec (told u z) I)
    (given : Delivers ((told u z).all I) (fun y => R y.1 y.2.1) fun y => W y.1 y.2.1) :
    ∃ᵈ (s₁ : MadeQ) (s₂ : MadeQ) (s₃ : MadeQ), ∀ n, 1 ≤ n ∧ 0 < a n →
      Reg09.Follow (@Running _ _ _ _ (R n)) (n := n) s₁.qalg s₂.qalg s₃.qalg (u n) (z n) reading (κ n)
        (fun x y => (decoderText (m n) (q n) (p n) (κ n) (a n) x.B x.ξ y).answered (S := distSig n (m n) (q n) (p n))
          fun y => putTest (f n y)) (dgsText (m n) (q n) (κ n) (a n)) ∧
      Runs @PolyQuantumProgram.Returns s₁.qalg s₂.qalg s₃.qalg (u n) (z n) (κ n) (a n) fun y => W n (f n y) :=
  (sampler_dgs hn hm hq hκ ha f).exists_running (decoder_test hn hm hq hp hκ ha (.reading .bool .var) hf short) given
    decode

variable {m q p κ : ℕ → ℕ} [∀ n, NeZero (q n)] (α : ℕ → ℝ) {a : ℕ → ℚ} {W : ∀ n, Test n (m n) (q n) (p n)}
  (bounded : PolyBounded κ)
include bounded

/-- The uniform form by these programs. -/
private theorem exists_reachedBy {runs} {R} (given : Delivers (.given (handed m q p a)) R fun y => W y.1 y.2)
    (hR : ∀ n s, runs n s (R ⟨n, s⟩)) :
    ∃ᵈ (s₁ : MadeQAfter) (s₂ : MadeQAfter) (s₃ : MadeQAfter), ReachedBy (s₁.qalg, s₂.qalg, s₃.qalg) κ α a W runs := by
  obtain ⟨hn, hm, hq, hp, hκ, ha⟩ := polys_told (fun n => n) m q p κ a
  obtain ⟨s₁, s₂, s₃, H⟩ := exists_following (W := W) (R := fun n s => R ⟨n, s⟩) (f := fun _ => id) hn hm hq hp hκ ha
    .var (by size) (Reg09.polyDec_samples hn hm hq hp) (given.le (le_handed hn hm hq hp ha))
  have input := Poly.given (x := fun n => (n, m n, q n, p n, κ n, a n))
  have rest := input.snd.snd.snd
  have bound : Poly (.given fun n => (n, m n, q n, p n, κ n, a n)) fun n : ℕ => n + m n + p n + κ n :=
    ((input.fst.nat_add input.snd.fst).nat_add rest.fst).nat_add rest.snd.fst
  obtain ⟨s₁, s₂, s₃, H⟩ := exists_untold (n := fun n => n) (Ξ := fun n => Supply n (κ n))
    (I := fun n => Samples (ZMod (q n)) (ZMod (2 ^ p n)) (m n) n) (O := fun _ => Bool) bound s₁ s₂ s₃ H
  exact ⟨s₁, s₂, s₃, rfl, rfl, rfl, _, hR,
    reaches bounded fun n setting => (H n ⟨setting.rank, setting.pos⟩).2,
    fun n pos pos' => (H n ⟨pos, pos'⟩).1⟩

/-- The programs for a classical test. -/
theorem exists_reachedClassical {t : Code} (ht : t.Samples (handed m q p a) fun y => W y.1 y.2) :
    ∃ᵈ (s₁ : MadeQAfter) (s₂ : MadeQAfter) (s₃ : MadeQAfter),
      ReachedBy (s₁.qalg, s₂.qalg, s₃.qalg) κ α a W fun n s => t.Draw (handed m q p a ⟨n, s⟩) :=
  have ⟨_, given, runs⟩ := ht.exists_delivers
  exists_reachedBy α bounded given fun n s => runs ⟨n, s⟩

/-- The programs for a quantum test. -/
theorem exists_reachedQuantum {g f : Code} (h : QPTBy g f (handed m q p a) fun y => W y.1 y.2) :
    ∃ᵈ (s₁ : MadeQAfter) (s₂ : MadeQAfter) (s₃ : MadeQAfter),
      ReachedBy (s₁.qalg, s₂.qalg, s₃.qalg) κ α a W fun n s => RunQ g f (handed m q p a ⟨n, s⟩) :=
  have ⟨_, given, runs⟩ := h.exists_delivers .refl PolyDec.bool.option
  exists_reachedBy α bounded given fun n s => runs ⟨n, s⟩

end QL.PRS17
