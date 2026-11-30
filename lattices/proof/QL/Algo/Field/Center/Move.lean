/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Algo.Lattice.Rat.Chol
public import QLStatement.Cited.Text.LWE.OHCP
import QL.Num.App.Functions
import QL.Run.Texts.Draw
import QL.LinAlg.Euclid.Points

/-! # The steps `v_i` of the random walk of [PRS17, Proposition 4.4] -/

public section

namespace QL.OHCP

open Real Cryptography Common Draw

variable {α β : Type} {n k κ j u : ℕ} {σ : Bool} {d l s : ℚ}

private theorem mul_le_pr_bind (μ : PMF α) {f : α → PMF β} {B : Set β} (a : α) {c : ℝ} (h : c ≤ (f a).prob B) :
    μ.prob {a} * c ≤ (μ.bind f).prob B :=
  (mul_comm ..).trans_le (PMF.mul_pr_le_pr_bind (by rintro _ _ rfl; exact h))

/-- A uniform point of `n⁻¹ ℤ ∩ [0, 1)` lies in `[a, b]` with probability at most `b - a + 1/n`. -/
private theorem pr_grid_le (hn : 1 ≤ n) {a b : ℝ} (hab : a ≤ b) :
    (uniformBelow n).prob {u | (u / n : ℝ) ∈ Set.Icc a b} ≤ b - a + 1 / n := by
  have pos : (0 : ℝ) < n := mod_cast hn
  refine (pr_uniformBelow hn _).trans_le ((div_le_iff₀ pos).2 ?_)
  have card_le : ((Finset.range n).filter (· ∈ {u : ℕ | (u / n : ℝ) ∈ Set.Icc a b})).card ≤
      (Finset.Icc ⌈a * n⌉ ⌊b * n⌋).card := by
    refine Finset.card_le_card_of_injOn (↑) (fun u hu => ?_) Nat.cast_injective.injOn
    obtain ⟨lo, hi⟩ := (Finset.mem_filter.1 hu).2
    exact Finset.mem_Icc.2 ⟨Int.ceil_le.2 ((le_div_iff₀ pos).1 lo), Int.le_floor.2 ((div_le_iff₀ pos).1 hi)⟩
  have count : ((Finset.Icc ⌈a * n⌉ ⌊b * n⌋).card : ℝ) ≤ (b - a) * n + 1 := by
    rw [Int.card_Icc, ← Int.cast_natCast, Int.ofNat_toNat, Int.cast_max, max_le_iff]
    push_cast
    exact ⟨by linarith [Int.le_ceil (a * n), Int.floor_le (b * n)], by nlinarith⟩
  calc _ ≤ (b - a) * n + 1 := le_trans (by convert (Nat.cast_le (α := ℝ)).2 card_le) count
    _ = _ := by field_simp

private theorem pr_fair (σ : Bool) : fair.prob {σ} = 1 / 2 := by simp [fair, PMF.real]

/-- The law of the vector `v_i`. -/
@[expose] noncomputable def move [∀ q : ℚ, HasApp (exp q)] (k κ : ℕ) (d : ℚ) : PMF (Fin k → ℚ) := do
  let j ← uniformBelow k
  let u ← uniformBelow (2 ^ depth k κ)
  let σ ← fair
  return vec k j σ (d / 2 ^ depth k κ * shrink k κ u)

theorem mem_support_move [∀ q : ℚ, HasApp (exp q)] (hk : 1 ≤ k) {v} (h : v ∈ (move k κ d).support) :
    ∃ j u σ, j < k ∧ u < 2 ^ depth k κ ∧ v = vec k j σ (d / 2 ^ depth k κ * shrink k κ u) := by
  simp only [move, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
    mem_support_uniformBelow hk, mem_support_uniformBelow Nat.one_le_two_pow] at h
  obtain ⟨j, hj, u, hu, σ, -, e⟩ := h
  exact ⟨j, u, σ, hj, hu, e⟩

private theorem pt_vec (hj : j < k) :
    toSpace (vec k j σ l) = EuclideanSpace.single ⟨j, hj⟩ (if σ then (l : ℝ) else -l) := by
  ext i
  simp only [castPoint_apply, eq_ratCast, vec, PiLp.single_apply, Fin.ext_iff]
  split_ifs <;> simp

private theorem norm_vec (hj : j < k) : ‖toSpace (vec k j σ l)‖ = |(l : ℝ)| := by
  rw [pt_vec hj]; cases σ <;> simp [-Rat.norm_cast_real]

/-! ## The parameters -/

/-- The hypothesis on the confidence parameter. -/
structure Confident (k κ : ℕ) : Prop where
  pos : 1 ≤ k
  le : 20 * log (k + 1) ≤ κ

/-- `exp(-λ/2)` -/
@[expose] noncomputable def tiny (k κ : ℕ) : ℝ := exp (-depth k κ / 2)

theorem tiny_pos (k κ : ℕ) : 0 < tiny k κ := exp_pos _

theorem tiny_sq (k κ : ℕ) : tiny k κ ^ 2 = exp (-depth k κ) := by
  rw [tiny, ← exp_nat_mul]
  ring_nf

private theorem inv_pow_le_tiny (k κ : ℕ) : 1 / 2 ^ depth k κ ≤ tiny k κ := by
  rw [one_div, ← inv_pow, tiny, neg_div]
  exact half_pow_le_exp_neg (by linarith [(depth k κ).cast_nonneg (α := ℝ)])

namespace Confident

variable (h : Confident k κ)
include h

@[sign] theorem one_le : (1 : ℝ) ≤ k := mod_cast h.pos

@[sign] theorem thirteen_le : (13 : ℝ) ≤ κ := by
  have log_le : log 2 ≤ log (k + 1) := log_le_log two_pos (by linarith [h.one_le])
  linarith [h.le, log_two_gt_d9]

theorem le_rounds : 2000 ≤ rounds k κ := by
  have large : 13 ≤ κ := mod_cast h.thirteen_le
  exact le_mul_of_le_of_one_le (Nat.le_mul_of_pos_right _ (by positivity)) (Nat.one_le_pow _ _ h.pos)

theorem le_depth : 20 * κ * (k : ℝ) ^ 2 ≤ depth k κ := by
  have two_le : 2 ≤ Nat.clog 2 (rounds k κ) := (Nat.lt_clog_iff_pow_lt one_lt_two).2 (by linarith [h.le_rounds])
  have depth_ge : 10 * κ * k ^ 2 * 2 ≤ depth k κ := Nat.mul_le_mul_left _ two_le
  exact_mod_cast (by linarith : 20 * κ * k ^ 2 ≤ depth k κ)

theorem mul_le_depth : 20 * (κ : ℝ) ≤ depth k κ :=
  (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.one_le)).trans h.le_depth

private theorem tiny_le_exp : tiny k κ ≤ exp (-(10 * κ)) := exp_le_exp.2 (by linarith [h.mul_le_depth])

theorem tiny_le : tiny k κ ≤ 1 / (10 * κ) := by
  refine h.tiny_le_exp.trans ?_
  rw [exp_neg, one_div]
  gcongr
  linarith [add_one_le_exp (10 * κ : ℝ)]

private theorem tiny_le_const : tiny k κ ≤ 1 / 130 := h.tiny_le.trans (by gcongr; linarith [h.thirteen_le])

private theorem two_mul_sqrt_le : 2 * √k ≤ exp κ := by
  have root : √k ≤ k := sqrt_le_iff.2 ⟨by positivity, by nlinarith [h.one_le]⟩
  have dim : (k : ℝ) + 1 ≤ exp (κ / 20) := (log_le_iff_le_exp (by positivity)).1 (by linarith [h.le])
  calc 2 * √k ≤ exp (κ / 2) * exp (κ / 20) := by
        gcongr <;> linarith [add_one_le_exp (κ / 2 : ℝ), h.thirteen_le]
    _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.2 (by linarith [h.thirteen_le])

/-- The number `exp(-2 κ x)` is computed from below, with a small relative error. -/
private theorem shrink_mem [∀ q : ℚ, HasApp (exp q)] (hu : u < 2 ^ depth k κ) : (shrink k κ u / 2 ^ depth k κ : ℝ) ∈
    Set.Icc ((1 - tiny k κ) * exp (-(2 * κ * (u / 2 ^ depth k κ)))) (exp (-(2 * κ * (u / 2 ^ depth k κ)))) := by
  have exact : ((-(2 * κ * u / 2 ^ depth k κ) : ℚ) : ℝ) = -(2 * κ * (u / 2 ^ depth k κ)) := by push_cast; ring
  have near := abs_le.1 (app_spec (exp (-(2 * κ * u / 2 ^ depth k κ) : ℚ)) (depth k κ))
  have x_le : (u / 2 ^ depth k κ : ℝ) ≤ 1 := div_le_one_of_le₀ (mod_cast hu.le) (by positivity)
  have error : 3 * 2⁻¹ ^ depth k κ ≤ tiny k κ * exp (-(2 * κ * (u / 2 ^ depth k κ))) :=
    calc (3 : ℝ) * 2⁻¹ ^ depth k κ ≤ exp κ * exp (-(0.693 * depth k κ)) := by
          gcongr
          exacts [by linarith [add_one_le_exp (κ : ℝ), h.thirteen_le], half_pow_le_exp_neg le_rfl]
      _ ≤ _ := by
          rw [tiny, ← exp_add, ← exp_add]
          exact exp_le_exp.2 (by nlinarith [h.mul_le_depth, h.thirteen_le])
  rw [shrink]
  generalize app (exp (-(2 * κ * u / 2 ^ depth k κ) : ℚ)) (depth k κ) = a at near ⊢
  rw [exact] at near
  have floor : ((⌊a * 2 ^ depth k κ⌋ : ℤ) : ℝ) ∈ Set.Ioc (a * 2 ^ depth k κ - 1 : ℝ) (a * 2 ^ depth k κ) :=
    ⟨mod_cast Int.sub_one_lt_floor _, mod_cast Int.floor_le _⟩
  have unit : (2⁻¹ : ℝ) ^ depth k κ * 2 ^ depth k κ = 1 := by simp
  have pos : (0 : ℝ) < 2 ^ depth k κ := by positivity
  rw [Set.mem_Icc, le_div_iff₀ pos, div_le_iff₀ pos]
  push_cast at *
  constructor <;> nlinarith [floor.1, floor.2]

private theorem scale_mem (hs : 0 < s) :
    (scale k κ s : ℝ) ∈ Set.Icc ((1 - tiny k κ) * (√s / (κ * √k))) (√s / (κ * √k)) := by
  have root_sq : (√s / (κ * √k)) ^ 2 = (s / (κ ^ 2 * k) : ℚ) := by
    rw [div_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    push_cast
    rfl
  obtain ⟨nonneg, lo, hi⟩ := sqrtBelow_cast (K := ℝ) (depth k κ) (x := s / (κ ^ 2 * k)) (by positivity)
  rw [← root_sq] at lo hi
  change (sqrtBelow _ _ : ℝ) ∈ _
  refine ⟨le_of_sq_le_sq (le_trans ?_ lo) nonneg, le_of_sq_le_sq hi (by positivity)⟩
  rw [mul_pow]
  gcongr
  nlinarith [inv_pow_le_tiny k κ, tiny_pos k κ, h.tiny_le_const]

end Confident

/-! ## The steps -/

private theorem exists_coord (hk : 1 ≤ k) (y : EuclideanSpace ℝ (Fin k)) : ∃ j, ‖y‖ ^ 2 ≤ k * y j ^ 2 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => y j ^ 2
  refine ⟨j, ?_⟩
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => hj i

/-- The length `exp(-2 κ x)/√(κ² k)` at the scale `√s`, for `x = u/2^λ`. -/
private noncomputable def exactLen (k κ : ℕ) (s : ℚ) (u : ℕ) : ℝ :=
  √s / (κ * √k) * exp (-(2 * κ * (u / 2 ^ depth k κ)))

variable [∀ q : ℚ, HasApp (exp q)]

/-- The length that the algorithm computes. -/
private noncomputable abbrev len (k κ : ℕ) (s : ℚ) (u : ℕ) : ℚ := scale k κ s / 2 ^ depth k κ * shrink k κ u

namespace Confident

variable (h : Confident k κ) (hs : 0 < s)
include h hs

private theorem len_mem (hu : u < 2 ^ depth k κ) :
    (len k κ s u : ℝ) ∈ Set.Icc ((1 - 2 * tiny k κ) * exactLen k κ s u) (exactLen k κ s u) := by
  obtain ⟨scale_ge, scale_le⟩ := h.scale_mem hs
  obtain ⟨shrink_ge, shrink_le⟩ := h.shrink_mem hu
  have small : 0 ≤ 1 - tiny k κ := by linarith [h.tiny_le_const]
  have cast : (len k κ s u : ℝ) = scale k κ s * (shrink k κ u / 2 ^ depth k κ) := by push_cast; ring
  rw [cast, exactLen]
  constructor
  · calc _ ≤ (1 - tiny k κ) ^ 2 * (√s / (κ * √k) * exp (-(2 * κ * (u / 2 ^ depth k κ)))) := by
          gcongr
          nlinarith [sq_nonneg (tiny k κ)]
      _ = (1 - tiny k κ) * (√s / (κ * √k)) * ((1 - tiny k κ) * exp (-(2 * κ * (u / 2 ^ depth k κ)))) := by ring
      _ ≤ _ := by gcongr; exact le_trans (by positivity) scale_ge
  · gcongr
    exact le_trans (by positivity) shrink_ge

/-- At the scale `√s`, the length of a step lies between `11 exp(-λ/2)` and `1/κ`. -/
private theorem len_mem_range (hu : u < 2 ^ depth k κ) :
    (len k κ s u : ℝ) ∈ Set.Icc (11 * tiny k κ * √s) (1 / κ * √s) := by
  have large := h.thirteen_le
  have root_ge : 1 ≤ √(k : ℝ) := one_le_sqrt.2 h.one_le
  have x_le : (u / 2 ^ depth k κ : ℝ) ≤ 1 := div_le_one_of_le₀ (mod_cast hu.le) (by positivity)
  have exp_ge := add_one_le_exp (κ : ℝ)
  obtain ⟨lo, hi⟩ := h.len_mem hs hu
  constructor
  · have exact_ge : 12 * tiny k κ * √s ≤ exactLen k κ s u :=
      calc _ ≤ exp κ * exp (-(10 * κ)) * √s := by
            gcongr ?_ * ?_ * _
            exacts [(tiny_pos k κ).le, by linarith, h.tiny_le_exp]
        _ ≤ exp (-(2 * κ * 1)) / (exp κ * exp κ) * √s := by
          rw [← exp_add, ← exp_add, ← exp_sub]
          gcongr
          linarith
        _ ≤ exp (-(2 * κ * (u / 2 ^ depth k κ))) / (κ * √k) * √s := by
          gcongr <;> linarith [h.two_mul_sqrt_le]
        _ = _ := by rw [exactLen]; ring
    have unit_nonneg : 0 ≤ tiny k κ * √s := mul_nonneg (tiny_pos k κ).le (sqrt_nonneg _)
    nlinarith [h.tiny_le_const]
  · calc _ ≤ √s / (κ * 1) * 1 := hi.trans <| by
          unfold exactLen
          gcongr
          exact exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
      _ = _ := by ring

theorem norm_move_le {v} (hv : v ∈ (move k κ (scale k κ s)).support) : ‖toSpace v‖ ≤ 1 / κ * √s := by
  obtain ⟨j, u, σ, hj, hu, rfl⟩ := mem_support_move h.pos hv
  obtain ⟨lo, hi⟩ := h.len_mem_range hs hu
  rwa [norm_vec hj, abs_of_nonneg (le_trans (by have := tiny_pos k κ; positivity) lo)]

/-- If (4.5) holds at a distance `a ≥ 10 exp(-λ/2) √s`, then `x` lies in a short interval. -/
private theorem mem_of_len_near {a : ℝ} (far : 10 * tiny k κ * √s ≤ a) (hu : u < 2 ^ depth k κ)
    (near : |len k κ s u - a| < tiny k κ ^ 2 * √s) :
    (u / 2 ^ depth k κ : ℝ) ∈ Set.Icc (log (√s / (κ * √k) / a) / (2 * κ) - tiny k κ / 2)
      (log (√s / (κ * √k) / a) / (2 * κ) + tiny k κ / 2) := by
  have large := h.thirteen_le
  have root_pos : 0 < √(s : ℝ) := sqrt_pos.2 (mod_cast hs)
  have small := h.tiny_le_const
  have pos := tiny_pos k κ
  have a_pos : 0 < a := lt_of_lt_of_le (by positivity) far
  have error : tiny k κ ^ 2 * √s ≤ tiny k κ * a := by nlinarith [mul_pos pos (mul_pos pos root_pos)]
  obtain ⟨lo, hi⟩ := h.len_mem hs hu
  rw [abs_lt] at near
  have exact_pos : 0 < exactLen k κ s u := by unfold exactLen; positivity
  have log_exact : log (exactLen k κ s u / a) = log (√s / (κ * √k) / a) - 2 * κ * (u / 2 ^ depth k κ) := by
    rw [exactLen, mul_div_right_comm, log_mul (by positivity) (by positivity), log_exp, sub_eq_add_neg]
  have upper : log (exactLen k κ s u / a) ≤ 4 * tiny k κ := by
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ a_pos]
    refine le_of_mul_le_mul_left ?_ (show 0 < 1 - 2 * tiny k κ by linarith)
    nlinarith [mul_pos pos a_pos]
  have lower : -(4 * tiny k κ) ≤ log (exactLen k κ s u / a) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
    rw [inv_div, le_sub_comm, div_le_iff₀ exact_pos]
    nlinarith [mul_pos pos a_pos]
  rw [Set.mem_Icc, sub_le_iff_le_add, div_le_iff₀ (by positivity), ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  constructor <;> nlinarith

/-- Equation (4.5) is unlikely. -/
theorem pr_move_near (y : EuclideanSpace ℝ (Fin k)) :
    (move k κ (scale k κ s)).prob {v | ‖y + toSpace v‖ < exp (-depth k κ) * √s} ≤ 2 * tiny k κ := by
  have pos := tiny_pos k κ
  refine PMF.pr_bind_le_of_forall fun j hj => ?_
  rw [mem_support_uniformBelow h.pos] at hj
  have triangle {u σ} (hu : u < 2 ^ depth k κ) (near : ‖y + toSpace (vec k j σ (len k κ s u))‖ <
      exp (-depth k κ) * √s) :
      |len k κ s u - ‖y‖| < tiny k κ ^ 2 * √s := by
    have nonneg : (0 : ℝ) ≤ len k κ s u := le_trans (by positivity) (h.len_mem_range hs hu).1
    refine lt_of_le_of_lt ?_ (tiny_sq k κ ▸ near)
    rw [← abs_of_nonneg nonneg, ← norm_vec (σ := σ) hj, ← norm_neg y]
    exact (abs_norm_sub_norm_le ..).trans_eq (by rw [sub_neg_eq_add, add_comm])
  set x₀ := log (√s / (κ * √k) / ‖y‖) / (2 * κ)
  refine (PMF.pr_bind_le_add_pr
    (S := {u : ℕ | (u / (2 ^ depth k κ : ℕ) : ℝ) ∈ Set.Icc (x₀ - tiny k κ / 2) (x₀ + tiny k κ / 2)})
    le_rfl fun u hu out => PMF.pr_bind_le_of_forall fun σ _ => ?_).trans ?_
  · rw [mem_support_uniformBelow Nat.one_le_two_pow] at hu
    have far : ¬‖y + toSpace (vec k j σ (len k κ s u))‖ < exp (-depth k κ) * √s := fun near => by
      rcases le_total ‖y‖ (10 * tiny k κ * √s) with close | far
      · have unit_nonneg : 0 ≤ tiny k κ * √s := by positivity
        nlinarith [(abs_lt.1 (triangle hu near)).2, (h.len_mem_range hs hu).1, h.tiny_le_const]
      · exact out (by simpa using h.mem_of_len_near hs far hu (triangle hu near))
    simp [pure, PMF.prob, -not_lt, far]
  · refine (zero_add _).trans_le ((pr_grid_le Nat.one_le_two_pow (by linarith)).trans ?_)
    push_cast
    linarith [inv_pow_le_tiny k κ]

/-- A step of length in `[|y_j|/2, |y_j|]/√(κ² k)` against the largest coordinate. -/
private theorem norm_add_le {y : EuclideanSpace ℝ (Fin k)} {j : Fin k} (hj : ‖y‖ ^ 2 ≤ k * y j ^ 2)
    (hu : u < 2 ^ depth k κ) (lo : |y j| / (2 * (κ * √k)) ≤ exactLen k κ s u)
    (hi : exactLen k κ s u ≤ |y j| / (κ * √k)) :
    ‖y + toSpace (vec k j (decide (y j < 0)) (len k κ s u))‖ ≤ exp (-(1 / (4 * κ * (k * √k)))) * ‖y‖ := by
  have large := h.thirteen_le
  have dim := h.one_le
  have root_ge : 1 ≤ √(k : ℝ) := one_le_sqrt.2 dim
  obtain ⟨len_ge, len_le⟩ := h.len_mem hs hu
  set l := len k κ s u
  set c : ℝ := 1 / (2 * (κ * √k)) with hc
  have c_pos : 0 < c := by positivity
  have len_ge' : 0.9 * (c * |y j|) ≤ l :=
    calc 0.9 * (c * |y j|) ≤ (1 - 2 * tiny k κ) * exactLen k κ s u := by
          gcongr
          exacts [by linarith [h.tiny_le_const], by linarith [h.tiny_le_const], by rwa [hc, one_div, ← div_eq_inv_mul]]
      _ ≤ l := len_ge
  have len_le' : l ≤ |y j| / 13 := len_le.trans (hi.trans (by gcongr; nlinarith))
  have square : ‖y + toSpace (vec k j (decide (y j < 0)) l)‖ ^ 2 = ‖y‖ ^ 2 - l * (2 * |y j| - l) := by
    rw [pt_vec j.2, norm_add_sq_real, EuclideanSpace.inner_single_right]
    rcases lt_or_ge (y j) 0 with neg | nonneg
    · simp [neg, abs_of_neg neg, -Rat.norm_cast_real]; ring
    · simp [nonneg.not_gt, abs_of_nonneg nonneg, -Rat.norm_cast_real]; ring
  have gain : c / k * ‖y‖ ^ 2 ≤ l * (2 * |y j| - l) :=
    calc _ ≤ c / k * (k * y j ^ 2) := by gcongr
      _ = 0.9 * (c * |y j|) * (10 / 9 * |y j|) := by
        rw [← sq_abs]
        field
      _ ≤ _ := by gcongr; exacts [le_trans (by positivity) len_ge', by linarith [abs_nonneg (y j)]]
  have factor : 1 - c / k ≤ exp (-(1 / (4 * κ * (k * √k)))) ^ 2 := by
    rw [← exp_nat_mul,
      show ((2 : ℕ) : ℝ) * -(1 / (4 * κ * (k * √k))) = -(c / k) by rw [hc]; push_cast; field_simp; norm_num]
    linarith [add_one_le_exp (-(c / k))]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [square, mul_pow]
  nlinarith [sq_nonneg ‖y‖]

/-- With probability at least `1/(10 κ k)` the step leads toward the center. -/
theorem le_pr_move (y : EuclideanSpace ℝ (Fin k)) (far : exp (-κ) * √s < ‖y‖) (inside : ‖y‖ ≤ √s) :
    1 / (10 * κ * k) ≤
      (move k κ (scale k κ s)).prob {v | ‖y + toSpace v‖ ≤ exp (-(1 / (4 * κ * (k * √k)))) * ‖y‖} := by
  have dim := h.one_le
  have root_pos : 0 < √(s : ℝ) := sqrt_pos.2 (mod_cast hs)
  obtain ⟨j, hj⟩ := exists_coord h.pos y
  have norm_le : ‖y‖ ≤ √k * |y j| :=
    le_of_sq_le_sq (by rwa [mul_pow, sq_sqrt (by positivity), sq_abs]) (by positivity)
  set r := |y j| / √s with hr
  have r_le : r ≤ 1 := div_le_one_of_le₀ ((PiLp.norm_apply_le y j).trans inside) root_pos.le
  have r_ge : exp (-(2 * κ)) ≤ r / 2 := by
    rw [hr, le_div_iff₀ two_pos, le_div_iff₀ root_pos]
    refine le_of_mul_le_mul_left (le_trans ?_ (far.le.trans norm_le)) (sqrt_pos.2 (by linarith))
    calc _ = 2 * √k * exp (-(2 * κ)) * √s := by ring
      _ ≤ exp κ * exp (-(2 * κ)) * √s := by gcongr; exact h.two_mul_sqrt_le
      _ = _ := by rw [← exp_add]; ring_nf
  have r_pos : 0 < r := by linarith [exp_pos (-(2 * κ : ℝ))]
  set good := {u : ℕ | (u / (2 ^ depth k κ : ℕ) : ℝ) ∈ Set.Icc (-log r / (2 * κ)) (-log (r / 2) / (2 * κ))}
  have interval : 1 / (5 * κ) ≤ (uniformBelow (2 ^ depth k κ)).prob good := by
    refine le_trans ?_ ((le_pr_uniformBelow_Ico Nat.one_le_two_pow ?_ ?_).trans (PMF.pr_mono _ fun _ =>
      Set.mem_Icc_of_Ico))
    · have length : -log (r / 2) / (2 * κ) - -log r / (2 * κ) = log 2 / (2 * κ) := by
        rw [log_div r_pos.ne' two_ne_zero]
        ring
      have length_ge : 3 * (1 / (10 * κ : ℝ)) ≤ log 2 / (2 * κ) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [log_two_gt_d9]
      rw [show 1 / (5 * κ : ℝ) = 2 * (1 / (10 * κ)) by ring]
      push_cast
      linarith [inv_pow_le_tiny k κ, h.tiny_le]
    · exact div_nonneg (neg_nonneg.2 (log_nonpos r_pos.le r_le)) (by positivity)
    · rw [div_le_one (by positivity), neg_le]
      exact (le_log_iff_exp_le (by positivity)).2 r_ge
  have closer {u} (hu : u < 2 ^ depth k κ) (mem : u ∈ good) :
      ‖y + toSpace (vec k j (decide (y j < 0)) (len k κ s u))‖ ≤ exp (-(1 / (4 * κ * (k * √k)))) * ‖y‖ := by
    rw [Set.mem_ofPred_eq, Set.mem_Icc, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)] at mem
    push_cast at mem
    have exact_ge : r / 2 ≤ exp (-(2 * κ * (u / 2 ^ depth k κ))) := (log_le_iff_le_exp (by positivity)).1 (by linarith)
    have exact_le : exp (-(2 * κ * (u / 2 ^ depth k κ))) ≤ r := (le_log_iff_exp_le r_pos).1 (by linarith)
    exact h.norm_add_le hs hj hu
      (le_trans (le_of_eq (by rw [hr]; field_simp)) (mul_le_mul_of_nonneg_left exact_ge (by positivity)))
      ((mul_le_mul_of_nonneg_left exact_le (by positivity)).trans_eq (by rw [hr]; field_simp))
  have sign (u) (hu : u ∈ (uniformBelow (2 ^ depth k κ)).support) (mem : u ∈ good) :
      1 / 2 ≤ (fair.map fun σ => vec k j σ (len k κ s u)).prob
        {v | ‖y + toSpace v‖ ≤ exp (-(1 / (4 * κ * (k * √k)))) * ‖y‖} := by
    rw [PMF.pr_map, ← pr_fair (decide (y j < 0))]
    exact PMF.pr_mono _ (Set.singleton_subset_iff.2 (closer ((mem_support_uniformBelow Nat.one_le_two_pow).1 hu) mem))
  have coordinate : (uniformBelow k).prob {j.1} = 1 / k := by
    rw [PMF.pr_singleton, real_uniformBelow h.pos, ite_eq_left j.2, one_div]
  calc 1 / (10 * κ * k : ℝ) = (uniformBelow k).prob {j.1} * (1 / 2 * (1 / (5 * κ))) := by rw [coordinate]; field
    _ ≤ (uniformBelow k).prob {j.1} * (1 / 2 * (uniformBelow (2 ^ depth k κ)).prob good) := by gcongr
    _ ≤ _ := mul_le_pr_bind _ j.1 (by exact PMF.mul_pr_le_pr_bind sign)

end Confident

end QL.OHCP
