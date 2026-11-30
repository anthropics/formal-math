/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Draw.Gaussian.Invert
public import QL.Algo.Draw.Gaussian.Tails
import QL.Algo.Draw.Gaussian.Cont
import QL.Algo.Draw.Klein.Rules
import QL.Data.Real.Rounding
import QL.Num.Logs.Basic
import QL.Gauss.Int.Mass
import QL.Prob.Pmf.Bits
import QL.Data.Sets.Build

/-! # The one-dimensional sampler of [BLPRS13, Section 5.1] with random bits -/

public section

namespace QL.BLPRS

open Alg Draw Real Set Filter Topology

/-! ## The law -/

section
variable {r a : ℝ} {p : ℕ}

/-- The point number `i` of the grid. -/
private noncomputable def knot (a : ℝ) (p i : ℕ) : ℝ := a + i / 2 ^ p

/-- The integral of `ρ_r` over the cell between the points `i` and `i + 1`. -/
private noncomputable def mass (r a : ℝ) (p i : ℕ) : ℝ := tail r (knot a p i) - tail r (knot a p (i + 1))

/-- The element of `ℤ + a` that follows the cell. -/
private noncomputable def next (a : ℝ) (p i : ℕ) : ℝ := a + (i / 2 ^ p + 1 : ℕ)

/-- The cell of an exact sample. -/
private noncomputable def cellLaw (r a : ℝ) (p : ℕ) : PMF ℕ := ofTails fun i => tail r (knot a p i)

/-- The probability of acceptance, averaged over the cell. -/
private noncomputable def mean (r a : ℝ) (p i : ℕ) : ℝ := gaussianWeight r (next a p i) * 2⁻¹ ^ p / mass r a p i

/-- The cases three and four, with exact draws. -/
private noncomputable def ideal (r a : ℝ) (p : ℕ) : PMF (Option ℕ) :=
  (attempt (cellLaw r a p) fun i => PMF.bernoulliReal (mean r a p i)).map (Option.map (· / 2 ^ p + 1))

private theorem knot_zero : knot a p 0 = a := by simp [knot]

private theorem knot_succ (i : ℕ) : knot a p (i + 1) = knot a p i + 2⁻¹ ^ p := by simp [knot, add_div, add_assoc]

private theorem knot_le_next (i : ℕ) : knot a p (i + 1) ≤ next a p i := by
  rw [knot, next, add_le_add_iff_left, div_le_iff₀ (by positivity)]
  exact_mod_cast (Nat.lt_div_mul_add (a := i) (Nat.two_pow_pos p)).trans_eq (by ring)

private theorem knot_nonneg (ha : 0 ≤ a) (i : ℕ) : 0 ≤ knot a p i := by unfold knot; positivity

private theorem ratio_mem (ha : 0 ≤ a) (i : ℕ) : ratio r (knot a p i) (next a p i) ∈ Icc 0 1 := by
  have le : knot a p i ≤ next a p i := le_trans (by simp [knot_succ]) (knot_le_next i)
  exact ⟨(div_pos (exp_pos _) (exp_pos _)).le, (div_le_one (exp_pos _)).2 (gaussianWeight_anti (knot_nonneg ha i) le)⟩

variable (hr : 0 < r)
include hr

private theorem real_cellLaw (i : ℕ) : (cellLaw r a p).real i = mass r a p i / tail r a :=
  ((decays_tail hr a p).real_ofTails i).trans (by simp [mass, knot])

/-- The mean over the four cases. -/
private theorem ex_cases (c : ℝ) (g : ℕ → ℝ) : (ofTails (rest r c)).expectation g =
    (gaussianWeight r c * g 0 + gaussianWeight r (c - 1) * g 1 + tail r c * g 2 + tail r (1 - c) * g 3) /
      rest r c 0 := by
  simp only [PMF.expectation, (decays_rest hr c).real_ofTails]
  rw [tsum_eq_sum (s := Finset.range 4) fun i hi => by grind]
  generalize rest r c 0 = Z
  simp [Finset.sum_range_succ, rest]
  ring

variable (ha : 0 ≤ a)
include ha

private theorem mass_mem (i : ℕ) :
    mass r a p i ∈ Icc (2⁻¹ ^ p * gaussianWeight r (knot a p (i + 1))) (2⁻¹ ^ p * gaussianWeight r (knot a p i)) := by
  simpa only [knot_succ, add_sub_cancel_left, mass] using
    tail_sub_mem (u := knot a p i) (w := knot a p i + 2⁻¹ ^ p) hr (knot_nonneg ha i) (by simp)

private theorem mass_pos (i : ℕ) : 0 < mass r a p i :=
  (mul_pos (by positivity) (exp_pos _)).trans_le (mass_mem hr ha i).1

private theorem mean_mem (i : ℕ) : mean r a p i ∈ Icc 0 1 := by
  have pos := mass_pos (p := p) hr ha i
  refine ⟨div_nonneg (mul_nonneg (exp_pos _).le (by positivity)) pos.le, (div_le_one pos).2 ?_⟩
  grw [← (mass_mem hr ha i).1, mul_comm, gaussianWeight_anti (knot_nonneg ha _) (knot_le_next i)]

/-- The probability of putting out `a + k` is `ρ_r(a + k) / Z₀`. -/
private theorem real_ideal (k : ℕ) :
    (ideal r a p).real (some k) = if k = 0 then 0 else gaussianWeight r (a + k) / tail r a := by
  have cell (i : ℕ) : (cellLaw r a p).real i *
      (((PMF.bernoulliReal (mean r a p i)).map fun b => if b then some (i / 2 ^ p + 1) else none).real (some k)) =
      if i / 2 ^ p + 1 = k then gaussianWeight r (a + k) / tail r a * 2⁻¹ ^ p else 0 := by
    rw [PMF.real_map]
    split_ifs with h
    · have pos := (mass_pos (p := p) hr ha i).ne'
      rw [show {b | _} = {true} from by ext b; cases b <;> simp [h], PMF.pr_singleton,
        (PMF.real_bernoulliReal (mean_mem hr ha i)).1, real_cellLaw hr, mean, next, h]
      field_simp
    · rw [show {b | _} = ∅ from by ext b; cases b <;> simp [h], PMF.pr_empty, mul_zero]
  simp only [ideal, attempt, PMF.map_bind, PMF.map_comp, Function.comp_def, apply_ite (Option.map _), Option.map_some,
    Option.map_none, PMF.real_bind, PMF.expectation, cell]
  rcases k with _ | k
  · simp
  have block (i : ℕ) : i / 2 ^ p + 1 = k + 1 ↔ i ∈ Finset.Ico (k * 2 ^ p) (k * 2 ^ p + 2 ^ p) := by
    rw [Nat.add_right_cancel_iff, Nat.div_eq_iff (Nat.two_pow_pos p), Finset.mem_Ico]
    have := Nat.two_pow_pos p
    omega
  simp only [block]
  rw [tsum_eq_sum (s := Finset.Ico (k * 2 ^ p) (k * 2 ^ p + 2 ^ p)) fun i hi => ite_eq_right hi,
    Finset.sum_ite_of_true fun _ h => h]
  simp [mul_left_comm ((2 : ℝ) ^ p)]

/-- The error of the probability of acceptance, which is computed at the left end of the cell. -/
private theorem real_mul_abs_le (i : ℕ) : (cellLaw r a p).real i * |ratio r (knot a p i) (next a p i) - mean r a p i| ≤
    2⁻¹ ^ p * (gaussianWeight r (knot a p i) - gaussianWeight r (knot a p (i + 1))) / tail r a := by
  obtain ⟨lower, upper⟩ := mass_mem (p := p) hr ha i
  obtain ⟨nonneg, le_one⟩ := ratio_mem (r := r) (p := p) ha i
  have pos := mass_pos (p := p) hr ha i
  have excess : mean r a p i - ratio r (knot a p i) (next a p i) =
      ratio r (knot a p i) (next a p i) * (2⁻¹ ^ p * gaussianWeight r (knot a p i) - mass r a p i) / mass r a p i := by
    rw [mean, ratio]
    field_simp
  rw [real_cellLaw hr, abs_sub_comm, excess, abs_of_nonneg (div_nonneg (mul_nonneg nonneg (sub_nonneg.2 upper)) pos.le),
    div_mul_div_comm, mul_comm (tail r a), mul_div_mul_left _ _ pos.ne']
  grw [le_one, ← lower, one_mul, mul_sub]

/-- The errors form a telescoping sum. -/
private theorem tv_rounded :
    (attempt (cellLaw r a p) fun i => PMF.bernoulliReal (ratio r (knot a p i) (next a p i))).totalVariation
    (attempt (cellLaw r a p) fun i => PMF.bernoulliReal (mean r a p i)) ≤ 2⁻¹ ^ p * gaussianWeight r a / tail r a := by
  refine (PMF.tv_bind_right ..).trans (Real.tsum_le_of_sum_range_le
    (fun i => mul_nonneg (PMF.real_nonneg ..) (PMF.tv_nonneg ..)) fun n => ?_)
  calc _ ≤ ∑ i ∈ Finset.range n, 2⁻¹ ^ p * (gaussianWeight r (knot a p i) - gaussianWeight r (knot a p (i + 1))) /
    tail r a :=
        Finset.sum_le_sum fun i _ => le_trans (mul_le_mul_of_nonneg_left ((PMF.tv_map_le ..).trans_eq
          (PMF.tv_bernoulliReal (ratio_mem ha i) (mean_mem hr ha i))) (PMF.real_nonneg ..)) (real_mul_abs_le hr ha i)
    _ = 2⁻¹ ^ p * (gaussianWeight r a - gaussianWeight r (knot a p n)) / tail r a := by
        rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_range_sub' fun i => gaussianWeight r (knot a p i), knot_zero]
    _ ≤ _ := by
        gcongr
        exact sub_le_self _ (exp_pos _).le

end

variable {sq a x : ℚ} {L : ℕ}

private theorem knots_pos : 0 < knots sq L :=
  Nat.mul_pos (Nat.mul_pos (by omega) (sqrtUp_pos _)) (by positivity)

private theorem floor_grid (i : ℕ) : ⌊a + i / 2 ^ L - a⌋₊ = i / 2 ^ L := by
  rw [add_sub_cancel_left, ← Nat.floor_div_eq_div (K := ℚ), Nat.cast_pow, Nat.cast_two]

/-- Inversion finds the cell of a sample. -/
private theorem tv_cell (wide : (0.49 : ℝ) ≤ sq) (ha : (a : ℝ) ∈ Icc 0 1) :
    (invertLaw (lower sq a L) (knots sq L) ((knots sq L).size + L)).totalVariation (cellLaw √sq a L) ≤
      4 * 2⁻¹ ^ L := by
  have hr : 0 < √sq := by linarith [sqrt_ge wide]
  have count : (knots sq L : ℝ) * 2⁻¹ ^ ((knots sq L).size + L) ≤ 2⁻¹ ^ L := by logs
  have far : (a : ℝ) + (L + 22) * √sq ≤ a + knots sq L / 2 ^ L := by logs [knots, (sqrtUp_bounds sq).1]
  refine ((decays_tail hr a L).tv_invertLaw knots_pos fun m _ => ?_).trans ?_
  · simpa [lower] using app_spec (1 - tail √sq (a + m / 2 ^ L : ℚ) / tail √sq a) _
  · simp only [Nat.cast_zero, zero_div, add_zero]
    linarith [tail_div_le (sqrt_ge wide) ha far]

private theorem tv_odds (ha : (0 : ℝ) ≤ a) (i : ℕ) :
    (bernApx (odds sq L (a + i / 2 ^ L) (a + (i / 2 ^ L + 1 : ℕ))) L).totalVariation
      (PMF.bernoulliReal (ratio √sq (knot a L i) (next a L i))) ≤ 2⁻¹ ^ L + 2⁻¹ ^ L := by
  refine tv_bernApx (ratio_mem ha i) ?_ L
  simpa [odds, knot, next] using app_spec (ratio √sq (a + i / 2 ^ L : ℚ) (a + (i / 2 ^ L + 1 : ℕ) : ℚ)) L

private theorem dist_beyond (wide : (0.49 : ℝ) ≤ sq) (ha : a ∈ Icc 0 1) : ∃ μ, (beyond sq a L).Dist .fair μ ∧
    μ.totalVariation (ideal √sq a L) ≤ 6 * 2⁻¹ ^ L + 2⁻¹ ^ L * gaussianWeight √sq (a : ℝ) / tail √sq a := by
  have hr : 0 < √sq := by linarith [sqrt_ge wide]
  have ha' : (a : ℝ) ∈ Icc 0 1 := ⟨mod_cast ha.1, mod_cast ha.2⟩
  have draws := tv_attempt (tv_cell (L := L) wide ha') fun i _ => tv_odds (sq := sq) (L := L) ha'.1 i
  have both := (PMF.tv_triangle ..).trans (add_le_add draws (tv_rounded hr ha'.1))
  refine ⟨_, (dist_invert.map_step _).bind fun t _ => (dist_bern _ L).map_step _, ?_⟩
  convert (PMF.tv_map_le _ _ (Option.map (· / 2 ^ L + 1))).trans both using 2
  · simp only [attempt, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, floor_grid,
      apply_ite (Option.map _), Option.map_some, Option.map_none]
  · rfl
  · ring

private theorem real_map_miss {μ : PMF (Option ℕ)} {g : ℕ → ℤ} {v : ℤ} (h : ∀ k, g k ≠ v) :
    (μ.map (Option.map g)).real (some v) = 0 := by
  rw [PMF.real_map, show {o | _} = ∅ from by ext (_ | k) <;> simp [h], PMF.pr_empty]

private theorem real_map_hit {μ : PMF (Option ℕ)} {g : ℕ → ℤ} (hg : g.Injective) (k : ℕ) :
    (μ.map (Option.map g)).real (some (g k)) = μ.real (some k) :=
  μ.real_map_of_injective (Option.map_injective hg) (some k)

/-- The outcome in the case `i`, if the cases three and four have the laws `μ` and `μ'`; `n = ⌈x⌉`. -/
private noncomputable def outcome (n : ℤ) (μ μ' : PMF (Option ℕ)) (i : ℕ) : PMF (Option ℤ) :=
  if i = 0 then .pure (some n) else if i = 1 then .pure (some (n - 1))
  else if i = 2 then μ.map (Option.map fun k : ℕ => n + k) else μ'.map (Option.map fun k : ℕ => n - 1 - k)

/-- The errors of the cases three and four are weighted with `Z₀ / Z` and `Z₁ / Z`. -/
private theorem tv_outcome {r c ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) (n : ℤ) {μ μ' ν ν' : PMF (Option ℕ)}
    (third : μ.totalVariation ν ≤ 6 * ε + ε * gaussianWeight r c / tail r c)
    (fourth : μ'.totalVariation ν' ≤ 6 * ε + ε * gaussianWeight r (1 - c) / tail r (1 - c)) :
    ((ofTails (rest r c)).bind (outcome n μ μ')).totalVariation ((ofTails (rest r c)).bind (outcome n ν ν')) ≤
      7 * ε := by
  have weigh {a e : ℝ} (h : e ≤ 6 * ε + ε * gaussianWeight r a / tail r a) :
      tail r a * e ≤ 7 * ε * (gaussianWeight r a + tail r a) := by
    logs [tail_pos hr a, (exp_pos _ : 0 < gaussianWeight r a)]
  have right : tail r c * (outcome n μ μ' 2).totalVariation (outcome n ν ν' 2) ≤ _ :=
    weigh ((PMF.tv_map_le ..).trans third)
  have left : tail r (1 - c) * (outcome n μ μ' 3).totalVariation (outcome n ν ν' 3) ≤ _ :=
    weigh ((PMF.tv_map_le ..).trans fourth)
  have same (i) (hi : i ≤ 1) : (outcome n μ μ' i).totalVariation (outcome n ν ν' i) = 0 := by
    interval_cases i <;> exact PMF.tv_self _
  rw [← neg_sub c, gaussianWeight_neg, neg_sub] at left
  grw [PMF.tv_bind_right, ex_cases hr, div_le_iff₀ (decays_rest hr c).pos, same 0 zero_le_one, same 1 le_rfl, right,
    left]
  simp only [rest, zero_le, ite_true]
  linarith

/-- The four cases give the law of an iteration, if the third and the fourth one put out `a + k`, `k ≥ 1`, with the
probability `ρ_r(a + k) / Z₀`, for `a = c` and `a = 1 - c`. -/
theorem real_trial_eq_cases {r x : ℝ} (hr : 0 < r) {μ : ℝ → PMF (Option ℕ)}
    (hμ : ∀ a ≥ 0, ∀ k, (μ a).real (some k) = if k = 0 then 0 else gaussianWeight r (a + k) / tail r a) (v : ℤ) :
    (Draw.trial r x).real (some v) = (gaussianWeight r (⌈x⌉ - x) * (PMF.pure (some ⌈x⌉)).real (some v) +
      gaussianWeight r (⌈x⌉ - x - 1) * (PMF.pure (some (⌈x⌉ - 1))).real (some v) +
      tail r (⌈x⌉ - x) * ((μ (⌈x⌉ - x)).map (Option.map fun k : ℕ => ⌈x⌉ + k)).real (some v) +
      tail r (1 - (⌈x⌉ - x)) * ((μ (1 - (⌈x⌉ - x))).map (Option.map fun k : ℕ => ⌈x⌉ - 1 - k)).real (some v)) /
        rest r (⌈x⌉ - x) 0 := by
  have right : 0 ≤ ⌈x⌉ - x := sub_nonneg.2 (Int.le_ceil x)
  have left : 0 ≤ 1 - (⌈x⌉ - x) := by linarith [Int.ceil_lt_add_one x]
  have nonzero a := (tail_pos hr a).ne'
  rw [real_trial hr]
  refine congrArg (· / _) (Eq.symm ?_)
  simp only [PMF.real_pure, Option.some.injEq]
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ : (∃ k : ℕ, v = ⌈x⌉ + k) ∨ ∃ k : ℕ, v = ⌈x⌉ - 1 - k :=
    (le_or_gt ⌈x⌉ v).imp (fun _ => ⟨(v - ⌈x⌉).toNat, by omega⟩) fun _ => ⟨(⌈x⌉ - 1 - v).toNat, by omega⟩
  · rw [real_map_hit fun _ _ _ => by omega, real_map_miss fun _ => by omega, hμ _ right,
      ite_eq_right (c := _ = ⌈x⌉ - 1) (by omega), show ((⌈x⌉ + k : ℤ) : ℝ) - x = ⌈x⌉ - x + k by push_cast; ring]
    rcases k with _ | k <;> simp [mul_div_cancel₀, nonzero, Nat.cast_add_one_ne_zero]
  · rw [real_map_miss fun _ => by omega, real_map_hit (g := fun k : ℕ => ⌈x⌉ - 1 - k) fun _ _ _ => by grind,
      hμ _ left, ite_eq_right (c := _ = ⌈x⌉) (by omega),
      show ((⌈x⌉ - 1 - k : ℤ) : ℝ) - x = -(1 - (⌈x⌉ - x) + k) by
        push_cast; ring, gaussianWeight_neg, ← neg_sub 1, gaussianWeight_neg]
    rcases k with _ | k <;> simp [mul_div_cancel₀, nonzero, Nat.cast_add_one_ne_zero]

/-- With exact draws, the four cases give the law of an iteration. -/
private theorem bind_ideal {r x : ℝ} (hr : 0 < r) (p : ℕ) : (ofTails (rest r (⌈x⌉ - x))).bind
    (outcome ⌈x⌉ (ideal r (⌈x⌉ - x) p) (ideal r (1 - (⌈x⌉ - x)) p)) = Draw.trial r x := by
  refine PMF.ext_real_some fun v => ?_
  rw [PMF.real_bind, ex_cases hr, real_trial_eq_cases hr (μ := (ideal r · p)) fun _ => real_ideal hr]
  rfl

/-- An iteration with random bits has nearly the law of an iteration with real numbers. -/
theorem close_trial (wide : (0.49 : ℝ) ≤ sq) :
    Close .fair (trial sq x L ((List.range 4).map (before sq x L))) (Draw.trial √sq x) (19 * 2⁻¹ ^ L) := by
  have hr : 0 < √sq := by linarith [sqrt_ge wide]
  have lo := Int.le_ceil x
  have hi := Int.ceil_lt_add_one x
  obtain ⟨μ₂, dist₂, near₂⟩ := dist_beyond (a := ⌈x⌉ - x) (L := L) wide ⟨by linarith, by linarith⟩
  obtain ⟨μ₃, dist₃, near₃⟩ := dist_beyond (a := 1 - (⌈x⌉ - x)) (L := L) wide ⟨by linarith, by linarith⟩
  let A i := ((List.range 4).map (before sq x L)).getD i 0
  have choice := (decays_rest hr (⌈x⌉ - x : ℚ)).tv_invertLaw (A := A) (N := 4) (j := L) (by norm_num)
    fun i lt => (show A i = before sq x L i by simp [A, lt]) ▸ app_spec ..
  have dist : (trial sq x L ((List.range 4).map (before sq x L))).Dist .fair
      ((invertLaw A 4 L).bind (outcome ⌈x⌉ μ₂ μ₃)) :=
    ((dist_invert.map_step id).congr (PMF.map_id _)).bind fun i _ =>
      .ite (fun _ => .pure _) fun _ => .ite (fun _ => .pure _) fun _ => .ite (fun _ => dist₂.map _) fun _ => dist₃.map _
  push_cast at near₂ near₃ choice
  have cases := tv_outcome hr (by positivity) ⌈x⌉ near₂ near₃
  rw [show rest √sq (⌈x⌉ - x) 4 = 0 by simp [rest], zero_div, add_zero] at choice
  rw [← bind_ideal hr L, Rat.ceil_cast]
  exact ⟨_, dist, (PMF.tv_triangle ..).trans
    ((add_le_add ((PMF.tv_bind_left ..).trans choice) cases).trans_eq (by ring))⟩

/-! ## Sizes and time -/

private theorem sure_half {ans} : (half sq a L).Sure ans fun t => a ≤ t ∧ t < a + (L + 22) * sqrtUp sq := by
  rintro _ ⟨i, o, _, -, rfl⟩
  have lt : (i : ℚ) < knots sq L := mod_cast sure_invert knots_pos i o
  refine ⟨le_add_of_nonneg_right (by positivity), add_lt_add_right ((div_lt_iff₀ (by positivity)).2 ?_) a⟩
  simpa [knots] using lt

private theorem sure_beyond {ans} : (beyond sq a L).Sure ans fun o => ∀ k ∈ o, k ≤ (L + 22) * sqrtUp sq := by
  rintro _ ⟨t, o, b, -, _, -, rfl⟩ k hk
  obtain ⟨lo, hi⟩ := sure_half t o
  have : ⌊t - a⌋₊ < (L + 22) * sqrtUp sq := (Nat.floor_lt (sub_nonneg.2 lo)).2 (by push_cast; linarith)
  cases b <;> simp at hk
  omega

theorem sure_trial {ans A} : (trial sq x L A).Sure ans fun o => ∀ v ∈ o, |v - x| ≤ (L + 22) * sqrtUp sq + 1 := by
  have lo := Int.le_ceil x
  have hi := Int.ceil_lt_add_one x
  have nonneg : (0 : ℚ) ≤ (L + 22) * sqrtUp sq := by positivity
  refine .bind (P := ⊤) (fun _ _ => trivial) fun i _ => ?_
  split_ifs
  · rintro _ rfl _ ⟨⟩
    rw [abs_le]
    constructor <;> linarith
  · rintro _ rfl _ ⟨⟩
    rw [abs_le]
    push_cast
    constructor <;> linarith
  all_goals
    rintro _ ⟨_ | k, o, rfl⟩ _ ⟨⟩
    have le : (k : ℚ) ≤ (L + 22) * sqrtUp sq := mod_cast sure_beyond _ o k rfl
    rw [abs_le]
    push_cast
    constructor <;> linarith

variable {Γ : Ctx} {sq a x : Γ.ι → ℚ} {L : Γ.ι → ℕ} (hs : Poly Γ sq) (hL : PolyU Γ L) (wide : ∀ i, (0.49 : ℝ) ≤ sq i)
include hs hL wide

private theorem swift_half (ha : Poly Γ a) (le : ∀ i, a i ≤ 1) :
    Brisk Γ (fun _ => ⊤) fun i => half (sq i) (a i) (L i) := by
  have hN : Poly Γ fun i => knots (sq i) (L i) := by poly [knots]
  have thresholds := polyA_lower (Γ := Γ.all fun _ => ℕ) (y := fun p => a p.1 + p.2.1 / 2 ^ L p.1) hs.weaken
    (fun p => wide p.1) ha.weaken (by poly) fun p => le p.1
  refine .bind (swift_invert ?_ hN (by poly)) (.step _ (by poly))
  exact thresholds.at (by poly)

private theorem swift_beyond (ha : Poly Γ a) (mem : ∀ i, a i ∈ Icc 0 1) :
    Brisk Γ (fun _ => ⊤) fun i => beyond (sq i) (a i) (L i) := by
  refine (swift_half hs hL wide ha fun i => (mem i).2).bind ((swift_bern ((polyA_ratio hs.weaken (fun p => wide p.1)
    .var (by poly) fun p => ?_).at hL.weaken) hL.weaken).bind (.step _ (by poly)))
  exact pow_le_pow_left₀ ((mem _).1.trans (sure_half _ p.2.2).1) (by logs [(sure_half _ p.2.2).1]) 2

theorem poly_cases (hx : Poly Γ x) : Poly Γ fun i => (List.range 4).map (before (sq i) (x i) (L i)) :=
  (Poly.const _).list_map ((polyA_before hs.weaken (fun p => wide p.1) (by poly) .var fun p => by
    linarith [Int.ceil_lt_add_one (x p.1)]).at hL.weaken)

theorem swift_trial {A : Γ.ι → List ℚ} (hx : Poly Γ x) (hA : Poly Γ A) :
    Brisk Γ (fun _ => ⊤) fun i => trial (sq i) (x i) (L i) (A i) := by
  have mem i : ⌈x i⌉ - x i ∈ Icc 0 1 ∧ 1 - (⌈x i⌉ - x i) ∈ Icc 0 1 := by
    constructor <;> constructor <;> linarith [Int.le_ceil (x i), Int.ceil_lt_add_one (x i)]
  have right := swift_beyond hs hL wide (a := fun i => ⌈x i⌉ - x i) (by poly) fun i => (mem i).1
  have left := swift_beyond hs hL wide (a := fun i => 1 - (⌈x i⌉ - x i)) (by poly) fun i => (mem i).2
  refine ((swift_invert (by poly) (.const 4) hL).bind (.step _ .var)).bind ?_
  poly

end QL.BLPRS
