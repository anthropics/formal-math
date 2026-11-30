/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Draw.Gaussian.Cdf
import QL.Algo.Draw.Gaussian.Int
import Mathlib.MeasureTheory.Function.Floor
public import QL.Algo.Num.Bisect
import QL.Run.Inside.Det
import QL.Num.Logs.Basic
public import QL.Run.Texts.Draw
import QL.Prob.Measure.Interval

/-! # The continuous Gaussian with random bits (P02 Lemma A.2 (b)) -/

public section

namespace QL.Draw

open Alg Real MeasureTheory Set

theorem yields_locate {S : Interface} {ans : AllowedAnswers S} {ok w} {A : ℤ → ℚ} {N : ℤ} {v : ℚ} :
    Yields ans ok w (locate A N v) (bisect (A · ≤ v) 0 N) 0 :=
  yields_bisection fun _ => Yields.step.map _

theorem brisk_locate {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {A : Γ.ι → ℤ → ℚ} {N : Γ.ι → ℤ} {v : Γ.ι → ℚ} (hA : Poly (Γ.all fun _ => ℤ) fun p => A p.1 p.2.1) (hN : Poly Γ N)
    (hv : Poly Γ v) :
    Brisk Γ ans fun i => locate (A i) (N i) (v i) :=
  feas_bisection (.const 0) hN (.bind (.step _ (hA.le Ctx.Le.refl.all)) (.pure (by poly)))

/-- The distribution of the output of `cont`. -/
@[expose] noncomputable def contLaw (p : ℕ) : PMF ℚ := (PMF.uniformOfFintype _).map (contOf p)

variable {p : ℕ}

/-- The interval that the bisection finds. -/
private noncomputable def cell (p : ℕ) (v : ℚ) : ℤ :=
  bisect (fun i => app (cdf (endpoint p i)) (5 * p) ≤ v) 0 (2 * p * 2 ^ p)

private theorem yields_contFrom {S : Interface} {ans : AllowedAnswers S} {ω} :
    Yields ans (fun _ => False) 0 (contFrom p ω)
    (middle p (cell p (num ω / 2 ^ (5 * p)))) 0 :=
  .first .step (.first yields_locate .step)

private theorem contOf_eq (ω) : contOf p ω = middle p (cell p (num ω / 2 ^ (5 * p))) :=
  yields_contFrom.out.value_eq

theorem always_contFrom {S : Interface} (ω) : Always (contFrom p ω : Alg S ℚ) (contOf p ω) :=
  contOf_eq ω ▸ yields_contFrom.always

theorem dist_cont (p : ℕ) : (cont p).Dist .fair (contLaw p) := (dist_flips _).bind fun ω _ => (always_contFrom ω).dist _

private theorem cell_spec (hp : 1 ≤ p) (v : ℚ) : 0 ≤ cell p v ∧ cell p v < 2 * p * 2 ^ p ∧
    (cell p v = 0 ∨ app (cdf (endpoint p (cell p v))) (5 * p) ≤ v) ∧
    (cell p v + 1 = 2 * p * 2 ^ p ∨ v < app (cdf (endpoint p (cell p v + 1))) (5 * p)) := by
  obtain ⟨lo, hi, left, right⟩ :=
    bisect_spec (low := fun i => app (cdf (endpoint p i)) (5 * p) ≤ v) (by positivity : 0 < 2 * (p : ℤ) * 2 ^ p)
  exact ⟨lo, hi, left.imp_right of_decide_eq_true, right.imp_right fun h => not_le.1 (mt decide_eq_true h)⟩

theorem contOf_spec (p : ℕ) (ω) : |contOf p ω| ≤ p ∧ ∃ m : ℤ, contOf p ω = m / 2 ^ (p + 1) := by
  obtain rfl | hp := p.eq_zero_or_pos
  · exact ⟨by simp [contOf_eq, middle], 0, by simp [contOf_eq, middle]⟩
  obtain ⟨lo, hi, -⟩ := cell_spec hp (num ω / 2 ^ (5 * p))
  rw [contOf_eq, middle, ite_eq_right hp.ne', endpoint]
  generalize cell p _ = s at *
  refine ⟨?_, 2 * s + 1 - p * 2 ^ (p + 1), by push_cast; field_simp; ring⟩
  have h₁ : (s + 1 : ℚ) ≤ 2 * p * 2 ^ p := mod_cast hi
  have h₂ : (s / 2 ^ p + 1 / 2 ^ (p + 1) : ℚ) ≤ 2 * p := by
    refine le_trans ?_ ((div_le_iff₀ (by positivity)).2 h₁)
    rw [add_div]
    gcongr <;> simp
  rw [abs_le]
  constructor
  · have : (0 : ℚ) ≤ s / 2 ^ p + 1 / 2 ^ (p + 1) := by positivity
    linarith
  · linarith

/-- The interval that is returned contains `x`, unless one of the two cases of the proof occurs. -/
private theorem near (hp : 1 ≤ p) {x : ℝ} {ω} (h₁ : (num ω / 2 ^ (5 * p) : ℝ) ≤ cdf x)
    (h₂ : cdf x < num ω / 2 ^ (5 * p) + 2⁻¹ ^ (5 * p)) (hx : -p ≤ x ∧ x ≤ p) (far : ∀ i ≤ 2 * p * 2 ^ p,
      cdf x ∉ Ico (cdf (endpoint p i) - 2 * 2⁻¹ ^ (5 * p)) (cdf (endpoint p i) + 2 * 2⁻¹ ^ (5 * p))) :
    |x - contOf p ω| ≤ 2⁻¹ ^ p := by
  obtain ⟨s0, lt, left, right⟩ := cell_spec hp (num ω / 2 ^ (5 * p))
  rw [contOf_eq, middle, ite_eq_right (by omega)]
  generalize cell p _ = s at *
  lift s to ℕ using s0
  have lo : endpoint p s ≤ x := by
    rcases left with e | e
    · simpa [e, endpoint] using hx.1
    · have e' := (Rat.cast_le (K := ℝ)).2 e
      push_cast at e'
      have := far s (mod_cast lt.le)
      rw [mem_Ico, not_and, not_lt] at this
      exact strictMono_cdf.le_iff_le.1
        (by linarith [this (by linarith [(abs_le.1 (app_spec (cdf (endpoint p s)) (5 * p))).1])])
  have hi : x ≤ endpoint p (s + 1) := by
    rcases right with e | e
    · rw [e, endpoint]
      push_cast
      rw [mul_div_cancel_right₀ _ (by positivity)]
      linarith
    · have e' := (Rat.cast_lt (K := ℝ)).2 e
      push_cast at e'
      have := far (s + 1) (mod_cast lt)
      rw [mem_Ico, not_and', not_le, Nat.cast_succ] at this
      exact strictMono_cdf.le_iff_le.1
        (by linarith [this (by linarith [(abs_le.1 (app_spec (cdf (endpoint p (s + 1))) (5 * p))).2])])
  rw [endpoint] at lo hi ⊢
  push_cast at lo hi ⊢
  rw [add_div, one_div, ← inv_pow] at hi
  rw [one_div, ← inv_pow, pow_succ, abs_le]
  have : (0 : ℝ) < 2⁻¹ ^ p := by positivity
  constructor <;> linarith

/-- A uniform element of `{0, …, N - 1}` is the integer part of `N t`, for a uniform `t ∈ [0, 1)`. -/
theorem measurePreserving_floor {N : ℕ} (hN : 1 ≤ N) :
    MeasurePreserving (fun t : ℝ => ⌊t * N⌋₊) (volume.restrict (Ico 0 1)) (uniformBelow N).toMeasure := by
  have mj : Measurable fun t : ℝ => ⌊t * N⌋₊ := (measurable_id.mul_const _).nat_floor
  have N0 : (0 : ℝ) < N := mod_cast hN
  refine ⟨mj, Measure.ext_of_singleton fun k => ?_⟩
  rw [Measure.map_apply mj (.singleton k), Measure.restrict_apply (mj (.singleton k)),
    PMF.toMeasure_apply_singleton _ _ (.singleton k), ← PMF.ofReal_real (uniformBelow N) k, real_uniformBelow hN]
  have cell : (fun t : ℝ => ⌊t * N⌋₊) ⁻¹' {k} ∩ Ico 0 1 = Ico (k / N : ℝ) ((k + 1) / N) ∩ Ico 0 1 := by
    ext t
    refine and_congr_left fun ht => ?_
    simp [Nat.floor_eq_iff (mul_nonneg ht.1 N0.le), div_le_iff₀ N0, lt_div_iff₀ N0]
  rw [cell]
  split_ifs with lt
  · rw [inter_eq_left.2 (Ico_subset_Ico (by positivity) ((div_le_one N0).2 (mod_cast lt))), Real.volume_Ico]
    congr 1
    field
  · rw [(Ico_disjoint_Ico.2 ?_).inter_eq, measure_empty, ENNReal.ofReal_zero]
    exact (min_le_right ..).trans (le_max_of_le_left ((one_le_div N0).2 (mod_cast not_lt.1 lt)))

/-- The first binary digits of a uniform number in `[0, 1)` are fair bits. -/
theorem exists_digits (c : ℕ) : ∃ φ : ℝ → Fin c → Bool,
    MeasurePreserving φ (volume.restrict (Ico 0 1)) (PMF.uniformOfFintype _).toMeasure ∧
      ∀ u ∈ Ico (0 : ℝ) 1, num (φ u) = ⌊u * 2 ^ c⌋₊ := by
  choose! digits num_digits using fun y => @exists_num_eq c y
  have uniform : MeasurePreserving digits (uniformBelow (2 ^ c)).toMeasure (PMF.uniformOfFintype _).toMeasure :=
    ⟨.of_discrete, by rw [PMF.toMeasure_map _ _ .of_discrete, ← map_num, PMF.map_comp,
      show digits ∘ num = id from funext fun ω => num_injective (num_digits _ (num_lt ω)), PMF.map_id]⟩
  refine ⟨_, uniform.comp (measurePreserving_floor Nat.one_le_two_pow), fun u hu => ?_⟩
  simpa using num_digits _ ((Nat.floor_lt (mul_nonneg hu.1 (by positivity))).2
    (mul_lt_of_lt_one_left (by positivity) hu.2))

/-- The coupling of the bits with a sample from `ν_1`. The bits are the first binary digits of the value
`v'` of the distribution function at `x`. -/
theorem exists_coupling_contOf {p : ℕ} (hp : 8 ≤ p) : ∃ γ : Measure ((Fin (5 * p) → Bool) × ℝ), IsProbabilityMeasure γ ∧
    γ.map Prod.fst = (PMF.uniformOfFintype _).toMeasure ∧ γ.map Prod.snd = gaussianMeasure ℝ 1 ∧
    γ.real {z | 2⁻¹ ^ p < |z.2 - contOf p z.1|} ≤ 2⁻¹ ^ p := by
  obtain ⟨β, uniform, digits⟩ := exists_digits (5 * p)
  have M0 : (0 : ℝ) < 2 ^ (5 * p) := by positivity
  have bits := uniform.comp measurePreserving_cdf
  have m : Measurable fun x => (β (cdf x), x) := bits.measurable.prodMk measurable_id
  refine ⟨(gaussianMeasure ℝ 1).map fun x => (β (cdf x), x), ⟨by rw [Measure.map_apply m .univ]; simp⟩,
    (Measure.map_map measurable_fst m).trans bits.map_eq,
    (Measure.map_map measurable_snd m).trans Measure.map_id, ?_⟩
  have mS : MeasurableSet {z : (Fin (5 * p) → Bool) × ℝ | 2⁻¹ ^ p < |z.2 - contOf p z.1|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_snd.sub
      ((measurable_of_countable fun ω => (contOf p ω : ℝ)).comp measurable_fst)))
  have tail : 1 - cdf p ≤ 2⁻¹ ^ (p + 2) := (one_sub_cdf_le (by num)).trans (by logs)
  rw [map_measureReal_apply m mS]
  refine (measureReal_mono (s₂ := ({x | cdf x ∈ Ico 0 (1 - cdf p)} ∪ {x | cdf x ∈ Ico (cdf p) 1}) ∪
    ⋃ i ∈ Finset.range (2 * p * 2 ^ p + 1), {x | cdf x ∈ Ico (cdf (endpoint p i) - 2 * 2⁻¹ ^ (5 * p))
      (cdf (endpoint p i) + 2 * 2⁻¹ ^ (5 * p))}) fun x hx => by_contra fun c => ?_).trans ?_
  · simp only [mem_union, mem_iUnion, not_or, not_exists, Finset.mem_range, mem_ofPred_eq] at c
    have e := (Nat.floor_eq_iff (mul_nonneg (cdf_nonneg x) M0.le)).1 (digits _ ⟨cdf_nonneg x, cdf_lt_one x⟩).symm
    rw [← div_le_iff₀ M0, ← lt_div_iff₀ M0, add_div, one_div, ← inv_pow] at e
    refine (near (by omega) e.1 e.2 ⟨not_lt.1 fun l => c.1.1 ⟨cdf_nonneg x, ?_⟩,
      not_lt.1 fun l => c.1.2 ⟨?_, cdf_lt_one x⟩⟩
      fun i hi => c.2 i (by omega)).not_gt hx
    exacts [cdf_neg p ▸ strictMono_cdf l, (strictMono_cdf l).le]
  have le₁ := real_cdf_mem_le (a := 0) (b := 1 - cdf p) (sub_nonneg.2 (cdf_lt_one _).le)
  have le₂ := real_cdf_mem_le (a := cdf p) (b := 1) (cdf_lt_one _).le
  have le₃ := (measureReal_biUnion_finset_le (μ := gaussianMeasure ℝ 1) (Finset.range (2 * p * 2 ^ p + 1)) _).trans
    (Finset.sum_le_card_nsmul _ _ (4 * 2⁻¹ ^ (5 * p)) fun i _ =>
      (real_cdf_mem_le (a := cdf (endpoint p i) - 2 * 2⁻¹ ^ (5 * p))
      (b := cdf (endpoint p i) + 2 * 2⁻¹ ^ (5 * p)) (by linarith [inv_pos.2 M0, inv_pow (2 : ℝ) (5 * p)])).trans_eq
        (by ring))
  have n₂ : ((2 * p * 2 ^ p + 1 : ℕ) : ℝ) * 8 * 2⁻¹ ^ (5 * p) ≤ 2⁻¹ ^ p := by logs
  rw [Finset.card_range, nsmul_eq_mul] at le₃
  rw [pow_add] at tail
  grw [measureReal_union_le, measureReal_union_le, le₁, le₂, le₃]
  linarith

section
variable {Γ : Ctx} {p : Γ.ι → ℕ} {ω : ∀ i, Fin (5 * p i) → Bool} (hp : PolyU Γ p) (h : Poly Γ ω)
include hp h

theorem brisk_contFrom {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} :
    Brisk Γ ans fun i => contFrom (p i) (ω i) := by
  refine .bind (.step _ (by poly))
    (.bind (brisk_locate ((polyA_cdf (by poly [endpoint])).at (by poly)) (by poly) .var) (.step _ ?_))
  poly [middle, endpoint]

end

theorem swift_cont {Γ : Ctx} {p : Γ.ι → ℕ} (hp : PolyU Γ p) : Brisk Γ (fun _ => ⊤) fun i => cont (p i) := by
  poly [swift_flips, brisk_contFrom, cont]

end QL.Draw
