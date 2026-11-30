/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Indep
import QL.Prob.Distance.Mixture
import QL.Prob.Pmf.FoldlM
public import PaperDetails.Common.Mixtures

/-! # Statistical distance along experiments: data processing, hybrid arguments, products

The basic rules are those for measures, read along `PMF.toMeasure`. -/

public section

open MeasureTheory
open scoped ENNReal

namespace PMF

variable {α β ι : Type*} {μ ν : PMF α}

/-- Expectations of a function with values in `[0, 1]` differ by at most the distance. -/
theorem abs_ex_sub_le_tv (μ ν : PMF α) {f : α → ℝ} (h : ∀ a, f a ∈ Set.Icc 0 1) :
    |μ.expectation f - ν.expectation f| ≤ μ.totalVariation ν := by
  let : MeasurableSpace α := ⊤
  simpa only [integral_eq_ex, tv_toMeasure] using
    μ.toMeasure.abs_integral_sub_le_tv ν.toMeasure measurable_from_top (fun a => (h a).1) fun a => (h a).2

theorem abs_ex_sub_le_mul_tv (μ ν : PMF α) {f : α → ℝ} {c : ℝ} (h : ∀ a, |f a| ≤ c) :
    |μ.expectation f - ν.expectation f| ≤ 2 * c * μ.totalVariation ν := by
  obtain rfl | hc := ((abs_nonneg _).trans (h μ.support_nonempty.some)).eq_or_lt
  · simp [funext fun a => abs_nonpos_iff.1 (h a)]
  have scaled := abs_ex_sub_le_tv μ ν (f := fun a => (f a + c) / (2 * c)) fun a =>
    have ⟨lower, upper⟩ := abs_le.1 (h a)
    ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩
  rwa [ex_div_const, ex_div_const, HasEx.ex_add, HasEx.ex_add, ex_const, ex_const, ← sub_div, add_sub_add_right_eq_sub,
    abs_div, abs_of_pos (a := 2 * c) (by positivity), div_le_iff₀' (by positivity)] at scaled

theorem ex_le_add_tv (μ ν : PMF α) {f : α → ℝ} (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) :
    μ.expectation f ≤ ν.expectation f + μ.totalVariation ν :=
  sub_le_iff_le_add'.1 (le_of_abs_le (abs_ex_sub_le_tv μ ν fun a => ⟨h0 a, h1 a⟩))

theorem tsum_mul_le_add_tv (μ ν : PMF α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    ∑' a, μ a * g a ≤ ∑' a, ν a * g a + .ofReal (μ.totalVariation ν) := by
  let : MeasurableSpace α := ⊤
  simpa only [lintegral_toMeasure, tv_toMeasure] using
    μ.toMeasure.lintegral_le_add_tv ν.toMeasure measurable_from_top hg

/-- A randomized function does not increase the distance. -/
theorem tv_bind_left (μ ν : PMF α) (f : α → PMF β) : (μ.bind f).totalVariation (ν.bind f) ≤ μ.totalVariation ν := by
  let : MeasurableSpace β := ⊤
  simpa only [mix_toMeasure, tv_toMeasure] using μ.tv_mix_le ν fun a => (f a).toMeasure

/-- The same first step: the distance is at most the expectation of the distances. -/
theorem tv_bind_right (μ : PMF α) (f g : α → PMF β) :
    (μ.bind f).totalVariation (μ.bind g) ≤ μ.expectation fun a => (f a).totalVariation (g a) := by
  let : MeasurableSpace β := ⊤
  simpa only [mix_toMeasure, tv_toMeasure] using
    μ.tv_mix_mix_le_ex (fun a => (f a).toMeasure) (fun a => (g a).toMeasure) fun a _ => (tv_toMeasure ..).le

/-- If the first variable is kept, the distance is the expectation of the distances. -/
theorem tv_bind_prod (μ : PMF α) (f g : α → PMF β) :
    (μ.bind fun a => (f a).map (a, ·)).totalVariation (μ.bind fun a => (g a).map (a, ·)) =
      μ.expectation fun a => (f a).totalVariation (g a) := by
  rw [totalVariation, ((summable_real _).sub (summable_real _)).abs.tsum_prod]
  simp only [real_bind_map_prod, ← mul_sub, abs_mul, abs_of_nonneg (μ.real_nonneg _), tsum_mul_left, totalVariation,
    ex_const_mul]
  rfl

theorem tv_bind_le_of_forall {f g : α → PMF β} {ε : ℝ} (h : ∀ a ∈ μ.support, (f a).totalVariation (g a) ≤ ε) :
    (μ.bind f).totalVariation (μ.bind g) ≤ ε :=
  (μ.tv_bind_right f g).trans (ex_le h)

/-- The hybrid argument for two experiments that draw variables in turn; the expectation is taken in the first one. -/
theorem tv_bind_bind (μ ν : PMF α) (f g : α → PMF β) :
    (μ.bind f).totalVariation (ν.bind g) ≤ μ.totalVariation ν + μ.expectation fun a => (f a).totalVariation (g a) := by
  linarith [tv_triangle (μ.bind f) (μ.bind g) (ν.bind g), μ.tv_bind_right f g, tv_bind_left μ ν g]

theorem tv_bind_bind_le {f g : α → PMF β} {ε ε' : ℝ} (h : μ.totalVariation ν ≤ ε)
    (h' : ∀ a ∈ μ.support, (f a).totalVariation (g a) ≤ ε') :
    (μ.bind f).totalVariation (ν.bind g) ≤ ε + ε' := (tv_bind_bind ..).trans (add_le_add h (ex_le h'))

/-- The first step is bad, or the second steps are close. -/
theorem tv_bind_le_add_pr {f g : α → PMF β} {S : Set α} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a ∈ μ.support, a ∉ S → (f a).totalVariation (g a) ≤ ε) :
    (μ.bind f).totalVariation (μ.bind g) ≤ ε + μ.prob S :=
  (μ.tv_bind_right f g).trans (ex_le_add_pr (fun _ => tv_le_one ..) hε h)

/-- The data are drawn, then used. -/
theorem tv_bind_le_ex (μ : PMF α) (f : α → PMF β) (ν : PMF β) :
    (μ.bind f).totalVariation ν ≤ μ.expectation fun a => (f a).totalVariation ν := by
  simpa using μ.tv_bind_right f fun _ => ν

theorem tv_bind_const_le {f : α → PMF β} {ν : PMF β} {ε : ℝ} (h : ∀ a ∈ μ.support, (f a).totalVariation ν ≤ ε) :
    (μ.bind f).totalVariation ν ≤ ε := by
  simpa using tv_bind_le_of_forall (g := fun _ => ν) h

theorem tv_map_of_injective (μ ν : PMF α) {g : α → β} (hg : g.Injective) :
    (μ.map g).totalVariation (ν.map g) = μ.totalVariation ν := by
  have : Nonempty α := ⟨μ.support_nonempty.some⟩
  obtain ⟨k, hk⟩ := hg.hasLeftInverse
  refine (μ.tv_map_le ν g).antisymm (le_of_eq_of_le ?_ (tv_map_le _ _ k))
  rw [map_comp, map_comp, hk.comp_eq_id, map_id, map_id]

/-- Independent samples: the distances add up. -/
theorem tv_pi_le [Fintype ι] {α : ι → Type*} (μ ν : ∀ i, PMF (α i)) :
    (pi μ).totalVariation (pi ν) ≤ ∑ i, (μ i).totalVariation (ν i) := by
  let (i : ι) : MeasurableSpace (α i) := ⊤
  simpa only [← toMeasure_pi, tv_toMeasure] using Measure.tv_pi_le (fun i => (μ i).toMeasure) fun i => (ν i).toMeasure

theorem tv_pi_le_card_mul [Fintype ι] {α : ι → Type*} {μ ν : ∀ i, PMF (α i)} {ε : ℝ}
    (h : ∀ i, (μ i).totalVariation (ν i) ≤ ε) : (pi μ).totalVariation (pi ν) ≤ Fintype.card ι * ε :=
  (tv_pi_le μ ν).trans ((Finset.sum_le_card_nsmul _ _ ε fun i _ => h i).trans_eq (nsmul_eq_mul ..))

theorem tv_mapM_le {α β : Type} {l : List α} {f g : α → PMF β} {ε : ℝ} (h : ∀ a ∈ l, (f a).totalVariation (g a) ≤ ε) :
    (l.mapM f).totalVariation (l.mapM g) ≤ l.length * ε := by
  rw [mapM_eq_pi, mapM_eq_pi]
  refine (tv_map_le ..).trans ((tv_pi_le ..).trans ?_)
  simpa using Finset.sum_le_card_nsmul .univ _ ε fun (i : Fin l.length) _ => h l[i] (List.getElem_mem _)

theorem tv_samples_le {α : Type} {μ ν : PMF α} {ε : ℝ} (h : μ.totalVariation ν ≤ ε) (N : ℕ) :
    (μ.samples N).totalVariation (ν.samples N) ≤ N * ε :=
  (tv_map_le ..).trans ((tv_pi_le_card_mul fun _ => h).trans_eq (by simp))

theorem tv_foldlM_le {σ β : Type} {f g : σ → β → PMF σ} {ε : ℝ} {l : List β}
    (h : ∀ x ∈ l, ∀ s, (f s x).totalVariation (g s x) ≤ ε) (s : σ) :
    (l.foldlM f s).totalVariation (l.foldlM g s) ≤ l.length * ε := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [foldlM_concat, foldlM_concat, List.length_append, Nat.cast_add, add_mul]
    simpa using tv_bind_bind_le (ih fun y hy => h y (by simp [hy])) fun s _ => h x (by simp) s

/-- Two chains with the same draws that agree in each step, except with probability `δ`. -/
theorem pr_chain_le {σ τ A : Type} {μ : τ → PMF A} {real : τ → A → τ} {ideal : τ × σ → A → τ × σ}
    {G B : Set τ} {δ : ℝ} (hδ : 0 ≤ δ)
    (agree : ∀ x : τ × σ, x.1 ∈ G → (μ x.1).prob {a | (ideal x a).1 = real x.1 a ∧ (ideal x a).1 ∈ G}ᶜ ≤ δ) :
    ∀ (l : List ℕ) (x : τ × σ), x.1 ∈ G → (l.foldlM (fun z _ => (μ z).map (real z)) x.1).prob B ≤
      (l.foldlM (fun x _ => (μ x.1).map (ideal x)) x).prob (Prod.fst ⁻¹' B) + l.length * δ
  | [], x, _ => by by_cases mem : x.1 ∈ B <;> simp [Pure.pure, prob, mem]
  | _ :: l, x, hx => by
    rw [foldlM_cons, foldlM_cons, bind_map, bind_map, pr_bind, pr_bind, List.length_cons,
      Nat.cast_succ, add_one_mul, ← add_assoc, ← (μ x.1).ex_const (l.length * δ), ← HasEx.ex_add]
    refine (ex_le_ex_add_pr (fun _ => pr_le_one ..) (fun _ => add_nonneg (pr_nonneg ..) (by positivity))
      fun a _ ha => ?_).trans (add_le_add le_rfl (agree x hx))
    obtain ⟨same, good⟩ := not_not.1 ha
    simpa only [Function.comp_apply, same] using pr_chain_le hδ agree l (ideal x a) good

end PMF
