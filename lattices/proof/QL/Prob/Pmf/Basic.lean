/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Probability
public import QL.Tactic.Num.Sign
public import PaperDefs.Common.Probability

/-! # Probabilities of points and events for distributions on countable supports, as real numbers

In names of lemmas `pr`, `ex` and `tv` stand for `PMF.prob`, `PMF.expectation` and `totalVariation`. -/

public section

namespace PMF

variable {α β : Type*} (μ ν : PMF α) {A B : Set α}

@[sign] theorem real_nonneg (a : α) : 0 ≤ μ.real a := ENNReal.toReal_nonneg

theorem hasSum_real : HasSum μ.real 1 := by
  have h := ENNReal.hasSum_toReal (f := μ) (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
  rwa [← ENNReal.tsum_toReal_eq fun a => μ.apply_ne_top a, μ.tsum_coe, ENNReal.toReal_one] at h

theorem summable_real : Summable μ.real := μ.hasSum_real.summable

theorem ofReal_real (a : α) : ENNReal.ofReal (μ.real a) = μ a := ENNReal.ofReal_toReal (μ.apply_ne_top a)

theorem ext_real {μ ν : PMF α} (h : ∀ a, μ.real a = ν.real a) : μ = ν :=
  PMF.ext fun a => (ENNReal.toReal_eq_toReal_iff' (μ.apply_ne_top a) (ν.apply_ne_top a)).1 (h a)

/-- The distribution with the real weights `w`. -/
noncomputable def ofHasSum {w : α → ℝ} (h0 : ∀ a, 0 ≤ w a) (h : HasSum w 1) : PMF α :=
  ⟨fun a => .ofReal (w a), by
    rw [ENNReal.summable.hasSum_iff, ← ENNReal.ofReal_tsum_of_nonneg h0 h.summable, h.tsum_eq, ENNReal.ofReal_one]⟩

theorem real_ofHasSum {w : α → ℝ} (h0 : ∀ a, 0 ≤ w a) (h : HasSum w 1) (a : α) : (ofHasSum h0 h).real a = w a :=
  ENNReal.toReal_ofReal (h0 a)

/-! ## Events -/

/-- The probability of an event is the sum of the weights of its points. -/
theorem pr_eq_tsum (A : Set α) : μ.prob A = ∑' a, A.indicator μ.real a := by
  rw [prob, PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq fun a => ?_]
  · refine tsum_congr fun a => ?_
    by_cases ha : a ∈ A <;> simp [ha, PMF.real]
  · by_cases ha : a ∈ A <;> simp [ha, μ.apply_ne_top a]

theorem hasSum_pr (A : Set α) : HasSum (A.indicator μ.real) (μ.prob A) :=
  μ.pr_eq_tsum A ▸ (μ.summable_real.indicator A).hasSum

theorem pr_eq_tsum_subtype (A : Set α) : μ.prob A = ∑' a : A, μ.real a := by
  rw [pr_eq_tsum, tsum_subtype]

@[sign] theorem pr_nonneg (A : Set α) : 0 ≤ μ.prob A := ENNReal.toReal_nonneg

@[simp] theorem pr_univ : μ.prob Set.univ = 1 := by
  rw [pr_eq_tsum, Set.indicator_univ, μ.hasSum_real.tsum_eq]

@[simp] theorem pr_empty : μ.prob ∅ = 0 := by simp [prob]

@[simp] theorem pr_singleton (a : α) : μ.prob {a} = μ.real a := by
  rw [prob, PMF.toOuterMeasure_apply_singleton, real]

/-- The probability of a finite event. -/
theorem pr_eq_finsum (hA : A.Finite) : μ.prob A = ∑ᶠ a ∈ A, μ.real a := by
  rw [pr_eq_tsum, finsum_mem_def, tsum_eq_finsum (hA.subset Set.support_indicator_subset)]

theorem pr_finset (s : Finset α) : μ.prob s = ∑ a ∈ s, μ.real a := by
  rw [μ.pr_eq_finsum s.finite_toSet, finsum_mem_coe_finset]

/-- An event on which the weights are at most `g ≥ 0` has probability at most `∑ g`. -/
theorem pr_le_tsum {g : α → ℝ} (hg : Summable g) (h0 : ∀ a, 0 ≤ g a) (h : ∀ a ∈ A, μ.real a ≤ g a) :
    μ.prob A ≤ ∑' a, g a := by
  rw [pr_eq_tsum]
  refine (μ.summable_real.indicator A).tsum_le_tsum (fun a => ?_) hg
  by_cases ha : a ∈ A
  · simpa [ha] using h a ha
  · simpa [ha] using h0 a

theorem toOuterMeasure_ne_top (A : Set α) : μ.toOuterMeasure A ≠ ⊤ := by
  rw [PMF.toOuterMeasure_apply]
  exact ne_top_of_le_ne_top μ.tsum_coe_ne_top (ENNReal.tsum_le_tsum fun a => Set.indicator_le_self _ _ a)

@[gcongr] theorem pr_mono (h : A ⊆ B) : μ.prob A ≤ μ.prob B :=
  ENNReal.toReal_mono (μ.toOuterMeasure_ne_top B) (μ.toOuterMeasure.mono h)

theorem pr_le_one (A : Set α) : μ.prob A ≤ 1 := (μ.pr_mono A.subset_univ).trans_eq μ.pr_univ

theorem abs_pr_le_one (A : Set α) : |μ.prob A| ≤ 1 := (abs_of_nonneg (μ.pr_nonneg A)).trans_le (μ.pr_le_one A)

theorem pr_mem_Icc (A : Set α) : μ.prob A ∈ Set.Icc 0 1 := ⟨μ.pr_nonneg A, μ.pr_le_one A⟩

theorem real_le_one (a : α) : μ.real a ≤ 1 := μ.pr_singleton a ▸ μ.pr_le_one _

theorem ofReal_pr (A : Set α) : ENNReal.ofReal (μ.prob A) = μ.toOuterMeasure A :=
  ENNReal.ofReal_toReal (μ.toOuterMeasure_ne_top A)

theorem pr_add_pr_compl (A : Set α) : μ.prob A + μ.prob Aᶜ = 1 := by
  rw [pr_eq_tsum, pr_eq_tsum, ← (μ.summable_real.indicator A).tsum_add (μ.summable_real.indicator Aᶜ),
    ← μ.hasSum_real.tsum_eq]
  exact tsum_congr fun a => congrFun (Set.indicator_self_add_compl A μ.real) a

theorem pr_compl (A : Set α) : μ.prob Aᶜ = 1 - μ.prob A := by linarith [μ.pr_add_pr_compl A]

/-- A probability is a step of the distribution function. -/
theorem real_eq_pr_Iio_sub [LinearOrder α] [Add α] [One α] [SuccAddOrder α] [NoMaxOrder α] (μ : PMF α) (x : α) :
    μ.real x = μ.prob (Set.Iio (x + 1)) - μ.prob (Set.Iio x) := by
  rw [μ.pr_eq_tsum, μ.pr_eq_tsum, ← (μ.summable_real.indicator _).tsum_sub (μ.summable_real.indicator _),
    tsum_eq_single x]
  · simp
  · intro y hy
    by_cases y < x <;> simp [*, le_iff_lt_or_eq]

theorem sum_real [Fintype α] : ∑ a, μ.real a = 1 := (tsum_fintype _).symm.trans μ.hasSum_real.tsum_eq

theorem real_false (μ : PMF Bool) : μ.real false = 1 - μ.real true :=
  eq_sub_of_add_eq' (by simpa using μ.sum_real)

theorem ext_bool {μ ν : PMF Bool} (h : μ.prob {true} = ν.prob {true}) : μ = ν := by
  rw [pr_singleton, pr_singleton] at h
  exact ext_real (Bool.forall_bool.2 ⟨by rw [real_false, real_false, h], h⟩)

/-! ## Unions -/

theorem pr_union_le (A B : Set α) : μ.prob (A ∪ B) ≤ μ.prob A + μ.prob B := by
  rw [prob, prob, prob, ← ENNReal.toReal_add (μ.toOuterMeasure_ne_top A) (μ.toOuterMeasure_ne_top B)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨μ.toOuterMeasure_ne_top A, μ.toOuterMeasure_ne_top B⟩)
    (MeasureTheory.measure_union_le A B)

/-- The two tails. -/
theorem pr_le_abs_le (f : α → ℝ) (t : ℝ) : μ.prob {a | t ≤ |f a|} ≤ μ.prob {a | t ≤ f a} + μ.prob {a | f a ≤ -t} :=
  (μ.pr_mono fun a ha => by simpa only [Set.mem_union, Set.mem_ofPred_eq, le_abs, le_neg] using ha).trans
    (μ.pr_union_le ..)

/-- The union bound. -/
theorem pr_biUnion_le {ι : Type*} (s : Finset ι) (E : ι → Set α) :
    μ.prob (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, μ.prob (E i) := by
  simp only [prob, ← ENNReal.toReal_sum fun i _ => μ.toOuterMeasure_ne_top (E i)]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => μ.toOuterMeasure_ne_top (E i))
    (MeasureTheory.measure_biUnion_finset_le s E)

/-- The union bound over a finite type, for an event covered by the events `E i`. -/
theorem pr_le_sum_of_subset {ι : Type*} [Fintype ι] {E : ι → Set α} (h : ∀ a ∈ A, ∃ i, a ∈ E i) :
    μ.prob A ≤ ∑ i, μ.prob (E i) :=
  (μ.pr_mono fun a ha => by simpa using h a ha).trans (μ.pr_biUnion_le Finset.univ E)

/-- The union bound for events of probability at most `x`. -/
theorem pr_exists_le {ι : Type*} (s : Finset ι) {p : ι → α → Prop} {x : ℝ}
    (h : ∀ i ∈ s, μ.prob {a | p i a} ≤ x) :
    μ.prob {a | ∃ i ∈ s, p i a} ≤ s.card * x :=
  (μ.pr_mono fun a ha => by simpa using ha).trans ((μ.pr_biUnion_le s fun i => {a | p i a}).trans
    ((s.sum_le_card_nsmul _ _ h).trans_eq (nsmul_eq_mul ..)))

/-! ## Supports -/

section
variable {μ ν} {a : α}

theorem real_eq_zero (h : a ∉ μ.support) : μ.real a = 0 := by simp [real, (μ.apply_eq_zero_iff a).2 h]

@[sign] theorem real_pos (h : a ∈ μ.support) : 0 < μ.real a := ENNReal.toReal_pos h (μ.apply_ne_top a)

theorem mem_support_iff_real : a ∈ μ.support ↔ μ.real a ≠ 0 :=
  ⟨fun h => (real_pos h).ne', fun h => by_contra fun h' => h (real_eq_zero h')⟩

theorem pr_le_of_support (h : ∀ a ∈ μ.support, a ∈ A → a ∈ B) : μ.prob A ≤ μ.prob B :=
  ENNReal.toReal_mono (μ.toOuterMeasure_ne_top B) (μ.toOuterMeasure_mono fun a ha => h a ha.2 ha.1)

/-- Outside `C` the event `A` implies `B`. -/
theorem pr_le_add_pr {C : Set α} (h : ∀ a ∈ μ.support, a ∈ A → a ∉ C → a ∈ B) : μ.prob A ≤ μ.prob B + μ.prob C :=
  (pr_le_of_support fun a ha hA => or_iff_not_imp_right.2 (h a ha hA)).trans (μ.pr_union_le ..)

theorem pr_congr_support (h : ∀ a ∈ μ.support, a ∈ A ↔ a ∈ B) : μ.prob A = μ.prob B :=
  (pr_le_of_support fun a ha => (h a ha).1).antisymm (pr_le_of_support fun a ha => (h a ha).2)

theorem pr_eq_zero (h : ∀ a ∈ μ.support, a ∉ A) : μ.prob A = 0 :=
  (pr_congr_support (B := ∅) fun a ha => iff_of_false (h a ha) id).trans μ.pr_empty

theorem pr_eq_one (h : μ.support ⊆ A) : μ.prob A = 1 :=
  (pr_congr_support (B := .univ) fun _ ha => iff_of_true (h ha) trivial).trans μ.pr_univ

theorem mem_of_one_le_pr (h : 1 ≤ μ.prob A) (ha : a ∈ μ.support) : a ∈ A := by_contra fun hA => by
  linarith [real_pos ha, μ.pr_singleton a, μ.pr_mono (Set.singleton_subset_iff.2 (Set.mem_compl hA)), μ.pr_compl A]

theorem pr_eq_sum {s : Finset α} (hs : μ.support ⊆ s) (A : Set α) [DecidablePred (· ∈ A)] :
    μ.prob A = ∑ a ∈ s, if a ∈ A then μ.real a else 0 := by
  rw [pr_eq_tsum, tsum_eq_sum (s := s) fun a ha => by simp [Set.indicator, real_eq_zero fun h => ha (hs h)]]
  simp only [Set.indicator_apply]

end

@[sign] theorem pr_pos (h : ∃ a ∈ A, a ∈ μ.support) : 0 < μ.prob A :=
  have ⟨a, ha, h⟩ := h
  (real_pos h).trans_le ((μ.pr_singleton a).ge.trans (μ.pr_mono (Set.singleton_subset_iff.2 ha)))

/-! ## Points, images, two steps, filters -/

@[simp] theorem pr_map (f : α → β) (B : Set β) : (μ.map f).prob B = μ.prob (f ⁻¹' B) := by
  rw [prob, prob, PMF.toOuterMeasure_map_apply]

theorem pr_bind (f : α → PMF β) (B : Set β) : (μ.bind f).prob B = μ.expectation fun a => (f a).prob B := by
  rw [prob, PMF.toOuterMeasure_bind_apply, ENNReal.tsum_toReal_eq fun a =>
    ENNReal.mul_ne_top (μ.apply_ne_top a) ((f a).toOuterMeasure_ne_top B)]
  exact tsum_congr fun a => ENNReal.toReal_mul

open Classical in
theorem pr_pure (a : α) (A : Set α) : (pure a).prob A = if a ∈ A then 1 else 0 := by
  rw [prob, toOuterMeasure_pure_apply]
  split_ifs <;> simp

open Classical in
theorem real_pure (a b : α) : (pure a).real b = if b = a then 1 else 0 := by
  rw [real, pure_apply]
  split_ifs <;> simp

theorem real_map (f : α → β) (b : β) : (μ.map f).real b = μ.prob {a | f a = b} := by
  rw [← pr_singleton, pr_map]; rfl

theorem real_map_of_injective {e : α → β} (he : e.Injective) (a : α) : (μ.map e).real (e a) = μ.real a := by
  simp [real_map, he.eq_iff]

theorem real_le_real_map (f : α → β) (a : α) : μ.real a ≤ (μ.map f).real (f a) := by
  rw [real_map, ← pr_singleton]
  exact μ.pr_mono (by simp)

theorem real_bind (g : α → PMF β) (b : β) : (μ.bind g).real b = μ.expectation fun a => (g a).real b := by
  simpa using μ.pr_bind g {b}

open Classical in
theorem real_filter (h) (a : α) : (μ.filter A h).real a = if a ∈ A then μ.real a / μ.prob A else 0 := by
  rw [real, filter_apply, prob, toOuterMeasure_apply]
  split <;> simp [*, real, div_eq_mul_inv]

theorem pr_filter (h) (B : Set α) : (μ.filter A h).prob B = μ.prob (A ∩ B) / μ.prob A := by
  rw [pr_eq_tsum, μ.pr_eq_tsum (A ∩ B), ← tsum_div_const]
  exact tsum_congr fun a => by by_cases hA : a ∈ A <;> by_cases hB : a ∈ B <;> simp [hA, hB, real_filter]

end PMF
