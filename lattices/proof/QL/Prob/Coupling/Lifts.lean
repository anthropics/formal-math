/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Prob.Distance.Measure
import QL.Prob.Measure.Pi
public import QL.Prob.Coupling.Functional
import QL.Prob.Measure.Mixture
public import PaperDetails.Common.Mixtures

/-! # Couplings up to an error, seen through test functions

`Lifts A ν R δ` is what a coupling of two variables that are related by `R` except with probability `δ` gives for
expectations. The first variable enters by its expectation `A` only: that of a measure, of a discrete distribution,
or of an algorithm. -/

public section

open MeasureTheory
open scoped ENNReal

variable {α α' β β' γ : Type} {N : ℕ}

namespace QL

variable [MeasurableSpace β] [MeasurableSpace β']

/-- `A f ≤ ∫ g + δ` whenever `f ≤ 1` and `f a ≤ g b` for `R a b`. -/
@[expose] def Lifts (A : Expect α) (ν : Measure β) (R : α → β → Prop) (δ : ℝ) : Prop :=
  ∀ f g, Measurable g → (∀ a, f a ≤ 1) → (∀ a b, R a b → f a ≤ g b) → A f ≤ ∫⁻ b, g b ∂ν + .ofReal δ

namespace Lifts

variable {A A' : Expect α} {ν ν₁ : Measure β} {ν' : Measure β'} {R Q : α → β → Prop} {δ δ' : ℝ}

theorem mono (h : Lifts A ν R δ) (hQ : ∀ a b, R a b → Q a b) (le : δ ≤ δ') : Lifts A ν Q δ' :=
  fun f g hg h1 hf => (h f g hg h1 fun a b r => hf a b (hQ a b r)).trans (by gcongr)

theorem le (h : Lifts A ν R δ) (le : δ ≤ δ') : Lifts A ν R δ' := h.mono (fun _ _ => id) le

theorem of_le (h : Lifts A ν R δ) (h0 : 0 ≤ δ) (h0' : 0 ≤ δ') (le : ∀ f, (∀ a, f a ≤ 1) → A' f ≤ A f + .ofReal δ') :
    Lifts A' ν R (δ + δ') := fun f g hg h1 hf => by
  grw [le f h1, h f g hg h1 hf, ENNReal.ofReal_add h0 h0', add_assoc]

theorem comap (h : Lifts A ν R δ) (φ : α → α') {Q : α' → β → Prop} (hQ : ∀ a b, R a b → Q (φ a) b) :
    Lifts (fun f => A (f ∘ φ)) ν Q δ :=
  fun f g hg h1 hf => h (f ∘ φ) g hg (fun _ => h1 _) fun a b r => hf _ _ (hQ a b r)

theorem map_right (h : Lifts A ν R δ) {ψ : β → β'} (hψ : MeasurePreserving ψ ν ν') {Q : α → β' → Prop}
    (hQ : ∀ a b, R a b → Q a (ψ b)) : Lifts A ν' Q δ := fun f g hg h1 hf =>
  (h f (g ∘ ψ) (hg.comp hψ.measurable) h1 fun a b r => hf _ _ (hQ a b r)).trans_eq
    (congrArg (· + _) (hψ.lintegral_comp hg))

theorem of_tv [IsProbabilityMeasure ν] [IsProbabilityMeasure ν₁] (h : Lifts A ν R δ) (h0 : 0 ≤ δ)
    (le : ν.totalVariation ν₁ ≤ δ') : Lifts A ν₁ R (δ + δ') := fun f g hg h1 hf => by
  have meas : Measurable fun b => min (g b) 1 := hg.min measurable_const
  calc A f ≤ ∫⁻ b, min (g b) 1 ∂ν + .ofReal δ := h f _ meas h1 fun a b r => le_min (hf a b r) (h1 a)
    _ ≤ ∫⁻ b, min (g b) 1 ∂ν₁ + .ofReal δ' + .ofReal δ := by
        grw [ν.lintegral_le_add_tv ν₁ meas fun _ => min_le_right .., le]
    _ ≤ ∫⁻ b, g b ∂ν₁ + .ofReal δ' + .ofReal δ := by grw [min_le_left]
    _ = _ := by rw [ENNReal.ofReal_add h0 ((ν.tv_nonneg _).trans le), add_assoc, add_comm (ENNReal.ofReal δ)]

/-- An exceptional event is charged to the error. -/
theorem except (h : Lifts A ν R δ) (h0 : 0 ≤ δ) (h0' : 0 ≤ δ') {B : Set β} (le : ν B ≤ .ofReal δ') :
    Lifts A ν (fun a b => R a b ∧ b ∉ B) (δ + δ') := fun f g hg h1 hf => by
  have meas := measurableSet_toMeasurable ν B
  have le_raised (a b) (r : R a b) : f a ≤ g b + (toMeasurable ν B).indicator 1 b := by
    by_cases mem : b ∈ B
    · simpa [Set.indicator_of_mem (subset_toMeasurable ν B mem)] using le_add_left (h1 a)
    · exact le_add_right (hf a b ⟨r, mem⟩)
  calc A f ≤ ∫⁻ b, g b + (toMeasurable ν B).indicator 1 b ∂ν + .ofReal δ :=
        h f _ (hg.add (measurable_one.indicator meas)) h1 le_raised
    _ = ∫⁻ b, g b ∂ν + ν B + .ofReal δ := by
        rw [lintegral_add_left hg, lintegral_indicator_one meas, measure_toMeasurable]
    _ ≤ _ := by grw [le, ENNReal.ofReal_add h0 h0', add_assoc, add_comm (ENNReal.ofReal δ)]

theorem and_ae (h : Lifts A ν R δ) (h0 : 0 ≤ δ) {P : β → Prop} (hP : ∀ᵐ b ∂ν, P b) :
    Lifts A ν (fun a b => R a b ∧ P b) δ :=
  (h.except h0 le_rfl (B := {b | ¬P b}) (by simp [ae_iff.1 hP])).mono (fun _ _ r => ⟨r.1, not_not.1 r.2⟩) (by simp)

/-- Exceptional events for the coordinates of the right variable. -/
theorem except_pi {ι : Type} [Fintype ι] {ν : ι → Measure β} [∀ i, IsProbabilityMeasure (ν i)] {R : α → (ι → β) → Prop}
    (h : Lifts A (Measure.pi ν) R δ) (h0 : 0 ≤ δ) (h0' : 0 ≤ δ') {B : ι → Set β} (le : ∀ i, ν i (B i) ≤ .ofReal δ') :
    Lifts A (Measure.pi ν) (fun a b => R a b ∧ ∀ i, b i ∉ B i) (δ + Fintype.card ι * δ') := by
  have union_le : Measure.pi ν (⋃ i, Function.eval i ⁻¹' B i) ≤ .ofReal (Fintype.card ι * δ') :=
    calc _ ≤ ∑ i, Measure.pi ν (Function.eval i ⁻¹' B i) := measure_iUnion_fintype_le ..
      _ ≤ ∑ _ : ι, ENNReal.ofReal δ' :=
          Finset.sum_le_sum fun i _ => ((measurePreserving_eval ν i).measure_preimage_le _).trans (le i)
      _ = _ := by simp [ENNReal.ofReal_mul]
  exact (h.except h0 (by positivity) union_le).mono (by simp +contextual) le_rfl

theorem expect_pr_le (h : Lifts A ν R δ) {P : α → Prop} {B : Set β} (hB : MeasurableSet B)
    (le : ∀ a b, R a b → P a → b ∈ B) : A.pr P ≤ ν B + .ofReal δ := by
  refine (h _ (B.indicator 1) (measurable_one.indicator hB) (fun a => ?_) fun a b r => ?_).trans_eq
    (by rw [lintegral_indicator_one hB])
  · split <;> simp
  · by_cases hP : P a <;> simp [hP, le a b r]

theorem const [IsProbabilityMeasure ν] {a : α} (h : ∀ᵐ b ∂ν, R a b) : Lifts (· a) ν R δ := fun f g _ _ hf =>
  le_add_right (le_trans (by simp) (lintegral_mono_ae (f := fun _ => f a) (h.mono (hf a))))

/-- If the function is at most `x` wherever `R` holds. -/
theorem le_add [IsProbabilityMeasure ν] (h : Lifts A ν R δ) {f : α → ℝ≥0∞} (h1 : ∀ a, f a ≤ 1) {g : β → ℝ≥0∞}
    (hg : Measurable g) {x : ℝ≥0∞} (le : ∀ a b, R a b → f a ≤ g b + x) : A f ≤ ∫⁻ b, g b ∂ν + (x + .ofReal δ) :=
  (h f _ (hg.add_const x) h1 le).trans_eq (by simp [lintegral_add_right, add_assoc])

variable {B : α → Expect γ}

/-- Two steps: the second variables are drawn depending on the first. -/
theorem comp [IsProbabilityMeasure ν] (h : Lifts A ν R δ) (hB : ∀ a, (B a).Sub) (h0 : 0 ≤ δ) (h0' : 0 ≤ δ')
    {K : β → Measure β'} (hK : Measurable K) {Q : γ → β' → Prop} (hk : ∀ a b, R a b → Lifts (B a) (K b) Q δ') :
    Lifts (fun f => A fun a => B a f) (ν.bind K) Q (δ + δ') := fun f g hg h1 hf => by
  rw [Measure.lintegral_bind hK.aemeasurable hg.aemeasurable, ENNReal.ofReal_add h0 h0', add_comm (ENNReal.ofReal δ)]
  exact h.le_add (fun a => hB a f h1) ((Measure.measurable_lintegral hg).comp hK) fun a b r => hk a b r f g hg h1 hf

/-- Two steps, with an independent second variable on the right. -/
theorem comp_prod [IsProbabilityMeasure ν] [SFinite ν'] (h : Lifts A ν R δ) (hB : ∀ a, (B a).Sub) (h0 : 0 ≤ δ)
    (h0' : 0 ≤ δ') {Q : γ → β × β' → Prop} (hk : ∀ a b, R a b → Lifts (B a) ν' (fun c b' => Q c (b, b')) δ') :
    Lifts (fun f => A fun a => B a f) (ν.prod ν') Q (δ + δ') :=
  Measure.prod_def ν ν' ▸ h.comp hB h0 h0' Measurable.map_prodMk_left fun a b r =>
    (hk a b r).map_right ⟨measurable_prodMk_left, rfl⟩ fun _ _ => id

theorem seq {A : Fin N → Expect α} {ν : Fin N → Measure β} [∀ j, IsProbabilityMeasure (ν j)] {R : Fin N → α → β → Prop}
    (hA : ∀ j, (A j).Sub) (h0 : 0 ≤ δ) (h : ∀ j, Lifts (A j) (ν j) (R j) δ) :
    Lifts (Expect.seq A) (Measure.pi ν) (fun a b => ∀ j, R j (a j) (b j)) (N * δ) := by
  induction N with
  | zero => exact const (.of_forall fun _ j => j.elim0)
  | succ N ih =>
    let cons {X : Type} (a : X) (x : Fin N → X) : Fin (N + 1) → X := Fin.cons a x
    have tail_sub (a : α) : Expect.Sub fun f => Expect.seq (Fin.tail A) fun x => f (cons a x) :=
      fun f hf => Expect.Sub.seq (fun j => hA j.succ) _ fun _ => hf _
    have tail (a b) (r : R 0 a b) : Lifts (fun f => Expect.seq (Fin.tail A) fun x => f (cons a x))
        (Measure.pi fun j : Fin N => ν j.succ) (fun c y => ∀ j, R j (c j) (cons b y j)) (N * δ) :=
      (ih (fun j => hA j.succ) fun j => h j.succ).comap (cons a) fun x y r' => Fin.cases r r'
    have both := (h 0).comp_prod (Q := fun c b => ∀ j, R j (c j) (cons b.1 b.2 j)) tail_sub h0 (by positivity) tail
    exact (both.map_right (measurePreserving_cons ν) fun _ _ => id).le (by push_cast; linarith)

/-- An event is coupled with a coin that shows `true` at least as often. -/
theorem of_pr_le (hA : A.Affine) {P : α → Prop} {μ : PMF Bool} (h : A.pr P ≤ μ true) :
    Lifts A μ.toMeasure (fun a b => P a → b = true) 0 := fun f g _ h1 hf => by
  classical
  set lo := min (g true) (g false)
  have total : μ true + μ false = 1 := by simpa [tsum_fintype] using μ.tsum_coe
  have bound (a) : f a ≤ (min (g true) 1 - lo) * (if P a then 1 else 0) + lo := by
    split
    · simpa using (le_min (hf a true fun _ => rfl) (h1 a)).trans le_tsub_add
    · simpa [lo] using ⟨hf a true fun _ => rfl, hf a false (absurd · ‹_›)⟩
  calc A f ≤ (min (g true) 1 - lo) * μ true + lo := (hA f _ _ _ (by simp) bound).trans (by gcongr; exact h)
    _ = μ true * (min (g true) 1 - lo + lo) + μ false * lo := by
        rw [mul_add, add_assoc, ← add_mul, total, one_mul, mul_comm]
    _ ≤ μ true * g true + μ false * g false := by
        gcongr
        exacts [tsub_add_eq_max.trans_le (max_le (min_le_left ..) (min_le_left ..)), min_le_right ..]
    _ = _ := by simp [← μ.lex_eq_lintegral, tsum_fintype]

end Lifts

end QL
