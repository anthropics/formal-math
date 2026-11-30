/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Mixtures
public import PaperDetails.Common.Probability
public import QLStatement.Base.Math.Coupling
import QL.Prob.Coupling.Measure
import QL.Prob.Pmf.Monad
import QL.Prob.Distance.Mixture
public import PaperDefs.Common.Probability

/-! # Couplings of discrete laws

`Coupled R μ ν ε`: samples from `μ` and `ν` have a joint law in which `R` holds except with probability `ε`
(by default `0`). -/

public section

namespace PMF

open MeasureTheory

variable {α β γ δ Ω : Type*} {R R' : α → β → Prop} {Q : γ → δ → Prop} {μ : PMF α} {ν : PMF β} {κ : PMF Ω} {ε ε' : ℝ}

/-- A joint law of samples from `μ` and `ν` that are related by `R` except with probability `ε`. -/
@[expose] def Coupled (R : α → β → Prop) (μ : PMF α) (ν : PMF β) (ε : ℝ := 0) : Prop :=
  ∃ ω : PMF (α × β), ω.map Prod.fst = μ ∧ ω.map Prod.snd = ν ∧ ω.prob {p | ¬R p.1 p.2} ≤ ε

namespace Coupled

theorem le (h : Coupled R μ ν ε) (e : ε ≤ ε') : Coupled R μ ν ε' := h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.trans e⟩

theorem mono (h : Coupled R μ ν ε) (e : ∀ a ∈ μ.support, ∀ b ∈ ν.support, R a b → R' a b) : Coupled R' μ ν ε := by
  obtain ⟨ω, rfl, rfl, h⟩ := h
  refine ⟨ω, rfl, rfl, le_trans (pr_le_of_support fun p hp => mt (e _ ?_ _ ?_)) h⟩ <;>
    exact (mem_support_map_iff ..).2 ⟨p, hp, rfl⟩

theorem imp (h : Coupled R μ ν ε) (e : ∀ a b, R a b → R' a b) : Coupled R' μ ν ε := h.mono fun a _ b _ => e a b

/-- Functions of one sample. -/
theorem map_map_le {f : Ω → α} {g : Ω → β} (h : κ.prob {c | ¬R (f c) (g c)} ≤ ε) : Coupled R (κ.map f) (κ.map g) ε :=
  ⟨κ.map fun c => (f c, g c), map_comp .., map_comp .., by simpa using h⟩

theorem map_map {f : Ω → α} {g : Ω → β} (h : ∀ c ∈ κ.support, R (f c) (g c)) : Coupled R (κ.map f) (κ.map g) :=
  map_map_le ((pr_le_of_support fun c hc hR => absurd (h c hc) hR).trans_eq κ.pr_empty)

theorem pure {a b} (h : R a b) : Coupled R (.pure a) (.pure b) := by
  simpa only [pure_map] using map_map (κ := .pure ()) (f := fun _ => a) (g := fun _ => b) fun _ _ => h

theorem symm (h : Coupled R μ ν ε) : Coupled (fun b a => R a b) ν μ ε :=
  have ⟨ω, h₁, h₂, h⟩ := h
  ⟨ω.map Prod.swap, (map_comp ..).trans h₂, (map_comp ..).trans h₁, by simpa using h⟩

/-- Functions are applied to both samples. -/
theorem map {f : α → γ} {g : β → δ} (h : Coupled (fun a b => Q (f a) (g b)) μ ν ε) :
    Coupled Q (μ.map f) (ν.map g) ε := by
  obtain ⟨ω, rfl, rfl, h⟩ := h
  simpa only [map_comp] using map_map_le (f := f ∘ Prod.fst) (g := g ∘ Prod.snd) h

/-- A function is applied to the first sample. -/
theorem mapL {f : γ → α} {μ : PMF γ} (h : Coupled (fun a b => R (f a) b) μ ν ε) : Coupled R (μ.map f) ν ε :=
  ν.map_id ▸ map (g := id) h

/-- A function is applied to the second sample. -/
theorem mapR {g : γ → β} {ν : PMF γ} (h : Coupled (fun a b => R a (g b)) μ ν ε) : Coupled R μ (ν.map g) ε :=
  μ.map_id ▸ map (f := id) h

/-- Independent samples. -/
theorem of_forall (h : ∀ a ∈ μ.support, ∀ b ∈ ν.support, R a b) : Coupled R μ ν := by
  have := map_map (κ := μ.bind fun a => ν.bind fun b => .pure (a, b)) (f := Prod.fst) (g := Prod.snd) (R := R) (by
    simp only [mem_support_bind_iff, mem_support_pure_iff]; rintro _ ⟨a, ha, b, hb, rfl⟩; exact h a ha b hb)
  simpa [map_bind, pure_map] using this

/-- A common first step: the errors average. -/
theorem bind_same_ex {f : Ω → PMF α} {g : Ω → PMF β} {e : Ω → ℝ} {c : ℝ} (hc : ∀ x, |e x| ≤ c)
    (h : ∀ x ∈ κ.support, Coupled R (f x) (g x) (e x)) : Coupled R (κ.bind f) (κ.bind g) (κ.expectation e) := by
  have joint (x : Ω) : ∃ ω : PMF (α × β), x ∈ κ.support →
      ω.map Prod.fst = f x ∧ ω.map Prod.snd = g x ∧ ω.prob {p | ¬R p.1 p.2} ≤ e x := by
    by_cases hx : x ∈ κ.support
    · exact Exists.imp (fun _ h _ => h) (h x hx)
    · exact ⟨(f x).bind fun a => (g x).map (a, ·), fun h => (hx h).elim⟩
  choose ω hω using joint
  refine ⟨κ.bind ω, ?_, ?_, ?_⟩
  · rw [map_bind]; exact bind_congr_support fun x hx => (hω x hx).1
  · rw [map_bind]; exact bind_congr_support fun x hx => (hω x hx).2.1
  · rw [pr_bind]
    exact ex_le_ex fun x hx => (hω x hx).2.2

theorem bind_same {f : Ω → PMF α} {g : Ω → PMF β} (h : ∀ x ∈ κ.support, Coupled R (f x) (g x) ε) :
    Coupled R (κ.bind f) (κ.bind g) ε := (bind_same_ex (fun _ => le_rfl) h).le (κ.ex_const ε).le

/-- A first step that only the second sample has. -/
theorem bind_right {g : Ω → PMF β} (h : ∀ x ∈ κ.support, Coupled R μ (g x) ε) : Coupled R μ (κ.bind g) ε :=
  κ.bind_const μ ▸ bind_same h

/-- The errors of successive steps add up. -/
theorem bind_add {f : α → PMF γ} {g : β → PMF δ} (h : Coupled R μ ν ε) (hε : 0 ≤ ε')
    (hk : ∀ a b, R a b → Coupled Q (f a) (g b) ε') : Coupled Q (μ.bind f) (ν.bind g) (ε + ε') := by
  obtain ⟨ω, rfl, rfl, h⟩ := h
  let bad (p : α × β) := (PMF.pure p).prob {p | ¬R p.1 p.2}
  have bound (p) : |bad p + ε'| ≤ 1 + |ε'| := (abs_add_le ..).trans (add_le_add_left (abs_pr_le_one ..) _)
  have step (p : α × β) : Coupled Q (f p.1) (g p.2) (bad p + ε') := by
    by_cases hp : R p.1 p.2
    · exact (hk _ _ hp).le (le_add_of_nonneg_left (pr_nonneg ..))
    · obtain ⟨ω, h₁, h₂, -⟩ := of_forall (R := ⊤) (μ := f p.1) (ν := g p.2) fun _ _ _ _ => trivial
      exact ⟨ω, h₁, h₂, (pr_le_one ..).trans (by simpa [bad, prob, hp])⟩
  have mean : ω.expectation (fun p => bad p + ε') ≤ ε + ε' := by
    rw [HasEx.ex_add, ← pr_bind, bind_pure, ex_const]
    exact add_le_add_left h _
  rw [bind_map, bind_map]
  exact (bind_same_ex bound fun p _ => step p).le mean

theorem pr_le_add (h : Coupled R μ ν ε) {A : Set α} {B : Set β} (e : ∀ a b, R a b → a ∈ A → b ∈ B) :
    μ.prob A ≤ ν.prob B + ε := by
  obtain ⟨ω, rfl, rfl, h⟩ := h
  rw [pr_map, pr_map]
  exact le_trans (pr_le_add_pr fun p _ hA hR => e _ _ (not_not.1 hR) hA) (add_le_add_right h _)

/-! ## Couplings of the measures -/

section
variable {α β : Type} [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
  {R : α → β → Prop} {μ : PMF α} {ν : PMF β}

/-- Couplings of discrete laws are the couplings of their measures. -/
theorem toMeasure_iff : Measure.Coupled R μ.toMeasure ν.toMeasure ε ↔ Coupled R μ ν ε := by
  constructor
  · rintro ⟨_, _, P, _, X, Y, hX, hY, bad⟩
    have pair := hX.measurable.prodMk hY.measurable
    have countable := μ.support_countable.prod ν.support_countable
    obtain ⟨ω, hω⟩ := exists_toMeasure_eq (P.map fun t => (X t, Y t)) countable
      ((ae_map_iff pair.aemeasurable countable.measurableSet).2 ((hX.quasiMeasurePreserving.ae
        (μ.ae_of_support fun _ => id)).and (hY.quasiMeasurePreserving.ae (ν.ae_of_support fun _ => id))))
    have apart := (ω.support_countable.mono (Set.inter_subset_right (s := {p | ¬R p.1 p.2}))).measurableSet
    refine ⟨ω, toMeasure_injective ?_, toMeasure_injective ?_, ?_⟩
    · rw [← toMeasure_map _ _ measurable_fst, hω, Measure.map_map measurable_fst pair, ← hX.map_eq]; rfl
    · rw [← toMeasure_map _ _ measurable_snd, hω, Measure.map_map measurable_snd pair, ← hY.map_eq]; rfl
    · refine (pr_le_of_support fun _ hp h => Set.mem_inter h hp).trans ?_
      rw [← real_toMeasure _ apart, hω, map_measureReal_apply pair apart]
      exact (measureReal_mono fun _ h => h.1).trans bad
  · rintro ⟨ω, rfl, rfl, bad⟩
    exact .of_measure (toMeasure_map _ _ measurable_fst) (toMeasure_map _ _ measurable_snd)
      (by rwa [Measure.real, toMeasure_apply_eq_toOuterMeasure])

end

/-- The maximal coupling (one choice in P02 Fact A.1 (c)). -/
theorem of_tv {α : Type} (μ ν : PMF α) : Coupled Eq μ ν (μ.totalVariation ν) :=
  let : MeasurableSpace α := ⊤
  zero_add (μ.totalVariation ν) ▸ toMeasure_iff.1 (Measure.Coupled.refl.of_tv (tv_toMeasure μ ν).le)

end Coupled

end PMF
