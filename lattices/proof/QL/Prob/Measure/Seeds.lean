/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Representation

/-! # Uniform elements of `[0, 1]` as a source of randomness -/

public section

open scoped ENNReal unitInterval
open MeasureTheory ProbabilityTheory

namespace QL.Counting

variable {β γ : Type}

theorem exists_draw (ν : PMF β) :
    ∃ f : I → β, (∀ s, ν (f s) ≠ 0) ∧ ∀ b, MeasurableSet {s | f s = b} ∧ volume {s | f s = b} = ν b := by
  have := ν.support_countable.to_subtype
  have := ν.support_nonempty.to_subtype
  let _ : MeasurableSpace ν.support := ⊤
  let ν' : PMF ν.support := ⟨fun y => ν y, (hasSum_subtype_iff_of_support_subset subset_rfl).2 ν.hasSum_coe_one⟩
  obtain ⟨f, hf, e⟩ := Measure.exists_measurable_map_eq ν'.toMeasure
  refine ⟨fun s => f s, fun s => (f s).2, fun b => ?_⟩
  by_cases hb : b ∈ ν.support
  · have : {s | (f s : β) = b} = f ⁻¹' {⟨b, hb⟩} := by ext; simp [Subtype.ext_iff]
    rw [this, ← Measure.map_apply hf MeasurableSpace.measurableSet_top, e,
      PMF.toMeasure_apply_singleton _ _ MeasurableSpace.measurableSet_top]
    exact ⟨hf trivial, rfl⟩
  · have : {s | (f s : β) = b} = ∅ := Set.eq_empty_of_forall_notMem fun s e => hb (e ▸ (f s).2)
    rw [this]
    exact ⟨.empty, by simpa [eq_comm] using hb⟩

/-- A function of a uniform element of `[0, 1]` that has the law `ν`. -/
@[expose] noncomputable def draw (ν : PMF β) : I → β := (exists_draw ν).choose

theorem draw_ne_zero (ν : PMF β) (s) : ν (draw ν s) ≠ 0 := (exists_draw ν).choose_spec.1 s

theorem draw_law (ν : PMF β) (b) : MeasurableSet {s | draw ν s = b} ∧ volume {s | draw ν s = b} = ν b :=
  (exists_draw ν).choose_spec.2 b

variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}

/-- The member `n` of the random sequence `Y` is known at the time `n + 1`, uniform, and independent of what is known at
the time `n`. -/
structure Fresh (μ : Measure Ω) (𝓕 : ℕ → MeasurableSpace Ω) (Y : Ω → ℕ → I) : Prop where
  meas : ∀ n A, MeasurableSet A → MeasurableSet[𝓕 (n + 1)] {ω | Y ω n ∈ A}
  law : ∀ n A B, MeasurableSet A → MeasurableSet[𝓕 n] B → μ (B ∩ {ω | Y ω n ∈ A}) = μ B * volume A

/-- What the members before the `n`-th of the sequences `Y c` determine. -/
@[expose, reducible] def past {C : Type} (Y : C → Ω → ℕ → I) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ p ∈ {p : C × ℕ | p.2 < n}, .comap (fun ω => Y p.1 ω p.2) inferInstance

omit m in
theorem past_mono {C : Type} (Y : C → Ω → ℕ → I) : Monotone (past Y) := fun _ _ h =>
  biSup_mono fun _ hp => lt_of_lt_of_le hp h

theorem past_le {C : Type} {Y : C → Ω → ℕ → I} (hY : ∀ c n, Measurable fun ω => Y c ω n) (n) : past Y n ≤ m :=
  iSup₂_le fun p _ => (hY p.1 p.2).comap_le

theorem fresh_past {C : Type} {Y : C → Ω → ℕ → I} (hY : ∀ c n, MeasurePreserving (fun ω => Y c ω n) μ volume)
    (ind : iIndepFun (fun (p : C × ℕ) ω => Y p.1 ω p.2) μ) (c) : Fresh μ (past Y) (Y c) := by
  refine ⟨fun n A hA => ?_, fun n A B hA hB => ?_⟩
  · exact le_iSup₂ (f := fun (p : C × ℕ) (_ : p ∈ {p : C × ℕ | p.2 < n + 1}) =>
      MeasurableSpace.comap (fun ω => Y p.1 ω p.2) inferInstance) (c, n) n.lt_succ_self _ ⟨A, hA, rfl⟩
  · have := indep_iSup_of_disjoint (fun p => (hY p.1 p.2).measurable.comap_le) ind.iIndep
      (S := {p : C × ℕ | p.2 < n}) (T := {(c, n)}) (by simp)
    rw [← (hY c n).measure_preimage hA.nullMeasurableSet]
    exact (Indep_iff _ _ _).1 this _ _ hB (by rw [iSup_singleton]; exact ⟨A, hA, rfl⟩)

/-- The law of a sequence of independent uniform elements of `[0, 1]`. -/
noncomputable abbrev seq : Measure (ℕ → I) := .infinitePi fun _ => volume

/-- The law of a family of independent sequences. -/
noncomputable abbrev seqs (C : Type) : Measure (C → ℕ → I) := .infinitePi fun _ => seq

theorem fresh_seq : Fresh seq (past fun (_ : Unit) v => v) fun v => v :=
  fresh_past (fun _ n => measurePreserving_eval_infinitePi _ n)
    ((iIndepFun_infinitePi (X := fun _ s => s) fun _ => measurable_id).precomp (g := Prod.snd)
      fun _ _ => Prod.ext rfl) ()

theorem fresh_seqs {C : Type} (c : C) : Fresh (seqs C) (past fun c ω => ω c) fun ω => ω c :=
  fresh_past (fun c n => (measurePreserving_eval_infinitePi (fun _ => volume) n).comp
    (measurePreserving_eval_infinitePi (fun _ => seq) c))
    (iIndepFun_uncurry_infinitePi' (X := fun _ _ s => s) _ fun _ _ => measurable_id) c

/-- Expectations over all sequences are taken first over the sequence `none`, the others being fixed. -/
theorem lintegral_seqs {C : Type} {g : (Option C → ℕ → I) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g ω ∂seqs (Option C) = ∫⁻ u, ∫⁻ v, g (fun c => c.elim v u) ∂seq ∂seqs C := by
  have m₁ : Measurable fun (ω : Option C → ℕ → I) c => ω (some c) := by fun_prop
  have m₂ : Measurable fun p : (C → ℕ → I) × (ℕ → I) => g fun c => c.elim p.2 p.1 :=
    hg.comp (measurable_pi_iff.2 fun | none => measurable_snd | some c => (measurable_pi_apply c).comp measurable_fst)
  have ind : IndepFun (fun (ω : Option C → ℕ → I) c => ω (some c)) (fun ω => ω none) (seqs (Option C)) := by
    have := indep_iSup_of_disjoint (fun c => (measurable_pi_apply c).comap_le)
      (iIndepFun_infinitePi (P := fun _ : Option C => seq) (X := fun _ s => s) fun _ => measurable_id).iIndep
      (S := Set.range some) (T := {none}) (by simp)
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right this (by simp)) (Measurable.comap_le ?_)
    exact (@measurable_pi_iff _ _ _ (_) _ _).2 fun c => measurable_iff_comap_le.2
      (le_iSup₂_of_le (some c) ⟨c, rfl⟩ le_rfl)
  have e := ind.map_prod_eq_prod_map_map m₁.aemeasurable (measurable_pi_apply none).aemeasurable
  rw [Measure.map_infinitePi_infinitePi_of_inj (Option.some_injective C), Measure.infinitePi_map_eval] at e
  rw [← lintegral_prod _ m₂.aemeasurable, ← e, lintegral_map m₂ (by fun_prop)]
  exact lintegral_congr fun ω => congrArg g (funext fun | none => rfl | some _ => rfl)

end QL.Counting
