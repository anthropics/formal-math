/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Encodings
public import PaperDetails.Common.Alg.Outer

/-! # The upper integral -/

public section

open scoped ENNReal

namespace QL.Alg

open MeasureTheory

variable {α : Type} [MeasurableSpace α]

theorem upper_eq {ν : Measure α} {f : α → ℝ≥0∞} (hf : Measurable f) : upper ν f = ∫⁻ a, f a ∂ν :=
  (iInf_le_of_le f (iInf₂_le hf .rfl)).antisymm (le_iInf fun _ => le_iInf₂ fun _ h => lintegral_mono_ae h)

theorem upper_le {ν : Measure α} {f g : α → ℝ≥0∞} (hg : Measurable g) (h : f ≤ᵐ[ν] g) :
    upper ν f ≤ ∫⁻ a, g a ∂ν := iInf_le_of_le g (iInf₂_le hg h)

/-- The infimum is attained. -/
theorem exists_upper_eq (ν : Measure α) (f : α → ℝ≥0∞) :
    ∃ g, Measurable g ∧ f ≤ᵐ[ν] g ∧ ∫⁻ a, g a ∂ν = upper ν f := by
  obtain ⟨u, -, hu, h⟩ := exists_seq_tendsto_sInf (S := {x | ∃ g, Measurable g ∧ f ≤ᵐ[ν] g ∧ ∫⁻ a, g a ∂ν = x})
    ⟨_, ⊤, measurable_const, .of_forall fun _ => le_top, rfl⟩ (OrderBot.bddBelow _)
  choose g hg hf e using h
  have m : Measurable fun a => ⨅ n, g n a := .iInf hg
  have le : f ≤ᵐ[ν] fun a => ⨅ n, g n a := (ae_all_iff.2 hf).mono fun a h => le_iInf h
  refine ⟨_, m, le, le_antisymm (le_trans (ge_of_tendsto' hu fun n => ?_) ?_) (upper_le m le)⟩
  · exact (lintegral_mono fun a => iInf_le _ n).trans_eq (e n)
  · exact le_iInf fun g => le_iInf₂ fun h h' => sInf_le ⟨g, h, h', rfl⟩

end QL.Alg
