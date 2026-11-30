/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Distance.Rules

/-! # Distributions that are close to a mixture of the members of a family -/

public section

namespace PMF

variable {ι α β : Type} {κ : ι → PMF α} {W W' : Set ι} {e e' : ℝ} {μ μ' : PMF α} {ω : PMF β} {f : β → PMF α}

/-- `μ` is within `e` of `κ i` for a random `i ∈ W`. -/
@[expose] def NearMix (κ : ι → PMF α) (W : Set ι) (e : ℝ) (μ : PMF α) : Prop :=
  ∃ ν : PMF ι, ν.support ⊆ W ∧ μ.totalVariation (ν.bind κ) ≤ e

namespace NearMix

theorem single {i : ι} (h : i ∈ W) : NearMix κ W 0 (κ i) := ⟨.pure i, by simpa, by simp⟩

theorem mono (h : NearMix κ W e μ) (he : e ≤ e') : NearMix κ W e' μ :=
  h.imp fun _ ⟨mem, near⟩ => ⟨mem, near.trans he⟩

theorem of_subset (h : NearMix κ W e μ) (hW : W ⊆ W') : NearMix κ W' e μ :=
  h.imp fun _ ⟨mem, near⟩ => ⟨mem.trans hW, near⟩

theorem of_tv (h : NearMix κ W e μ) (h' : μ'.totalVariation μ ≤ e') : NearMix κ W (e' + e) μ' :=
  h.imp fun _ ⟨mem, near⟩ => ⟨mem, (tv_triangle _ μ _).trans (add_le_add h' near)⟩

theorem bind (h : ∀ b ∈ ω.support, NearMix κ W e (f b)) : NearMix κ W e (ω.bind f) := by
  obtain ⟨b₀, hb₀⟩ := ω.support_nonempty
  have : Nonempty (PMF ι) := ⟨(h b₀ hb₀).choose⟩
  choose! ν mem near using h
  refine ⟨ω.bind ν, fun i hi => ?_, ?_⟩
  · obtain ⟨b, hb, hi⟩ := (mem_support_bind_iff ..).1 hi
    exact mem b hb hi
  · rw [bind_bind]
    exact tv_bind_le_of_forall near

/-- The same, outside an event `S`. -/
theorem bind_add_pr {S : Set β} {i : ι} (hi : i ∈ W) (he : 0 ≤ e) (h : ∀ b ∈ ω.support, b ∉ S → NearMix κ W e (f b)) :
    NearMix κ W (ω.prob S + e) (ω.bind f) := by
  classical
  have mended : NearMix κ W e (ω.bind fun b => if b ∈ S then κ i else f b) := by
    refine .bind fun b hb => ?_
    split_ifs with hS
    exacts [(single hi).mono he, h b hb hS]
  exact mended.of_tv ((tv_bind_le_add_pr le_rfl fun b _ hS => by simp [hS]).trans_eq (zero_add _))

end NearMix

end PMF
