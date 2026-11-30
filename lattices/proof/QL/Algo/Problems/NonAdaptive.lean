/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Words.Classical
import QL.Run.Short.Lists
import QL.Text.Alg.Law.Weights

/-! # Texts with coins in polynomial time: their laws and their programs -/

public section

namespace QL.Common

open Alg

/-- A text with coins that runs in polynomial time has a law. -/
theorem _root_.QL.Brisk.exists_dist {Γ : Ctx} {β : Γ.ι → Type} [∀ i, Enc (β i)] {t : ∀ i, Alg coinSig (β i)}
    (h : Brisk Γ (fun _ => ⊤) t) (i) : ∃ μ, (t i).Dist .fair μ :=
  Alg.exists_dist (ne_top_of_le_ne_top (h.events_ne_top i) (wp_mono_laws (fun _ _ _ _ _ => trivial) zero_le le_rfl))

/-- A program without oracle, for a text with a known law. -/
theorem _root_.QL.Brisk.exists_returns {ι : Type} {u : ι → ℕ} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)]
    [∀ i, Enc.Injective (γ i)] {x : ∀ i, α i} {t : ∀ i, Alg coinSig (Option (γ i))}
    (h : Brisk (told u x) (fun _ => ⊤) t) :
    ∃ᵈ s : Made, ∀ i μ, (t i).Dist .fair μ → s.oalg.Returns (u i) (x i) (· = μ) :=
  have ⟨_, hE, events⟩ := h.events
  have ⟨s, returns⟩ := Common.exists_returns h.feas hE events
  ⟨s, fun i _ law => returns i _ fun _ below => below.eq_of_dist law⟩

end QL.Common
