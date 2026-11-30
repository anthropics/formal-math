/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Text.Alg.Compare.Costed
import QL.Run.Short.Refine
import QL.Run.Texts.Records
public import QL.Text.Alg.Compare.Lags
public import QL.Run.Short.Basic

/-! # A program for a text carries out the texts that differ from it in the number of rounds only -/

public section

open scoped ENNReal

namespace QL

open Alg

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β : Γ.ι → Type} [∀ i, Enc (β i)]
  {ans : ∀ i, AllowedAnswers (S i)} {u t : ∀ i, Alg (S i) (β i)}

/-- A program for `u` is one for a text `t` that differs in the number of rounds only. -/
theorem Feas.mimic (h : Brisk Γ ans u) (same : ∀ i, Mimics (ans i) (u i) (t i)) {E : Γ.ι → ℕ} (hE : PBd Γ E)
    (few : ∀ i, (t i).events (.on (ans i)) ≤ E i) : Brisk Γ ans t := by
  obtain ⟨E', hE', few'⟩ := h.events
  obtain ⟨m, hm, asks⟩ := h.asks
  have costed i : Costed (ans i) (u i) (t i) (E' i + E i) :=
    ⟨same i, (few' i).trans (Nat.cast_le.2 le_self_add), (few i).trans (Nat.cast_le.2 le_add_self)⟩
  have small : Small Γ β fun i => (t i).Out (ans i) := h.small.mono fun i _ => (same i).out.2
  obtain ⟨_, _, _, hK, hZ, sim⟩ := (h.feas.program.refine (fun _ b => b) (hE'.add hE)
    (fun i => (costed i).refines) (fun _ _ _ => ⟨rfl, rfl⟩) small).sim
  exact (Feas.of_events hK hK hZ sim small hm (fun i => (same i).symm.asks (asks i)) few).brisk ⟨E, hE, few⟩

theorem Feas.lags (h : Brisk Γ ans u) (more : ∀ i, Lags (ans i) (u i) (t i)) : Brisk Γ ans t :=
  have ⟨_, hE, few⟩ := h.events
  h.mimic (fun i => (more i).mimics) hE fun i => ((more i).more _ _ _ (good_on ..)).trans (few i)

end QL
