/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Party.Unfold
public import QL.Text.Alg.Records.Shown
public import QL.Text.Party.Value
public import PaperDetails.Common.Wiring
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # The executions of a text without calls are those of its party -/

namespace QL

/-- No calls; the events are the recorded values. -/
@[expose] public def Display.listed : Display noInterface BinaryTree :=
  ⟨fun q : Empty => q.elim, fun v => .once fun _ l => l = [v]⟩

open Cryptography

/-- What the party records is what the text shows. -/
private theorem Alg.Unfolds.shown {α : Type} {t : Alg noInterface α} {u : Text silent α} (h : t.Unfolds ⊤ u) {p}
    (hp : p ∈ u.traced.support) : t.Shown .listed p.1 (some p.2) := by
  induction h with
  | pure => simp_all [Process.traced]
  | ask q => exact q.elim
  | note v =>
    obtain rfl : p = ([v], ()) := by simpa [Process.query, Process.traced, PMF.pure_map] using hp
    exact .inr ⟨(), rfl, fun _ _ => rfl⟩
  | bind _ _ ih ih' =>
    simp only [Process.traced_bind, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
    obtain ⟨a, ha, b, hb, rfl⟩ := hp
    exact (ih ha).bind (ih' _ ((ih ha).out fun _ _ _ _ => trivial) hb)
  | loop _ ih => exact Alg.shown_round.2 (ih hp)

/-- A run that the text shows is a possible trace of the party. -/
private theorem Alg.Unfolds.mem_traced {α : Type} {t : Alg noInterface α} {u : Text silent α} (h : t.Unfolds ⊤ u) {l a}
    (run : t.Shown .listed l (some a)) : (l, a) ∈ u.traced.support := by
  induction h generalizing l with
  | pure =>
    obtain ⟨rfl, rfl⟩ := Alg.shown_pure.1 run
    simp [Process.traced]
  | ask q => exact q.elim
  | note v =>
    obtain ⟨-, ⟨⟩⟩ | ⟨_, rfl, -⟩ := run
    simp [Process.query, Process.traced, PMF.pure_map]
  | bind _ _ ih ih' =>
    obtain ⟨l₁, b, l₂, first, second, rfl⟩ := Alg.shown_bind.1 run
    simp only [Process.traced_bind, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    exact ⟨_, ih first, _, ih' b (first.out fun _ _ _ _ => trivial) second, rfl⟩
  | loop _ ih => exact ih (Alg.shown_round.1 run)

/-- An algorithm without calls that unfolds has exactly one complete execution, that of its party. -/
public theorem Alg.Unfolds.shown_iff {α : Type} {t : Alg noInterface α} {u : Text silent α} (h : t.Unfolds ⊤ u) {l a} :
    t.Shown .listed l (some a) ↔ l = (u.upTo []).1 ∧ a = u.value := by
  have only : (l, a) ∈ u.traced.support ↔ l = (u.upTo []).1 ∧ a = u.value := by simp [h.certain.traced]
  exact ⟨fun run => only.1 (h.mem_traced run), fun e => h.shown (only.2 e)⟩

end QL
