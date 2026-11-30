/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stream.Term.Timed
public import QLStatement.Base.Tie.Text.Queries
import QL.Text.Alg.Records.Queries

/-! # The steps of all circuits of an execution -/

public section

namespace QL

open Alg

section
variable {α : Type} {t : Alg runSig α} {l : List Stream}

/-- `l` lists the circuits that an execution of `t`, or an initial part of one, executes. -/
abbrev Alg.Executes (t : Alg runSig α) (l : List Stream) : Prop := ∃ o, t.Shown (.queries runLaws.ans) l o

theorem Alg.Executes.asked (run : t.Executes l) {J : Stream} (mem : J ∈ l) : t.Asked runLaws.ans J := by
  obtain ⟨o, run⟩ := run
  induction t generalizing l with
  | pure => simp [run.1] at mem
  | note => simp [show l = [] from run] at mem
  | ask => exact List.mem_singleton.1 (run.1 ▸ mem)
  | bind t k ih ih' =>
    obtain ⟨first, rfl⟩ | ⟨_, a, _, first, rest, rfl⟩ := run
    · exact .inl (ih mem _ first)
    · exact (List.mem_append.1 mem).imp (ih · _ first) fun late =>
        ⟨a, first.out Display.answers_queries, ih' a late _ rest⟩
  | loop b s ih =>
    replace run : Behavior.Rounds (fun s => (b s).Shown (.queries runLaws.ans)) s l o := run
    induction run with
    | within one | last one | ended one => exact ⟨_, .refl, ih _ mem _ one⟩
    | more one _ rest =>
      obtain early | late := List.mem_append.1 mem
      · exact ⟨_, .refl, ih _ early _ one⟩
      · obtain ⟨s', reach, asked⟩ := rest late
        exact ⟨s', .head (one.out Display.answers_queries) reach, asked⟩

theorem Alg.Asked.exists_executes {J : Stream} (asked : t.Asked runLaws.ans J) : ∃ l, t.Executes l ∧ J ∈ l :=
  have ⟨_, run⟩ := Asked.exists_shown (D := .queries runLaws.ans) (fun _ => ⟨[], rfl⟩)
    (asked.mono fun J a ans => ⟨[J], rfl, fun _ e => Option.some.inj e ▸ ans⟩)
  ⟨_, ⟨_, run [J] ⟨rfl, nofun⟩⟩, by simp⟩

/-- The circuits of an execution are at most as many as the events. -/
theorem Alg.Executes.length_le {E : ℕ} (run : t.Executes l) (events : t.events runAll ≤ E) : l.length ≤ E := by
  obtain ⟨_, run⟩ := run
  have calls := (run.countP_le (c := fun _ => true) (p := 1) fun _ _ => le_rfl).trans
    ((wp_mono_laws (fun _ => le_rfl) le_rfl zero_le).trans events)
  rwa [List.countP_true, Nat.cast_le] at calls

end

/-- One program carries out `t i`, with polynomially many calls and rounds in every execution. The operations of all
circuits of an execution, each with the `B i` steps that compute it, are at most `M poly`; the space is at most
`W poly`. The closings read it through `Stepped.timed`. -/
structure Stepped (Γ : Ctx) {β : Γ.ι → Type} [∀ i, Enc (β i)] (t : ∀ i, Alg runSig (β i)) (M W : Γ.ι → ℝ) : Prop where
  feas : Feas Γ (fun _ => runLaws.ans) t
  events : Γ.Bdd fun i E => (t i).events runAll ≤ E
  total : ∃ B, PBd Γ B ∧ Γ.Bdd fun i p => ∃ (size : Stream → ℕ) (w : ℕ), w ≤ p * max (W i) 0 ∧
    (t i).Asks runLaws.ans (fun J => J.Fits (B i) (size J) w) ∧
    ∀ l, (t i).Executes l → ((1 + B i) * (l.map size).sum : ℕ) ≤ p * max (M i) 0

/-- The passage to the machine: no circuit has more operations than the execution has steps. The program that the
theorems of QL/Quantum/Long/Closings make of `Timed` gives this time to each circuit, since its loops do not depend on
the input; that costs a polynomial factor, as does its simulation of the classical steps. -/
theorem Stepped.timed {Γ : Ctx} {β : Γ.ι → Type} [∀ i, Enc (β i)] {t : ∀ i, Alg runSig (β i)} {M W : Γ.ι → ℝ}
    (h : Stepped Γ t M W) : Timed Γ runAll t M W := by
  obtain ⟨B, hB, p, hp, total⟩ := h.total
  refine ⟨h.feas, h.events, B, hB, p, hp, fun i J asked => ?_⟩
  obtain ⟨size, w, space, fits, total⟩ := total i
  obtain ⟨l, run, mem⟩ := asked.exists_executes
  have part : size J ≤ (1 + B i) * (l.map size).sum :=
    (List.le_sum_of_mem (List.mem_map_of_mem mem)).trans (Nat.le_mul_of_pos_left _ (by omega))
  exact ⟨size J, w, (Nat.cast_le.2 part).trans (total l run), space, fits J asked⟩

end QL
