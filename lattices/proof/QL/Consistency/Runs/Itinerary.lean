/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Words.Shapes
public import QLStatement.Base.Tie.Party.Course
import QL.Machine.Recorded.Alike

/-! # Runs are determined, and `OracleClass.Fair` excludes none -/

public section

/-! ## Positions, memories and events of a run are determined -/

namespace QL

open Crypto Prog

variable {Ω α : Type} [DecidableEq Ω] [Enc α] {ar : Arity Ω Empty} {P : Prog Ω Empty} {V : Prog Empty Empty} {x : α}
  {l l' : List Snapshot}

/-- The states that are listed are those of a run. -/
private theorem Passage.exec {c c' : Cfg Empty Empty (Transcript .empty)}
    (h : Passage (E := Empty) ⊥ c (l.map (.inr <| enc ·)) c') (O R) :
    l ≠ [] ∧ (∀ i (hi : i < l.length), ∃ r ∈ exec .empty O R i c, l[i].Of r.1) ∧
      ∃ r ∈ exec .empty O R (l.length - 1) c, r.1.Final := by
  generalize e : l.map _ = es at h
  induction h generalizing l with
  | last now halted =>
    obtain ⟨_, _, rfl, same, rest⟩ := List.map_eq_cons_iff.1 e
    obtain rfl := List.map_eq_nil_iff.1 rest
    obtain rfl := Enc.Injective.inj (Sum.inr.inj same)
    exact ⟨nofun, fun | 0, _ => ⟨_, List.mem_singleton_self _, now⟩, _, List.mem_singleton_self _, halted⟩
  | @next c _ r _ _ _ _ now first silent _ ih =>
    obtain ⟨-, rfl⟩ | ⟨_, -, ⟨⟩⟩ := silent
    obtain ⟨_, l, rfl, same, rest⟩ := List.map_eq_cons_iff.1 e
    obtain rfl := Enc.Injective.inj (Sum.inr.inj same)
    replace first : r ∈ Prog.step .empty O R c := by convert first
    obtain ⟨some, states, last⟩ := ih rest
    have later {i} {Φ : Cfg Empty Empty (Transcript .empty) → Prop} :
        (∃ r' ∈ Prog.exec .empty O R i r.1, Φ r'.1) → ∃ r' ∈ Prog.exec .empty O R (i + 1) c, Φ r'.1 :=
      fun ⟨_, mem, holds⟩ => ⟨_, List.mem_flatMap.2 ⟨r, first, List.mem_map_of_mem mem⟩, holds⟩
    refine ⟨nofun, fun
      | 0, _ => ⟨_, List.mem_singleton_self _, now⟩
      | i + 1, hi => later (Φ := (l[i]'(by simpa using hi)).Of) (states i _), ?_⟩
    obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil some
    exact later (Φ := (·.Final)) last

/-- Two lists of states of a classical program agree in the position and in the memory, at each index that both have. -/
theorem Itinerary.agree (h : Itinerary V x l) (h' : Itinerary V x l') (hV : V.Classical)
    {i : ℕ} (hi : i < l.length) (hi' : i < l'.length) (a : ℕ) :
    l[i].1 = l'[i].1 ∧ (l[i].2.2.2.lookup a).getD 0 = (l'[i].2.2.2.lookup a).getD 0 := by
  obtain ⟨_, mem, seen⟩ := (h.choose_spec.exec nofun nofun).2.1 i hi
  obtain ⟨_, mem', seen'⟩ := (h'.choose_spec.exec nofun nofun).2.1 i hi'
  rw [Prog.atStart, hV.exec_start, List.mem_singleton] at mem mem'
  obtain rfl := mem.trans mem'.symm
  exact ⟨seen.1.symm.trans seen'.1, (seen.2 a).2.2.symm.trans (seen'.2 a).2.2⟩

/-- In the last state the program has halted. -/
theorem Itinerary.halts (h : Itinerary V x l) :
    ∃ r ∈ exec .empty nofun nofun (l.length - 1) (V.atStart [(wordsOf x).length] (wordsOf x)), r.1.Final :=
  (h.choose_spec.exec ..).2.2

/-- A program with an instruction passes through at least two states. -/
theorem Itinerary.two_le (h : Itinerary V x l) (hV : 0 < V.size) : 2 ≤ l.length := by
  by_contra short
  obtain ⟨_, mem, halted⟩ := h.halts
  rw [show l.length - 1 = 0 by omega] at mem
  exact hV.not_ge (List.mem_singleton.1 mem ▸ halted).2

/-- CONSISTENCY of `Tabulates`: a program with an instruction has no table of one state. -/
theorem Tabulates.two_le {α : Type} [Enc α] {V : Prog Empty Empty} {l : α → List Snapshot} (h : Tabulates V l)
    (hV : 0 < V.size) (x : α) : 2 ≤ (l x).length := (h x).two_le hV

open Machine in
/-- CONSISTENCY of `BehavesOn`: if a classical program that halts behaves in two ways, these have complete executions
with the same events. -/
theorem BehavesOn.common {α β γ γ' : Type} [Enc α] [Enc β] [Enc γ] [Enc γ'] {x : α} {T S : ℝ} {ok : β → Prop}
    {B : Behavior (Sight ar) γ} {B' : Behavior (Sight ar) γ'} (halts : TimeWithOracles ar P x T (space := S) ok)
    (h : BehavesOn ⊤ P x B) (h' : BehavesOn ⊤ P x B') :
    ∃ l l' a a', B l (some a) ∧ B' l' (some a') ∧ l.map (·.1) = l'.map (·.1) := by
  obtain ⟨classical, N, all⟩ := timeWith_iff.1 halts
  obtain ⟨p, last, path⟩ := (all_tree_louder (Φ := ⊤) (all.mono fun _ _ _ => trivial)).exists_path
  obtain ⟨m, h⟩ := h
  obtain ⟨m', h'⟩ := h'
  obtain ⟨l, a, events, shown, -⟩ := h.of_path classical (ITree.path_map.2 ⟨last, path, rfl⟩) fun _ _ => trivial
  obtain ⟨l', a', events', shown', -⟩ := h'.of_path classical (ITree.path_map.2 ⟨last, path, rfl⟩) fun _ _ => trivial
  exact ⟨l, l', a, a', shown, shown', events.trans events'.symm⟩

end QL

/-! ## `OracleClass.Fair` excludes no run by the choice of a query -/

namespace QL.Common

/-- CONSISTENCY of `OracleClass.Fair`: if every query has an answer, then every word that a program may send has a fair
answer. -/
theorem OracleClass.Total.exists_fair {I : Type} {O : I → Type} [Enc I] [Enc.Injective I] [∀ x, Enc (O x)]
    [∀ x, Enc.Injective (O x)] [∀ x, Dec (O x)] {L : OracleClass I O} (total : L.Total) {W : ℕ} (q : BitVec W) :
    ∃ a, L.Fair W ⟨some none, q, a⟩ :=
  have ⟨K, obeys⟩ := exists_obeys L W
  have ⟨a, possible⟩ := (K [] q).support_nonempty
  ⟨a, obeys.fair possible⟩

end QL.Common
