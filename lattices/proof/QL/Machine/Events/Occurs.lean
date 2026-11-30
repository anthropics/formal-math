/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Events.Traces
public import QL.Machine.Text.Withheld
import QL.Machine.Events.Acts
import Crypto.Machine.Paths
import Crypto.Util.List

/-! # The branches of the machine that occur are paths of the tree of the program -/

public section

namespace QL.Machine

open Crypto Crypto.Comp ITree Prog

variable {Ω α : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {O : Oracle (recording ar)} {base : ℕ} {K : QBank}
  {c : Control (Adjoin Ω) Empty Unit} {x : Transcript (recording ar)} {fair : Exchange ar.inLen ar.outLen → Prop}

omit [DecidableEq Ω] in
/-- What the trusted definition shows of a transition is its event. -/
private theorem shown_next (h : c.WellFormed True base K.W) {b} (hb : b ∈ (c.next (Rec ar) base).branches O nofun K x) :
    (b.side.take (b.side.length - x.length)).map Event.ofExchange ++
      (stepActs (c.cfg K x) (b.control.cfg b.bank b.side)).map .act = eventsOf K.W b.events ∧
      b.bank = bankAfter K b.events ∧ Heeds O x b.events := by
  rw [stepActs_next h hb]
  have shape := h.next (Θ := Rec ar)
  generalize c.next (Rec ar) base = t at hb shape
  cases shape
  case qcall | idle => exact ‹Empty›.elim
  case measure inside _ =>
    simp only [Transition.branches, branches, QBank.measure, dite_eq_left (inside trivial), List.mem_flatMap,
      List.mem_map, List.mem_singleton] at hb
    obtain ⟨_, ⟨_, ⟨_, -, rfl⟩, rfl⟩, rfl⟩ := hb
    simp [eventsOf, eventOf, actOf, bankStep, inside trivial, Heeds]
  all_goals
    obtain rfl := List.mem_singleton.1 hb
    simp [eventsOf, eventOf, actOf, bankStep, Heeds]

omit [DecidableEq Ω] in
/-- A result of a transition whose answer is that of the oracle is a branch. -/
private theorem mem_branches_next {t : Transition (Rec ar)} (h : t.Shape True base K.W) {p r} (path : t.Path p r)
    (heeds : Heeds O x p) : ∃ K' x', ⟨p, r.1, r.2, K', x'⟩ ∈ t.branches O nofun K x := by
  cases h <;> cases path <;> try cases ‹Path (.done _) _ _›
  case call =>
    obtain ⟨rfl, -⟩ := heeds
    exact ⟨K, _, List.mem_singleton_self _⟩
  case measure q _ inside _ m =>
    refine ⟨⟨K.W, K.qs.measured ⟨q, inside trivial⟩ m⟩, x, ?_⟩
    cases m <;> simp [Transition.branches, branches, QBank.measure, inside trivial]
  all_goals exact ⟨_, x, List.mem_singleton_self _⟩

private theorem traces_final (h : c.Final) (fuel : ℕ) : traces O fuel (c.cfg K x) = [(c.cfg K x, [])] := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    have stay (R) : step _ O R (c.cfg K x) = [(c.cfg K x, {})] ∧ stepActs (c.cfg K x) (c.cfg K x) = [] := by
      simp [step, stepActs, at?_eq_none_iff.2 h.2, ret, h.1]
    rw [traces, (stay _).1, List.flatMap_singleton, (stay nofun).2, ih]
    simp

/-- A halted branch is a path of the computation, with the same events, store and bank. -/
private theorem path_of_mem_traces (h : c.WellFormed True base K.W) {fuel : ℕ} {r} (hr : r ∈ traces O fuel (c.cfg K x))
    (halted : r.1.Final) : ∃ p l, (c.tree (Rec ar) base fuel).Path p l ∧ r.2 = eventsOf K.W p ∧ r.1.C = l.1 ∧
      r.1.bank = bankAfter K p ∧ Heeds O x p := by
  induction fuel generalizing c K x r with
  | zero =>
    cases List.mem_singleton.1 hr
    exact ⟨[], _, by rw [Control.tree_final (Control.final_cfg.1 halted)]; exact .done _, rfl, rfl, rfl, trivial⟩
  | succ fuel ih =>
    by_cases hc : c.Final
    · cases List.mem_singleton.1 (traces_final hc _ ▸ hr)
      exact ⟨[], _, by rw [Control.tree_final hc]; exact .done _, rfl, rfl, rfl, trivial⟩
    obtain ⟨r₁, h₁, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨r₂, h₂, rfl⟩ := List.mem_map.1 hr
    obtain ⟨b, hb, e, -⟩ := forall₂_mem_left (matches_step (O := O) (R := nofun) (x := x) h) h₁
    obtain ⟨first, layout⟩ := h.next.of_mem_branches hb
    obtain ⟨shown, bank, heeds⟩ := shown_next h hb
    rw [e] at h₂ ⊢
    obtain ⟨p, l, second, seen, store, last, later⟩ := ih layout h₂ halted
    refine ⟨b.events ++ p, (l.1, ⟨b.steps, c.fp⟩ + l.2), Control.tree_succ hc _ ▸ path_bind.2 ⟨_, _, _, first,
      path_map.2 ⟨l, second, rfl⟩, rfl⟩, ?_, store, last.trans (bank ▸ List.foldl_append.symm),
      heeds_append.2 ⟨heeds, h.next.side_of_mem_branches hb ▸ later⟩⟩
    rw [eventsOf_append, ← width_bankAfter, ← bank, ← seen, ← shown]

/-- A path of the computation that follows the oracle is a halted branch. -/
private theorem mem_traces_of_path (h : c.WellFormed True base K.W) {fuel p l}
    (path : (c.tree (Rec ar) base fuel).Path p l) (heeds : Heeds O x p) :
    ∃ r, (r, eventsOf K.W p) ∈ traces O fuel (c.cfg K x) ∧ r.Final ∧ r.C = l.1 ∧ r.bank = bankAfter K p := by
  revert K x
  refine Control.path_tree_induction (motive := fun fuel c p l => ∀ {K x}, c.WellFormed True base K.W → Heeds O x p →
    ∃ r, (r, eventsOf K.W p) ∈ traces O fuel (c.cfg K x) ∧ r.Final ∧ r.C = l.1 ∧ r.bank = bankAfter K p)
    (fun fuel c final K x h _ => ⟨_, traces_final final _ ▸ List.mem_singleton_self _, Control.final_cfg.2 final, rfl,
      rfl⟩) (fun fuel c p r p' l _ first _ ih K x h heeds => ?_) path
  obtain ⟨now, heeds⟩ := heeds_append.1 heeds
  obtain ⟨K', x', branch⟩ := mem_branches_next h.next first now
  obtain ⟨r₁, stepped, e, -⟩ := forall₂_mem_right (matches_step (O := O) (R := nofun) (x := x) h) branch
  obtain ⟨shown, bank, -⟩ := shown_next h branch
  obtain ⟨r₂, later, final, store, last⟩ :=
    ih (x := x') (h.next.of_mem_branches branch).2 ((h.next.side_of_mem_branches branch).symm ▸ heeds :)
  refine ⟨r₂, List.mem_flatMap.2 ⟨r₁, stepped, List.mem_map.2 ⟨_, e ▸ later, ?_⟩⟩, final, store,
    last.trans (bank ▸ List.foldl_append.symm)⟩
  rw [eventsOf_append, ← width_bankAfter, ← bank, ← shown, e]

variable {P : Prog (Adjoin Ω) Empty} {ps : List ℕ} {input : List Word} {m : ℕ}

/-- The branches that occur are the fair paths of positive weight that follow the oracle. -/
theorem occurs_iff {O : Oracle ar} {r : BitVec m} {es} : Occurs ar fair ps input P O r es ↔ ∃ fuel p,
    (P.output (Rec ar) ps 0 fuel input m).Path p r ∧ es = eventsOf 0 p ∧ (bankAfter ⟨0, .basis 0⟩ p).qs.trace ≠ 0 ∧
      Heeds (ar := recording ar) (O.adjoin fun _ _ => 0) [] p ∧ ∀ e, .call e ∈ es → fair e := by
  have layout : (Control.root P 0 id 0 (.start ps input)).WellFormed True 0 0 := Control.wellFormed_whole
  refine exists_congr fun fuel => ⟨?_, ?_⟩
  · rintro ⟨c, mem, halted, weight, isFair, rfl⟩
    obtain ⟨p, l, path, rfl, store, bank, heeds⟩ := path_of_mem_traces (K := ⟨0, .basis 0⟩) layout mem halted
    exact ⟨p, path_map.2 ⟨l, path, store ▸ rfl⟩, rfl, bank ▸ weight, heeds, isFair⟩
  · rintro ⟨p, path, rfl, weight, heeds, isFair⟩
    obtain ⟨l, path, out⟩ := path_map.1 path
    obtain ⟨c, mem, halted, store, bank⟩ := mem_traces_of_path (K := ⟨0, .basis 0⟩) layout path heeds
    exact ⟨c, mem, halted, by rwa [show c.bank = _ from bank], isFair, out.trans (store ▸ rfl)⟩

/-- All paths of a classical program have the weight one. -/
theorem occurs_classical_iff (hP : P.Classical) {O : Oracle ar} {r : BitVec m} {es} :
    Occurs ar fair ps input P O r es ↔ ∃ fuel p l, (P.tree (Rec ar) 0 0 (.start ps input) fuel).Path p l ∧
      Heeds (ar := recording ar) (O.adjoin fun _ _ => 0) [] p ∧ (∀ e, .call e ∈ es → fair e) ∧ es = eventsOf 0 p ∧
      r = l.1.result m := by
  refine occurs_iff.trans (exists₂_congr fun fuel p => ⟨fun ⟨path, events, _, heeds, isFair⟩ => ?_,
    fun ⟨l, path, heeds, isFair, events, out⟩ => ⟨path_map.2 ⟨l, path, out⟩, events, ?_, heeds, isFair⟩⟩)
  · exact (path_map.1 path).imp fun _ ⟨path, out⟩ => ⟨path, heeds, isFair, events, out⟩
  · rw [bankAfter_classical (hP.tree fuel) path]
    simp [QState.basis, Matrix.trace]

/-- Without oracles only the weight counts. -/
theorem occurs_empty_iff {fair} {P : Prog (Adjoin Empty) Empty} {O} {r : BitVec m} {es} :
    Occurs .empty fair ps input P O r es ↔ ∃ T p, (P.output (Rec .empty) ps 0 T input m).Path p r ∧
      es = eventsOf 0 p ∧ (bankAfter ⟨0, .basis 0⟩ p).qs.trace ≠ 0 :=
  occurs_iff.trans (exists₂_congr fun _ _ => ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩,
    fun h => ⟨h.1, h.2.1, h.2.2, heeds_empty, fun e => e.1.elim⟩⟩)

/-- A branch that occurs is a live path of the computation of the program. -/
theorem _root_.QL.Occurs.path {O : Oracle ar} {r : BitVec m} {es} (h : Occurs ar fair ps input P O r es) :
    ∃ fuel p, (P.output (Rec ar) ps 0 fuel input m).Path p r ∧ Live fair 0 p ∧ es = eventsOf 0 p := by
  obtain ⟨fuel, p, path, rfl, weight, -, isFair⟩ := occurs_iff.1 h
  exact ⟨fuel, p, path, ⟨fun null => weight (by rw [null, Matrix.trace_zero]), isFair⟩, rfl⟩

/-- The paths of the program, on any fuel, show complete executions in `B`. -/
theorem Exhibits.executes [Withheld none P] {B : Behavior (Sight ar) α} {spells : BitVec m → α → Prop}
    (h : Exhibits fair 0 (fun p r => ∃ fuel, (P.output (Rec ar) ps 0 fuel input m).Path p r)
      fun l r => ∃ l' last a, l = l' ++ last ∧ Idle last ∧ B l' (some a) ∧ spells r a) :
    Executes ar fair ps input (silence P) B spells := by
  refine ⟨P, voices_silence P, fun O r es occurs => ?_⟩
  obtain ⟨fuel, p, path, live, rfl⟩ := occurs.path
  refine h _ (fun es (occurs : ∃ _, _) => ?_) p r ⟨fuel, path⟩ live
  obtain ⟨r, occurs⟩ := occurs
  obtain ⟨fuel, p, path, live, rfl⟩ := occurs.path
  exact ⟨p, r, ⟨fuel, path⟩, live, List.prefix_rfl⟩

/-- The same for a program that, from `N` steps on, is the computation `t`. -/
theorem Traced.executes [Withheld none P] {t : Comp (Rec ar) (BitVec m)} {N : ℕ} {B : Behavior (Sight ar) α}
    {spells : BitVec m → α → Prop}
    (h : Traced fair 0 t fun l r => ∃ l' last a, l = l' ++ last ∧ Idle last ∧ B l' (some a) ∧ spells r a)
    (output : ∀ T, N ≤ T → P.output (Rec ar) ps 0 T input m = t) :
    Executes ar fair ps input (silence P) B spells := by
  refine ((h 0 id (isPlacement_id 0)).anti fun p r ⟨fuel, path⟩ => ?_).executes
  obtain ⟨l, run, e⟩ := path_map.1 path
  rw [rename_id, ← output _ (le_max_right fuel N)]
  exact path_map.2 ⟨l, Control.path_tree_of_le run (.inl (le_max_left ..)), e⟩

end QL.Machine
