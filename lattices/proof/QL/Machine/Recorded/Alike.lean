/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Recorded.Louder
public import QL.Machine.Events.Traces
import QL.Machine.Events.Occurs
import Crypto.Machine.Paths

/-! # Programs with the same paths execute the same -/

public section

namespace QL

open Crypto Crypto.Comp ITree Prog Machine

variable {Ω α : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {fair : Exchange ar.inLen ar.outLen → Prop}
  {ps ps' : List ℕ} {input input' : List Word} {m m' N N' : ℕ} {P Q : Prog (Adjoin Ω) Empty} {O : Oracle ar}

/-- A branch of `P` is a branch of every classical program whose paths are those of `P`. -/
private theorem Occurs.of_rel {R} {r : BitVec m} {es} (h : Occurs ar fair ps input P O r es)
    (hP : P.Classical) (hQ : Q.Classical) (total : (P.tree (Rec ar) 0 0 (.start ps input) N).Total)
    (rel : Rel R (P.tree (Rec ar) 0 0 (.start ps input) N) (Q.tree (Rec ar) 0 0 (.start ps' input') N')) :
    ∃ l l', R l l' ∧ r = l.1.result m ∧ Occurs ar fair ps' input' Q O (l'.1.result m') es := by
  obtain ⟨fuel, p, l, path, heeds, isFair, events, out⟩ := (occurs_classical_iff hP).1 h
  obtain ⟨l', path', related⟩ := rel.path (path_tree_of_total total path)
  exact ⟨l, l', related, out, (occurs_classical_iff hQ).2 ⟨N', p, l', path', heeds, isFair, events, rfl⟩⟩

/-- A classical program whose paths are those of `A`, the records included, executes what `A` executes. -/
theorem Executes.of_rel [Withheld none Q] {A : Prog Ω Empty} {B : Behavior (Sight ar) α}
    {spells : BitVec m → α → Prop} {spells' : BitVec m' → α → Prop} (h : Executes ar fair ps input A B spells)
    (hA : A.Classical) (hQ : Q.Classical)
    (total : ((louder A).tree (Rec ar) 0 0 (.start ps input) N).Total)
    (rel : Rel (fun l l' => ∀ a, spells (l.1.result m) a → spells' (l'.1.result m') a)
      ((louder A).tree (Rec ar) 0 0 (.start ps input) N) (Q.tree (Rec ar) 0 0 (.start ps' input') N')) :
    Executes ar fair ps' input' (silence Q) B spells' := by
  obtain ⟨P, ⟨rfl, own⟩, h⟩ := h
  have loud := rel_tree_louder_silence (ar := ar) (w := 0) (pc := 0) (fuel := N) (C := .start ps input) own.withheld
  have same := loud.flip.trans rel
  have hP := classical_silence.1 hA
  have branches O : {es | ∃ r : BitVec m', Occurs ar fair ps' input' Q O r es} =
      {es | ∃ r : BitVec m, Occurs ar fair ps input P O r es} := by
    refine Set.ext fun es => ⟨fun ⟨_, ofQ⟩ => ?_, fun ⟨_, ofP⟩ => ?_⟩
    · obtain ⟨_, _, -, -, ofP⟩ := ofQ.of_rel hQ hP (rel.flip.total total) same.flip
      exact ⟨_, ofP⟩
    · obtain ⟨_, _, -, -, ofQ⟩ := ofP.of_rel hP hQ (loud.flip.total total) same
      exact ⟨_, ofQ⟩
  refine ⟨Q, voices_silence Q, fun O r es ofQ => ?_⟩
  obtain ⟨_, _, ⟨_, store, spelt⟩, rfl, ofP⟩ := ofQ.of_rel (m' := m) hQ hP (rel.flip.total total) same.flip
  obtain ⟨l, last, a, seen, idle, run, out⟩ := h O _ es ofP
  exact ⟨l, last, a, branches O ▸ seen, idle, run, spelt a (store ▸ out)⟩

/-- A fair path of `A`, the records included, shows what `A` executes. -/
theorem Executes.of_path {A : Prog Ω Empty} {B : Behavior (Sight ar) α} {spells : BitVec m → α → Prop}
    (h : Executes ar fair ps input A B spells) (hA : A.Classical) {p r}
    (path : ((louder A).output (Rec ar) ps 0 N input m).Path p r) (isFair : ∀ e, .call e ∈ eventsOf 0 p → fair e) :
    ∃ l a, l.map (·.1) = eventsOf 0 p ∧ B l (some a) ∧ spells r a := by
  obtain ⟨P, ⟨rfl, own⟩, h⟩ := h
  have hP := classical_silence.1 hA
  obtain ⟨l, run, rfl⟩ := path_map.1 path
  obtain ⟨l₀, run₀, same⟩ := (rel_tree_louder_silence own.withheld).path run
  obtain ⟨O, -, heeds⟩ := exists_heeds (hP.tree N) run₀ [] fun _ _ _ => 0
  obtain ⟨seen, last, a, e, idle, shown, out⟩ :=
    h O _ _ ((occurs_classical_iff (m := m) hP).2 ⟨N, p, l₀, run₀, heeds, isFair, rfl, rfl⟩)
  have events : (seen ++ last).map (·.1) = eventsOf 0 p := e ▸ map_fst_annotate ..
  obtain rfl : last = [] := List.eq_nil_iff_forall_not_mem.2 fun s hs => by
    have mem : s.1 ∈ eventsOf 0 p := events ▸ List.mem_map_of_mem (List.mem_append_right seen hs)
    obtain ⟨_, _, act | act⟩ := idle _ hs <;> exact not_act_mem (hP.tree N) run₀ (act ▸ mem)
  exact ⟨seen, a, List.append_nil seen ▸ events, shown, same ▸ out⟩

variable {fair : Exchange Arity.empty.inLen Arity.empty.outLen → Prop} {Q : Prog (Adjoin Empty) Empty}

/-- A program that makes the classical computation `t` and then the computation of `A`, the records included, shows the
records of `t` and then executes what `A` executes. -/
theorem Executes.of_output_after [Withheld none Q] {γ : Type} {A : Prog Empty Empty}
    {B : Behavior (Sight .empty) α} {spells : BitVec m → α → Prop} {t : Comp (Rec .empty) γ} {p₀ c}
    (h : Executes .empty fair ps input A B spells)
    (total : ((louder A).tree (Rec .empty) 0 0 (.start ps input) N).Total) (classical : t.Classical)
    (first : t.Path p₀ c) (same : ∀ T, N' ≤ T →
      Q.output (Rec .empty) ps' 0 T input' m = t.bind fun _ => (louder A).output (Rec .empty) ps 0 N input m) :
    Executes .empty fair ps' input' (silence Q)
      (fun l o => ∃ l₁ l₂, l = l₁ ++ l₂ ∧ l₁.map (·.1) = eventsOf 0 p₀ ∧ B l₂ o) spells := by
  obtain ⟨P, ⟨rfl, own⟩, h⟩ := h
  have loud := rel_tree_louder_silence (ar := .empty) (w := 0) (pc := 0) (fuel := N) (C := .start ps input) own.withheld
  have voiced := output_louder_silence (ar := .empty) (ps := ps) (N := N) (input := input) (m := m) own.withheld
  have bank p : bankAfter ⟨0, .basis 0⟩ (p₀ ++ p) = bankAfter ⟨0, .basis 0⟩ p :=
    List.foldl_append.trans (congrArg (bankAfter · p) (bankAfter_classical classical first _))
  have events p : eventsOf 0 (p₀ ++ p) = eventsOf 0 p₀ ++ eventsOf 0 p := by
    rw [eventsOf_append, ← width_bankAfter ⟨0, .basis 0⟩ p₀, bankAfter_classical classical first]
  have branches O (r : BitVec m) es : Occurs .empty fair ps' input' Q O r es ↔
      ∃ es', es = eventsOf 0 p₀ ++ es' ∧ Occurs .empty fair ps input P O r es' := by
    simp only [occurs_empty_iff]
    constructor
    · rintro ⟨T, p, path, rfl, weight⟩
      obtain ⟨l, run, out⟩ := path_map.1 path
      have whole : (Q.output (Rec .empty) ps' 0 (max T N') input' m).Path p r :=
        path_map.2 ⟨l, path_tree_mono run (le_max_left ..), out⟩
      rw [same _ (le_max_right ..), voiced] at whole
      obtain ⟨p₁, _, p₂, before, after, rfl⟩ := path_bind.1 whole
      obtain rfl := eq_of_heeds (ar := recording .empty) (O := O.adjoin fun _ _ => 0) (x := []) classical first before
        heeds_empty heeds_empty
      exact ⟨_, events p₂, N, p₂, after, rfl, bank p₂ ▸ weight⟩
    · rintro ⟨_, rfl, T, p, path, rfl, weight⟩
      obtain ⟨l, run, out⟩ := path_map.1 path
      refine ⟨N', p₀ ++ p, ?_, (events p).symm, (bank p).symm ▸ weight⟩
      rw [same _ le_rfl, voiced]
      exact path_bind.2 ⟨_, _, _, first, path_map.2 ⟨l, path_tree_of_total (loud.flip.total total) run, out⟩, rfl⟩
  refine ⟨Q, voices_silence Q, fun O r es occurs => ?_⟩
  obtain ⟨es, rfl, later⟩ := (branches ..).1 occurs
  obtain ⟨l, last, a, seen, idle, run, out⟩ := h O r es later
  let T := {es | ∃ r : BitVec m, Occurs .empty fair ps' input' Q O r es}
  refine ⟨_, last, a, ?_, idle, ⟨_, l, rfl, map_fst_annotate T _, run⟩, out⟩
  rw [annotate_append, List.append_assoc, ← seen]
  simp [branches, T]

end QL
