/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Table.Sim.Next
import Crypto.Machine.Paths

/-! # The interpreter follows the runs of the trusted machine -/

public section

namespace QL.ProgramTable

open Crypto Prog ITree

variable {T : Table} {plan : Plan T} {Ω : Type} {num : Ω → ℕ}
  {Θ : QSig Ω Empty} {dec : ℕ → Option Ω} {M base : ℕ} {c : Control Ω Empty Unit} {s : Config}

open Classical in
/-- The run on fuel with the transitions `next`. -/
@[expose] noncomputable def treeBy (T : Table) (next : Config → Comp Θ Config) : ℕ → Config → Comp Θ Config
  | 0, s => if s.Fin T then .done s else Comp.abort
  | n + 1, s => if s.Fin T then .done s else (next s).bind (treeBy T next n)

/-- The run on fuel, the operations on qubits left out. -/
@[expose]
noncomputable def itree (Θ : QSig Ω Empty) (dec : ℕ → Option Ω) (T : Table) (M : ℕ) : ℕ → Config → Comp Θ Config :=
  treeBy T (inext Θ dec T M)

/-- The run on fuel. -/
@[expose]
noncomputable def qtree (Θ : QSig Ω Empty) (dec : ℕ → Option Ω) (T : Table) (M : ℕ) : ℕ → Config → Comp Θ Config :=
  treeBy T (qnext Θ dec T M)

/-- The run halts on the fuel, and `M` bits are as many as can be moved in its time. -/
abbrev Paid (M : ℕ) (t : Comp Θ (Store × Cost)) : Prop := t.All fun _ l => 64 * l.2.steps ≤ M

/-- The next transition and the rest of the run are paid for. -/
theorem Paid.next {n : ℕ} (paid : Paid M (c.tree Θ base (n + 1))) (hc : ¬c.Final) {es r}
    (p : (c.next Θ base).Path es r) : 64 * r.2 ≤ M ∧ Paid M (r.1.tree Θ base n) := by
  rw [Control.tree_succ hc] at paid
  have rest := all_map.1 ((all_bind.1 paid).path p)
  obtain ⟨_, _, some⟩ := rest.exists
  exact ⟨le_trans (by simp) some, rest.mono fun _ _ h => le_trans (by simp) h⟩

theorem Sim.need_le_of_paid {n : ℕ} (h : Sim T num base c s plan) (paid : Paid M (c.tree Θ base (n + 1)))
    (hc : ¬c.Final) : s.need T ≤ M :=
  have ⟨_, _, p⟩ := (c.total_next (Θ := Θ) (base := base)).exists_path
  (h.need_le p).trans (paid.next hc p).1

private theorem Sim.store (h : Sim T num base c s plan) : s.S.Is c.C := have ⟨_, _, _, h, _⟩ := h; h

theorem Sim.tree (hd : ∀ o, dec (num o) = some o) {n : ℕ} (h : Sim T num base c s plan) (due : s.due ≤ M)
    (paid : Paid M (c.tree Θ base n)) :
    Rel (fun l s' => s'.S.Is l.1 ∧ s'.Fin T) (c.tree Θ base n) (qtree Θ dec T M n s) := by
  unfold qtree
  induction n generalizing c s with
  | zero =>
    by_cases hc : c.Final
    · rw [Control.tree_final hc, treeBy, ite_eq_left (h.final.1 hc)]; exact .done ⟨h.store, h.final.1 hc⟩
    · rw [Control.tree_zero hc, treeBy, ite_eq_right (mt h.final.2 hc)]; exact .ask nofun
  | succ n ih =>
    by_cases hc : c.Final
    · rw [Control.tree_final hc, treeBy, ite_eq_left (h.final.1 hc)]; exact .done ⟨h.store, h.final.1 hc⟩
    have need := h.need_le_of_paid paid hc
    rw [Control.tree_succ hc, treeBy, ite_eq_right (mt h.final.2 hc)]
    exact ((h.next hd due need).of_path
      (R' := fun r s' => Sim T num base r.1 s' plan ∧ s'.due ≤ M ∧ Paid M (r.1.tree Θ base n))
      fun _ _ _ p p' h => ⟨h, (qnext_due due need).path p', (paid.next hc p).2⟩).bind
      fun r s' h => rel_map_left.2 (ih h.1 h.2.1 h.2.2)

/-- THE SIMULATION: the interpreter makes the calls and the operations on qubits of the program and ends with its
store. -/
theorem DescribesAt.qtree {P : Prog Ω Empty} {k n : ℕ} {ps : List ℕ} (h : DescribesAt T num P k)
    (hd : ∀ o, dec (num o) = some o) {input : List Word} (paid : Paid M (P.tree Θ 0 0 (.start ps input) n)) :
    Rel (fun l s => s.S.Is l.1 ∧ s.Fin T)
      (P.tree Θ 0 0 (.start ps input) n) (qtree Θ dec T M n (.start k ps input)) :=
  (sim_start h ps input).tree hd (Nat.zero_le _) paid

/-- In a run that touches no qubit there is nothing to leave out. -/
theorem qtree_eq_itree {n : ℕ} (h : (qtree Θ dec T M n s).Classical) : qtree Θ dec T M n s = itree Θ dec T M n s := by
  unfold qtree itree at *
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [treeBy] at h
    rw [treeBy, treeBy]
    split
    · rfl
    rw [ite_eq_right ‹_›] at h
    unfold qnext inext at *
    split at h
    · split at h
      exacts [ih h, congrArg (ITree.ask _ _) (funext fun r => ih (h r))]
    all_goals exact h.elim

/-- The simulation of a classical program. -/
theorem DescribesAt.tree {P : Prog Ω Empty} {k n : ℕ} {ps : List ℕ} (h : DescribesAt T num P k)
    (hd : ∀ o, dec (num o) = some o) (hP : P.Classical) {input : List Word}
    (paid : Paid M (P.tree Θ 0 0 (.start ps input) n)) :
    Rel (fun l s => s.S.Is l.1 ∧ s.Fin T) (P.tree Θ 0 0 (.start ps input) n)
      (itree Θ dec T M n (.start k ps input)) := by
  have run := h.qtree (Θ := Θ) hd paid
  rwa [qtree_eq_itree (run.classical_iff.1 (hP.tree n))] at run

theorem DescribesAt.tree_result {P : Prog Ω Empty} {k n : ℕ} {ps : List ℕ} (h : DescribesAt T num P k)
    (hd : ∀ o, dec (num o) = some o) (hP : P.Classical) {input : List Word}
    (paid : Paid M (P.tree Θ 0 0 (.start ps input) n)) (m : ℕ) :
    ((P.tree Θ 0 0 (.start ps input) n).map fun l => l.1.result m) =
      (itree Θ dec T M n (.start k ps input)).map (·.out T m) :=
  Rel.map_eq <| (h.tree hd hP paid).mono fun l s h => by
    simp only [Config.out, h.2, ite_true, Store.result, h.1.a, h.1.m]

/-- Whatever the program does elsewhere, the interpreter follows it along the paths that are paid for. -/
theorem Sim.path (hd : ∀ o, dec (num o) = some o) {n es l} (h : Sim T num base c s plan) (due : s.due ≤ M)
    (classical : (c.tree Θ base n).Classical) (p : (c.tree Θ base n).Path es l) (paid : 64 * l.2.steps ≤ M) :
    ∃ s', (itree Θ dec T M n s).Path es s' ∧ s'.S.Is l.1 ∧ s'.Fin T := by
  revert s classical paid
  refine Control.path_tree_induction (motive := fun n c es l => ∀ {s}, Sim T num base c s plan → s.due ≤ M →
    (c.tree Θ base n).Classical → 64 * l.2.steps ≤ M → ∃ s', (itree Θ dec T M n s).Path es s' ∧ s'.S.Is l.1 ∧ s'.Fin T)
    (fun n c hc s h _ _ _ => ⟨s, ?_, h.store, h.final.1 hc⟩)
    (fun n c _ r _ l hc step _ ih s h due classical paid => ?_) p
  · cases n <;> rw [itree, treeBy, ite_eq_left (h.final.1 hc)] <;> exact .done s
  · obtain ⟨first, rest⟩ := Comp.classical_bind.1 (Control.tree_succ hc n ▸ classical)
    have need := (h.need_le step).trans (le_trans (by simp) paid)
    obtain ⟨s₁, step', sim, due'⟩ := (h.next_classical hd due need first).path step
    obtain ⟨s', later, ends⟩ := ih sim due' (Comp.classical_map.1 (rest _ _ step)) (le_trans (by simp) paid)
    rw [itree, treeBy, ite_eq_right (mt h.final.2 hc)]
    exact ⟨s', path_bind.2 ⟨_, s₁, _, step', later, rfl⟩, ends⟩

theorem step_fin (h : s.Fin T) (a) : step T M a s = s := by simp only [step, Config.back, h.1, h.2]

/-- The result of a program without names. -/
theorem DescribesAt.result {P : Prog Empty Empty} {num k n} {ps : List ℕ} (h : DescribesAt T num P k) (hP : P.Classical)
    {input : List Word} (halts : P.Within .empty ps 0 n (· = input)) (room : 64 * n ≤ M) (m : ℕ) :
    P.result .empty nofun ps input m n = ((step T M (0, []))^[n] (.start k ps input)).out T m := by
  rw [Prog.result_eq (F := nofun) nofun hP, halts.timed_eq rfl le_rfl, Prog.output, h.tree_result (M := M)
    (dec := fun _ => none) nofun hP ((Prog.within_iff.1 halts _ rfl).mono fun _ _ _ => by omega), Comp.eval_map]
  clear halts room
  unfold itree
  generalize Config.start k ps input = s
  induction n generalizing s with
  | zero => by_cases hs : s.Fin T <;> simp [treeBy, hs, Config.out, Comp.eval]
  | succ n ih =>
    by_cases hs : s.Fin T
    · rw [treeBy, ite_eq_left hs, Function.iterate_fixed (step_fin hs _)]; rfl
    · rw [treeBy, ite_eq_right hs, Function.iterate_succ_apply, ← ih]
      simp [inext]

end QL.ProgramTable
