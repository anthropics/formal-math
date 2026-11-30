/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Computes
import Crypto.Comp.Cases
import Crypto.Machine.Runs
import Crypto.Quantum.Ket

/-! # The one run of a classical program

A classical program does not branch: its run against an oracle is one configuration with its charge (`Prog.branch`).
Without oracles, the store in which the program halts is `Prog.final`. -/

namespace Crypto

open ITree Crypto.Comp

namespace Prog

/-! ## The one branch -/

section Branch

variable {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} {O : Oracle ar} {R : QOracle ar}
  {P : Prog Ω Ξ} {ps : List ℕ} {T : ℕ} {l : List Word} {Inp : List Word → Prop}

/-- In the certified time, each branch of any program ends as some path of the computation that it runs as. -/
public theorem Within.path_of_runs (hW : P.Within ar ps 0 T Inp) (hl : Inp l) {α : Type} {t : Comp ar.qsig α}
    {Φ : α → Store → Cost → Prop} (h : P.Runs ar.qsig 0 0 (.start ps l) t Φ) {r}
    (hr : r ∈ exec ar O R T (.start P ps l [])) : ∃ es a κ, t.Path es a ∧ Φ a r.1.C κ := by
  obtain ⟨_, _, path, reports⟩ | ⟨-, partly⟩ := path_of_mem_exec (c := .root P 0 id 0 (.start ps l)) (K := ⟨0, _⟩)
    Control.wellFormed_start hr
  · obtain ⟨a, path, κ, -, h⟩ := h.path_tree path
    exact ⟨_, a, κ, path, reports.store ▸ h⟩
  · exact (partly (within_iff.1 hW l hl).total).elim

variable (ar O P ps T l) in
/-- The first branch of the run on fuel `T`; a classical program has no other. -/
public noncomputable def branch : Cfg Ω Ξ (Transcript ar) × Tally Ω Ξ :=
  (exec ar O (fun _ _ => 0) T (.start P ps l [])).headD (.start P ps l [], {})

theorem Classical.exec_start_and_bank (cl : P.Classical) :
    (∀ R, exec ar O R T (.start P ps l []) = [P.branch ar O ps T l]) ∧
      (P.branch ar O ps T l).1.bank = ⟨0, .basis 0⟩ := by
  obtain ⟨r, bank, one⟩ := exec_classical (c := .root P 0 id 0 (.start ps l)) (K := ⟨0, .basis 0⟩) O
    Control.wellFormed_start cl.root [] T
  obtain rfl : P.branch ar O ps T l = r := congrArg (List.headD · _) (one _)
  exact ⟨one, bank⟩

/-- A classical program has one branch, whatever the coherent oracle. -/
public theorem Classical.exec_start (cl : P.Classical) :
    exec ar O R T (.start P ps l []) = [P.branch ar O ps T l] :=
  cl.exec_start_and_bank.1 R

/-- It has no qubits. -/
public theorem Classical.bank_branch (cl : P.Classical) : (P.branch ar O ps T l).1.bank = ⟨0, .basis 0⟩ :=
  cl.exec_start_and_bank.2

public theorem Classical.branch_mem (cl : P.Classical) : P.branch ar O ps T l ∈ exec ar O R T (.start P ps l []) :=
  cl.exec_start ▸ List.mem_singleton_self _

public theorem Classical.eq_branch (cl : P.Classical) {r} (hr : r ∈ exec ar O R T (.start P ps l [])) :
    r = P.branch ar O ps T l :=
  List.mem_singleton.1 (cl.exec_start ▸ hr)

public theorem Classical.exists_mem_run (cl : P.Classical) {m : ℕ} : ∃ r, r ∈ P.run ar O R ps T l m :=
  ⟨_, List.mem_map_of_mem cl.branch_mem⟩

variable {m : ℕ} (cl : P.Classical) {r} (hr : r ∈ P.run ar O R ps T l m)
include cl hr

/-- The payoff of any run against `O` is that of the one outcome, if it has halted. -/
public theorem Classical.haltedPayoff_eq (R') (pay : Outcome Ω Ξ (Transcript ar) m → ℝ) :
    haltedPayoff pay (P.run ar O R' ps T l m) = if r.halted then pay r else 0 := by
  simp only [run, cl.exec_start, List.map_singleton, List.mem_singleton] at hr ⊢
  subst hr
  have weight : (P.branch ar O ps T l).1.bank.qs.trace.re = 1 := by rw [cl.bank_branch]; simp [QState.trace_basis_zero]
  simp only [haltedPayoff, List.map_singleton, List.sum_singleton, weight]
  split <;> simp

/-- Under answers without memory, an outcome that has halted reports the value of the computation. -/
public theorem Classical.eval_tree (hO : ∀ o t q, O o t q = O o [] q) (halted : r.halted) :
    ∃ e, eval (O · []) (P.tree ar.qsig 0 0 (.start ps l) T) = some e ∧ e.2 ≤ ⟨r.cost, r.space⟩ ∧
      e.1.result m = r.out := by
  obtain ⟨b, mem, rfl⟩ := List.mem_map.1 hr
  obtain ⟨e, value, store, space, steps⟩ := eval_of_mem_exec hO (c := .root P 0 id 0 (.start ps l))
    (K := ⟨0, .basis 0⟩) Control.wellFormed_start cl.root mem (of_decide_eq_true halted).1
  exact ⟨e, value, ⟨le_add_left steps, le_add_left space.ge⟩, ((ite_eq_left halted).trans (store ▸ rfl)).symm⟩

end Branch

/-! ## The final store, without oracles -/

section Final

variable {O : Oracle .empty} {R : QOracle .empty} {P : Prog Empty Empty} {ps : List ℕ} {T m : ℕ} {l : List Word}
  {Inp : List Word → Prop}

variable (P ps T l) in
/-- The store after `T` transitions: that in which the program halts, if it halts in time. -/
public noncomputable def final : Store := (P.branch .empty nofun ps T l).1.C

public theorem store_branch : (P.branch .empty O ps T l).1.C = P.final ps T l := by
  obtain rfl : O = nofun := funext nofun
  rfl

variable (cl : P.Classical) (hW : P.Within .empty ps 0 T Inp) (hl : Inp l)
include cl hW hl

public theorem Within.result_eq_final : P.result .empty O ps l m T = (P.final ps T l).result m := by
  have halted := (hW O nofun l hl _ (List.mem_map_of_mem cl.branch_mem)).1
  simp only [result, run, cl.exec_start, List.map_singleton, ← store_branch (O := O)]
  exact ite_eq_left halted

/-- The computation of the program returns the final store at once. -/
public theorem Within.tree_eq_final : ∃ κ, P.tree noOracle 0 0 (.start ps l) T = .done (P.final ps T l, κ) ∧
    P.length + (ps.map wt).sum + κ.steps ≤ T := by
  have all := within_iff.1 hW l hl
  obtain ⟨r, e⟩ := (cl.tree T).eq_done all.total
  obtain ⟨_, _, κ, path, rfl⟩ := hW.path_of_runs hl (runs_tree all.total) (cl.branch_mem (O := nofun) (R := nofun))
  rw [store_branch, e] at path
  cases path
  exact ⟨κ, e, (e ▸ all :).result⟩

/-- What a proof of the run establishes at the end holds of the final store. -/
public theorem Within.final_of_runs {α : Type} {a : α} {Φ : α → Store → Cost → Prop}
    (h : P.Runs noOracle 0 0 (.start ps l) (.done a) Φ) : ∃ κ, Φ a (P.final ps T l) κ := by
  obtain ⟨_, _, κ, ⟨⟩, h⟩ := hW.path_of_runs hl h (cl.branch_mem (O := nofun) (R := nofun))
  exact ⟨κ, store_branch ▸ h⟩

/-- It returns its result at once. -/
public theorem Within.timed_eq_done : P.timed .empty ps 0 T l m = .done (P.result .empty O ps l m T) := by
  obtain ⟨_, tree, -⟩ := hW.tree_eq_final cl hl
  rw [hW.timed_eq hl le_rfl, output, tree, ITree.map_done, hW.result_eq_final cl hl]

omit hl in
/-- As a black box, the program computes the words at the result address of the final store. -/
public theorem Within.computes_final (m : ℕ) :
    P.Computes noOracle ps 0 (fun l => .done ((P.final ps T l).words m)) (fun _ => T) Inp :=
  ⟨fun _ => Nat.zero_le _, fun _ _ hl => have ⟨κ, e, h⟩ := hW.tree_eq_final cl hl
    runs_iff.2 ⟨.done trivial, T, e ▸ .done ⟨κ, le_rfl, rfl, h⟩⟩⟩

end Final

end Prog

end Crypto
