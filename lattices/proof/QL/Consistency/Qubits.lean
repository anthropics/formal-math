/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Events.Traces
public import QLStatement.Base.Tie.Guest.Clocked
public import QLStatement.Base.Tie.Run.Stretches
import QL.Machine.Recorded.Louder
import QL.Host.Rounds.Stretches

/-! # A qubit costs a step; the qubits of the circuits of a program -/

public section

namespace QL.Common

open Crypto Prog

variable {Ω Ξ : Type} {ar : Arity Ω Ξ} {O : Oracle ar} {R : QOracle ar} {c : Control Ω Ξ Unit} {K : QBank}
  {x : Transcript ar} {base : ℕ}

/-- Only the call of a text takes qubits, and it pays a step for each. -/
private theorem qubits_next : (c.next ar.qsig base).All fun _ r => r.1.qubits ≤ c.qubits + r.2 := by
  refine Control.next_cases fun t move => ?_
  cases move
  case back e => exact ITree.all_map.2 ((Comp.total_free _).mono fun _ _ _ => by simp +arith [← c.pop_qubits e])
  case enter => exact ITree.all_map.2 ((Comp.total_alloc _).mono fun _ _ _ => by simp [entryCost]; omega)
  all_goals simp

variable [DecidableEq Ω] [DecidableEq Ξ]

/-- The qubits that a run gains are paid for in steps. -/
private theorem width_exec (h : c.WellFormed False base K.W) {fuel} :
    ∀ r ∈ exec ar O R fuel (c.cfg K x), r.1.bank.W ≤ K.W + r.2.own := by
  induction fuel generalizing c K x with
  | zero => exact List.forall_mem_singleton.2 (Nat.le_add_right ..)
  | succ fuel ih =>
    intro r hr
    obtain ⟨b, hb, τ, charges, r', rest, rfl⟩ := mem_exec_succ h hr
    obtain ⟨path, layout⟩ := h.next.of_mem_branches hb
    have first := qubits_next.path path
    have later := ih layout r' rest
    change r'.1.bank.W ≤ K.W + (0 + τ.own + r'.2.own)
    rw [layout.top_eq] at later
    rw [h.top_eq, charges.own]
    dsimp only at first
    omega

/-- At every moment a run holds at most as many qubits as it has made steps. -/
theorem qubits_le_steps (P : Prog Ω Ξ) (ps : List ℕ) (input : List Word) (fuel : ℕ) :
    ∀ r ∈ exec ar O R fuel (.start P ps input []), r.1.bank.W ≤ r.2.own := fun r hr =>
  (width_exec (c := .root P 0 id 0 (.start ps input)) (K := ⟨0, _⟩) Control.wellFormed_start r hr).trans_eq
    (Nat.zero_add _)

end QL.Common

namespace QL

open Crypto Machine

variable {Ω : Type} {ar : Arity Ω Empty} {n : ℕ}

private theorem le_circuitQubits (l : List (Event ar)) : n ≤ circuitQubits n l := by
  fun_induction circuitQubits n l <;> omega

/-- What comes later is counted too. -/
private theorem exists_circuitQubits_le (a l : List (Event ar)) :
    ∃ n', circuitQubits n' l ≤ circuitQubits n (a ++ l) := by
  fun_induction circuitQubits n a
  case case1 => exact ⟨_, le_rfl⟩
  case case2 ih => exact ih.imp fun _ => le_max_of_le_right
  all_goals simp only [List.cons_append, circuitQubits, *]

/-- The number of measurements. -/
@[expose] def measurements (l : List (Event ar)) : ℕ := l.countP fun | .act (.read ..) => true | _ => false

private theorem add_measurements_le {b : List (Event ar)} (held : ∀ k, .act (.fresh 0 k) ∉ b) (c : List (Event ar)) :
    n + measurements b ≤ circuitQubits n (b ++ c) := by
  fun_induction circuitQubits n b
  case case1 => exact le_circuitQubits c
  case case2 => exact (held _ (.head _)).elim
  all_goals
    rename_i ih
    replace ih := ih fun k mem => held k (.tail _ mem)
    simp only [measurements, List.cons_append, circuitQubits, List.countP_cons, *] at ih ⊢
    simp
    omega

/-- CONSISTENCY of `CircuitQubits`: a program that measures (so resets) more than `s` times without giving up all its
qubits is refused. -/
theorem CircuitQubits.measurements_le {P ps input s} (h : CircuitQubits P ps input s) {O a b c} {r : BitVec 0}
    (occurs : Occurs .empty ⊤ ps input (louder P) O r (a ++ (b ++ c))) (held : ∀ k, .act (.fresh 0 k) ∉ b) :
    measurements b ≤ s := by
  obtain ⟨n, later⟩ := exists_circuitQubits_le (n := 0) a (b ++ c)
  have counted : measurements b ≤ circuitQubits 0 (a ++ (b ++ c)) :=
    (le_of_add_le_right (add_measurements_le held c)).trans later
  exact (Nat.cast_le.2 counted).trans (h _ (silence_louder P) O r _ occurs)

/-- CONSISTENCY: where the steps are bounded in every execution, they bound the number of qubits of Definition A.8. -/
theorem Within.circuitQubits {P ps input N s m} {Φ : ((BitVec m → Prop) → ℝ) → Prop} (h : Within P ps input N s Φ) :
    CircuitQubits P ps input N :=
  have ⟨_, _, steps, halts, _⟩ := h
  halts.circuitQubits.mono steps

/-- CONSISTENCY: the qubits that are held at any moment of a path are counted. -/
theorem widthAfter_le_circuitQubits {top : ℕ} (counted : top ≤ n) (p p' : Comp.Trace (Rec ar)) :
    widthAfter top p ≤ circuitQubits n (eventsOf top (p ++ p')) := by
  induction p generalizing top n with
  | nil => exact counted.trans (le_circuitQubits _)
  | cons e p ih =>
    obtain ⟨e, q, a⟩ := e
    cases e
    case call o => cases o <;> exact ih counted
    case gate => exact ih counted
    case measure => exact ih (le_add_right counted)
    case alloc =>
      obtain _ | top := top
      · exact le_max_of_le_right (ih (Nat.zero_add _).le)
      · exact ih (Nat.add_le_add_right counted _)
    case free => exact ih ((Nat.sub_le ..).trans counted)
    case abort => exact a.elim
    all_goals exact Empty.elim ‹_›

/-- One qubit that is measured three times counts as four; three qubits, each measured and given up, as two. -/
example : circuitQubits (ar := .empty) 0
      ([.fresh 0 1, .read 0 true, .read 0 true, .read 0 true, .free 1].map .act) = 4 ∧
    circuitQubits (ar := .empty) 0 ((List.replicate 3 [.fresh 0 1, .read 0 true, .free 1]).flatten.map .act) = 2 :=
  ⟨rfl, rfl⟩

end QL
