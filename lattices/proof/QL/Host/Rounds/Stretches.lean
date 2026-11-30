/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Rounds.Again
public import QL.Machine.Events.Traces
public import QLStatement.Base.Tie.Run.Stretches
import QL.Host.Rounds.Trace
import QL.Machine.Runs.Halting
import Crypto.Machine.Paths
import Crypto.Machine.Width
import QL.Machine.Events.Occurs

/-! # The qubits of the circuits that a program executes

A qubit that is taken and a measurement cost a step each; so the circuits of a program have at most as many qubits as
the program, or a round of it, has steps. -/

public section

namespace QL

open Crypto Crypto.Comp ITree Prog

variable {Ω α : Type} {Θ : QSig Ω Empty} {ar : Arity Ω Empty}

theorem CircuitQubits.mono {P ps input} {s s' : ℝ} (h : CircuitQubits P ps input s) (le : s ≤ s') :
    CircuitQubits P ps input s' :=
  fun P' same O r es occurs => (h P' same O r es occurs).trans le

namespace Machine

/-- The qubits that are taken and the measurements along a path. -/
private def spent : Trace Θ → ℕ
  | [] => 0
  | ⟨.alloc, n, _⟩ :: p => (n : ℕ) + spent p
  | ⟨.measure, _, _⟩ :: p => 1 + spent p
  | _ :: p => spent p

private theorem spent_append (p p' : Trace Θ) : spent (p ++ p') = spent p + spent p' := by
  fun_induction spent p <;> simp_all [spent, Nat.add_assoc]

private theorem spent_next {base} (c : Control Ω Empty Unit) : (c.next Θ base).All fun p r => spent p ≤ r.2 := by
  refine Control.next_cases fun t move => ?_
  cases move
  case back => unfold free; split <;> simp [spent]
  case enter => unfold Comp.alloc; split <;> simp [spent, entryCost]; omega
  all_goals simp [spent]

private theorem spent_le_steps {P : Prog Ω Empty} {w pc C fuel p l} (h : (P.tree Θ w pc C fuel).Path p l) :
    spent p ≤ l.2.steps :=
  Control.path_tree_induction (motive := fun _ _ p l => spent p ≤ l.2.steps) (fun _ _ _ => le_rfl)
    (fun _ c _ _ _ _ _ first _ ih => spent_append .. ▸ Nat.add_le_add ((spent_next c).path first) ih) h

private theorem spent_unrecorded (p : Trace (Rec ar)) : spent (unrecorded p) = spent p := by
  fun_induction unrecorded p <;> simp only [spent, *]

/-- The largest circuit along a path that starts on `top` qubits. -/
@[expose] def largestAlong : (top n : ℕ) → Trace Θ → ℕ
  | _, n, [] => n
  | 0, n, ⟨.alloc, k, _⟩ :: p => max n (largestAlong (0 + (k : ℕ)) k p)
  | top + 1, n, ⟨.alloc, k, _⟩ :: p => largestAlong (top + 1 + (k : ℕ)) (n + (k : ℕ)) p
  | top, n, ⟨.free, k, _⟩ :: p => largestAlong (top - (k : ℕ)) n p
  | top, n, ⟨.measure, _, _⟩ :: p => largestAlong top (n + 1) p
  | top, n, _ :: p => largestAlong top n p

theorem largestAlong_unrecorded (top n) (p : Trace (Rec ar)) :
    largestAlong top n (unrecorded p) = largestAlong top n p := by
  fun_induction unrecorded p generalizing top n <;> cases top <;> simp only [largestAlong, *]

private theorem circuitQubits_exchange {n l} :
    ∀ e, circuitQubits (ar := ar) n (.ofExchange e :: l) = circuitQubits n l
  | ⟨none, _, _⟩ | ⟨some _, _, _⟩ => rfl

theorem largestAlong_eq {t : Comp (Rec ar) α} {p a} (path : t.Path p a) (top n) :
    largestAlong top n p = circuitQubits n (eventsOf top p) := by
  induction path generalizing top n with
  | done => rw [largestAlong]; rfl
  | @ask e _ _ x _ _ _ ih =>
    cases e
    case call => cases top <;> exact (ih ..).trans (circuitQubits_exchange _).symm
    case gate | measure | free => cases top <;> exact ih ..
    case alloc => cases top <;> simp only [largestAlong, eventsOf, eventOf, topAfter, circuitQubits, ih]
    case abort => exact x.elim
    all_goals exact Empty.elim ‹_›

/-- The records do not count. -/
private theorem exists_path_of_silence {P P' : Prog (Adjoin Empty) Empty} {ps input O} {r : BitVec 0} {es}
    (occurs : Occurs .empty ⊤ ps input P' O r es) (same : silence P' = silence P) :
    ∃ fuel p l, (P.tree (Rec .empty) 0 0 (.start ps input) fuel).Path p l ∧
      circuitQubits 0 es = circuitQubits 0 (eventsOf 0 p) := by
  obtain ⟨fuel, p', path, -, rfl⟩ := occurs.path
  obtain ⟨_, path', -⟩ := path_map.1 path
  obtain ⟨_, silent, -⟩ := (rel_tree_silence fuel).flip.path (path_mute path')
  obtain ⟨_, heard, -⟩ := (rel_tree_silence fuel).path (same ▸ silent)
  obtain ⟨p, path, alike⟩ := exists_path_of_mute heard
  refine ⟨fuel, p, _, path, ?_⟩
  rw [← largestAlong_eq path, ← largestAlong_eq path', ← largestAlong_unrecorded, ← alike, largestAlong_unrecorded]

/-- A computation that ends on no qubit and spends at most `N`, counted together with the circuit that is under way if
qubits are held. -/
private theorem circuitQubits_le {t : Comp (Rec ar) α} {p a top n N} {l : List (QL.Event ar)}
    (path : t.Path p a) (scope : ScopedFrom 0 top t) (later : ∀ n ≤ N, circuitQubits n l ≤ N) (counted : n ≤ N)
    (alone : spent p ≤ N) (together : 0 < top → n + spent p ≤ N) : circuitQubits n (eventsOf top p ++ l) ≤ N := by
  induction path generalizing top n with
  | done => exact later n counted
  | @ask e q k x p a _ ih =>
    cases e
    case call => exact (circuitQubits_exchange _).trans_le (ih (scope x) counted alone together)
    case gate => exact ih scope.2.2 counted alone together
    case measure =>
      have held := together (Nat.zero_lt_of_lt scope.1)
      simp only [spent] at alone held
      exact ih (scope.2 x) (by omega) (by omega) fun _ => by omega
    case alloc =>
      simp only [spent] at alone together
      obtain _ | top := top
      · exact max_le counted (ih scope (by omega) (by omega) fun _ => alone)
      · have held := together top.succ_pos
        exact ih scope (by omega) (by omega) fun _ => by omega
    case free => exact ih scope.2 counted alone fun pos => together (Nat.zero_lt_of_lt (Nat.lt_of_sub_pos pos))
    case abort => exact x.elim
    all_goals exact Empty.elim ‹_›

/-- The circuits of a program that halts within `T` steps have at most `T` qubits. -/
theorem _root_.QL.HaltsOn.circuitQubits {P ps input T} (h : HaltsOn P ps input T) : CircuitQubits P ps input T := by
  rintro P' rfl O r es occurs
  obtain ⟨fuel, p, path, -, rfl⟩ := occurs.path
  obtain ⟨_, path, -⟩ := path_map.1 path
  obtain ⟨l, silent, -⟩ := (rel_tree_silence fuel).flip.path (path_mute path)
  replace silent := path_tree_of_total h.steps_le.total silent
  have few : spent p ≤ T :=
    spent_unrecorded p ▸ (spent_le_steps silent).trans (le_of_add_le_right (h.steps_le.path silent))
  exact_mod_cast List.append_nil (eventsOf 0 p) ▸
    circuitQubits_le path (scoped_tree fuel) (fun _ => id) T.zero_le few nofun

/-- If no path hands out more than `N - top` qubits, at most `N` are held at any time. -/
private theorem qubitsWithin_of_spent {t : Comp Θ α} {top N : ℕ} (h : t.All fun p _ => top + spent p ≤ N) :
    Comp.QubitsWithin N top t := by
  induction t generalizing top with
  | done => exact Nat.cast_le.2 (all_done.1 h)
  | ask e q k ih =>
    obtain ⟨_, _, some⟩ := h.exists
    refine ⟨Nat.cast_le.2 (le_of_add_le_left some), fun r => ih r ((h.next r).mono fun p _ le => ?_)⟩
    cases e <;> simp only [spent, topAfter] at le ⊢ <;> omega

/-- A program that halts within `T` steps holds at most `T` qubits. -/
theorem _root_.QL.HaltsOn.qubitsOn {P ps input T} (h : HaltsOn P ps input T) : QubitsOn P ps input T := by
  refine qubitsOn_iff.2 ((runs_tree h.steps_le.total).qubitsWithin
    (qubitsWithin_of_spent (h.steps_le.of_path fun p _ path => ?_)))
  have few : spent p ≤ T := (spent_le_steps path).trans (le_of_add_le_right (h.steps_le.path path))
  exact (Nat.zero_add _).trans_le few

/-- The circuits of a program that makes rounds of at most `N` steps have at most `N` qubits. -/
theorem Resumes.circuitQubits {Q A : Prog (Adjoin Empty) Empty} {ps ps' l} {T b N : ℕ}
    {input : BitVec (64 * b) → List Word}
    (h : Resumes (recording .empty) Q ps l T fun s => A.output (Rec .empty) ps' 0 N (input s) (64 * b))
    (halts : ∀ s, Ceases (recording .empty) A ps' N (input s)) : CircuitQubits (silence Q) ps l N := by
  classical
  intro Q' same O r es occurs
  obtain ⟨fuel, p, _, path, counted⟩ := exists_path_of_silence occurs same
  obtain ⟨c, -, priced⟩ := h.priced
  let turn s : Comp (Rec .empty) _ := (A.output (Rec .empty) ps' 0 N (input s) (64 * b)).map nextOf
  have round {s p y} (one : (turn s).Path p y) : spent p ≤ N := by
    obtain ⟨_, one, -⟩ := path_map.1 one
    obtain ⟨_, one, -⟩ := path_map.1 one
    exact (spent_le_steps one).trans (le_of_add_le_right ((halts s).steps_le.path one))
  have scope s : (turn s).Scoped 0 := scopedFrom_map.2 (h.scope s)
  have rounds {s p o} (loop : Turns turn s p o) : ∀ n ≤ N, QL.circuitQubits n (eventsOf 0 p) ≤ N := by
    induction loop with
    | last one =>
      exact fun n counted => List.append_nil (eventsOf 0 _) ▸
        circuitQubits_le one (scope _) (fun _ => id) counted (round one) nofun
    | more one _ ih =>
      intro n counted
      rw [eventsOf_append, widthAfter_of_scoped (scope _) one]
      exact circuitQubits_le one (scope _) ih counted (round one) nofun
  obtain ⟨o, loop, -⟩ := (priced good_logging T_logging).paths (m := 0) (path_map.2 ⟨_, path, rfl⟩)
  exact_mod_cast counted.trans_le (rounds loop 0 N.zero_le)

end Machine

end QL
