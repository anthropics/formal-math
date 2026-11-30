/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Swaps
import QL.Quantum.Built.OneCircuit.Runner
public import QL.Tactic.Small

/-! # Consistency: the clause on the circuit of Lemma 13.1 speaks of the bits that the qubits really hold, and of every
branch of the program -/

public section

namespace QL.Deferred

open Qubit

variable {ok : Qubit → Prop} {l : List Flip} {v v' : Qubit → Bool}

private theorem Reversible.tail {f} (h : Reversible ok (f :: l)) : Reversible ok l := fun g mem => h g (.tail _ mem)

/-- A qubit that is not `ok`, the input and the outcomes keep their bits. -/
theorem Reversible.flips_eq (h : Reversible ok l) {a : Qubit} (kept : ¬ok a ∨ ∃ k, a = input k ∨ a = outcome k) :
    flips l v a = v a := by
  induction l generalizing v with
  | nil => rfl
  | cons f l ih =>
    obtain ⟨-, target, allowed⟩ := h f (.head _)
    refine (ih h.tail).trans (Function.update_of_ne ?_ ..)
    rintro rfl
    obtain outside | ⟨k, named⟩ := kept
    exacts [outside (allowed _ (.head _)), named.elim (target k).1 (target k).2]

/-- The bits that are computed depend on the qubits that are `ok` only. -/
theorem Reversible.flips_congr (h : Reversible ok l) (same : ∀ a, ok a → v a = v' a) {a : Qubit} (ha : ok a) :
    flips l v a = flips l v' a := by
  induction l generalizing v v' with
  | nil => exact same a ha
  | cons f l ih =>
    obtain ⟨-, -, allowed⟩ := h f (.head _)
    refine ih h.tail fun b hb => ?_
    have controls : f.1.all v = f.1.all v' := by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact forall₂_congr fun c mem => by rw [same c (allowed c (.tail _ mem))]
    by_cases target : b = f.2
    · simp [target, controls, same _ (allowed _ (.head _))]
    · simp [Function.update_of_ne target, same b hb]

/-- Instruction 1 of the round `r` sees the input and the earlier outcomes: two branches that agree on them get the same
description and the same states. -/
theorem flips_known {β r : ℕ} (h : Reversible (InRound r) l) (x : BitVec β) {p p' : List (Operation × Bool)}
    (same : p.take r = p'.take r) (k : ℕ) : flips l (known x p) (fresh r k) = flips l (known x p') (fresh r k) := by
  refine h.flips_congr ?_ rfl
  rintro (_ | _ | j | _ | _ | _ | _ | _) inside <;> try rfl
  have entry := congrArg (·[j]?) same
  simp only [List.getElem?_take_of_lt (show j < r from inside)] at entry
  simp [known, entry]

/-- The states after the last operation are held in a round. -/
theorem Swapping.exists_past {G : Type} [Gates G] [Gates.Matrices G] {C : Common.QuantumCircuit G} {n N branch}
    (h : Swapping C n N branch) (rounds : 0 < N) {x p past y} (occurs : branch x p past y) :
    p.length < N ∧ ∃ L, past p.length L := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, tells⟩ := h
  obtain ⟨length, -, -, -, round⟩ := tells x p past y occurs
  have lt : p.length < N := by omega
  obtain ⟨-, L, passed, -⟩ := round _ lt
  exact ⟨lt, L, passed⟩

/-! ## The branches that are stopped -/

section
open Crypto Prog

variable {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {O : Oracle ar} {R : QOracle ar} {c : State ar}

/-- A transition takes the same positive number of steps on all branches, and has at most one exchange. -/
private theorem exists_steps (busy : ¬c.Final) : ∃ k > 0, ∀ r ∈ step ar O R c,
    r.2.own = k ∧ (r.1.side = c.side ∨ ∃ o q, r.1.side = ⟨o, q, O o c.side q⟩ :: c.side) := by
  obtain rfl : R = nofun := funext nofun
  obtain ⟨k, pos, silent | ⟨o, q, asks⟩⟩ := Prog.step_cases c
  exacts [⟨k, pos busy, fun r mem => ((silent O O).2 r mem).imp_right .inl⟩,
    ⟨k, pos busy, fun r mem => ((asks O O).2 r mem).imp_right fun side => .inr ⟨o, q, side⟩⟩]

variable {acts : State ar → State ar → List Act → Prop}
  (total : ∀ c : State ar, ¬c.Final → ∀ R, ∀ r ∈ step ar O R c, ∃ a, acts c r.1 a)
include total

private theorem exists_stopped {fuel left r} (enough : left ≤ fuel) (mem : r ∈ exec ar O R fuel c) :
    ∃ run c', Stopped O acts left c run c' ∧ (c'.Final ↔ r.1.Final ∧ r.2.own ≤ left) ∧ (c'.Final → c' = r.1) := by
  induction fuel generalizing left c r
  all_goals
    by_cases final : c.Final
    · obtain rfl := List.mem_singleton.1 (exec_final (c := ⟨c.a, c.stack, c.stores, ()⟩) final _ ▸ mem :)
      exact ⟨[], _, .stop (.inl final), by simp, fun _ => rfl⟩
    have any {r R R'} (mem : r ∈ step ar O R c) : r ∈ step ar O R' c := by rwa [show R' = R from funext nofun]
    obtain ⟨k, pos, steps⟩ := exists_steps (O := O) (R := R) final
  · obtain rfl := List.mem_singleton.1 mem
    exact ⟨[], c, .stop (.inr fun r mem => by have := (steps r (any mem)).1; omega), by simp [final], fun _ => rfl⟩
  rename_i ih
  obtain ⟨r₁, first, mem⟩ := List.mem_flatMap.1 mem
  obtain ⟨r₂, later, rfl⟩ := List.mem_map.1 mem
  rw [show (_ + r₁.2 + r₂.2).own = r₁.2.own + r₂.2.own from congrArg (· + _) (Nat.zero_add _)]
  have := (steps r₁ first).1
  by_cases paid : r₁.2.own ≤ left
  · obtain ⟨a, behind⟩ := total c final R r₁ first
    obtain ⟨run, c', stopped, ended, same⟩ := ih (left := left - r₁.2.own) (by omega) later
    exact ⟨_, c', .go final (any first) paid behind stopped, ended.trans (and_congr_right' (by omega)), same⟩
  · exact ⟨[], c, .stop (.inr fun r mem => by have := (steps r (any mem)).1; omega),
      iff_of_false final fun ended => by omega, (absurd · final)⟩

private theorem exists_timedWith {A ps T input m r} (mem : r ∈ runsWith A ps T input O m) :
    ∃ l past, TimedWith O acts A ps input T l past (if r.halted then some r.out else none) := by
  obtain ⟨r, branch, rfl⟩ := List.mem_map.1 mem
  obtain ⟨run, c, stopped, ended, same⟩ :=
    exists_stopped total (left := T - (A.length + (ps.map wt).sum)) (Nat.sub_le ..) branch
  refine ⟨_, _, run, c, stopped, rfl, rfl, ?_⟩
  have timely : c.Final ∧ A.length + (ps.map wt).sum ≤ T ↔
      r.1.Final ∧ A.length + (ps.map wt).sum + r.2.own ≤ T := by
    rw [ended, and_assoc]
    exact and_congr_right' (by omega)
  by_cases halted : c.Final ∧ A.length + (ps.map wt).sum ≤ T
  · simp [halted, timely.1 halted, same halted.1]
  · simp [halted, mt timely.2 halted]

end

/-- Each branch of the run in the time `T`, halted or not, is spoken of, with the output that the machine gives it. -/
theorem exists_timed_of_mem_runs {A ps T input m r} (mem : r ∈ runs A ps T input m) :
    ∃ l past, Timed A ps input T l past (if r.halted then some r.out else none) := by
  refine exists_timedWith (fun _ _ _ _ _ => ⟨_, rfl⟩) ?_
  unfold runs at mem
  unfold runsWith
  convert mem

/-- An output that occurs has its ones on qubits on which a gate acts. -/
private theorem acted_of_mem_support {G : Type} [Gates G] [Gates.Matrices G] {C : Common.QuantumCircuit G} {x y}
    (occurs : y ∈ (C.law x).support) {k} (one : y k = true) : acted C (C.inputQubits + k) := by
  unfold Common.QuantumCircuit.law Common.QuantumCircuit.lawWith at occurs
  split at occurs
  case isFalse => simp [PMF.eq_of_mem_support_pure occurs] at one
  have likely : C.prob x y ≠ 0 := fun zero => by simp [zero] at occurs
  rw [Common.QuantumCircuit.prob] at likely
  obtain ⟨_, mem, part⟩ := List.exists_mem_ne_zero_of_sum_ne_zero likely
  obtain ⟨φ, final, rfl⟩ := List.mem_map.1 mem
  obtain ⟨h, -, part⟩ := Finset.exists_ne_zero_of_sum_ne_zero part
  obtain ⟨x', -, entry⟩ := Finset.exists_ne_zero_of_sum_ne_zero part
  have read := getLsbD_asked k.2 final (z := C.join (.ofFn x') (.ofFn y) h) (by simpa using entry)
  rw [getLsbD_join (q := C.inputQubits + k) _ _ _ (by omega)] at read
  by_contra idle
  simp [asked, idle, one] at read

/-- `exists_timed_of_mem_runs` for a program that executes circuits, if the answers have positive probability. -/
theorem exists_timedOver {G : Type} [Gates G] [Gates.Matrices G] [Enc G] {W : ℕ} {O : Crypto.Oracle (oracleAndCoin W)}
    (possible : ∀ t q, executor G W t q (O (some none) t q) ≠ 0) {A ps T input m r}
    (mem : r ∈ runsWith A ps T input O m) :
    ∃ l past, TimedWith O (Unfolds G) A ps input T l past (if r.halted then some r.out else none) := by
  refine exists_timedWith (fun c busy _ r mem => ?_) mem
  obtain ⟨_, -, steps⟩ := exists_steps busy
  obtain silent | ⟨_ | _ | ⟨⟨⟩⟩, q, asked⟩ := (steps r mem).2
  · exact ⟨[], by simp [Unfolds, silent]⟩
  all_goals simp only [Unfolds, asked, List.length_cons, Nat.add_sub_cancel_left, List.take_succ_cons, List.take_zero]
  · exact ⟨_, rfl⟩
  have drawn := possible c.side q
  unfold executor at drawn
  split at drawn
  · next circuit =>
    obtain ⟨y, occurs, answer⟩ := (PMF.mem_support_map_iff ..).1 drawn
    simp only [dite_eq_left circuit]
    refine ⟨_, fun _ => false, ((List.ofFn y).getD · false), answer.symm.trans (congrArg _ ?_), rfl⟩
    refine List.ext_getElem (by simp) fun i lt _ => ?_
    rw [List.length_ofFn] at lt
    simpa [lt] using acted_of_mem_support occurs (k := ⟨i, lt⟩)
  · next other => exact ⟨[], by simpa only [dite_eq_right other, and_true] using PMF.eq_of_mem_support_pure drawn⟩

end QL.Deferred
