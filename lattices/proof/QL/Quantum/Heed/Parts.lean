/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Device.Held
public import QL.Quantum.Heed.Control
public import QL.Quantum.Heed.Heard
import Batteries.Data.BitVec.Lemmas

/-! # The acts of the machine carry out the operations -/

public section

namespace QL.Deferred

open Crypto Crypto.Lang Crypto.Quantum Matrix QL.Stream Part1 Ket

variable {S : Type} {N : ℕ} {op : S → Option (Order Crypto.Gate)} {next : S → Bool → S}

/-- The acts for an order are the operation. -/
private theorem exists_parts {L W base k : ℕ} {s x moves} (way : (steer N op next).Way (k, s) moves x) (cells : N ≤ L)
    (real : ∀ m ∈ moves, Obeyed.Real m) : ∃ orders s' parts, Orders N op next k s orders s' ∧ x = (0, s') ∧
      List.Forall₂ (fun l o => QAct.Do (base + W) (base + N) l (Operation.apply base ⟨_, ·⟩ o) ∧ QAct.Find l o.2) parts
        (orders.map (Prod.map Order.operation id)) ∧ (Obeyed.acts L moves).map (QAct.shift base) = parts.flatten := by
  generalize e : (k, s) = y at way
  induction way generalizing k s with
  | done rests =>
    subst e
    obtain _ | k := k
    · exact ⟨[], s, [], .done, rfl, .nil, rfl⟩
    have := (steer_succ (N := N) (op := op) (next := next) (k := k) (s := s) false).2
    simp [Steer.after, show Steer.step _ _ = _ from rests, QL.Order.reads] at this
  | @next _ z _ _ _ ih =>
    subst e
    obtain ⟨first, later⟩ := List.forall_mem_cons.1 real
    obtain _ | k := k
    · exact ih later rfl
    obtain ⟨orders, s', parts, ordered, last, carried, split⟩ := ih later (steer_succ z).2.symm
    have place {c} (lt : c < N) : Spot.place L (false, c) = c :=
      (zero_add _).trans (Nat.mod_eq_of_lt (lt.trans_le cells))
    rw [Obeyed.acts, List.flatMap_cons, List.map_append, split, (steer_succ z).1]
    rw [(steer_succ z).1] at first
    obtain ⟨idle, -⟩ | ⟨g, cs, q, order, -, -, named⟩ | ⟨c, order, -⟩ := Order.elem_cases (N := N) (op s)
    · rw [idle] at ordered ⊢
      exact ⟨orders, s', parts, .idle idle ordered, last, carried, rfl⟩
    · rw [order] at ordered ⊢
      refine ⟨_, s', _ :: parts, .gate order ordered, last,
        .cons ⟨fun σ _ => ?_, fun i => by cases i <;> rfl⟩ carried, rfl⟩
      have wire (j : Fin g.numQubits) : Spot.place L ((cs.map (false, ·)).getD j default) = cs.getD j 0 :=
        (congrArg _ (List.getD_map ..)).trans (place (named j ▸ (q j).2))
      simp only [Order.given, QL.Order.acts, Option.elim, wire]
      rfl
    · rw [order] at ordered ⊢
      refine ⟨_, s', _ :: parts, .read order ordered, last, .cons ⟨fun σ _ => ?_, fun i => ?_⟩ carried, rfl⟩
      · simp only [Order.given, QL.Order.acts, Option.elim, place c.2]
        rfl
      · cases i <;> simp [Order.given, QL.Order.acts, QAct.shift, QAct.outcome]

/-- What is seen of the stream falls into parts, one for each order. -/
theorem parts_of_heard {J : Stream} {tell} {k M : ℕ} {s : S} (drives : (steer N op next).Drives J tell (k, s) M)
    (cells : N ≤ J.b) {o : List Bool} {l : List (Sight .empty)} (heard : J.Heard o l) :
    ∃ orders s' acts, Orders N op next k s orders s' ∧ o = padded J.b (tell (0, s')) ∧
      CarriedOut N (orders.map (Prod.map Order.operation id)) acts ∧
      l.map (·.1) = acts.map .act ++ (toWords (BitVec.ofFnLE fun i : Fin o.length => o[i])).map .note := by
  obtain ⟨L, W, base, moves, last, _, low, wide, way, rfl, real, confined, events⟩ := heard
  obtain ⟨x, steered, rfl⟩ := drives.way _ _ way
  obtain ⟨orders, s', parts, ordered, rfl, carried, split⟩ :=
    exists_parts (base := base) steered (cells.trans low) real
  exact ⟨orders, s', _, ordered, rfl, ⟨base, W, parts, [], last, (cells.trans low).trans wide, carried, fun _ _ => rfl,
    confined, rfl⟩, by simpa [split] using events⟩

/-! ## The qubits are given back -/

private theorem _root_.QL.QAct.Do.zero {W top l f} (h : QAct.Do W top l f) (zero : f 0 = ⟨W, 0⟩) :
    l.foldl QAct.apply ⟨W, 0⟩ = ⟨W, 0⟩ := (h 0 fun _ _ ne => (ne rfl).elim).trans zero

private theorem apply_zero {W base o} : Operation.apply base ⟨W, 0⟩ o = ⟨W, 0⟩ := by
  obtain ⟨⟨U, cs⟩ | c, b⟩ := o
  · simp only [Operation.apply]
    cases Crypto.qubits id W W U.1 fun j => base + cs.getD j 0 <;> simp [QState.conj]
  · simp only [Operation.apply, QAct.apply_eq, map_zero]

private theorem CarriedOut.back {ops acts} (h : CarriedOut N ops acts) : ∃ base n l, acts = .fresh base n :: l ∧
    (base = 0 → (acts.foldl QAct.apply ⟨0, 0⟩).W = 0) := by
  obtain ⟨base, n, parts, idle, last, -, carried, idles, confined, rfl⟩ := h
  refine ⟨base, n, _, rfl, ?_⟩
  rintro rfl
  have operations : parts.flatten.foldl QAct.apply ⟨0 + n, 0⟩ = ⟨0 + n, 0⟩ := by
    induction carried with
    | nil => rfl
    | cons first _ ih => rw [List.flatten_cons, List.foldl_append, first.1.zero apply_zero, ih]
  have measured : last.foldl QAct.apply ⟨0 + n, 0⟩ = ⟨0 + n, 0⟩ := by
    obtain ⟨groups, rfl⟩ := confined
    refine List.foldlRecOn (motive := (· = _)) _ _ rfl ?_
    rintro _ rfl a mem
    obtain ⟨_, -, mem⟩ := List.mem_flatMap.1 mem
    obtain mem | mem := List.mem_append.1 mem <;> obtain ⟨_, -, rfl⟩ := List.mem_map.1 mem <;>
      rw [QAct.apply_eq, map_zero]
  simp only [List.cons_append, List.foldl_cons, List.foldl_append, QAct.apply_eq 0, map_zero]
  rw [operations, idles.zero rfl, measured]
  exact Nat.add_sub_cancel ..

theorem _root_.QL.RunQuery.returns_seen (q : RunQuery) (A : Prog Empty Empty) : (q.seen A).Returns := by
  rintro l y (⟨-, ⟨⟩⟩ | ⟨_, ⟨_, _, _, acts, _, s, -, -, -, carried, -, events⟩, -⟩)
  obtain ⟨base, n, acts, rfl, back⟩ := carried.back
  exact ⟨base, n, _, events, fun rest low sparing => .of_run (back low) (events ▸ sparing)⟩

end QL.Deferred
