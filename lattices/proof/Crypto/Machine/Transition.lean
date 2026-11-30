/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Tree
import Crypto.Machine.Moves
import Crypto.Machine.Text

/-! # The steps and the exchanges of one transition

The trusted notions on runs quantify over all configurations, also those that no run reaches, so `Prog.step` is read as
it is defined. -/

namespace Crypto.Prog

open Crypto.Comp ITree

/-- The steps of a transition do not depend on the answer. -/
public theorem Control.next_steps {Ω Ξ : Type} {Θ : QSig Ω Ξ} {w : ℕ} (c : Control Ω Ξ Unit) :
    ∃ k, (c.next Θ w).All fun _ r => r.2 = k := by
  refine Control.next_cases fun t move => ?_
  cases move
  case back => exact ⟨_, all_map.2 ((total_free _).mono fun _ _ _ => rfl)⟩
  case enter => exact ⟨_, all_map.2 ((total_alloc _).mono fun _ _ _ => rfl)⟩
  case gate | measure | ask | qask | idle => exact ⟨_, .ask inferInstance fun _ => .done rfl⟩
  all_goals exact ⟨_, .done rfl⟩

/-- The steps of a call do not depend on the answer. -/
public theorem steps_of_call {Ω Ξ : Type} {Θ : QSig Ω Ξ} {c : Control Ω Ξ Unit} {base o q k}
    (call : c.next Θ base = .ask (.call o) q k) (a) : (k a).All fun _ r => r.2 = Θ.callSteps (.inl o) := by
  have move := call ▸ Control.moves_next Θ base c
  generalize e : ITree.ask _ q k = t at move
  cases move <;> try simp only [free, alloc] at e
  case ask => cases e; exact .done rfl
  all_goals (try split at e) <;> cases e

variable {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty}

/-- A transition takes the same number of steps on all branches, at least one before the end. It asks the oracle after
the exchanges so far only; it adds at most one exchange, and if it adds none, the oracle has no part in it. -/
public theorem step_cases (c : Cfg Ω Empty (Transcript ar)) (R : QOracle ar := nofun) : ∃ k, (¬c.Final → 0 < k) ∧
    ((∀ O O', step ar O R c = step ar O' R c ∧ ∀ r ∈ step ar O R c, r.2.own = k ∧ r.1.side = c.side) ∨
    ∃ o q, ∀ O O' : Oracle ar, (O o c.side q = O' o c.side q → step ar O R c = step ar O' R c) ∧
      ∀ r ∈ step ar O R c, r.2.own = k ∧ r.1.side = ⟨o, q, O o c.side q⟩ :: c.side) := by
  unfold step
  dsimp only
  rcases at_pc : c.a.prog.at? c.a.pc with _ | u | _ | ⟨o | _, v⟩ | _ | _ | o | _ | _ <;> dsimp only
  case none =>
    refine ⟨(ret c).2.own, fun busy => ?_, .inl fun _ _ => ⟨rfl, List.forall_mem_singleton.2 ⟨rfl, ?_⟩⟩⟩ <;>
      unfold ret <;> split
    exacts [(busy ⟨‹_›, at?_eq_none_iff.1 at_pc⟩).elim, one_pos, rfl, rfl]
  case atom =>
    exact ⟨u.cost c.C, fun _ => by cases u <;> simp [Atom.cost, wt, words, bitLen, wordBits],
      .inl fun _ _ => ⟨rfl, List.forall_mem_singleton.2 ⟨rfl, rfl⟩⟩⟩
  case name =>
    cases c.a.names o with
    | oracle o₀ =>
      exact ⟨callCost ar o₀, fun _ => by simp [callCost], .inr ⟨o₀, _, fun O O' =>
        ⟨fun same => by simp only [call, same], List.forall_mem_singleton.2 ⟨rfl, rfl⟩⟩⟩⟩
    | code => exact ⟨_, fun _ => Nat.succ_pos _, .inl fun _ _ => ⟨rfl, List.forall_mem_singleton.2 ⟨rfl, rfl⟩⟩⟩
  case qcall =>
    cases c.a.qnames o with
    | oracle o => exact o.elim
    | code =>
      refine ⟨_, fun _ => Nat.succ_pos _, .inl fun _ _ => ⟨rfl, List.forall_mem_singleton.2 ⟨rfl, ?_⟩⟩⟩
      simp only [qcall]
      split <;> rfl
  case qgate | measure =>
    refine ⟨1, fun _ => one_pos, .inl fun _ _ => ⟨rfl, List.forall_mem_map.2 fun _ _ => ⟨?_, rfl⟩⟩⟩
    simp only [qgateEffect, measureEffect]
    repeat' split
    all_goals rfl
  case text => exact ⟨_, fun _ => by simp [entryCost], .inl fun _ _ => ⟨rfl, List.forall_mem_singleton.2 ⟨rfl, rfl⟩⟩⟩
  all_goals exact ⟨1, fun _ => one_pos, .inl fun _ _ => ⟨rfl, List.forall_mem_singleton.2 ⟨rfl, rfl⟩⟩⟩

end Crypto.Prog
