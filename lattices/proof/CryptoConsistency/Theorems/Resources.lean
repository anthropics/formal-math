/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Guests
public import CryptoDefs.Notions
public import Mathlib.LinearAlgebra.UnitaryGroup
import CryptoConsistency.Deterministic.Typed
import CryptoConsistency.Deterministic.WithoutCoin
import CryptoConsistency.Languages.Chance
import CryptoConsistency.Resources.Branches
import CryptoConsistency.Resources.Finite
import CryptoConsistency.Resources.NoInterrupt
import Crypto.Machine.Footprint
import Crypto.Machine.Paths
import Crypto.Machine.Space
import Crypto.World.Weights

/-! # The meters of the machine, and what a host can do to its guest -/

namespace Crypto.Complexity

open Prog

variable {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} {O : Oracle ar} {R : QOracle ar}
  {P : Prog Ω Ξ} {ps : List ℕ} {T m : ℕ} {input : List Word}

/-! ## Space, depth and weight -/

/-- On every branch, halted or not, the space is at most the cost. -/
public theorem _root_.Crypto.Prog.space_le_cost (P : Prog Ω Ξ) (ps : List ℕ) (T : ℕ) (input : List Word) (m : ℕ) :
    ∀ r ∈ P.run ar O R ps T input m, r.space ≤ r.cost :=
  List.forall_mem_map.2 fun _ hr => Nat.add_assoc .. ▸ Nat.add_le_add_left
    ((space_le_of_mem_exec (P := P) hr).trans (Nat.add_le_add_right (fp_start ps input) _)) _

/-- The sets that the footprint counts are finite in every store that a run reaches. -/
public theorem finite_stores {fuel : ℕ} : ∀ c ∈ exec ar O R fuel (.start P ps input []), ∀ C ∈ c.1.stores,
    {a | C.mem a ≠ C.input a}.Finite ∧ {d | C.regs d ≠ 0}.Finite ∧ {j | C.aregs j ≠ 0}.Finite := fun c reached C live =>
  have h := finite_of_mem_exec (List.forall_mem_singleton.2 (Store.finite_start ps input)) c reached C live
  ⟨h.mem, h.regs, h.aregs⟩

/-- A finite depth is at most the cost times the largest depth of a gate (one) or of an oracle's answer. -/
public theorem depth_le_cost_mul {D : ℕ} (gate : 1 ≤ D) (oracle : ∀ o, ar.qdepth o ≤ D) :
    ∀ r ∈ P.run ar O R ps T input m, r.halted → r.depth = ⊤ ∨ r.depth ≤ (r.cost * D : ℕ) := fun _ hr halted =>
  have ⟨_, _, _, path, cost, _, depth⟩ := exists_path_of_halted hr halted
  depth ▸ (Comp.Trace.depth_le_length_mul gate oracle).imp_right (·.trans (Nat.cast_le.2
    (Nat.mul_le_mul_right D ((Control.length_le_steps path).trans (le_of_add_le_left cost)))))

/-- A classical program has depth zero. -/
public theorem depth_eq_zero_of_classical (hP : P.classical) :
    ∀ r ∈ P.run ar O R ps T input m, r.halted → r.depth = 0 := fun r hr halted => by
  obtain ⟨-, es, l, path, -, -, depth⟩ := exists_path_of_halted hr halted
  rw [depth, Comp.Trace.depth, (Classical.tree hP T).qevents_eq_nil path, cohDepth]

/-- A classical program never holds a qubit. -/
public theorem qubitsWithin_zero_of_classical (hP : P.classical) : P.QubitsWithin ar ps 0 := fun _ _ _ _ _ hr => by
  rw [Classical.eq_branch hP hr, Classical.bank_branch hP]; rfl

/-- A gate on distinct qubits is unitary on the bank. -/
public theorem gate_mem_unitaryGroup (g : Gate) {n : ℕ} {q : Fin g.numQubits → Fin n} (hq : q.Injective) :
    onQubits g.mat q ∈ Matrix.unitaryGroup (BitVec n) ℂ :=
  Matrix.mem_unitaryGroup_iff'.2 (onQubits_unitary hq (gate_mat_unitary g))

/-- The weights of a run are not negative and add up to at most one. -/
public theorem weight_nonneg_sum_le_one : (∀ r ∈ P.run ar O R ps T input m, 0 ≤ r.weight) ∧
    ((P.run ar O R ps T input m).map (·.weight)).sum ≤ 1 :=
  ⟨run_weight_nonneg ar O R P ps T input m, run_weight_le_one ..⟩

/-! ## Calls; what a bound on time or space gives -/

variable [Fintype Ω] [Fintype Ξ] {B : Resources} {counted : Ω → Bool}

/-- The cost covers every call of an oracle, classical or coherent, at its own cost, which is at least one. -/
public theorem callCost_le_cost : ∀ r ∈ P.run ar O R ps T input m, r.halted →
    ∑ o, callCost ar o * r.calls (.inl o) + ∑ o, callCost ar.sub o * r.calls (.inr o) ≤ r.cost := fun r hr halted =>
  have ⟨_, _, _, path, cost, calls, _⟩ := exists_path_of_halted hr halted
  (Fintype.sum_sum_type fun o => ar.askCost o * r.calls o).ge.trans (calls ▸ (askCost_le path).trans cost)

/-- In the time that a program keeps to, the weights add up to one. -/
public theorem sum_weight_eq_one (h : P.Uses ar ps B counted) :
    ((P.run ar O R ps B.time input m).map (·.weight)).sum = 1 := by
  simpa [haltedPayoff] using (haltedPayoff_run_eq O R P ps B.time input m fun _ => 1).trans (Comp.meanUnder_one []
    (fun _ _ _ => .done trivial) (fun _ _ => .ask ⟨()⟩ fun _ => .done trivial) (h.time.total_timed trivial m))

/-- A bound on space is a bound on qubits. -/
public theorem qubitsWithin_space (h : P.Uses ar ps B counted) : P.QubitsWithin ar ps B.space :=
  qubitsWithin_of_space h.time h.space

/-- A bound on time is a bound on qubits, on space and on queries. -/
public theorem uses_time_for_all (h : P.Uses ar ps B counted) :
    P.Uses ar ps { B with qubits := B.time, space := B.time, queries := B.time } counted :=
  have space := AtHalt.imp h.time.spaceWithin fun _ => Nat.cast_le.2
  have calls fuel := (h.time.asksSum fuel).imp fun _ le halted =>
    Nat.cast_le.2 ((Finset.sum_le_sum_of_subset (Finset.filter_subset ..)).trans (le halted))
  .intro h.time (qubitsWithin_of_space h.time space) space calls h.depth

/-! ## A host cannot interrupt its guest

Once called, a guest runs until it halts or calls one of its names. -/

variable {Ω' Ξ' : Type} [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] {wid : Ω' → ℕ × ℕ} {emb : Ξ' → Ω'}
  {fr : Callee.Frame} {a : ℕ}

/-- If a program with a time bound comes to a call of the program `A`, at any depth of calls and whatever the bindings
`h`, `hq`, then `A` alone, from the store and qubits that the call gives it, halts or asks within that time. -/
public theorem haltsOrAsks_of_call {A : Prog Ω' Ξ'} {fuel c h hq} (uses : P.Uses ar ps B counted)
    (reached : c ∈ exec ar O R fuel (.start P ps input []))
    (call : c.1.a.prog.at? c.1.a.pc = some (.call (.text wid emb A h hq fr) a)) :
    HaltsOrAsks A (fr.k.elim 0 c.1.C.aregs)
      (c.1.C.guest (c.1.C.aregs a) (c.1.C.aregs fr.ℓ) (c.1.C.aregs fr.lv)) B.time :=
  haltsOrAsks_of_total (c := ⟨c.1.a, c.1.stack, c.1.stores, ()⟩) call (total_of_mem_exec uses.time reached)

/-- So it never comes to a call of the loop `jmp 0`. -/
public theorem never_calls_loop {fuel c h hq} (uses : P.Uses ar ps B counted)
    (reached : c ∈ exec ar O R fuel (.start P ps input [])) :
    c.1.a.prog.at? c.1.a.pc ≠ some (.call (.text wid emb (.cons (.jmp 0) .nil) h hq fr) a) :=
  fun call => not_haltsOrAsks_loop emb (haltsOrAsks_of_call uses reached call)

/-! ## A host program at work -/

/-- One host program serves all classical guests with results of length `m`: it answers their coin by code of its own,
and with the guest plugged in it computes the same function in polynomial time. -/
public theorem exists_hostProgram_without_coin (m : LenExpr) : ∃ H : HostProgram (Adjoin Empty) Empty Empty Empty,
    ∀ (A : Prog (Adjoin Empty) Empty) (c : ℕ) (f : (n : ℕ) → BitVec n → BitVec (m.eval n)), A.classical →
      A.Solves (fun n => .compute toWords (f n)) (fun n => { time := poly c n }) 1 →
        (H.plug A).classical ∧ ∃ d, ∀ n, m.eval n ≤ poly d n ∧ (H.plug A).Uses .empty [n] { time := poly d n } ∧
          ∀ x, (H.plug A).result .empty (Empty.rec _) [n] (toWords x) (m.eval n) (poly d n) = f n x :=
  have ⟨H, plug⟩ := exists_plug_eq_withoutCoin m
  ⟨H, fun A _ _ cl h => have ⟨d, time, out⟩ := outputs_withoutCoin cl h
    plug A ▸ ⟨classical_withoutCoin cl, d, fun n => ⟨length_le_of_outputs out n, uses_time_iff.2 (time n),
      result_of_outputs out (classical_withoutCoin cl) n⟩⟩⟩

end Crypto.Complexity
