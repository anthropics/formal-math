/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import CryptoDefs.Notions
import ConsistencyDefs.Circuits
import ConsistencyDefs.Classes
import ConsistencyDefs.Guests
import ConsistencyDefs.Strings
import ConsistencyDefs.Turing
import Mathlib.LinearAlgebra.UnitaryGroup

/-! # The machine of `CryptoDefs/` against textbook notions

The imported files hold definitions only: those of `CryptoDefs/` and `ConsistencyDefs/`. -/

/-! ## The machine computes the functions that Turing machines compute -/

namespace Crypto.Complexity

/-! ### A Turing machine follows a classical program without oracles, for any time and space -/

section
variable {P : Prog Empty Empty}

/-- A Turing machine, which depends on the program alone, follows a classical program in time `T S³` and space `S²`,
input and output added. -/
theorem turing_simulates_machine (cl : P.classical) : ∃ (A : Turing.TM2ComputableAux Bool Bool) (C : ℕ),
    ∀ x y T (S : ℕ), Machine.Outputs P x y T S →
      TM2.Outputs A x y (C * ((x.length + T + y.length + 1) * (x.length + S + y.length + 1) ^ 3))
        (C * (x.length + S + y.length + 1) ^ 2) := by sorry

/-- In terms of the time alone: `T⁴` steps, stacks of height `T²`. -/
theorem turing_simulates_machine_time (cl : P.classical) : ∃ (A : Turing.TM2ComputableAux Bool Bool) (C : ℕ),
    ∀ x y T, Machine.Outputs P x y T →
      TM2.Outputs A x y (C * (x.length + T + 1) ^ 4) (C * (x.length + T + 1) ^ 2) := by sorry

end

/-! ### Polynomial time and space -/

/-- The machine and Turing machines compute the same string functions in polynomial time. -/
theorem polyTimeStr_iff {f : List Bool → List Bool} : Machine.PolyTimeStr f ↔ TM2.PolyTimeStr f := by sorry

/-- The machine and Turing machines compute the same string functions in polynomial space. -/
theorem polySpaceStr_iff {f : List Bool → List Bool} : Machine.PolySpaceStr f ↔ TM2.PolySpaceStr f := by sorry

/-- A typed family is `PolyComputable` if and only if a Turing machine computes its strings in polynomial time. -/
theorem polyComputable_iff {m : LenExpr} {f : (n : ℕ) → BitVec n → BitVec (m.eval n)} :
    PolyComputable m f ↔ TM2.PolyTimeStr (strFn m f) := by sorry

/-- The coin adds nothing to `PolyComputable`: a classical program without oracles has the value as its result. -/
theorem polyComputable_iff_withoutCoin {m : LenExpr} {f : (n : ℕ) → BitVec n → BitVec (m.eval n)} :
    PolyComputable m f ↔ ∃ (C : Prog Empty Empty) (c : ℕ), C.classical ∧ ∀ n, m.eval n ≤ poly c n ∧
      C.Uses .empty [n] { time := poly c n } ∧
        ∀ x, C.result .empty (Empty.rec _) [n] (toWords x) (m.eval n) (poly c n) = f n x := by sorry

end Crypto.Complexity

/-! ## The classes of the machine are those of Turing machines and circuits

Explicit bounds on the overhead, for every running time, are in `turing_simulates_machine` and
`circuits_simulate_machine`. -/

namespace Crypto.Complexity

variable {k : Model} {p : ℝ} {L : Language Bool}

/-! ### Against Turing machines and circuits -/

open Classical in
/-- P by string functions: the machine puts out the verdict as a string of one bit. -/
theorem mem_P_iff_polyTimeStr : L ∈ Machine.P ↔ Machine.PolyTimeStr fun x => [decide (x ∈ L)] := by sorry

/-- P on the machine is P. -/
theorem P_eq : Machine.P = TM2.P := by sorry

/-- BPP on the machine is BPP. -/
theorem BPP_eq : Machine.BPP = TM2.BPP := by sorry

open Classical in
/-- PSPACE by string functions: no coin, and bounds on the words of the input only. -/
theorem mem_PSPACE_iff_polySpaceStr : L ∈ Machine.PSPACE ↔ Machine.PolySpaceStr fun x => [decide (x ∈ L)] := by sorry

/-- PSPACE on the machine is PSPACE. -/
theorem PSPACE_eq : Machine.PSPACE = TM2.PSPACE := by sorry

/-- BQP needs no coin: a program without oracles halts in polynomial time, mostly with the verdict. -/
theorem mem_BQP_iff : L ∈ Machine.BQP ↔ ∃ (P : Prog Empty Empty) (c : ℕ),
    (∀ n, P.Uses .empty [n] { time := poly c n }) ∧
      ∀ x, 2 / 3 ≤ Machine.outProb P (poly c x.length) x (verdictBit L x) := by sorry

/-- BQP on the machine is BQP. -/
theorem BQP_eq : Machine.BQP = TM2.BQP := by sorry

/-- P, BPP, PSPACE and BQP on the machine are those of Turing machines and uniform circuits. -/
theorem machine_eq_standard :
    Machine.P = TM2.P ∧ Machine.BPP = TM2.BPP ∧ Machine.PSPACE = TM2.PSPACE ∧ Machine.BQP = TM2.BQP := by sorry

/-- A member of P, hence of every class: the strings whose first bit is 1. -/
theorem startsWithOne_mem_P : ({x | x.head? = some true} : Language Bool) ∈ Machine.P := by sorry

/-! ### The error does not matter -/

/-- Any constant between one half and one defines the same class, with the coin and with qubits. -/
theorem polyTime_eq_two_thirds (half : 1 / 2 < p) (one : p < 1) : PolyTime k p = PolyTime k (2 / 3) := by sorry

/-- An inverse polynomial advantage over guessing is raised to an inverse polynomial error. It is meant for `g ≥ 2`. -/
theorem solvedBy_amplified {g : ℕ} (h : SolvedBy k (fun n => 1 / 2 + 1 / (poly g n : ℕ)) (decision L)) (e : ℕ) :
    SolvedBy k (fun n => 1 - 1 / (poly e n : ℕ)) (decision L) := by sorry

/-! ### Inclusions -/

/-- P ⊆ BPP. -/
theorem P_subset_BPP : Machine.P ⊆ Machine.BPP := by sorry

/-- BPP ⊆ BQP. -/
theorem BPP_subset_BQP : Machine.BPP ⊆ Machine.BQP := by sorry

/-- Polynomial time lies in polynomial space, for the same programs and the same error. -/
theorem polyTime_subset_polySpace : PolyTime k p ⊆ PolySpace k p := by sorry

/-- P ⊆ PSPACE. -/
theorem P_subset_PSPACE : Machine.P ⊆ Machine.PSPACE := by sorry

end Crypto.Complexity

/-! ## The classes relative to a language -/

namespace Crypto.Complexity

open Machine

variable {k : Model} {p : ℝ} {K L : Language Bool}

/-! ### The two forms -/

/-- An oracle takes nothing away. -/
theorem polyTime_subset_onAllAnswers : PolyTime k p ⊆ PolyTime k p (.onAllAnswers L) := by sorry

/-- Bounds that hold whatever the oracle answers hold when it answers for `L`. -/
theorem PolyTime.onAllAnswers_subset_onTrueAnswers :
    PolyTime k p (.onAllAnswers L) ⊆ PolyTime k p (.onTrueAnswers L) := by sorry

/-- An oracle takes nothing away. -/
theorem polySpace_subset_onAllAnswers : PolySpace k p ⊆ PolySpace k p (.onAllAnswers L) := by sorry

/-- Bounds that hold whatever the oracle answers hold when it answers for `L`. -/
theorem PolySpace.onAllAnswers_subset_onTrueAnswers :
    PolySpace k p (.onAllAnswers L) ⊆ PolySpace k p (.onTrueAnswers L) := by sorry

/-! ### An oracle from the class does not help -/

/-- For `L` in P, P^L = P in both forms. -/
theorem relative_P (hL : L ∈ P) : P (.onTrueAnswers L) = P ∧ P (.onAllAnswers L) = P := by sorry

/-- For `L` in BPP, BPP^L = BPP in both forms. -/
theorem relative_BPP (hL : L ∈ BPP) : BPP (.onTrueAnswers L) = BPP ∧ BPP (.onAllAnswers L) = BPP := by sorry

/-- For `L` in BQP, BQP^L = BQP in both forms, the oracle being asked classically or coherently. -/
theorem relative_BQP (hL : L ∈ BQP) : BQP (.onTrueAnswers L) = BQP ∧ BQP (.onAllAnswers L) = BQP := by sorry

/-- For `L` in PSPACE, PSPACE^L = PSPACE in both forms. -/
theorem relative_PSPACE (hL : L ∈ PSPACE) :
    PSPACE (.onTrueAnswers L) = PSPACE ∧ PSPACE (.onAllAnswers L) = PSPACE := by sorry

/-- The same for programs without the coin, in terms of their runs under true answers. -/
theorem mem_PSPACE_of_runs (hL : L ∈ PSPACE) {G : Prog Unit Unit} {c d : ℕ} (cl : G.classical)
    (runs : ∀ x : List Bool, ∃ T,
      ∀ r ∈ G.run (askArity (poly d x.length)) (member L) (fun _ => member L () []) [x.length] T (inputWords x) 1,
        r.halted ∧ r.space ≤ poly c x.length ∧ r.out = verdictBit K x) : K ∈ PSPACE := by sorry

/-! ### The same as unions -/

/-- P^P = P. -/
theorem iUnion_P_P : ⋃ L ∈ P, P (.onTrueAnswers L) = P := by sorry

/-- BPP^BPP = BPP. -/
theorem iUnion_BPP_BPP : ⋃ L ∈ BPP, BPP (.onTrueAnswers L) = BPP := by sorry

/-- BQP^BQP = BQP. -/
theorem iUnion_BQP_BQP : ⋃ L ∈ BQP, BQP (.onTrueAnswers L) = BQP := by sorry

/-- PSPACE^PSPACE = PSPACE. -/
theorem iUnion_PSPACE_PSPACE : ⋃ L ∈ PSPACE, PSPACE (.onTrueAnswers L) = PSPACE := by sorry

/-- BQP^P = BQP. -/
theorem iUnion_BQP_P : ⋃ L ∈ P, BQP (.onTrueAnswers L) = BQP := by sorry

/-! ### Complements -/

/-- The time classes on true answers are closed under complement, though losing runs need not halt. -/
theorem PolyTime.compl_mem_onTrueAnswers (h : K ∈ PolyTime k p (.onTrueAnswers L)) :
    Kᶜ ∈ PolyTime k p (.onTrueAnswers L) := by sorry

/-- So are the time classes on all answers. -/
theorem PolyTime.compl_mem_onAllAnswers (h : K ∈ PolyTime k p (.onAllAnswers L)) :
    Kᶜ ∈ PolyTime k p (.onAllAnswers L) := by sorry

/-- P is closed under complement. -/
theorem compl_mem_P (h : K ∈ P) : Kᶜ ∈ P := by sorry

/-- BPP is closed under complement. -/
theorem compl_mem_BPP (h : K ∈ BPP) : Kᶜ ∈ BPP := by sorry

/-- BQP is closed under complement. -/
theorem compl_mem_BQP (h : K ∈ BQP) : Kᶜ ∈ BQP := by sorry

/-! ### The oracle is of use -/

/-- Every string shorter than the width of a query can be asked. -/
theorem exists_spelled {w : ℕ} {x : List Bool} (h : x.length < w) : ∃ q : BitVec w, spelled q = x := by sorry

/-- One classical program without the coin decides every `L` in polynomial time and space, by one call of the oracle
for `L`. -/
theorem one_call_decides : ∃ (P : Prog Unit Unit) (c : ℕ), P.classical ∧ ∀ n,
    P.Uses (askArity (poly 1 n)) [n] { time := poly c n, space := poly c n, queries := 1 } ∧ ∀ (L : Language Bool)
      (R : QOracle (askArity (poly 1 n))) (x : List Bool), x.length = n →
        ∀ r ∈ P.run (askArity (poly 1 n)) (member L) R [n] (poly c n) (inputWords x) 1, r.out = verdictBit L x := by
  sorry

/-- An oracle for `L` decides `L`, whatever `L` is, in every time class. -/
theorem mem_polyTime_onAllAnswers (hp : p ≤ 1) : L ∈ PolyTime k p (.onAllAnswers L) := by sorry

/-- And in every space class. -/
theorem mem_polySpace_onAllAnswers (hp : p ≤ 1) : L ∈ PolySpace k p (.onAllAnswers L) := by sorry

/-- One program decides every `L` by one call, from the coherent oracle, whatever the classical one says. -/
theorem coherent_call_decides : ∃ (P : Prog Unit Unit) (c : ℕ), ∀ n,
    P.Uses (askArity (poly 1 n)) [n] { time := poly c n, queries := 1 } ∧ ∀ (L : Language Bool)
      (O : Oracle (askArity (poly 1 n))) (x : List Bool), x.length = n →
        Prog.haltedPayoff (fun r => if r.out = verdictBit L x then 1 else 0)
          (P.run (askArity (poly 1 n)) O (fun _ => member L () []) [n] (poly c n) (inputWords x) 1) = 1 := by sorry

end Crypto.Complexity

/-! ## Uniform families of circuits follow programs without oracles -/

namespace Crypto.Complexity

/-- The probabilities of the outputs of a circuit add up to 1. -/
theorem QCirc.sum_outProb (C : QCirc) (x : List Bool) {m : ℕ} : ∑ y : BitVec m, C.outProb x y = 1 := by sorry

/-- The circuits of a uniform family have polynomial size. -/
theorem TM2.Uniform.size_le {C : ℕ → QCirc} (h : TM2.Uniform C) : ∃ c, ∀ n, (C n).size ≤ poly c n := by sorry

variable {P : Prog Empty Empty}

variable (P) in
/-- One uniform family follows a program for any time. If `2 ^ k` bounds the time and the length of the input, circuit
number `2 ^ k + |x|` gives each result of `m` bits at least as often as the program halts with it in time. For the least
such `k` this number is linear in the bounds, so the circuit is printed in time polynomial in them. -/
theorem circuits_simulate_machine (m : LenExpr) : ∃ C, TM2.Uniform C ∧ ∀ {k T} {x : List Bool},
    x.length < 2 ^ k → T ≤ 2 ^ k →
      ∀ y : BitVec (m.eval x.length), Machine.outProb P T x y ≤ (C (2 ^ k + x.length)).outProb x y := by sorry

/-- The `m` result bits of a polynomial-time program have the law of the first `m` wires of a uniform family. -/
theorem circuits_sample_machine {c : ℕ} (time : ∀ n, P.Uses .empty [n] { time := poly c n }) (m : LenExpr) :
    ∃ C, TM2.Uniform C ∧ ∀ (x : List Bool) (y : BitVec (m.eval x.length)),
      Machine.outProb P (poly c x.length) x y = (C x.length).outProb x y := by sorry

/-- Promise BQP on the machine is promise BQP: polynomial-time programs and uniform families tell the same pairs of
languages apart. -/
theorem promiseBQP_iff (yes no : Language Bool) :
    (∃ (P : Prog Empty Empty) (c : ℕ), (∀ n, P.Uses .empty [n] { time := poly c n }) ∧ ∀ x,
      (x ∈ yes → 2 / 3 ≤ Machine.outProb P (poly c x.length) x 1#1) ∧
        (x ∈ no → Machine.outProb P (poly c x.length) x 1#1 ≤ 1 / 3)) ↔
    ∃ C, TM2.Uniform C ∧ ∀ x,
      (x ∈ yes → 2 / 3 ≤ (C x.length).prob x true) ∧ (x ∈ no → (C x.length).prob x true ≤ 1 / 3) := by sorry

end Crypto.Complexity

/-! ## The meters of the machine, and what a host can do to its guest -/

namespace Crypto.Complexity

open Prog

variable {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} {O : Oracle ar} {R : QOracle ar}
  {P : Prog Ω Ξ} {ps : List ℕ} {T m : ℕ} {input : List Word}

/-! ### Space, depth and weight -/

/-- On every branch, halted or not, the space is at most the cost. -/
theorem _root_.Crypto.Prog.space_le_cost (P : Prog Ω Ξ) (ps : List ℕ) (T : ℕ) (input : List Word) (m : ℕ) :
    ∀ r ∈ P.run ar O R ps T input m, r.space ≤ r.cost := by sorry

/-- A finite depth is at most the cost times the largest depth of a gate (one) or of an oracle's answer. -/
theorem depth_le_cost_mul {D : ℕ} (gate : 1 ≤ D) (oracle : ∀ o, ar.qdepth o ≤ D) :
    ∀ r ∈ P.run ar O R ps T input m, r.halted → r.depth = ⊤ ∨ r.depth ≤ (r.cost * D : ℕ) := by sorry

/-- A classical program has depth zero. -/
theorem depth_eq_zero_of_classical (hP : P.classical) :
    ∀ r ∈ P.run ar O R ps T input m, r.halted → r.depth = 0 := by sorry

/-- A classical program never holds a qubit. -/
theorem qubitsWithin_zero_of_classical (hP : P.classical) : P.QubitsWithin ar ps 0 := by sorry

/-- A gate on distinct qubits is unitary on the bank. -/
theorem gate_mem_unitaryGroup (g : Gate) {n : ℕ} {q : Fin g.numQubits → Fin n} (hq : q.Injective) :
    onQubits g.mat q ∈ Matrix.unitaryGroup (BitVec n) ℂ := by sorry

/-- The weights of a run are not negative and add up to at most one. -/
theorem weight_nonneg_sum_le_one : (∀ r ∈ P.run ar O R ps T input m, 0 ≤ r.weight) ∧
    ((P.run ar O R ps T input m).map (·.weight)).sum ≤ 1 := by sorry

/-! ### Calls; what a bound on time or space gives -/

variable [Fintype Ω] [Fintype Ξ] {B : Resources} {counted : Ω → Bool}

/-- The cost covers every call of an oracle, classical or coherent, at its own cost, which is at least one. -/
theorem callCost_le_cost : ∀ r ∈ P.run ar O R ps T input m, r.halted →
    ∑ o, callCost ar o * r.calls (.inl o) + ∑ o, callCost ar.sub o * r.calls (.inr o) ≤ r.cost := by sorry

/-- In the time that a program keeps to, the weights add up to one. -/
theorem sum_weight_eq_one (h : P.Uses ar ps B counted) :
    ((P.run ar O R ps B.time input m).map (·.weight)).sum = 1 := by sorry

/-- A bound on space is a bound on qubits. -/
theorem qubitsWithin_space (h : P.Uses ar ps B counted) : P.QubitsWithin ar ps B.space := by sorry

/-- A bound on time is a bound on qubits, on space and on queries. -/
theorem uses_time_for_all (h : P.Uses ar ps B counted) :
    P.Uses ar ps { B with qubits := B.time, space := B.time, queries := B.time } counted := by sorry

/-! ### A host cannot interrupt its guest

Once called, a guest runs until it halts or calls one of its names. -/

variable {Ω' Ξ' : Type} [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] {wid : Ω' → ℕ × ℕ} {emb : Ξ' → Ω'}
  {fr : Callee.Frame} {a : ℕ}

/-- If a program with a time bound comes to a call of the program `A`, at any depth of calls and whatever the bindings
`h`, `hq`, then `A` alone, from the store and qubits that the call gives it, halts or asks within that time. -/
theorem haltsOrAsks_of_call {A : Prog Ω' Ξ'} {fuel c h hq} (uses : P.Uses ar ps B counted)
    (reached : c ∈ exec ar O R fuel (.start P ps input []))
    (call : c.1.a.prog.at? c.1.a.pc = some (.call (.text wid emb A h hq fr) a)) :
    HaltsOrAsks A (fr.k.elim 0 c.1.C.aregs)
      (c.1.C.guest (c.1.C.aregs a) (c.1.C.aregs fr.ℓ) (c.1.C.aregs fr.lv)) B.time := by sorry

/-- So it never comes to a call of the loop `jmp 0`. -/
theorem never_calls_loop {fuel c h hq} (uses : P.Uses ar ps B counted)
    (reached : c ∈ exec ar O R fuel (.start P ps input [])) :
    c.1.a.prog.at? c.1.a.pc ≠ some (.call (.text wid emb (.cons (.jmp 0) .nil) h hq fr) a) := by sorry

/-! ### A host program at work -/

/-- One host program serves all classical guests with results of length `m`: it answers their coin by code of its own,
and with the guest plugged in it computes the same function in polynomial time. -/
theorem exists_hostProgram_without_coin (m : LenExpr) : ∃ H : HostProgram (Adjoin Empty) Empty Empty Empty,
    ∀ (A : Prog (Adjoin Empty) Empty) (c : ℕ) (f : (n : ℕ) → BitVec n → BitVec (m.eval n)), A.classical →
      A.Solves (fun n => .compute toWords (f n)) (fun n => { time := poly c n }) 1 →
        (H.plug A).classical ∧ ∃ d, ∀ n, m.eval n ≤ poly d n ∧ (H.plug A).Uses .empty [n] { time := poly d n } ∧
          ∀ x, (H.plug A).result .empty (Empty.rec _) [n] (toWords x) (m.eval n) (poly d n) = f n x := by sorry

end Crypto.Complexity
