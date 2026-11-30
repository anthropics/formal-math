/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Stages
public import QLStatement.Base.Tie.Party.Course
public import QLStatement.Base.Tie.Run.Trace

/-! TRUSTED. The operations of a branch and the circuit in the proof of Lemma 13.1 of paper 1 (Steps 1 and 2). -/

public section

namespace QL.Deferred

open Crypto

/-- The qubits: the cells; the input and the outcomes; the fresh qubits of the round `r` (the description with its
ancillas, the fixed positions for the gate number `q` and for the measurement); the output with its ancillas. -/
inductive Qubit : Type
  | cell (i : ℕ) | input (k : ℕ) | outcome (r : ℕ) | fresh (r k : ℕ) | pos (r q j : ℕ) | spot (r : ℕ)
  | output (k : ℕ) | spare (k : ℕ)
  deriving @[expose] DecidableEq

open Qubit

/-- An operator on some number of qubits. -/
abbrev Operator : Type := Σ k, Matrix (BitVec k) (BitVec k) ℂ

/-- An operator with its qubits, or a qubit that is measured. -/
abbrev Instruction : Type := Operator × List Qubit ⊕ Qubit

/-- A gate of the machine. -/
@[expose] noncomputable def basic (g : Crypto.Gate) (qs : List Qubit) : Instruction := .inl (⟨_, g.mat⟩, qs)

/-- Controlled swaps; the first qubit is the control. -/
@[expose] noncomputable def fredkins (L : List (Qubit × Qubit × Qubit)) : List Instruction :=
  L.flatMap fun (c, a, b) => [basic .cnot [b, a], basic .ccx [c, a, b], basic .cnot [b, a]]

/-- A NOT, controlled-NOT or Toffoli gate: the controls and the target. -/
abbrev Flip : Type := List Qubit × Qubit

/-- The gate. -/
@[expose]
noncomputable def Flip.gate (f : Flip) : Instruction := basic ([.x, .cnot].getD f.1.length .ccx) (f.1 ++ [f.2])

/-- At most two controls; the input and the outcomes are controls only; all qubits are `ok`. -/
@[expose] def Reversible (ok : Qubit → Prop) (l : List Flip) : Prop :=
  ∀ f ∈ l, f.1.length ≤ 2 ∧ (∀ k, f.2 ≠ input k ∧ f.2 ≠ outcome k) ∧ ∀ a ∈ f.2 :: f.1, ok a

/-- The bits after the gates. -/
@[expose] def flips (l : List Flip) (v : Qubit → Bool) : Qubit → Bool :=
  l.foldl (fun v f => Function.update v f.2 (v f.2 ^^ f.1.all v)) v

/-- A gate on cells or the measurement of a cell. -/
abbrev Operation : Type := Operator × List ℕ ⊕ ℕ

/-- The cells after the qubits `qs` have been given cells; `cells` tells the qubit that each cell in use represents. -/
@[expose]
def house (cells : List (Option ℕ)) (qs : List ℕ) : List (Option ℕ) := cells ++ (qs.map some).filter (· ∉ cells)

/-- What an algorithm does to its qubits, which form a stack. -/
inductive Act : Type
  | gate (U : Operator) (qs : List ℕ) | read (q : ℕ) (b : Bool) | fresh (k : ℕ) | free (k : ℕ)

/-- An act of the machine. -/
@[expose] noncomputable def Act.of : QAct → Act
  | .gate g qs => gate ⟨_, g.mat⟩ (.ofFn qs)
  | .read q b => read q b
  | .fresh _ k => fresh k
  | .free k => free k

/-- Step 1: the quantum operations of a branch that starts on `top` qubits, on cells, each with its outcome (`0` for a
gate). -/
@[expose] def operations (top : ℕ) (cells : List (Option ℕ)) : List Act → List (Operation × Bool)
  | .gate U qs :: l => let cells := house cells qs
    (.inl (U, qs.map (cells.idxOf <| some ·)), false) :: operations top cells l
  | .read q b :: l => let cells := house cells [q]
    (.inr (cells.idxOf (some q)), b) :: operations top cells l
  | .fresh k :: l => operations (top + k) cells l
  | .free k :: l => operations (top - k) (cells.map (·.filter (· < top - k))) l
  | [] => []

/-- The states of a program with the oracles `ar`. -/
abbrev State {Ω : Type} (ar : Arity Ω Empty) : Type 1 := Prog.Cfg Ω Empty (Transcript ar)

section
variable {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} (O : Oracle ar) (acts : State ar → State ar → List Act → Prop)

/-- Step 1: a branch of the run from a state, which is stopped after `left` steps; `O` gives the answers. It lists the
states that are left, each with the `acts` of its transition. In its last state the program has ended, or the next
transition takes more steps than are left. -/
inductive Stopped : (left : ℕ) → State ar → List (State ar × List Act) → State ar → Prop
  | stop {left c} : c.Final ∨ (∀ r ∈ Prog.step ar O nofun c, left < r.2.own) → Stopped left c [] c
  | go {left c r a l c'} : ¬c.Final → r ∈ Prog.step ar O nofun c → r.2.own ≤ left → acts c r.1 a →
      Stopped (left - r.2.own) r.1 l c' → Stopped left c ((c, a) :: l) c'

/-- Step 1 on a branch of `A`, of any weight, that is stopped after `T` steps; the text and `ps` count as in `Prog.run`.
`l` lists its operations; `past r L` says that `L` lists its states as long as at most `r` operations lie behind them;
`y` is the output, if `A` has ended. -/
@[expose] def TimedWith (A : Prog Ω Empty) (ps : List ℕ) (input : List Word) (T : ℕ) (l : List (Operation × Bool))
    (past : ℕ → List Snapshot → Prop) {m : ℕ} (y : Option (BitVec m)) : Prop :=
  let told := A.length + (ps.map Prog.wt).sum
  ∃ run c, Stopped O acts (T - told) (A.atStart ps input) run c ∧
    let behind j := operations 0 [] ((run.take j).flatMap (·.2))
    l = behind run.length ∧
    (past = fun r L => ∀ j, ∀ c' ∈ (run.map (·.1) ++ [c])[j]?, (behind j).length ≤ r → ∃ s ∈ L[j]?, s.Of c') ∧
    y = if c.Final ∧ told ≤ T then some (readBits c.C.mem (c.C.aregs 0) m) else none

end

/-- The acts of a transition of a program without oracles. -/
abbrev Acts (c c' : State .empty) (l : List Act) : Prop := l = (stepActs c c').map .of

/-- The same for a program of the machine, without oracles. -/
abbrev Timed := @TimedWith Empty _ .empty nofun Acts

/-- The input `x`, the outcomes of the operations `l`, and zeros. -/
@[expose] def known {β : ℕ} (x : BitVec β) (l : List (Operation × Bool)) : Qubit → Bool
  | input k => x.getLsbD k
  | outcome r => (l.map (·.2)).getD r false
  | _ => false

variable (n r : ℕ)

/-- Instruction 2 for the gate `U` with the number `q`; the bit `δ q j i` of the description says that it is the next
operation and that its `j`-th cell is `i`. -/
@[expose] noncomputable def applying (δ : ℕ → ℕ → ℕ → ℕ) (U : Operator) (q : ℕ) : List Instruction :=
  let L := (List.range U.1 ×ˢ List.range n).map fun (j, i) => (fresh r (δ q j i), cell i, pos r q j)
  fredkins L ++ .inl (U, (List.range U.1).map (pos r q)) :: fredkins L.reverse

/-- Instruction 3; the bit `δ i` says that the next operation is the measurement of the cell `i`. -/
@[expose] noncomputable def measuring (δ : ℕ → ℕ) : List Instruction :=
  let L := (List.range n).map fun i => (fresh r (δ i), cell i, spot r)
  fredkins L ++ basic .cnot [spot r, outcome r] :: .inr (outcome r) :: fredkins L.reverse

/-- The bits describe the operation `o`, if there is one: a gate with its number `ν` in `γ` and its cells, or the cell
that is measured. -/
@[expose] def Tells (γ : List Operator) (gate : ℕ → ℕ → ℕ → Bool) (measure : ℕ → Bool) (o : Option Operation) : Prop :=
  ∃ ν, (∀ U cs, o = some (.inl (U, cs)) → γ[ν]? = some U) ∧ ∀ i < n, (measure i ↔ o = some (.inr i)) ∧
    ∀ q U, γ[q]? = some U → ∀ j < U.1, gate q j i ↔ q = ν ∧ ∃ cs, o = some (.inl (U, cs)) ∧ cs[j]? = some i

/-- The fresh qubit `k` holds no bit of the description of a gate or of a measurement. -/
@[expose] def Silent (γ : List Operator) (δ : ℕ → ℕ → ℕ → ℕ) (δ' : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ i < n, δ' i ≠ k ∧ ∀ q U, γ[q]? = some U → ∀ j < U.1, δ q j i ≠ k

/-- The qubits of instruction 1. -/
@[expose] def InRound : Qubit → Prop
  | input _ => True | outcome r' => r' < r | fresh r' _ => r' = r | _ => False

/-- The qubits of the computation of the output. -/
@[expose] def AtEnd : Qubit → Prop
  | input _ | outcome _ | output _ | spare _ => True | _ => False

variable {G : Type} [Gates G] [Gates.Matrices G]

/-- Step 1: a random bit `b` is the outcome of a measurement of a fresh qubit after a Hadamard gate. -/
@[expose] noncomputable def bitActs (b : Bool) : List Act :=
  [.fresh 1, .gate ⟨_, Crypto.Gate.h.mat⟩ [0], .read 0 b, .free 1]

/-- A gate of the circuit acts on the qubit number `q`. -/
@[expose] def acted (C : Common.QuantumCircuit G) (q : ℕ) : Bool :=
  C.steps.any (·.elim (fun p => q ∈ List.ofFn fun j => (p.qubit j).1) fun _ => false)

/-- Step 1: the circuit `C` is executed on fresh qubits; NOT gates write the input `t`; `mid i` is the outcome of the
step `i`, and `out` is measured in the output register, on the qubits on which a gate acts. -/
@[expose] noncomputable def circuitActs (C : Common.QuantumCircuit G) (t : List Bool) (mid out : ℕ → Bool) : List Act :=
  .fresh (C.inputQubits + C.outputQubits + C.otherQubits) ::
    (((List.range C.inputQubits).filter (t.getD · false)).map (.gate ⟨_, Crypto.Gate.x.mat⟩ [·]) ++
    (C.steps.zipIdx.map (fun (s, i) => s.elim (fun p => .gate ⟨_, Gates.Matrices.mat p.gate⟩ (.ofFn (p.qubit ·)))
      fun q => .read q.1 (mid i)) ++
      (((List.range C.outputQubits).filter fun k => acted C (C.inputQubits + k)).map
        (fun k => .read (C.inputQubits + k) (out k)) ++
        [.free (C.inputQubits + C.outputQubits + C.otherQubits)])))

open Classical in
variable (G) in
/-- The acts behind a transition of a classical program that tosses coins and executes circuits over `G`: those of the
call that is answered, if there is one. The bits of the output that are not measured are zero. -/
@[expose] def Unfolds [Enc G] {W : ℕ} (c c' : State (oracleAndCoin W)) (l : List Act) : Prop :=
  match c'.side.take (c'.side.length - c.side.length) with
  | [⟨none, _, a⟩] => l = (List.range wordBits).flatMap fun i => bitActs (a.getLsbD i)
  | [⟨some none, q, a⟩] => if h : ∃ p : Common.QuantumCircuit G × List Bool, Common.IsQuery q p then
      let C := h.choose.1
      ∃ mid out, a = Common.word W ((List.range C.outputQubits).map fun k => acted C (C.inputQubits + k) && out k) ∧
        l = circuitActs C h.choose.2 mid out
    else a = 0 ∧ l = []
  | _ => l = []

/-- The step carries the instruction out, if `name` tells what the qubits are. -/
@[expose] def Obeys {w : ℕ} (name : Fin w → Option Qubit) : Instruction → Placed w G ⊕ Fin w → Prop
  | .inl (U, qs), .inl p => U = ⟨_, Gates.Matrices.mat p.gate⟩ ∧ List.ofFn (name ∘ p.qubit) = qs.map some
  | .inr a, .inr i => name i = some a
  | _, _ => False

/-- `C` is the circuit with `n` cells and `N` rounds for an algorithm of which `branch x l past y` says that on the
input `x` it may perform the operations `l` and return `y`; `γ` lists each gate once. After instruction 1 of the round
`r` the first fresh qubits hold a list `L` of states with `past r L`; a round follows the last operation. The ancillas
of the reversible computations are back at zero (Fact A.10 (a)). -/
@[expose] def Swapping (C : Common.QuantumCircuit G) (n N : ℕ)
    (branch : BitVec C.inputQubits → List (Operation × Bool) → (ℕ → List Snapshot → Prop) → BitVec C.outputQubits →
      Prop) : Prop :=
  ∃ (name : Fin (C.inputQubits + C.outputQubits + C.otherQubits) → Option Qubit) (γ : List Operator) (δ : _) (δ' : _)
    (compute : ℕ → _) (finish : _), (∀ i i' a, name i = some a → name i' = some a → i = i') ∧
    (∀ i, (i.1 < C.inputQubits → name i = some (input i.1)) ∧ ∀ k < C.outputQubits, i.1 = C.inputQubits + k →
      name i = some (output k)) ∧
    (∃ gates : List G, gates.Nodup ∧ (∀ g, g ∈ gates) ∧ γ = gates.map fun g => ⟨_, Gates.Matrices.mat g⟩) ∧
    (∀ r < N, Reversible (InRound r) (compute r)) ∧ Reversible AtEnd finish ∧
    List.Forall₂ (Obeys name) ((List.range N).flatMap (fun r => (compute r).map Flip.gate ++
      (γ.zipIdx.flatMap (fun U => applying n r δ U.1 U.2) ++ measuring n r δ')) ++ finish.map Flip.gate) C.steps ∧
    ∀ x l past y, branch x l past y → l.length < max N 1 ∧ (∀ o ∈ l, ∀ i ∈ o.1.elim (·.2) ([·]), i < n) ∧
      (∀ k < C.outputQubits, flips finish (known x l) (output k) = y.getLsbD k) ∧
      (∀ k, flips finish (known x l) (spare k) = false) ∧ ∀ r < N,
      let v := flips (compute r) (known x l)
      Tells n γ (fun q j i => v (fresh r (δ q j i))) (fun i => v (fresh r (δ' i))) (l[r]?.map (·.1)) ∧
        ∃ L, past r L ∧ ∀ k, k < (bitsOf L).length ∨ Silent n γ δ δ' k → v (fresh r k) = (bitsOf L).getD k false

end QL.Deferred

/-! ## Sizes, termination and the execution of circuits -/

namespace QL

open Crypto Common

/-- The numbers that a program is told, the number `β` of bits of the input, the number `T` of steps and the number `m`
of bits of the output, all in unary. -/
abbrev CircuitSizes : Type := List UnaryNumber × UnaryNumber × UnaryNumber × UnaryNumber

/-- Every execution that occurs ends within `T` steps: the branches that have halted by then have total weight one. -/
@[expose] def EndsWithin (A : Prog Empty Empty) (ps : List ℕ) (input : List Word) (T : ℕ) : Prop :=
  outputWeight A ps T input (fun _ : BitVec 0 => True) = 1

open Classical in
/-- The oracle that executes circuits over `G` on fresh qubits (Definition A.8). The query is a circuit and the content
of its input register; the answer is the output, followed by zeros. (To see all outcomes, an algorithm counts all qubits
outside the input register as output qubits.) Other words are answered by zero. -/
@[expose] noncomputable def executor (G : Type) [Gates G] [Gates.Matrices G] [Enc G] (W : ℕ) : AnswerLaw W := fun _ q =>
  if h : ∃ p : QuantumCircuit G × List Bool, IsQuery q p then
    (h.choose.1.law (h.choose.2.getD · false)).map fun y => word W (.ofFn y)
  else .pure 0

/-! ### The unitary circuit `𝒞°` -/

namespace Common.QuantumCircuit

variable {G : Type} [Gates G] (C : QuantumCircuit G)

/-- The contents of the output register and of the other qubits outside the input register. -/
abbrev Work : Type := (Fin C.outputQubits → Bool) × (Fin C.otherQubits → Bool)

/-- All qubits outside the input register hold zero. -/
@[expose] def clear : C.Work := (fun _ => false, fun _ => false)

/-- The contents of all qubits, with `x` in the input register. -/
@[expose] def place (x : Fin C.inputQubits → Bool) (p : C.Work)
    (i : Fin (C.inputQubits + C.outputQubits + C.otherQubits)) : Bool :=
  (C.join (.ofFn x) (.ofFn p.1) (.ofFnLE p.2))[i]

open Staged in
/-- `𝒞°` gate by gate on the input `x`, which is written into the input register before the first gate and erased after
the last; after each gate the qubits hold what the gate has left. -/
@[expose] noncomputable def staged [Gates.Matrices G] (x : Fin C.inputQubits → Bool) : Staged C.Work C.Work :=
  map (C.place x) ⨾ iter (S := fun _ => Fin (C.inputQubits + C.outputQubits + C.otherQubits) → Bool)
    (fun l => step ((circuitOperator C.gates[l]?.toList).submatrix .ofFnLE .ofFnLE) ⨾ holdsBits id) C.gates.length ⨾
  (map (C.place x)).adj

end Common.QuantumCircuit

end QL
