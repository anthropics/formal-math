/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Foundations
public import PaperDefs.Common.Programs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Gates, quantum circuits, circuits as oracles and solvers

Where no set of gates is named, the gates are those of the machine (`Crypto.Gate`). -/

@[expose] public section

/-! ## Sets of gates and unitary circuits -/

namespace QL

open Crypto Matrix

/-- `G` is a set of gates: each acts on a number of qubits, some of which it uses only as controls. -/
class Gates (G : Type) : Type where
  arity : G → ℕ
  control : ∀ g, Fin (arity g) → Bool

/-- The matrices of the gates; bit `j` of an index is the qubit `j` of the gate. -/
class Gates.Matrices (G : Type) [Gates G] : Type where
  mat : ∀ g : G, Matrix (BitVec (arity g)) (BitVec (arity g)) ℂ

/-- The gate `g` is the operator `U` on `k` qubits. -/
def Gates.HasMatrix {G : Type} [Gates G] [Gates.Matrices G] (g : G) {k : ℕ} (U : Matrix (BitVec k) (BitVec k) ℂ) :
    Prop :=
  ∃ e : arity g = k, ∀ x y, Matrices.mat g x y = U (x.cast e) (y.cast e)

/-- A gate on distinct qubits among `w`. -/
structure Placed (w : ℕ) (G : Type := Gate) [Gates G] : Type where
  gate : G
  qubit : Fin (Gates.arity gate) → Fin w
  distinct : qubit.Injective

variable {w : ℕ} {G : Type} [Gates G]

/-- The gate and the list of its qubits. -/
instance [Enc G] : Enc (Placed w G) := ⟨fun g => enc (g.gate, List.ofFn g.qubit)⟩

/-- The qubits on which a gate acts otherwise than as on controls. -/
def Common.target (g : Placed w G) : Set (Fin w) := g.qubit '' {j | Gates.control g.gate j = false}

variable [Gates.Matrices G]

/-- The operator of a gate. -/
noncomputable abbrev Placed.operator (g : Placed w G) : Matrix (BitVec w) (BitVec w) ℂ :=
  onQubits (Gates.Matrices.mat g.gate) g.qubit

/-- The operator of a unitary circuit, the first gate first. -/
noncomputable def circuitOperator : List (Placed w G) → Matrix (BitVec w) (BitVec w) ℂ
  | [] => 1
  | g :: C => circuitOperator C * g.operator

end QL

/-! ## Finite sets of gates -/

namespace QL

open Crypto Matrix

/-- A finite set of gates. -/
structure GateSet : Type where
  card : ℕ
  arity : Fin card → ℕ
  mat : ∀ g, Matrix (BitVec (arity g)) (BitVec (arity g)) ℂ
  unitary : ∀ g, mat g ∈ unitaryGroup _ ℂ

namespace GateSet

variable (𝒢 : GateSet)

/-- The gates. -/
def Gate : Type := Fin 𝒢.card

/-- A gate is written as its number. -/
instance : Enc 𝒢.Gate := inferInstanceAs (Enc (Fin 𝒢.card))

open Classical in
/-- A qubit is a control of a gate if the gate does not change its content. -/
noncomputable instance : Gates 𝒢.Gate :=
  ⟨𝒢.arity, fun g j => decide (∀ x y, 𝒢.mat g x y ≠ 0 → x[j] = y[j])⟩

/-- The matrices of the gates. -/
instance : Gates.Matrices 𝒢.Gate := ⟨𝒢.mat⟩

/-- The operator `U` on `k` qubits is a gate of the set. -/
def Has {k : ℕ} (U : Matrix (BitVec k) (BitVec k) ℂ) : Prop := ∃ g : 𝒢.Gate, Gates.HasMatrix g U

/-- On `l` qubits every unitary operator is, up to a global phase, a limit of products of gates. -/
def UniversalOn (l : ℕ) : Prop := ∀ U ∈ unitaryGroup (BitVec l) ℂ, ∀ ε > (0 : ℝ),
  ∃ (C : List (Placed l 𝒢.Gate)) (z : ℂ), ‖z‖ = 1 ∧ ∀ x y, ‖U x y - z * circuitOperator C x y‖ ≤ ε

end GateSet

end QL

/-! ### Elementary sets (paper 1, Definition A.8) -/

namespace QL.GateSet

open Crypto Matrix

variable (𝒢 : GateSet)

/-- The controlled Hadamard gate; qubit 0 is the control. -/
noncomputable def controlledHadamard : Matrix (BitVec 2) (BitVec 2) ℂ := .of fun x y =>
  if x[0] ∧ y[0] then Crypto.Gate.h.mat (x.extractLsb' 1 1) (y.extractLsb' 1 1) else if x = y then 1 else 0

/-- The gate `diag(1, 1, 1, e^(2πi/16))`. -/
noncomputable def phase16 : Matrix (BitVec 2) (BitVec 2) ℂ :=
  diagonal fun x => if x = 3 then Complex.exp (2 * Real.pi * Complex.I / 16) else 1

/-- The entries are algebraic; the set contains the inverse of each of its gates, the NOT, Hadamard,
controlled-NOT and Toffoli gates and the two gates above; it is universal on every number of qubits. -/
structure Elementary : Prop where
  algebraic : ∀ g x y, IsAlgebraic ℚ (𝒢.mat g x y)
  inverse : ∀ g, 𝒢.Has (𝒢.mat g)ᴴ
  basic : ∀ g ∈ [Crypto.Gate.x, .h, .cnot, .ccx], 𝒢.Has g.mat
  controlledHadamard : 𝒢.Has controlledHadamard
  phase16 : 𝒢.Has phase16
  universal : ∀ n ≥ 1, 𝒢.UniversalOn n

end QL.GateSet

/-! ### Standard sets: universal, with computable entries (papers 2 and 3) -/

namespace QL.GateSet

open Crypto Matrix

variable (𝒢 : GateSet)

/-- The set is universal on some number of qubits, at least two. -/
def Universal : Prop := ∃ l ≥ 2, 𝒢.UniversalOn l

/-- A program computes the entries of the gates with error at most `2^(-j)` in time polynomial in `j`. -/
def Computed : Prop := ∃ f : (Σ g : Fin 𝒢.card, BitVec (𝒢.arity g) × BitVec (𝒢.arity g)) × ℕ → ℚ × ℚ,
  FP (fun i => (i.1.1, i.1.2.1.toNat, i.1.2.2.toNat, unary i.2)) f ∧
    ∀ g x y j, ‖𝒢.mat g x y - ⟨(f (⟨g, x, y⟩, j)).1, (f (⟨g, x, y⟩, j)).2⟩‖ ≤ 2⁻¹ ^ j

/-- The set is universal, has computable entries, and contains the Hadamard, NOT, controlled-NOT and Toffoli gates and
the inverse of each of its gates. -/
structure Standard : Prop where
  basic : ∀ g ∈ [Crypto.Gate.h, .x, .cnot, .ccx], 𝒢.Has g.mat
  inverse : ∀ g, 𝒢.Has (𝒢.mat g)ᴴ
  universal : 𝒢.Universal
  computed : 𝒢.Computed

/-- There is a standard set of gates. -/
def _root_.QL.StandardGatesExist : Prop := ∃ 𝒢 : GateSet, 𝒢.Standard

end QL.GateSet

/-! ## The preparation of a state `∑ p(y)^(1/2) |y⟩` on integer vectors (paper 1, Convention A.9) -/

namespace QL

open Crypto Matrix

/-- The vector that `y` spells: entry `j` is block `j` of `64 κ` bits, in two's complement. -/
def registerValue {κ m : ℕ} (y : BitVec (wordBits * κ * m)) (j : Fin m) : ℤ := (blocks y j).toInt

variable {G : Type} [Gates G] [Gates.Matrices G]

/-- `C` maps `|0⟩` to within `ε` of `∑ p(y)^(1/2) |y⟩ ⊗ |0⟩`, `y ∈ ℤ^m`. The low qubits hold `y`, `κ` words an entry;
the `y` that do not fit count in the distance. No global phase is allowed, though the convention would allow one. -/
def Prepares {a κ m : ℕ} (C : List (Placed (a + wordBits * κ * m) G)) (p : (Fin m → ℤ) → ℝ) (ε : ℝ) : Prop :=
  √(∑ x : BitVec a, ∑ y : BitVec (wordBits * κ * m),
    ‖circuitOperator C (x ++ y) 0 - (if x = 0 then √(p (registerValue y)) else 0 : ℝ)‖ ^ 2 +
    ∑' y : {y : Fin m → ℤ // y ∉ Set.range (registerValue (κ := κ))}, p y) ≤ ε

end QL

/-! ## Circuits with measurements, on density operators

Inside a circuit a measurement forgets its result; `read` keeps one result, and the trace of the state that follows is
the probability of the results so far. -/

namespace QL.Density

open Crypto
open scoped ComplexOrder

variable {w a : ℕ} {G : Type} [Gates G]

/-- A gate, the inverse of a gate (for sets of gates that lack inverses), or the measurement of a qubit. -/
inductive Step (w : ℕ) (G : Type := Gate) [Gates G] : Type
  | gate (g : Placed w G)
  | inverse (g : Placed w G)
  | measure (i : Fin w)

/-- A circuit on `w` qubits; its size is its length. -/
abbrev StepList (w : ℕ) (G : Type := Gate) [Gates G] : Type := List (Step w G)

/-- What a step does to the state. -/
noncomputable def Step.act [Gates.Matrices G] : Step w G → QState w → QState w
  | .gate g, σ => QState.conj g.operator σ
  | .inverse g, σ => QState.conj g.operator.conjTranspose σ
  | .measure i, σ => σ.measured i false + σ.measured i true

/-- What a circuit does to the state, the first step first. -/
noncomputable def StepList.act [Gates.Matrices G] (C : StepList w G) (σ : QState w) : QState w :=
  C.foldl (fun σ s => s.act σ) σ

/-- The state after the qubits `l` have been measured with the results `x`. -/
def read (l : List (Fin w)) (x : Fin l.length → Bool) (σ : QState w) : QState w :=
  (List.finRange l.length).foldl (fun σ j => σ.measured l[j] (x j)) σ

/-- The law of the results when the qubits `l` are measured in the state `σ`, divided by its trace (which is one at the
end of a circuit of unitary gates that starts in a state). -/
noncomputable def results (l : List (Fin w)) (σ : QState w) : PMF (Fin l.length → Bool) :=
  .weighted fun x => .ofReal (read l x σ).trace.re

/-- A density operator: positive semidefinite, of trace one. -/
abbrev _root_.QL.IsDensity {ι : Type} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- A state of `a` qubits. -/
def IsState (σ : QState a) : Prop := IsDensity σ

/-- `k` copies of a state. -/
noncomputable def copies (σ : QState a) (k : ℕ) : QState (a * k) :=
  Matrix.of fun x y => ∏ j, σ (blocks x j) (blocks y j)

variable [Enc G]

/-- A step as it is written: its kind (`0` gate, `1` inverse, `2` measurement), the gate, the qubits. -/
def Step.view : Step w G → ℕ × BinaryTree × List ℕ
  | .gate g => (0, enc g.gate, List.ofFn fun j => (g.qubit j).1)
  | .inverse g => (1, enc g.gate, List.ofFn fun j => (g.qubit j).1)
  | .measure i => (2, enc 0, [i.1])

/-- A step is written as its view. -/
instance : Enc (Step w G) := ⟨fun s => enc s.view⟩

end QL.Density

/-! ## Circuits on fresh qubits and copies of a state, as queries to an oracle (paper 2, Section 19.1) -/

namespace QL

open Crypto

namespace Density

variable {a : ℕ} {G : Type} [Gates G]

/-- A circuit on copies of a state of `a` qubits and on qubits in the state `0`; the qubits `out` are measured. -/
structure Routine (a : ℕ) (G : Type) [Gates G] : Type where
  (copyCount zeroQubits : ℕ)
  circuit : StepList (a * copyCount + zeroQubits) G
  out : List (Fin (a * copyCount + zeroQubits))

/-- The law of the measured bits when the circuit is applied to copies of `σ`. -/
noncomputable def Routine.law [Gates.Matrices G] (R : Routine a G) (σ : QState a) : PMF (List Bool) :=
  (results R.out (R.circuit.act ((copies σ R.copyCount).extend R.zeroQubits))).map List.ofFn

variable [Enc G]

/-- The numbers of copies and of further qubits are written in unary. -/
instance : Enc (Routine a G) :=
  ⟨fun R => enc (unary R.copyCount, unary R.zeroQubits, R.circuit, R.out.map (·.1))⟩

end Density

/-- The oracle that applies a circuit over `G` to fresh copies of `σ` and returns the measured bits. -/
noncomputable def Density.laboratory {a : ℕ} (σ : QState a) (G : Type) [Gates G] [Gates.Matrices G] :
    Common.RandomFunction (Density.Routine a G) fun _ => List Bool := fun R => (R.law σ).map some

end QL

/-! ## Quantum circuits as objects: gates and measurements of single qubits -/

namespace QL.Common

open Crypto Matrix

variable {G : Type} [Gates G]

/-- A circuit: the input register comes first, then the output register, then the other qubits; a step is a gate or the
measurement of a qubit. The output register starts in `|0⟩` and is measured at the end, if it has not been measured
before. -/
structure QuantumCircuit (G : Type := Gate) [Gates G] : Type where
  (inputQubits outputQubits otherQubits : ℕ)
  steps : List (Placed (inputQubits + outputQubits + otherQubits) G ⊕ Fin (inputQubits + outputQubits + otherQubits))

namespace QuantumCircuit

variable (C : QuantumCircuit G)

/-- The numbers of qubits are written in unary, as lists of that length. -/
instance [Enc G] : Enc (QuantumCircuit G) :=
  ⟨fun C => enc (unary C.inputQubits, unary C.outputQubits,
    unary C.otherQubits, C.steps)⟩

/-- The number of qubits, gates and measurements. The measurement at the end of output qubits that no step measures is
not counted; it adds at most `outputQubits`. -/
def size : ℕ := C.inputQubits + C.outputQubits + C.otherQubits + C.steps.length

/-- Well formed: gates use the input register, and every qubit that has been measured, only as a control. -/
structure WellFormed : Prop where
  input : ∀ g, .inl g ∈ C.steps → ∀ q ∈ target g, C.inputQubits ≤ q
  measured : C.steps.Pairwise fun s s' => ∀ q g, s = .inr q → s' = .inl g → q ∉ target g

/-- The circuit without its measurements. -/
def gates : List (Placed (C.inputQubits + C.outputQubits + C.otherQubits) G) := C.steps.filterMap Sum.getLeft?

/-- There is no measurement. -/
def Unitary : Prop := ∀ s ∈ C.steps, s.isLeft

/-- The basis state with these contents of the input register, the output register and the other qubits. -/
def join (x y : List Bool) (h : BitVec C.otherQubits) : BitVec (C.inputQubits + C.outputQubits + C.otherQubits) :=
  .ofFnLE fun i =>
  if i < C.inputQubits then x.getD i false else if i < C.inputQubits + C.outputQubits then
    y.getD (i - C.inputQubits) false else h.getLsbD (i - (C.inputQubits + C.outputQubits))

/-- The law with the probabilities `p`. The second case, where they do not add up to one, does not occur for well-formed
circuits over unitary gates. -/
noncomputable def lawWith {o : ℕ} (p : (Fin o → Bool) → ℝ) : PMF (Fin o → Bool) :=
  if h : ∑ y, ENNReal.ofReal (p y) = 1 then .ofFintype _ h else .pure fun _ => false

end QuantumCircuit

end QL.Common

/-! ### The same circuit with input and output registers of other lengths; its qubits are renumbered -/

namespace QL

/-- The gate on other qubits. -/
def Placed.move {G : Type} [Gates G] {n m : ℕ} (p : Placed n G) {e : Fin n → Fin m} (he : e.Injective) :
    Placed m G :=
  ⟨p.gate, e ∘ p.qubit, he.comp p.distinct⟩

namespace Common.QuantumCircuit

variable {G : Type} [Gates G]

/-- The new number of a qubit: qubits that are cut off the registers are moved behind the new registers. -/
def moved (a o a' o' q : ℕ) : ℕ :=
  if q < a ∧ q < a' then q else if a ≤ q ∧ q < a + o ∧ q < a + o' then a' + (q - a) else a' + o' + q

@[inherit_doc moved] def move (C : QuantumCircuit G) (a' o' : ℕ)
    (q : Fin (C.inputQubits + C.outputQubits + C.otherQubits)) :
    Fin (a' + o' + (C.inputQubits + C.outputQubits + C.otherQubits)) :=
  ⟨moved C.inputQubits C.outputQubits a' o' q, by unfold moved; split_ifs <;> omega⟩

variable {C : QuantumCircuit G} {a' o' : ℕ}

theorem move_injective : (C.move a' o').Injective := fun p q e => by
  simp only [move, moved, Fin.ext_iff] at e ⊢
  split_ifs at e <;> omega

/-- The circuit with `a'` input and `o'` output qubits. The qubits that are cut off the registers become further qubits;
new qubits of the registers are idle. -/
@[reducible] def resize (C : QuantumCircuit G) (a' o' : ℕ) : QuantumCircuit G :=
  ⟨a', o', C.inputQubits + C.outputQubits + C.otherQubits, C.steps.map (Sum.map (·.move move_injective) (C.move a' o'))⟩

end Common.QuantumCircuit

end QL

/-! ## Runs of a quantum circuit on state vectors

In a well-formed circuit a qubit that has been measured is used only as a control, so that the measurements could
stand at the end. -/

namespace QL.Common.QuantumCircuit

open Crypto Matrix

variable {G : Type} [Gates G] (C : QuantumCircuit G)

/-- The states after the steps, one for each sequence of outcomes, not normalized. -/
noncomputable def branches [Gates.Matrices G] {n : ℕ} : List (Placed n G ⊕ Fin n) → (BitVec n → ℂ) → List (BitVec n → ℂ)
  | [], ψ => [ψ]
  | .inl g :: l, ψ => branches l (g.operator *ᵥ ψ)
  | .inr q :: l, ψ => [false, true].flatMap fun b => branches l fun z => if z[q] = b then ψ z else 0

variable [Gates.Matrices G]

/-- The probability that a run on the input `x`, all other qubits starting in `|0⟩`, has the output `y`. -/
noncomputable def prob (x : Fin C.inputQubits → Bool) (y : Fin C.outputQubits → Bool) : ℝ :=
  ((branches C.steps (Pi.single (C.join (.ofFn x) [] 0) 1)).map fun ψ =>
    ∑ h, ∑ x' : Fin C.inputQubits → Bool, ‖ψ (C.join (.ofFn x') (.ofFn y) h)‖ ^ 2).sum

/-- The law of the output. -/
noncomputable def law (x : Fin C.inputQubits → Bool) : PMF (Fin C.outputQubits → Bool) := lawWith (C.prob x)

end QL.Common.QuantumCircuit

/-! ## The runs of a circuit as an oracle -/

namespace QL.Common.QuantumCircuit

/-- Runs with the law `μ` as an oracle: the query is written at the beginning of the input register, and `rd` reads the
answer from the output bits. There is none if the query does not fit. -/
noncomputable def asOracle {a o : ℕ} (μ : (Fin a → Bool) → PMF (Fin o → Bool)) {I : Type} {O : I → Type}
    [Enc I] (rd : ∀ x, List Bool → Option (O x)) : RandomFunction I O := fun x =>
  if (bitsOf x).length ≤ a then (μ fun k => (bitsOf x).getD k false).map fun y => rd x (.ofFn y) else .pure none

end QL.Common.QuantumCircuit

/-! ## Circuits with quantum advice, a mixed state (paper 2, Section 19.1) -/

namespace QL.Common.QuantumCircuit

open Crypto Matrix

variable {G : Type} [Gates G] (C : QuantumCircuit G)

/-- A state of the qubits outside the two registers. -/
def State : Type := {σ : QState C.otherQubits // Density.IsState σ}

variable [Gates.Matrices G]

/-- What the steps do to a density operator. -/
noncomputable def evolve {n : ℕ} (l : List (Placed n G ⊕ Fin n)) (ρ : QState n) : QState n :=
  Density.StepList.act (l.map (Sum.elim .gate .measure)) ρ

/-- The probability that a run on the input `x`, with the advice `σ`, has the output `y`. -/
noncomputable def probWithState (σ : C.State) (x : Fin C.inputQubits → Bool) (y : Fin C.outputQubits → Bool) : ℝ :=
  ∑ h, ∑ x' : Fin C.inputQubits → Bool,
    (evolve C.steps (∑ k, ∑ k', single (C.join (.ofFn x) [] k) (C.join (.ofFn x) [] k') (σ.1 k k'))
      (C.join (.ofFn x') (.ofFn y) h) (C.join (.ofFn x') (.ofFn y) h)).re

/-- The law of the output. -/
noncomputable def lawWithState (σ : C.State) (x : Fin C.inputQubits → Bool) : PMF (Fin C.outputQubits → Bool) :=
  lawWith (C.probWithState σ x)

/-- The circuit as a solver of a promise problem: the answer is the first output bit. -/
noncomputable def deciderWithState {I : Type} [Enc I] (σ : C.State) : RandomFunction I fun _ => Bool :=
  asOracle (C.lawWithState σ) fun _ => List.head?

end QL.Common.QuantumCircuit

/-! ## A quantum circuit as a solver -/

namespace QL.Common.QuantumCircuit

variable {G : Type} [Gates G] (C : QuantumCircuit G) [Gates.Matrices G]

/-- The circuit as an oracle: the answer is the object that the output bits spell after a leading one. -/
noncomputable def solver {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] : RandomFunction I O :=
  asOracle C.law fun _ => reading

end QL.Common.QuantumCircuit

/-! ## Circuits that solve search or decision LWE -/

namespace QL.Common

/-- A circuit whose output on the input `x` has the law `μ x` is a `δ`-solver (if `solver`) or a `δ`-distinguisher for
`LWE_(k,m,q,α)` that reads `p` binary digits of each sample. A solver writes the secret after a leading one; a
distinguisher accepts by its first output bit, and rejects if there is none or the samples do not fit. -/
def AttacksLWE (solver : Bool) (k m q p : ℕ) [NeZero q] (α δ : ℚ) {a o : ℕ} (μ : (Fin a → Bool) → PMF (Fin o → Bool)) :
    Prop :=
  if solver then δ ≤ (QuantumCircuit.asOracle μ fun _ => reading).finds (uniformLaw _)
    (lweTorusAt (k := k) m q p α)
  else δ ≤ Cryptography.testAdvantage (QuantumCircuit.asOracle μ fun _ => List.head?).test
    (lweTorus k m q p α) (uniformLaw _)

end QL.Common

/-! ## Templates: circuits that call a given circuit coherently -/

namespace QL.Common

open Crypto Matrix

variable {G G' : Type} [Gates G] [Gates G']

/-- A step of a circuit on `w` qubits and `r` registers, each for the qubits of a given circuit outside its input and
output. -/
inductive Template.Step (w r : ℕ) (G : Type := Gate) [Gates G] : Type
  | gate (g : Placed w G)
  /-- a coherent call: the given circuit without its measurements, or its inverse -/
  | call (inv : Bool) (ins outs : List (Fin w)) (k : Fin r)
  /-- `t` is flipped if the register is in the state `|0⟩` -/
  | zero (k : Fin r) (t : Fin w)
  /-- controlled exchange of two registers -/
  | swap (c : Fin w) (k k' : Fin r)

/-- A circuit that depends on a given circuit only through copies of it and of its inverse and through its number of
qubits. Each block of steps is repeated the given number of times. -/
structure Template (G : Type := Gate) [Gates G] : Type where
  (qubits registerCount : ℕ)
  blocks : List (ℕ × List (Template.Step qubits registerCount G))

namespace Template

/-- The first number tells the kind of the step. -/
instance instEncStep [Enc G] {w r : ℕ} : Enc (Step w r G) := ⟨fun
  | .gate g => enc (0, g)
  | .call b ins outs k => enc (1, b, ins, outs, k)
  | .zero k t => enc (2, k, t)
  | .swap c k k' => enc (3, c, k, k')⟩

/-- The numbers of qubits and registers are written in unary, as lists of that length. -/
instance [Enc G] : Enc (Template G) :=
  ⟨fun T => enc (unary T.qubits, unary T.registerCount, T.blocks)⟩

/-- A call is made on `a` input and `o` output qubits, all distinct; an exchange is of two different registers. -/
def Step.Formed {w r : ℕ} (a o : ℕ) : Step w r G → Prop
  | .call _ ins outs _ => ins.length = a ∧ outs.length = o ∧ (ins ++ outs).Nodup
  | .swap _ k k' => k ≠ k'
  | _ => True

variable (T : Template G')

/-- All steps. -/
def steps : List (Step T.qubits T.registerCount G') := T.blocks.flatMap fun b => (List.replicate b.1 b.2).flatten

/-- All steps are well formed. -/
def WellFormed (a o : ℕ) : Prop := ∀ s ∈ T.steps, s.Formed a o

/-- The number of coherent calls. -/
def calls : ℕ := T.steps.countP fun | .call .. => true | _ => false

/-- The number of qubits, registers, steps and measurements (one for each qubit outside the registers). A call, a test
and an exchange count as one step; written out they take a number of gates that is linear in the size of the given
circuit. -/
def size : ℕ := 2 * T.qubits + T.registerCount + T.steps.length

variable [Gates.Matrices G] [Gates.Matrices G']

/-- The operator of a step; it is unitary if the gates are and if `C` and the template are well formed. -/
noncomputable def Step.matrix {w r : ℕ} (C : QuantumCircuit G) : Step w r G' →
    Matrix (BitVec w × (Fin r → BitVec C.otherQubits)) (BitVec w × (Fin r → BitVec C.otherQubits)) ℂ
  | .gate g => .of fun p q => if p.2 = q.2 then g.operator p.1 q.1 else 0
  | .call inv ins outs k => .of fun p q =>
      if (∀ i ∉ outs, p.1[i] = q.1[i]) ∧ ∀ k' ≠ k, p.2 k' = q.2 k' then
        (bif inv then (circuitOperator C.gates)ᴴ else circuitOperator C.gates)
          (C.join (ins.map (p.1[·])) (outs.map (p.1[·])) (p.2 k))
          (C.join (ins.map (q.1[·])) (outs.map (q.1[·])) (q.2 k))
      else 0
  | .zero k t => .of fun p q => if p = (if q.2 k = 0 then q.1 ^^^ .twoPow w t else q.1, q.2) then 1 else 0
  | .swap c k k' => .of fun p q => if p = (q.1, if q.1[c] then q.2 ∘ Equiv.swap k k' else q.2) then 1 else 0

/-- The state after the steps, when all qubits and registers start in `|0⟩`. -/
noncomputable def final (C : QuantumCircuit G) : BitVec T.qubits × (Fin T.registerCount → BitVec C.otherQubits) → ℂ :=
  T.steps.foldl (fun ψ s => s.matrix C *ᵥ ψ) fun p => if p = (0, 0) then 1 else 0

/-- The probability of the outcome `y` when all qubits outside the registers are measured. -/
noncomputable def prob (C : QuantumCircuit G) (y : BitVec T.qubits) : ℝ := ∑ h, ‖T.final C (y, h)‖ ^ 2

end Template

variable [Gates.Matrices G]

/-- The oracle that runs templates over `G'` whose calls fit `C`, with copies of `C`, and returns their outcomes. -/
def QuantumCircuit.spec (C : QuantumCircuit G) (G' : Type := Gate) [Gates G'] [Gates.Matrices G'] :
    OracleClass (Template G') fun _ => List Bool := fun T =>
  {μ | T.WellFormed C.inputQubits C.outputQubits →
    ∀ y : BitVec T.qubits, μ (some (List.ofFn fun i : Fin T.qubits => y[i])) = .ofReal (T.prob C y)}

/-- The classical algorithm `P`, told `u` and given `x`, generates templates that are `ok` and reads their outcomes from
the oracle `S`; the law of its output satisfies `Φ`. In every run the templates contain at most `Q` calls and have size
at most `T` in all. -/
structure PolyOracleProgram.RunsTemplates {α γ : Type} [Enc α] [Enc γ] [Enc G'] (P : PolyOracleProgram) (u : ℕ) (x : α)
    (S : OracleClass (Template G') fun _ => List Bool) (ok : Template G' → Prop) (Q T : ℕ) (Φ : PMF (Option γ) → Prop) :
    Prop where
  runs : P.Runs u x S ok ⊤ Φ
  calls : P.Spends u x S Template.calls Q
  size : P.Spends u x S Template.size T

/-- Coherent calls: the templates are over `G'`, and a call is a copy of `C` without its measurements or of its inverse.
A statement keeps `C` out of `u` and `x`. -/
abbrev PolyOracleProgram.Coherent {α γ : Type} [Enc α] [Enc γ] (P : PolyOracleProgram) (u : ℕ) (x : α)
    (C : QuantumCircuit G) (Q T : ℕ) (Φ : PMF (Option γ) → Prop) (G' : Type := Gate) [Gates G'] [Gates.Matrices G']
    [Enc G'] : Prop :=
  P.RunsTemplates u x (C.spec G') (·.WellFormed C.inputQubits C.outputQubits) Q T Φ

end QL.Common

/-! ### Templates without tests and exchanges -/

namespace QL.Common.Template

variable {G' : Type} [Gates G'] (T : Template G')

/-- There is no test for `|0⟩` and no exchange: no step touches qubits of a register on which no gate of the given
circuit acts. -/
def Plain : Prop := ∀ s ∈ T.steps, match s with
  | .zero .. | .swap .. => False
  | _ => True

end QL.Common.Template
