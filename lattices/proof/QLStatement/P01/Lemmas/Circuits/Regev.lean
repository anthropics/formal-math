/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Applied
public import QLStatement.Base.Tie.Given.AppliedCalls
public import QLStatement.Base.Tie.Given.Copies
public import QLStatement.P01.Text.One.Regev
public import QLStatement.Base.Machine.Guest.Plugged
public import PaperDetails.Common.Strings
public import PaperDetails.Common.Fourier
public import QLStatement.Base.Model.Lawful

/-! TRUSTED. Paper 1, Construction B.1 and Proposition B.2. A program that is not given `𝒞` writes the circuit: gates
from a set `𝒢` as in Definition A.8, one copy of `𝒞°` and one copy of its inverse. -/

public section

namespace QL

open Crypto Matrix Staged Common Regev Euclid
open scoped InnerProductSpace

/-- The binary digits of `m` residues modulo `2^w`. -/
@[expose] def Regev.digits {m w : ℕ} (t : Words m w) : List Bool := (List.ofFn t).flatMap fun r => lowBits w r.val

open Classical in
/-- The qubits of the registers in a written circuit: first those of `y`, then the output register of the given
circuit, then qubits that spell the content of the other registers and are zero if this content is zero. -/
@[expose] noncomputable def Regev.qubits {m w o : ℕ} {R : Type} [Enc R] [Zero R] (y : Words m w) (out : Fin o → Bool)
    (rest : R) : List Bool :=
  digits y ++ .ofFn out ++ if rest = 0 then [] else bitsOf rest

/-- The data of Construction B.1: the Gram matrix and the numbers `⟨c, e_i⟩`. -/
structure Regev.StepInput (s : Size) : Type where
  gram : Matrix (Fin s.m) (Fin s.m) ℚ
  c : Fin s.m → ℚ
  posDef : gram.PosDef
  bits : leafCount (gram, c, s.ε) ≤ s.bits

namespace Regev.StepInput

variable {s : Size} (x : StepInput s)

instance : Enc (StepInput s) := ⟨fun x => enc (x.gram, x.c)⟩

/-- The data with the numbers `s`. -/
abbrev step : Step := ⟨s, x.gram, x.c⟩

/-- The `m lg M` bits of the coset `t`. -/
@[expose] def word {a : ℕ} (t : Words s.m s.log) (i : Fin a) : Bool := (digits t).getD i false

variable {G : Type} [Gates G] [Gates.Matrices G] (𝒞 : QuantumCircuit G) (further : BitVec 𝒞.otherQubits)

/-- The qubits of `𝒞` besides those for the coset and the output start in the basis state `further`: the further input
of `𝒞` where it is written, `0` on the ancillas. -/
@[expose] def holding : 𝒞.Advice := ⟨Pi.single further 1, by simp [Pi.single_apply, apply_ite]⟩

/-- `P(z)`, if `k` are the coordinates of `M z`: the probability that the output of `𝒞` on `z + Λ` spells `k`. -/
@[expose] noncomputable def success (s : Size) (k : Fin s.m → ℤ) : ℝ :=
  (𝒞.lawFrom (holding 𝒞 further) (word (s := s) (Ket.residueOf _ k))).prob {y | reading (.ofFn y) = some k}

/-- The circuit of Construction B.1, on its registers, the output register of `𝒞` and the other qubits of `𝒞`. -/
@[expose] noncomputable def circuit [Means] :
    Staged (s.Regs × (Fin 𝒞.outputQubits → Bool) × (Fin 1 → BitVec 𝒞.otherQubits))
    (s.Regs × (Fin 𝒞.outputQubits → Bool) × (Fin 1 → BitVec 𝒞.otherQubits)) :=
  x.step.circuit (fun t => 𝒞.socket.call (word t)) fun _ w => (reading (.ofFn w.1)).map (Ket.residueOf _)

/-- The situation of Construction B.1: a Euclidean lattice `Λ` with a basis `(e_i)` and a point `c ∈ Λ_ℝ`, whose Gram
matrix and numbers `⟨c, e_i⟩` are `x`. Every `x` comes from such a lattice (`nonempty_lattice`). -/
structure Lattice (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : Type where
  Λ : Submodule ℤ F
  isLat : IsDiscreteLattice Λ
  e : Module.Basis (Fin s.m) ℤ Λ
  c : F
  mem : c ∈ linearSpan Λ
  gram : ∀ i j, (x.gram i j : ℝ) = ⟪(e i : F), e j⟫_ℝ
  center : ∀ i, (x.c i : ℝ) = ⟪c, e i⟫_ℝ

namespace Lattice

variable {x} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (E : x.Lattice F)

/-- `L = Λ/M` -/
@[expose] noncomputable def fine : Submodule ℤ F := linearImage (K := ℝ) ((s.modulus : ℝ)⁻¹ • .id) E.Λ

/-- The coordinates of `M z`. -/
@[expose] noncomputable def coords (z : E.fine) : Fin s.m → ℤ :=
  E.e.equivFun ⟨(s.modulus : ℝ) • z.1, by
    obtain ⟨_, v, mem, rfl⟩ := z
    simpa [smul_smul] using mem⟩

/-- The integers `⟨y, e_i⟩` that represent `y ∈ Λ*`. -/
@[expose] noncomputable def ints (y : dual E.Λ) (i : Fin s.m) : ℤ := ⌊⟪y.1, E.e i⟫_ℝ⌋

/-- The set `𝒬`. -/
@[expose]
def window : Set (dual E.Λ) := {y | ∀ i, ⟪y.1 - E.c, E.e i⟫_ℝ ∈ Set.Ioc (-(s.modulus / 2 : ℝ)) (s.modulus / 2)}

/-- `D_(Λ*,1,c)`, on the integers that represent the points. -/
@[expose] noncomputable def law : PMF (Fin s.m → ℤ) := (latticeGaussian (dual E.Λ) 1 E.c).map E.ints

/-- `δ_Λ = ρ_1(Λ ∖ 0)`; in the space `F = (Λ_ℝ, S)` this is `δ_Λ = ρ_S(Λ ∖ 0)` of (13.1). -/
@[expose] noncomputable def mass : ℝ := gaussianMass 1 ((E.Λ : Set F) \ {0})

/-- `δ_𝒞 = ∑_(z ∈ L) (1 - P(z)) ρ_(1/2)(z) / ρ_(1/2)(L)`; in the space `F = (Λ_ℝ, S)` the function `ρ_(1/2)` is
`ρ_(4S)`, and this is `δ_𝒞` of (13.1). -/
@[expose] noncomputable def miss : ℝ :=
  ∑' z : E.fine, (1 - success 𝒞 further s (E.coords z)) * gaussianWeight (1 / 2) z.1 /
    gaussianMass (1 / 2) (E.fine : Set F)

/-- The errors in the operations 1 and 4 of Construction B.1: the state is within `ε/2⁴` of
`ρ_(1/2)(L)^(-1/2) ∑ ρ_(1/√2)(z) |z⟩`, where `|z⟩` is the basis state of the coordinates of `M z`; the phase and the
Fourier transform are within `ε/2⁴`. -/
structure Operations [Means] : Prop where
  state : ∃ φ : (Fin s.m → ℤ) → ℂ,
    (∀ z, φ (E.coords z) = ((√(gaussianMass (1 / 2) (E.fine : Set F)))⁻¹ * gaussianWeight (1 / √2) (z : F) : ℝ)) ∧
    StateNear (Prod.map Words.val id)
      ((superposition (s.bits + 1) (s.ε / 2 ^ 5) s.prepBits s.width x.step.fine (1 / 4)).mat · 0)
      (besideZero φ) (s.ε / 2 ^ 4)
  phase : ∃ θ : Words s.m s.width → ℝ, (∀ z k, k.val = E.coords z → θ k = ⟪E.c, (z : F)⟫_ℝ) ∧
    Approximates (onSnd fun k => ByBits.phaseShift s.acc (x.step.angle k)).mat
      (diagonal fun k => Complex.exp (2 * Real.pi * .I * θ k)) (s.ε / 2 ^ 4)
  fourier : Approximates (ByBits.fourierTransform s.acc s.log (Fin s.m)).mat (Ket.fourierMatrix s.modulus _)
    (s.ε / 2 ^ 4)

end Lattice

end Regev.StepInput

/-- The template `T.2` is the circuit of Construction B.1: a copy of `𝒞°`, a copy of its inverse, and at most `N`
further qubits and operations. Its input register has `T.1` qubits. -/
@[expose] def Regev.Size.LaidOut [Means] (s : Size) {G G' : Type} [Gates G] [Gates.Matrices G] [Gates G']
    [Gates.Matrices G'] (𝒞 : QuantumCircuit G) (N : ℕ) (T : ℕ × Template G') : Prop :=
  T.2.size ≤ N ∧ T.2.calls = 2 ∧ T.2.Once ∧ T.2.Applies T.1 𝒞 bitsOf (fun x : StepInput s => x.circuit 𝒞)
    (fun p => qubits p.1.2 p.2.1 p.1.1) fun p => p.2.2 0

/-- Proposition B.2 and the sentence before it, for every circuit `𝒞` over any gates. An output of `𝒞` other than «none»
is a one followed by the string of `m` integers, which have fewer bits than the output register has qubits. If these are
at most `(β + 2)^e`, there are `(β + 2)^(C e)` further operations. In the states, `|0⟩` includes the further input of
`𝒞`, and `|y⟩` is the basis state of the integers that represent `y`. For `F = (Λ_ℝ, S)` this is Section 13.1, «The
quantum step for an inner product `S`». -/
@[expose] def RegevCircuit [Means] (𝒢 : GateSet) (P : Prog Empty Empty) (C : ℕ) : Prop :=
  ∀ (G : Type) [Gates G] [Gates.Matrices G] [Gates.Lawful G] (𝒞 : QuantumCircuit G) (m β : ℕ) (ε : ℚ),
    let s : Size := ⟨m, ε, β, 𝒞.outputQubits + 1⟩
    1 ≤ m → 0 < ε → ε ≤ 1 / 2 → 𝒞.WellFormed → 𝒞.inputQubits = m * s.log →
    (∀ e ≥ 1, 𝒞.outputQubits ≤ (β + 2) ^ e → Nonempty (StepInput s) →
      let N := (β + 2) ^ (C * e)
      DeterministicTime P (UnaryNumber.mk m, UnaryNumber.mk β, ε, UnaryNumber.mk 𝒞.outputQubits) N
        (s.LaidOut (G' := 𝒢.Gate) 𝒞 N)) ∧
    ∀ (x : StepInput s) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      (E : x.Lattice F), E.Operations ∧ ∀ further : BitVec 𝒞.otherQubits, E.mass ≤ 1 / 3 → E.miss 𝒞 further ≤ 1 / 2 →
      let δ := √(2 * E.miss 𝒞 further + 3 * E.mass) + ε / 2
      let _ : Zero ((Fin 𝒞.outputQubits → Bool) × (Fin 1 → BitVec 𝒞.otherQubits)) :=
        ⟨(fun _ => false, fun _ => further)⟩
      StateNear (fun p => (p.1.2.val, p.1.1, p.2)) ((x.circuit 𝒞).mat · 0) (besideZero fun y => √(E.law.real y)) δ ∧
      ∃ μ, (Trial.born (map (fun _ => 0) ⨾ x.circuit 𝒞) (·.1.2.val)).HasLaw μ ∧ μ.totalVariation E.law ≤ δ

/-- The last clause of the text after Construction B.1, for every uniform circuit `𝒞`. A program `A` writes, from the
parameters `p` and in `t` steps for each operation, the numbers of output and of further qubits of `𝒞` and its
operations; each has at most `t` bits, and there are at most `2^t` operations (`t = poly(β')`). The program `P A`, which
calls `A` and is told neither `t` nor the size of `𝒞`, writes the whole circuit in polynomially many steps for each
operation of `𝒞`. The further qubits of `𝒞` come first; it writes the numbers of the input qubits and of the other
qubits, the places of the qubits outside `𝒞`, and the operations. The operations outside the copies serve every circuit
in the place of `𝒞`. A circuit whose operations are computed in turn has such a program `A`
(`Consistency.exists_writer`). The further input of `𝒞` stands among its further qubits (`holding`). -/
@[expose] def RegevWhole [Means] (𝒢 : GateSet) (P : Prog Empty Empty → Prog Empty Empty) (C : ℕ) : Prop :=
  Plugged P ∧ ∀ (𝒞 : QuantumCircuit 𝒢.Gate) (m β : ℕ) (ε : ℚ) (A : Prog Empty Empty) (p : BinaryTree) (t : ℕ),
    let s : Size := ⟨m, ε, β, 𝒞.outputQubits + 1⟩
    1 ≤ m → 0 < ε → ε ≤ 1 / 2 → 𝒞.WellFormed → 𝒞.inputQubits = m * s.log → Nonempty (StepInput s) →
    let T := (𝒞.steps.length + 1) * t
    DeterministicTime A p T (· = enc ((𝒞.outputQubits, 𝒞.otherQubits), 𝒞.steps)) →
      leafCount (𝒞.outputQubits, 𝒞.otherQubits) ≤ t → (∀ g ∈ 𝒞.steps, leafCount g ≤ t) →
    𝒞.steps.length ≤ 2 ^ t →
    let N := (𝒞.steps.length + 1) * (β + 𝒞.outputQubits + t + leafCount p + 2) ^ C
    DeterministicTime (P A) ((UnaryNumber.mk m, UnaryNumber.mk β, ε), p) N fun y : BinaryTree =>
      ∃ (U : ℕ × Template 𝒢.Gate) (R : Density.Routine 𝒞.otherQubits 𝒢.Gate),
        (∀ 𝒟 : QuantumCircuit 𝒢.Gate, 𝒟.WellFormed → 𝒟.inputQubits = 𝒞.inputQubits → 𝒟.outputQubits = 𝒞.outputQubits →
          s.LaidOut 𝒟 ((β + 𝒞.outputQubits + 2) ^ C) U) ∧
        U.2.WrittenAs (a := 𝒞.inputQubits) (o := 𝒞.outputQubits) (𝒞.gates.map .gate) R ∧
          R.zeroQubits ≤ U.2.qubits + 𝒞.otherQubits * U.2.registerCount ∧
          y = enc (U.1, R.zeroQubits, R.out.map (·.1), R.circuit)

end QL
