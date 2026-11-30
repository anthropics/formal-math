/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.GramSchmidt
public import QLStatement.Base.Tie.Given.Copies
public import QLStatement.P02.Objects
public import QLStatement.Base.Model.Unreadable
public import PaperDefs.Common.Probability

/-! TRUSTED. Paper 2, Part 3: the terms of the quantum reductions to LWE, and Problem 23.2. The given circuits and the
circuits that the algorithms generate consist of the gates `G` (Section 19.1). But for `SpansSolve`, the results are in
`EndsThree` and in `Side`. -/

public section

namespace QL.P02.End

open Common Real Module Submodule Cryptography Matrix

/-! ## Theorems C and 18.1, Corollary 18.2, Propositions 22.2 and 23.1 -/

variable {G : Type} [Gates G]

/-- The three forms in which a quantum algorithm is given the circuit `C`. Other than in `QBox`, the circuit is the same
in all forms, and `access` lets it and its inverse act at most once each on a copy of the advice. -/
inductive Form (C : QuantumCircuit G) : Type
  /-- a classical program generates circuits with copies of `C`, of its inverse and of the advice `σ`, and reads their
  outcomes -/
  | calls (σ : C.State)
  /-- a program of the quantum machine has `C` in its input; there is no advice -/
  | given
  /-- a classical program has `C` in its input, runs circuits on copies of `σ` and reads their outcomes -/
  | copies (σ : C.State)

variable [Gates.Matrices G]

namespace Form

variable {C : QuantumCircuit G}

/-- The circuit as a test. -/
@[expose] noncomputable def test {I : Type} [Enc I] : Form C → RandomFunction I fun _ => Bool
  | calls σ | copies σ => C.deciderWithState σ
  | given => C.decider

/-- The circuit as a solver. -/
@[expose] noncomputable def orc {I O : Type} [Enc I] [Enc O] : Form C → RandomFunction I fun _ => O
  | calls σ | copies σ => C.solverWithState σ
  | given => C.solver

/-- The law of the output of a run. -/
@[expose] noncomputable def law : Form C → (Fin C.inputQubits → Bool) → PMF (Fin C.outputQubits → Bool)
  | calls σ | copies σ => C.lawWithState σ
  | given => C.law

/-- The error `ε` occurs on the machine only, where the gates of `C` are replaced by words. -/
@[expose] def loss : Form C → ℝ → ℝ
  | given, ε => ε
  | _, _ => 0

/-- The circuits act on the copies of the advice only through `C` and its inverse, and apply each of the two at most
once to each copy; the rest is as in `circuitAccess` and `oracleAccess`. -/
@[expose] def access [Enc G] : Form C → Access QProg
  | calls σ => fun P => templateAccess (fun S => S.Plain ∧ S.Once) C σ P.calls
  | given => fun P u x => P.given.Returns u (x, C)
  | copies σ => fun P u x => P.device.Runs u (x, C) (Density.laboratory σ.1 G).spec
    (fun R => ∃ T : Template G, T.Once ∧ T.WrittenAs (a := C.inputQubits) (o := C.outputQubits) (C.gates.map .gate) R) ⊤

end Form

/-- The numbers `k, m, q, α, δ`; the circuit reads `p` binary digits and is a solver or a distinguisher. -/
structure Lwe : Type where
  solver : Bool
  (k m q p : ℕ)
  (α δ : ℚ)
  [pos : NeZero q]

attribute [instance] Lwe.pos

instance encLwe : Enc Lwe := ⟨fun I => enc (I.solver, I.k, I.m, I.q, I.p, I.α, I.δ)⟩

namespace Lwe

variable (I : Lwe)

/-- The numbers alone, for an algorithm that is given a distinguisher as an oracle. -/
abbrev numbers : ℕ × ℕ × ℕ × ℕ × ℚ × ℚ := (I.k, I.m, I.q, I.p, I.α, I.δ)

/-- The inputs of the circuit. -/
abbrev In : Type := Samples (ZMod I.q) (ZMod (2 ^ I.p)) I.m I.k

/-- P02 Definition 20.1 (b); P03 Definition 3.1 (b): a `δ`-distinguisher, for the numbers `I`. -/
@[expose] def Distinguishes (T : RandomFunction I.In fun _ => Bool) : Prop :=
  I.δ ≤ |T.signedAdvantage (lweTorus I.k I.m I.q I.p I.α) (uniformLaw _)|

/-- P02 Definition 20.1 (b); P03 Definition 3.1 (b): a `δ`-solver, for the numbers `I`. -/
@[expose]
def Solves (W : RandomFunction I.In fun _ => Fin I.k → ZMod I.q) : Prop :=
  I.δ ≤ W.finds (uniformLaw _) (lweTorusAt I.m I.q I.p I.α)

/-- The circuit is a `δ`-solver or a `δ`-distinguisher. -/
@[expose]
def Given (C : QuantumCircuit G) (f : Form C) : Prop :=
  C.WellFormed ∧ bif I.solver then I.Solves f.orc else I.Distinguishes f.test

/-- The hypotheses of Theorem C on the numbers. -/
structure Numbers (n : ℕ) : Prop where
  two_le : 2 ≤ n
  le_k : n ≤ I.k
  m_pos : 1 ≤ I.m
  q_ge : 2 ≤ I.q
  α_mem : 0 < I.α ∧ I.α < 1
  δ_mem : 0 < I.δ ∧ I.δ ≤ 1
  rate : 2 * √n ≤ I.α * I.q

/-- `ε = (δ / (n m ln (2/α)))^c` -/
@[expose] noncomputable def eps (c n : ℕ) : ℝ := (I.δ / (n * I.m * log (2 / I.α))) ^ c

/-- The hypothesis `n ≥ c' ln (n m ln (2/α) / δ)` of Theorem 18.1. -/
@[expose] def Large (c' n : ℕ) : Prop := c' * log (n * I.m * log (2 / I.α) / I.δ) ≤ n

/-- `⌈m/δ⌉` -/
@[expose] def ratio : ℕ := ⌈I.m / I.δ⌉₊

end Lwe

/-- The output is `good` with probability at least `p`. -/
@[expose] def Likely {γ : Type} (p : ℝ) (good : γ → Prop) (μ : PMF (Option γ)) : Prop :=
  p ≤ μ.prob {o | ∃ y ∈ o, good y}

section

variable {n : ℕ}

/-- The lattice that the members of a list generate. -/
@[expose] noncomputable def latOf (U : List (RatVector n)) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  span ℤ (toSpace '' {u | u ∈ U})

/-- The members of the list are linearly independent. -/
@[expose] def Free (U : List (RatVector n)) : Prop := LinearIndependent ℚ fun i : Fin U.length => U[i]

/-- The conclusion of Theorem C, of the paragraph before Theorem 18.1, and of the sentence on successive minima after
Theorem C. -/
@[expose] def SpansAll (I : Lwe) (c : ℕ) (B : RatMatrix n n) (v : Fin n → RatVector n) : Prop :=
  AreIndependentLatticeVectors B v ∧ Covers B (c * n / I.α) (I.eps c n) v ∧
    (SmoothingFiltration n (I.eps c n) (c * n / I.α)).IsSolution B v ∧
    (MinimaFiltration n (c * n * √(logb 2 (n * I.m * log (2 / I.α) / I.δ)) / I.α)).IsSolution B v

/-- `U` is a basis of a primitive sublattice `L^s` of `L` with `L_(s) ⊆ L^s ⊆ L_(s')`, `s' = c' √n s / α`. -/
@[expose] def Between (I : Lwe) (c c' : ℕ) (B : RatMatrix n n) (s : ℚ) (U : List (RatVector n)) : Prop :=
  Free U ∧ latOf U ≤ latticeOf B ∧
    (∀ x ∈ latticeOf B, x ∈ span ℝ (latOf U : Set (EuclideanSpace ℝ (Fin n))) → x ∈ latOf U) ∧
    smoothTerm (I.eps c n) (latticeOf B) s ≤ latOf U ∧
      latOf U ≤ smoothTerm (I.eps c n) (latticeOf B) (c' * √n * s / I.α)

/-- The conclusion of Theorem 18.1: a basis of `L^s`, and short vectors. -/
@[expose] def BetweenShort (I : Lwe) (c c' : ℕ) (B : RatMatrix n n) (s : ℚ)
    (y : List (RatVector n) × List (RatVector n)) : Prop :=
  Between I c c' B s y.1 ∧ Free y.2 ∧ y.2.length = y.1.length ∧
    ∀ v ∈ y.2, toSpace v ∈ latOf y.1 ∧ ‖toSpace v‖ ≤ c' * n / I.α * s

/-- Proposition 23.1 (b): the subspace `S_r` of the family that the list `y` of numbers and generators gives. -/
@[expose] noncomputable def family (y : List (ℚ × List (RatVector n))) (r : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  span ℝ {x | ∃ z ∈ y, z.1 ≤ r ∧ ∃ v ∈ z.2, x = toSpace v}

/-- The hypotheses of Corollary 18.2: the numbers, and a solver for `GapSVP_γ` in rank `m + 1` on the instances of size
at most `(m + b₀ + 2)^f`. -/
structure GapAs (f n m : ℕ) (γ : ℚ) (C : QuantumCircuit G)
    (T : RandomFunction (RatMatrix (m + 1) (m + 1) × ℚ) fun _ => Bool) :
    Prop where
  two_le : 2 ≤ n
  le_m : max n 50 ≤ m
  γ_mem : 1 ≤ γ ∧ γ ≤ 1.1 ^ m
  small : (7 * γ * m ^ (3 / 2 : ℝ)) ^ (n / m : ℝ) ≤ 0.2 * √m
  wf : C.WellFormed
  solves : ∀ x, (bitsOf x).length ≤ (m + (bitsOf γ).length + 2) ^ f → (GapSVP (m + 1) γ).IsInstance x →
    2 / 3 ≤ (GapSVP (m + 1) γ).wins x (T x)

/-- The hypotheses of Proposition 22.2 on the numbers; `B` is a basis of a lattice of rank `r` in `ℚ^n`. -/
structure ShortNumbers (I : Lwe) (n r : ℕ) (B : RatMatrix n r) (ε ε₁ ϱ : ℚ) : Prop where
  two_le : 2 ≤ n
  m_pos : 1 ≤ I.m
  q_ge : 2 ≤ I.q
  α_mem : 0 < I.α ∧ I.α < 1
  δ_mem : 0 < I.δ ∧ I.δ ≤ 1
  rate : 2 * √n ≤ I.α * I.q
  ε_mem : 0 < ε ∧ ε ≤ 3 / 8 * I.δ / (2 * 10 ^ 5 * n ^ 3 * I.m * log (√2 * (2 * √(log (4 * I.m / (I.δ * I.α)))) / I.α))
  ε₁_mem : 0 < ε₁ ∧ ε₁ < 1
  rank : 1 ≤ r ∧ r ≤ I.k
  basis : HasIndependentColumns B
  ϱ_pos : 0 < ϱ

/-- The outputs that Proposition 22.2 (a) allows. -/
@[expose] def ShortAllowed (I : Lwe) {r : ℕ} (B : RatMatrix n r) (ε ϱ : ℚ) (y : (Fin r → RatVector n) ⊕ RatVector n) :
    Prop :=
  y.elim (fun v => AreIndependentLatticeVectors B v ∧ ∀ i, ‖toSpace (v i)‖ ≤ 2 * n * ϱ / I.α) fun a =>
    a ≠ 0 ∧ toSpace a ∈ span ℝ (latticeOf B : Set (EuclideanSpace ℝ (Fin n))) ∧
    ∀ w ∈ span ℝ (smoothTerm ε (latticeOf B) (ϱ / 2) : Set (EuclideanSpace ℝ (Fin n))),
      |inner ℝ (toSpace a) w| ≤ 1 / (8 * n) * ‖toSpace a‖ * ‖w‖

/-- The hypotheses of Proposition 22.2 (b): the circuit is arbitrary, with an input register that holds the samples. -/
structure Rough (c : ℕ) (I : Lwe) {r : ℕ} (B : RatMatrix n r) (ε ϱ : ℚ) (C : QuantumCircuit G) : Prop where
  /-- "whose input consists of `m` elements of `ℤ_q^k × ℝ/ℤ`": it has a qubit for each of the `m k` residues and `p`
  more -/
  fit : I.m * I.k + I.p ≤ C.inputQubits
  large : c * log (logb 2 (4 + maxGramSchmidtNorm (fun j => toSpace (B.col j)) / ϱ) / ε) ≤ n
  rough : ¬Euclid.IsSmooth ε (√(2 * n) * ϱ / I.α) (latticeOf B)

/-- Proposition 22.2 (b): an output of the first kind has probability at most `8^(-n)`. -/
@[expose] def RarelyVectors (n r : ℕ) (μ : PMF (Option ((Fin r → RatVector n) ⊕ RatVector n))) : Prop :=
  μ.prob {o | ∃ v, o = some (.inl v)} ≤ 8⁻¹ ^ n

end

/-! ## Problem 23.2 -/

variable {d r : ℕ}

/-- The point with the coefficients `x` in the dual basis `(b_j^*)`. -/
@[expose] noncomputable def dualPt (B : RatMatrix d r) (x : Fin r → ℚ) : EuclideanSpace ℝ (Fin d) :=
  toSpace ((B * (Bᵀ * B)⁻¹) *ᵥ x)

/-- P02 Problem 23.2, the instances. The points of `R⁻¹ X^*`, `R = 2^l`, are given by their coefficients in the basis
`R⁻¹ (b_j^*)`; for `e ∼ D_(R⁻¹ X^*, s)` the oracle returns `e` on the input `e + X^*` with probability at least
`0.997`. -/
structure Decodes (B : RatMatrix d r) (s : ℚ) (l : ℕ) (𝒪 : RandomFunction (Fin r → ZMod (2 ^ l)) fun _ => Fin r → ℤ) :
    Prop where
  basis : HasIndependentColumns B
  pos : 0 < s
  fine : ∀ j, 6 * √r * ‖dualPt B (Pi.single j 1)‖ / s ≤ 2 ^ l
  succ : 0.997 ≤
    (∑' e : Fin r → ℤ, gaussianWeight s (dualPt B fun j => e j / 2 ^ l) * (𝒪 (fun j => e j) (some e)).toReal) /
    ∑' e : Fin r → ℤ, gaussianWeight s (dualPt B fun j => e j / 2 ^ l)

/-- The solutions of Problem 23.2 for `g = c √r`, where `r` is the rank. -/
@[expose]
def ShortWithin (B : RatMatrix d r) (s : ℚ) (c : ℕ) (v : Fin r → RatVector d) : Prop :=
  AreIndependentLatticeVectors B v ∧ ∀ i, ‖toSpace (v i)‖ ≤ c * √r / s

/-- The classical polynomial-time algorithm `P` solves Problem 23.2 for `g = c √r` with probability `2/3` if the
randomized algorithm is given as an oracle. -/
@[expose] def SolvesShort (P : PolyOracleProgram) (c : ℕ) : Prop := ∀ (d r) (B : RatMatrix d r) (s : ℚ) (l) (𝒪),
  Decodes B s l 𝒪 → P.Runs 0 (d, r, B, s, 2 ^ l) 𝒪.spec ⊤ ⊤ (Likely (2 / 3) (ShortWithin B s c))

/-- `r` linearly independent vectors of norm at most `√(2r) / s`. -/
@[expose]
def ShortVectors (B : RatMatrix d r) (s : ℚ) (v : Fin r → RatVector d) : Prop :=
  AreIndependentLatticeVectors B v ∧ ∀ i, ‖toSpace (v i)‖ ≤ √(2 * r) / s

/-- P02 Section 18; nothing is assumed. The vectors of Theorem C, ordered by their norms, solve the successive minima
problem and SIVP, and the first one solves SVP, within `c n √(lg (n m ln (2/α) / δ)) / α`. That they approximate the
filtration by minima within this factor is a part of `SpansAll`, the conclusion of Theorem C. -/
@[expose] def SpansSolve (c : ℕ) : Prop := ∀ (n) (I : Lwe) (B : RatMatrix n n) (v : Fin n → RatVector n),
  I.Numbers n → HasIndependentColumns B → SpansAll I c B v →
    let γ := c * n * √(logb 2 (n * I.m * log (2 / I.α) / I.δ)) / I.α
  ∀ σ : Equiv.Perm (Fin n), (Monotone fun i => ‖toSpace (v (σ i))‖) →
    (SMP n γ).IsSolution B (v ∘ σ) ∧ (SIVP n γ).IsSolution B (v ∘ σ) ∧ ∀ i, i.1 = 0 → (SVP n γ).IsSolution B (v (σ i))

end QL.P02.End
