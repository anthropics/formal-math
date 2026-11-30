/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Text.Three.Algorithms
public import QLStatement.P02.Lemmas.Three.Decoder
public import QLStatement.Base.Tie.Given.Made
public import QLStatement.Base.Model.Unreadable

/-! TRUSTED. Paper 2, Lemma 20.3 (Lemma 3.3 of paper 3) with Proposition B.2 for it, and Lemma 23.3: distinguishers that
are constructed from a given circuit with quantum advice and run it once. -/

public section

namespace QL.P02

open Crypto Common Matrix Real

/-! ## Tests that run the given circuit once -/

/-- The state `σ` on the qubits `reg`; the other qubits are in the state `|0⟩`. -/
@[expose] noncomputable def placedOn {w n : ℕ} (reg : Fin w → Fin n) (σ : QState w) : QState n :=
  let lay (u : BitVec w) : BitVec n := .ofFnLE (Function.extend reg (u[·]) fun _ => false)
  ∑ u, ∑ v, Matrix.single (lay u) (lay v) (σ u v)

/-- The circuit `D` is the test `τ`, which runs `V` once: a template with one call, which carries out `τ` for every
circuit with as many input and output qubits as `V`, is written out with a copy of `V` on the qubits `reg`. The advice
of `D` is the advice `σ` of `V` on these qubits, and `Φ σ` holds of `D` with it. -/
@[expose] def RunsOnce {G : Type} [Gates G] [Gates.Matrices G] {k m q p : ℕ} (τ : ℕ → Query k m q p → Alg runsSig Bool)
    (V D : QuantumCircuit G) (Φ : V.State → (RandomFunction (Query k m q p) fun _ => Bool) → Prop) : Prop :=
  ∃ (S : Template G) (reg : Fin V.otherQubits → Fin D.otherQubits),
    D.WellFormed ∧ S.WellFormed V.inputQubits V.outputQubits ∧ Chained S 1 ∧ reg.Injective ∧
    (∃ Z inv place, (∀ r i, place r (V.inputQubits + V.outputQubits + i.1) = D.inputQubits + D.outputQubits + reg i) ∧
      P03.CopiedAt S V D Z inv place) ∧
    (∀ V' : QuantumCircuit G, V'.WellFormed → V'.inputQubits = V.inputQubits → V'.outputQubits = V.outputQubits →
      S.Builds V' (testOf τ) D.inputQubits D.outputQubits) ∧
    ∀ σ : V.State, ∃ ρ : D.State, ρ.1 = placedOn reg σ.1 ∧ Φ σ (D.deciderWithState ρ)

/-- A deterministic program and the exponent of its running time. -/
abbrev PolyProg : Type 1 := Prog Empty Empty × ℕ

variable (𝒢 : GateSet)

/-- From `x i` and a circuit `V` the program `M` computes, in polynomial time, a circuit `D` with `P i V D`. -/
@[expose] def Constructs (M : PolyProg) {ι α : Type} [Enc α] (x : ι → α)
    (P : ι → QuantumCircuit 𝒢.Gate → QuantumCircuit 𝒢.Gate → Prop) : Prop :=
  ∃ D : ι × QuantumCircuit 𝒢.Gate → QuantumCircuit 𝒢.Gate,
    FPBy M.1 M.2 (fun z : ι × QuantumCircuit 𝒢.Gate => (x z.1, z.2)) D ∧ ∀ i V, V.WellFormed → P i V (D (i, V))

/-! ## Lemma 20.3 -/

/-- The numbers of Lemma 20.3, with `m' = m + N`. The solver reads `p` binary digits and the distinguisher `p₀`, as in
Appendix B.2, (v). -/
structure SolverCase : Type where
  (k m N q p p₀ : ℕ)
  (α δ : ℝ)
  k_pos : 1 ≤ k
  m_pos : 1 ≤ m
  q_ge : 2 ≤ q
  α_mem : 0 < α ∧ α < 1
  δ_mem : 0 < δ ∧ δ ≤ 1
  le_N : solverC * log (2 / δ) ≤ N
  digits : p ≤ p₀ ∧ 10 ^ 6 / α ≤ 2 ^ p₀

namespace SolverCase

variable (x : SolverCase)

instance : NeZero x.q := ⟨(zero_lt_two.trans_le x.q_ge).ne'⟩

/-- What the programs are given, besides what they are told of `α`. -/
@[expose] def numbers : List Unit × List Unit × List Unit × List Unit × ℕ :=
  (unary x.k, unary x.m, unary x.N, unary x.p, x.q)

/-- `t` consists of the number `l` and a rational approximation of the threshold `κ/2` as in Appendix B.2, (v). -/
@[expose] def Told (t : ℕ × ℚ) : Prop :=
  t.1 = ⌈1 / (2 * x.α)⌉₊ ∧ |t.2 - exp (-π * t.1 ^ 2 * x.α ^ 2) / 2| ≤ 1 / 10 ^ 4

/-- The last `N` samples and the output of the solver. -/
abbrev Compared : Type := Query x.k x.N x.q x.p₀ × (Fin x.k → ZMod x.q)

variable {𝒢} in
/-- `D` is the distinguisher of the proof, with the comparison `test`. If `V` is a `δ`-solver for `LWE_(k,m,q,α)`, then
`D` is a `0.8 δ`-distinguisher for `LWE_(k,m',q,α)`. -/
@[expose] def Distinguisher (test : x.Compared → Bool) (V D : QuantumCircuit 𝒢.Gate) : Prop :=
  RunsOnce (fun a (y : Query x.k (x.m + x.N) x.q x.p₀) => runSolver a x.p test.curry y) V D fun σ T =>
    x.δ ≤ (V.solverWithState σ).finds (uniformLaw _) (lweTorusAt (k := x.k) x.m x.q x.p x.α) →
      0.8 * x.δ ≤ |T.signedAdvantage (lweTorus x.k (x.m + x.N) x.q x.p₀ x.α) (uniformLaw _)|

end SolverCase

section
variable {ι β : Type} [Enc β] (x : ι → SolverCase) (told : ι → β)

/-- The comparisons are allowed by Appendix B.2, (v), and the program `W` computes them in polynomial time. -/
@[expose] def Compares (W : PolyProg) (test : ∀ i, (x i).Compared → Bool) : Prop :=
  (∀ i, ChangeCos (x i).α (test i).curry) ∧ FPBy W.1 W.2
    (fun z : Σ i, (x i).Compared => (((x z.1).numbers, unary (x z.1).p₀, told z.1), z.2)) fun z => test z.1 z.2

/-- From the numbers, `told i` and a solver, `M` computes a distinguisher that compares as Appendix B.2, (v), allows. -/
@[expose] def Distinguishers (M : PolyProg) : Prop :=
  ∃ test : ∀ i, (x i).Compared → Bool, (∀ i, ChangeCos (x i).α (test i).curry) ∧
    Constructs 𝒢 M (fun i => ((x i).numbers, told i)) fun i => (x i).Distinguisher (test i)

end

/-- P02 Lemma 20.3; P03 Lemma 3.3; with `C = 20000`; nothing is assumed. -/
structure FromSolver (M M' : PolyProg) : Prop where
  /-- A rational `α` is given; the distinguisher reads the number of digits that Definition 20.1 names. -/
  rational : Distinguishers 𝒢 (fun z : {z : SolverCase × ℚ // z.1.α = z.2 ∧
    z.1.p₀ = digitsOf (10 ^ 6) (z.1.m + z.1.N) z.2 z.1.p} => z.1.1) (·.1.2) M
  /-- For real `α` the number of digits, `l` and the threshold are given. -/
  real : Distinguishers 𝒢 (fun z : {z : SolverCase × ℕ × ℚ // z.1.Told z.2} => z.1.1)
    (fun z => (unary z.1.1.p₀, z.1.2)) M'

/-- P02 Proposition B.2, for Lemma 20.3; nothing is assumed. The lemma holds for every number `p₀` of digits and every
comparison that (v) allows, whatever the programs are told of `α`; such comparisons exist. -/
structure AnyComparison (M : PolyProg → PolyProg) : Prop where
  holds : ∀ W {ι β : Type} [Enc β] (x : ι → SolverCase) (told : ι → β) test, Compares x told W test →
    Constructs 𝒢 (M W) (fun i => ((x i).numbers, unary (x i).p₀, told i)) fun i => (x i).Distinguisher (test i)
  exists_choice : ∃ W test, Compares (fun z : {z : SolverCase × ℕ × ℚ // z.1.Told z.2} => z.1.1) (·.1.2) W test

/-! ## Lemma 23.3 -/

/-- The hypotheses of Lemma 23.3 on the numbers. -/
structure GapNumbers (n m q : ℕ) (γ : ℚ) (α : ℝ) : Prop where
  prime : q.Prime
  n_pos : 1 ≤ n
  le_m : max n 50 ≤ m
  small : (q : ℝ) ^ (n / m : ℝ) ≤ 0.2 * √m
  big : (m : ℝ) ^ (3 / 2 : ℝ) ≤ q
  γ_mem : 1 ≤ γ ∧ γ ≤ 1.1 ^ m
  α_pos : 0 < α
  α_le : α ≤ 1 / (1.5 * γ * √m)

section
variable {n m q p : ℕ} (γ : ℚ) (b : Query n m q p → RatMatrix (m + 1) (m + 1))

/-- `b y` is a basis of `Λ'`. -/
@[expose] def GapBases : Prop := ∀ y, HasIndependentColumns (b y) ∧ latticeOf (b y) = latL (gapGens γ y)

/-- `G` solves `GapSVP_γ` on the instances that occur. -/
@[expose] def SolvesGap (G : RandomFunction (RatMatrix (m + 1) (m + 1) × ℚ) fun _ => Bool) : Prop :=
  ∀ y, (GapSVP (m + 1) γ).IsInstance (b y, 0.98 / γ) →
    2 / 3 ≤ (GapSVP (m + 1) γ).wins (b y, 0.98 / γ) (G (b y, 0.98 / γ))

end

/-- The numbers of Lemma 23.3; the numbers `bᵢ` have `p` binary digits. -/
structure GapCase : Type where
  (n m q p : ℕ)
  γ : ℚ
  α : ℝ
  holds : GapNumbers n m q γ α
  digits : 200 * m / α ≤ 2 ^ p

namespace GapCase

variable (x : GapCase)

instance : NeZero x.q := ⟨x.holds.prime.ne_zero⟩

/-- What the programs are given. -/
@[expose] def numbers : List Unit × List Unit × List Unit × ℕ × ℚ := (unary x.n, unary x.m, unary x.p, x.q, x.γ)

/-- The inputs of the distinguisher. -/
abbrev In : Type := Query x.n x.m x.q x.p

variable {𝒢} in
/-- `D` computes the basis `b y`, runs `V` on it and on `0.98/γ`, and accepts if the answer is yes. If `V` solves
`GapSVP_γ`, then `D` is a `1/4`-distinguisher for `LWE_(n,m,q,α)`. -/
@[expose] def Distinguisher (b : x.In → RatMatrix (x.m + 1) (x.m + 1)) (V D : QuantumCircuit 𝒢.Gate) : Prop :=
  RunsOnce (fun a y => runTest a (b y, 0.98 / x.γ)) V D fun σ T =>
    SolvesGap x.γ b (V.deciderWithState σ) → 1 / 4 ≤ |T.signedAdvantage (lweTorus x.n x.m x.q x.p x.α) (uniformLaw _)|

end GapCase

/-- The program `W` computes bases of the lattices `Λ'` in polynomial time. -/
@[expose] def FindsBases (W : PolyProg) (b : ∀ x : GapCase, x.In → RatMatrix (x.m + 1) (x.m + 1)) : Prop :=
  (∀ x, GapBases x.γ (b x)) ∧ FPBy W.1 W.2 (fun z : Σ x : GapCase, x.In => (z.1.numbers, z.2)) fun z => b z.1 z.2

/-- LEMMA 23.3 (P02); nothing is assumed. It holds for every method to compute the basis, and `W₀` computes the basis
that Corollary 18.2 uses. -/
structure FromGapSolver (M : PolyProg → PolyProg) (W₀ : PolyProg) : Prop where
  holds : ∀ W b, FindsBases W b → Constructs 𝒢 (M W) GapCase.numbers fun x => x.Distinguisher (b x)
  basis : FindsBases W₀ fun x => gapBasis x.γ

end QL.P02
