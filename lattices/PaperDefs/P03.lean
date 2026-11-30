/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import PaperDefs.Common.Lattices
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Module.ZLattice.Basic

/-! # Paper 3: A converse of the dual attack, and a quantum equivalence of SIVP and LWE at small noise rates

**What the paper proves.**
* Theorem A. From a circuit that tells Gaussian noise of width `τ` modulo a lattice of rank `n` from uniform points, a
  quantum algorithm finds a nonzero dual vector of norm `Õ(√n)/τ`; conversely, one of norm `O(√(log n))/τ` yields such
  a circuit (`Abstract_converse`).
* `Abstract_Regev`. The IND-CPA security of Regev's cryptosystem rests on search CVP within `Õ(n^(3/2))`.
* Theorem B. SIVP within `Õ(n^(5/4)) α^(-1/2)` reduces quantumly to LWE with dimension `k`, noise rate `α` and modulus
  `q = 2^l ≥ Õ(n^(5/2))/α`, in the ranks `n` up to about `2 k l / log (n^(5/2)/α)`.
* Theorem C. A solution of SIVP for `Λ^⊥(A)` reveals the secret of LWE.
* Theorem 20.1. For small noise rates LWE is equivalent to SIVP within `2^((1 ± ε) ϑ n)` in the ranks of the order of
  `k log q / log (1/α)`, where `2^ϑ` is the root Hermite factor of the basic dual attack.
* Corollary 18.9. SIVP within `O(n √γ)` in rank `n` reduces quantumly to `SVP_γ` in rank `n + 1`.
* `Abstract_exponents`. No polynomial-time black-box reduction to rank `n + O(1)` lowers the exponent `2` or `1/2` of
  `γ` between SVP and SIVP by a constant for all `γ ∈ [poly(n), 2^n]`, unless both are solved within polynomial
  factors in quantum time `n^O(log n)`. Theorem 21.2 and Corollary 21.3: the same for reductions that are linear in the
  number of gates.

**What is assumed.** Nothing. The given solvers and distinguishers are circuits without quantum advice over a finite set
of gates as in Section 2.1; there is such a set (`StandardGatesExist`). In the last item the reductions are the
hypotheses of the theorems.

**Conventions.** An algorithm that uses a circuit coherently is a classical program that writes circuits with copies of
it, as in Section 2.1. A call, a test of the work register and an exchange of two such registers count as one step; each
takes a number of gates linear in the size of the circuit. Theorem A and Corollary 5.2 also have a program on the
machine, and Corollary 12.1 and `Abstract_Regev` are stated for programs on the machine. The number `u` that a program
is told, or that enters the bound for its time, is a formula in the given numbers that each statement names. A program
that uses a circuit for LWE is also given the number `p` of digits and the bit `solver`. In the comments `log` is
`log₂`, as in the paper, and `ln` is Lean's `log`. The names `τ2`, `α2` stand for the rational numbers `τ²`, `α²`.

**Where things are.** The definitions stand below and in `Common`. `PaperDetails/P03` has the steps of the proofs
(Theorems 7.3, 10.3, 16.3 and 18.6), Propositions 13.2 and 13.3, remarks, further forms from the abstract and the
Overview, and the forms `X_detailed`, which name the algorithms or add programs on the machine. The results of
Sections 1 to 4 are quoted from paper 2. For the differences from the printed text see `docs/departures.md`. -/

@[expose] public section

/-! ## Quantum algorithms that use a circuit

Programs on the machine, which are given the circuit, and classical programs that are not given the circuit and write
circuits with copies of it, as in Section 2.1. -/

namespace QL.P03

open QL.Common Crypto Real

/-! ### Programs on the machine -/

section
variable {𝒢 : GateSet} {X I : Type} {O : I → Type} [Enc X] [Enc I] [∀ x, Enc (O x)]

/-- On the input `x` the quantum program halts within `(|x| + u + 2)^e` steps, and its output is `good` with probability
at least `p`. The program is not told `u`. -/
def FindsInTime {Y : Type} [Enc Y] (P : Prog Empty Empty) (e u : ℕ) (x : X) (good : Y → Prop) (p : ℝ) : Prop :=
  QuantumTime P x ((bitSize x + u + 2) ^ e : ℕ) good p

/-- In the time of `FindsInTime` the program solves `A` in rank `n` with probability `1 - 2^(-n)`; `input x` contains
the instance. -/
def SolvesInTime (P : Prog Empty Empty) (e u : ℕ) (input : I → X) (A : Search I O) (n : ℕ) : Prop :=
  ∀ x, A.IsInstance x → FindsInTime P e u (input x) (A.IsSolution x) (1 - 2⁻¹ ^ n)

/-- The circuit solves the instances of `A` of bit length at most `b` with probability at least `2/3`. -/
def IsSolverUpToLength (V : QuantumCircuit 𝒢.Gate) (A : Search I O) (b : ℕ) : Prop :=
  V.WellFormed ∧ ∀ x, A.IsInstance x → bitSize x ≤ b → 2 / 3 ≤ A.wins x (V.solver x)

end

/-! ### Coherent calls -/

/-- Part 1: a quantum algorithm in two forms. `R` is not given the circuit and writes circuits with copies of it, as in
the paper; `P` is a program on the machine that is given the circuit; `e` is the degree of the polynomials. -/
structure TwoForms : Type 1 where
  R : PolyOracleProgram
  P : Prog Empty Empty
  e : ℕ

/-- The input `x` with the numbers of input and output qubits of `V`, in unary. -/
abbrev withWidths {𝒢 : GateSet} {X : Type} (x : X) (V : QuantumCircuit 𝒢.Gate) : X × List Unit × List Unit :=
  (x, unary V.inputQubits, unary V.outputQubits)

section
variable {𝒢 : GateSet} {X Y I : Type} {O : I → Type} [Enc X] [Enc Y] [Enc I] [∀ x, Enc (O x)]

/-- Both forms find a `good` output with probability `p`. Given `x`, `R` makes at most `Q` coherent calls to `D` with
circuits of size at most `N (|x| + 2)^e` in all. Given `(x, D)`, `P` halts within `N (|D| + 1)` times a polynomial in
`|x|` and `log |D|` steps; the logarithm pays for the numbers of qubits and for the words that replace the gates of
`D`. -/
def TwoForms.FindsInLinearTime (A : TwoForms) (N : ℕ) (x : X) (D : QuantumCircuit 𝒢.Gate) (Q : ℝ) (good : Y → Prop)
    (p : ℝ) : Prop :=
  A.R.Coherent 0 x D ⌊Q⌋₊ (N * (bitSize x + 2) ^ A.e) (fun μ => p ≤ μ.prob {o | ∃ y ∈ o, good y}) 𝒢.Gate ∧
    QuantumTime A.P (x, D) (N * (D.size + 1) * (bitSize x + (D.size + 1).log2 + 2) ^ A.e : ℕ) good p

variable (R : PolyOracleProgram) (e u : ℕ)

/-- Part 2. Told `u` and given `y`, that is, `x` and the widths of `V`, the program makes at most `Q` coherent calls to
`V` with circuits of size at most `(|y| + u + 2)^e` in all, and the law of its output satisfies `Φ`. A copy of `V`, a
test of its work register for `|0⟩` and an exchange of two such registers count as one step each; written out, each is
linear in the size of `V`, so that the running time is polynomial in `u`, `|x|` and the size of `V`. -/
def Calls (x : X) (V : QuantumCircuit 𝒢.Gate) (Q : ℝ) (Φ : PMF (Option Y) → Prop) : Prop :=
  let y := withWidths x V
  R.Coherent u y V ⌊Q⌋₊ ((bitSize y + u + 2) ^ e) Φ 𝒢.Gate

/-- The algorithm solves `S` in rank `n` with probability `1 - 2^(-n)`. -/
def SolvesByCalls (given : X) (V : QuantumCircuit 𝒢.Gate) (Q : ℝ) (S : Search I O) (n : ℕ) : Prop :=
  ∀ x, S.IsInstance x → Calls R e u (given, x) V Q (1 - 2⁻¹ ^ n ≤ S.wins x ·)

/-- The algorithm is a `1/2`-solver for `LWE_(k,m,q,α)` for every number `p ≥ log (C m/α)` of binary digits; `W x` is
the law of its output on the samples `x`. -/
def SolvesLWEByCalls (given : X) (V : QuantumCircuit 𝒢.Gate) (Q : ℝ) (C k m q : ℕ) (α : ℝ) : Prop :=
  ∀ (p : ℕ) [NeZero q], logb 2 (C * m / α) ≤ p →
  ∃ W : RandomFunction (Samples (ZMod q) (ZMod (2 ^ p)) m k) fun _ => Fin k → ZMod q,
    (∀ x, Calls R e u (given, x) V Q (· = W x)) ∧ 1 / 2 ≤ W.finds (uniformLaw _) (lweTorusAt m q p α)

end

end QL.P03

/-! ## Distinguishers

Gaussian noise modulo a lattice, LWE, Regev's cryptosystem, and the circuits that tell such distributions from
others. -/

namespace QL.P03

open QL.Common Matrix MeasureTheory

section
variable {𝒢 : GateSet} {n m q : ℕ}

/-! ### Circuits as distinguishers -/

/-- `D` has `a` input bits and one output bit. -/
def IsDistinguisher (D : QuantumCircuit 𝒢.Gate) (a : ℕ) : Prop := D.WellFormed ∧ D.inputQubits = a ∧ D.outputQubits = 1

/-- The law of the first output bit of `D` on the input `x`, written as `bits x`. -/
noncomputable def circuitAnswer {Y : Type} (D : QuantumCircuit 𝒢.Gate) (bits : Y → List Bool) (x : Y) : PMF Bool :=
  (D.law fun i => (bits x).getD i false).map fun y => (List.ofFn y).headD false

/-- The advantage of `D` in distinguishing `μ` from `ν`, when `x` is written as `bits x`. -/
noncomputable def circuitAdvantage {Y : Type} (D : QuantumCircuit 𝒢.Gate) (bits : Y → List Bool) (μ ν : PMF Y) : ℝ :=
  Cryptography.testAdvantage (circuitAnswer D bits) μ ν

/-- A vector modulo `N`, each entry with `w` binary digits, the lowest first. -/
def digits {N : ℕ} (w : ℕ) (y : Fin n → ZMod N) : List Bool :=
  List.ofFn fun i : Fin (n * w) => (y i.divNat).val.testBit i.modNat

/-! ### The distributions of Part 1 -/

/-- Gaussian noise `z` of width `τ` modulo `L = B ℤⁿ`: the coordinates of `B⁻¹ z`, rounded to multiples of `2^(-p)`. -/
noncomputable def noiseModLattice (B : RatMatrix n n) (p : ℕ) (τ : ℝ) : PMF (Fin n → ZMod (2 ^ p)) :=
  ((Measure.pi fun _ : Fin n => realGaussian τ).map fun z i =>
    ((round (2 ^ p * ((B⁻¹.map (↑) : Matrix _ _ ℝ) *ᵥ z) i) : ℤ) : ZMod (2 ^ p))).toPMF

/-- `A s + e` in `(g⁻¹ℤ/qℤ)^m`, held as `g (A s + e)`: `s` is uniform, `e` is Gaussian of width `α q`, rounded to
multiples of `1/g`. -/
noncomputable def roundedLWE (q g : ℕ) [NeZero q] (α : ℝ) (A : Matrix (Fin m) (Fin n) ℤ) : PMF (Fin m → ZMod (g * q)) :=
  (uniformLaw (Fin n → ZMod q)).bind fun s => (iid (floorLaw (g * (α * q)) (1 / 2)) m).map fun e i =>
    ((g * (A *ᵥ fun j => ((s j).val : ℤ)) i + e i : ℤ) : ZMod (g * q))

/-- Pairs `(𝐀, 𝐛)`, with `𝐛` held modulo `N`. -/
abbrev PublicKey (n m q N : ℕ) : Type := Matrix (Fin n) (Fin m) (ZMod q) × (Fin m → ZMod N)

/-- `(𝐀, 𝐀ᵀ 𝐬 + e)` with uniform `𝐀`. -/
noncomputable def publicKeyLaw (n m q g : ℕ) [NeZero q] (α : ℝ) : PMF (PublicKey n m q (g * q)) :=
  (uniformLaw (Matrix (Fin n) (Fin m) (ZMod q))).bind fun A =>
    (roundedLWE q g α (.of fun i j => (A j i).val)).map (A, ·)

/-- The rows of `𝐀`, then `𝐛`. -/
def publicKeyDigits {N : ℕ} (k : PublicKey n m q N) : List Bool :=
  (List.ofFn fun i => digits (Nat.clog 2 q) (k.1 i)).flatten ++ digits (Nat.clog 2 N) k.2

/-- A public key of Regev's cryptosystem and the encryption `(𝐀 𝐫, ⟨𝐛, 𝐫⟩ + μ ⌊q/2⌋)` of `μ`, `𝐫 ∈ {0,1}^m` uniform. -/
noncomputable def encryptionLaw (n m q : ℕ) [NeZero q] (α : ℝ) (μ : Bool) :
    PMF (PublicKey n m q q × (Fin n → ZMod q) × ZMod q) :=
  (lweColumns n m q (floorLaw (α * q) (1 / 2))).bind fun k => (uniformLaw (Fin m → Bool)).map fun r =>
    (k, k.1 *ᵥ (fun i => (r i).toNat), (k.2 ⬝ᵥ fun i => (r i).toNat) + (μ.toNat * (q / 2) : ℕ))

/-- `D` tells the pairs `(𝐀, 𝐀ᵀ 𝐬 + e)` from uniform pairs with advantage at least `δ`. -/
def BreaksDecisionLWE (D : QuantumCircuit 𝒢.Gate) (n m q g : ℕ) [NeZero q] [NeZero g] (α δ : ℝ) : Prop :=
  IsDistinguisher D (n * (m * Nat.clog 2 q) + m * Nat.clog 2 (g * q)) ∧
    δ ≤ circuitAdvantage D publicKeyDigits (publicKeyLaw n m q g α) (uniformLaw _)

/-- `D` tells encryptions of `0` from encryptions of `1` with advantage at least `δ`. -/
def BreaksEncryption (D : QuantumCircuit 𝒢.Gate) (n m q : ℕ) [NeZero q] (α δ : ℝ) : Prop :=
  let w := Nat.clog 2 q
  IsDistinguisher D ((n * m + m + n + 1) * w) ∧ δ ≤ circuitAdvantage D
    (fun v => publicKeyDigits v.1 ++ digits w v.2.1 ++ digits w ![v.2.2])
    (encryptionLaw n m q α false) (encryptionLaw n m q α true)

end

/-! ### LWE in Part 2 -/

/-- `V` is a `δ`-solver (if `solver`) or a `δ`-distinguisher for `LWE_(k,m,q,α)` that reads `p` binary digits, where
`k, m ≥ 1`, `q ≥ 2`, `α ∈ (0, 1)` and `δ ∈ (0, 1]` (Definition 3.1). -/
def AttacksLWE {𝒢 : GateSet} (V : QuantumCircuit 𝒢.Gate) (solver : Bool) (k m q p : ℕ) (α δ : ℚ) : Prop :=
  (1 ≤ k ∧ 1 ≤ m ∧ 2 ≤ q ∧ 0 < α ∧ α < 1 ∧ 0 < δ ∧ δ ≤ 1) ∧ ∃ _ : NeZero q, V.WellFormed ∧
    Common.AttacksLWE solver k m q p α δ V.law

end QL.P03

/-! ## Preprocessing

Short vectors of the dual lattice; what the two classical algorithms of Theorem 5.1 return. They see the
distinguisher through the law `a y` of its answer on a point of the grid `(2^(-p) ℤ/ℤ)ⁿ`, held as `y = 2^p x`. -/

namespace QL.P03

open QL.Common Matrix MeasureTheory Real
open Euclid (dual)

variable {n k p : ℕ}

/-- `d ∈ L* ∖ {0}` and `‖d‖ ≤ r`, for `L = B ℤ^n`. -/
def ShortDual (B : RatMatrix n n) (r : ℝ) (d : RatVector n) : Prop :=
  toSpace d ∈ dual (latticeOf B) ∧ d ≠ 0 ∧ ‖toSpace d‖ ≤ r

/-- The Fourier coefficient `â(d)` of the probability that the rounding of `B⁻¹ z` is accepted; here `z = B x` with `x`
uniform in `[0, 1)ⁿ`. -/
noncomputable def fourierCoefficient (B : RatMatrix n n) (a : (Fin n → ZMod (2 ^ p)) → PMF Bool) (d : RatVector n) :
    ℂ :=
  ∫ x in Set.univ.pi fun _ : Fin n => Set.Ico (0 : ℝ) 1,
    (a fun i => (round (2 ^ p * x i) : ℤ)).prob {true} *
      Complex.exp (-(2 * π * ((fun i => (d i : ℝ)) ⬝ᵥ (B.map (↑) : Matrix _ _ ℝ) *ᵥ x) : ℝ) * Complex.I)

/-- The columns `d_1, …, d_k` of `S` are a basis of a primitive sublattice `L'` of `L*`, the matrix `Γ` is positive
definite, and Theorem 5.1 (b) holds; `‖∑ x_i d_i‖_Γ² = xᵀ Γ x` and `det(L')² = det(Sᵀ S)`. -/
def IsDenseSublattice (B : RatMatrix n n) (a : (Fin n → ZMod (2 ^ p)) → PMF Bool) (τ δ κ : ℝ) (S : RatMatrix n k)
    (Γ : RatMatrix k k) : Prop :=
  let vector (x : Fin k → ℤ) : RatVector n := S *ᵥ fun j => x j
  let squaredNorm (x : Fin k → ℤ) : ℚ := (fun j => (x j : ℚ)) ⬝ᵥ Γ *ᵥ fun j => x j
  1 ≤ k ∧ HasIndependentColumns S ∧ IsSaturated (latticeOf S) (dual (latticeOf B)) ∧ Γ.PosDef ∧
    (∀ x, τ * ‖toSpace (vector x)‖ ≤ √(squaredNorm x)) ∧ Γ.det ≤ κ ^ (2 * k) ∧ (Sᵀ * S).det ≤ (κ / τ) ^ (2 * k) ∧
    δ / 2 ≤ ‖∑' x : {x : Fin k → ℤ // x ≠ 0}, fourierCoefficient B a (vector x) * exp (-π * squaredNorm x)‖

/-- Theorem 5.1 (c). Given the bit string `w`, `τ'² ≤ r²` and approximations within `2^(-h)` of the coordinates of
`λ + e`, which are any measurable function of this point, the program returns the integers `⟪λ, d_j⟫` for the columns
`d_j` of `S`, except with probability `10⁻⁴`, with at most `Q` runs; `failure x` bounds the probability of failure on
the input `x`. -/
def DecodesQuotient (P : PolyOracleProgram) (u Q : ℕ) (B : RatMatrix n n) (a : (Fin n → ZMod (2 ^ p)) → PMF Bool)
    (r : ℝ) (S : RatMatrix n k) (w : List Bool) (h : ℕ) : Prop :=
  ∀ τ'2 : ℚ, 0 < τ'2 → √τ'2 ≤ r → ∀ l ∈ latticeOf B, ∀ approximation : (Fin n → ℝ) → RatVector n,
    (∀ x, MeasurableSet (approximation ⁻¹' {x})) → (∀ z i, |approximation z i - z i| ≤ 2⁻¹ ^ h) →
    ∃ failure : RatVector n → ENNReal,
      (∀ x, P.Runs u (w, τ'2, x) (asOracle a) ⊤ Q fun μ : PMF (Option (Fin k → ℤ)) =>
        μ.toOuterMeasure {o | ¬∃ y ∈ o, ∀ j, (y j : ℝ) = inner ℝ l (toSpace (S.col j))} ≤ failure x) ∧
      ∫⁻ e, failure (approximation (l.ofLp + e)) ∂Measure.pi (fun _ => realGaussian √τ'2) ≤ .ofReal 1e-4

end QL.P03

/-! ## Section 21: the two kinds of reductions in the hypotheses, and the conclusion -/

namespace QL.P03

open QL.Common Crypto Real

/-- A black-box reduction. Either a program writes circuits with coherent calls to a solver `V` for the instances of
polynomial bit length, with polynomially many steps in all, and is not given `V`; or a classical polynomial-time program
uses an oracle. -/
def IsBlackBox (𝒢 : GateSet) {ι : Type} [Enc ι] {I I' : ι → Type} {O : ∀ i, I i → Type} {O' : ∀ i, I' i → Type}
    [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)] (dom : ι → Prop)
    (P : ∀ i, Search (I i) (O i)) (P' : ∀ i, Search (I' i) (O' i)) : Prop :=
  (∃ (R : PolyOracleProgram) (d : ℕ), ∀ i x (V : QuantumCircuit 𝒢.Gate), dom i → (P i).IsInstance x →
    IsSolverUpToLength V (P' i) ((bitSize (i, x) + 2) ^ d) → let y := withWidths (i, x) V; let T := (bitSize y + 2) ^ d
      R.Coherent 0 y V T T (2 / 3 ≤ (P i).wins x ·) 𝒢.Gate) ∨
  ∃ R : PolyOracleProgram, ∀ i, dom i → R.Reduces 0 i (P i) (P' i) (2 / 3)

/-- Definition 21.1, for the parameters `i` in `dom`: from a unitary circuit `V` that solves `P' i`, a deterministic
program computes one that solves `P i`. The number `b`, given in unary, is at least the bit length of `i`, and
`φ(b) = (b + 2)^d`. `V` solves the instances of bit length at most `φ(b)`, the result those of bit length at most `b`,
with at most `φ(b) (1 + |V|)` gates; the time is `φ(b) (s + 1) (log s + 2)^d` for the size `s` of `V`. -/
def IsLinearInGates (𝒢 : GateSet) {ι : Type} [Enc ι] {I I' : ι → Type} {O : ∀ i, I i → Type} {O' : ∀ i, I' i → Type}
    [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)] (dom : ι → Prop)
    (P : ∀ i, Search (I i) (O i)) (P' : ∀ i, Search (I' i) (O' i)) : Prop :=
  ∃ (M : Prog Empty Empty) (d : ℕ), ∀ i b (V : QuantumCircuit 𝒢.Gate), dom i → bitSize i ≤ b →
    V.Unitary ∧ IsSolverUpToLength V (P' i) ((b + 2) ^ d) →
    let T : ℕ := (b + 2) ^ d * (V.size + 1) * (V.size.log2 + 2) ^ d
    DeterministicTime M (i, unary b, V) T fun U : QuantumCircuit 𝒢.Gate =>
      (U.Unitary ∧ IsSolverUpToLength U (P i) b) ∧ U.gates.length ≤ (b + 2) ^ d * (1 + V.gates.length)

/-- The hypothesis of Theorem 21.2: a reduction from SIVP within `2^f` in rank `n` to SIVP within `2^f'` in rank
`n'`, for large `n'` and `c log n' ≤ f' ≤ ⌈n'/2⌉`, where `n` and `f` are computed from `(n', f')` in polynomial time,
`n'/c ≤ n ≤ c n'` and `f ≤ (1 - ε) (n/n') f' + c log n'`. -/
def ImprovesSIVP (𝒢 : GateSet) (ε c : ℝ) : Prop := ∃ (n₀ : ℕ) (n f : ℕ × ℕ → ℕ),
  let dom (i : ℕ × ℕ) := n₀ ≤ i.1 ∧ c * logb 2 i.1 ≤ i.2 ∧ i.2 ≤ (i.1 + 1) / 2
  FP (fun i : Subtype dom => i.1) (fun i => (n i, f i)) ∧
  (∀ i, dom i → i.1 / c ≤ n i ∧ n i ≤ c * i.1 ∧ f i ≤ (1 - ε) * (n i / i.1) * i.2 + c * logb 2 i.1) ∧
  IsLinearInGates 𝒢 dom (fun i => SIVP (n i) (2 ^ f i)) fun i => SIVP i.1 (2 ^ i.2)

/-- Quantum programs solve SIVP and SVP within `n^a` in time `n^O(log n)` times a polynomial in the bit length of the
input. -/
def QuasiPolynomialTime : Prop := ∃ (a : ℝ) (C : ℕ) (P₁ P₂ : Prog Empty Empty), ∀ n ≥ 1,
  let T (B : RatMatrix n n) : ℕ := n ^ (C * Nat.clog 2 n) * (bitSize B + 2) ^ C
  (∀ B, HasIndependentColumns B → QuantumTime P₁ B (T B) ((SIVP n (n ^ a)).IsSolution B) (2 / 3)) ∧
    ∀ B, HasIndependentColumns B → QuantumTime P₂ B (T B) ((SVP n (n ^ a)).IsSolution B) (2 / 3)

end QL.P03

namespace QL.P03

open QL.Common Crypto Matrix Real Filter
open Euclid (dual)

/-! ## Main theorems -/

/-- Theorem A. From a distinguisher `D` with advantage `δ` for Gaussian noise of width `τ` modulo `L = B ℤⁿ`, a quantum
algorithm finds a nonzero vector of `L*` of norm at most `C √n ln(2n/δ) / τ` with probability `1/2`, with at most
`C n⁷ δ⁻¹ ln³(2n/δ)` coherent calls, in time linear in `1/δ` and, up to a power of `log |D|`, in the size of `D`. The
bounds for the calls and the time hold for every distinguisher (`finds 0`). -/
def Theorem_A : Prop := ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ A : TwoForms,
  ∀ (n p : ℕ) (B : RatMatrix n n) (τ2 δ : ℚ) (D : QuantumCircuit 𝒢.Gate),
    1 ≤ n → HasIndependentColumns B → 0 < τ2 → 0 < δ → δ ≤ 1 → IsDistinguisher D (n * p) →
    let finds := A.FindsInLinearTime ⌈1 / δ⌉₊ (B, τ2, δ, unary p) D (C * n ^ 7 / δ * log (2 * n / δ) ^ 3)
      (ShortDual B (C * √n * log (2 * n / δ) / √τ2))
    finds 0 ∧ (δ ≤ circuitAdvantage D (digits p) (noiseModLattice B p √τ2) (uniformLaw _) → finds (1 / 2))

/-- The converse of Theorem A (abstract, Section 5.1). From `B`, a nonzero `d ∈ L*` and `p` in unary, a distinguisher
is computed in polynomial time. Its advantage at every width `τ` is `exp(-π τ² ‖d‖²) / 2` up to the rounding error
`(π ‖Bᵀ d‖₁ + 4) 2^(-p)`; it is inverse polynomial if `‖d‖ ≤ c √(ln n) / τ` and `p` is large enough. -/
def Abstract_converse : Prop :=
  ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ D : ∀ n, RatMatrix n n → RatVector n → ℕ → QuantumCircuit 𝒢.Gate,
  FP (fun z : Σ n, RatMatrix n n × RatVector n × ℕ => (z.2.1, z.2.2.1, unary z.2.2.2))
    (fun z => D z.1 z.2.1 z.2.2.1 z.2.2.2) ∧
  ∀ n (B : RatMatrix n n) (d : RatVector n) (p : ℕ),
    HasIndependentColumns B → toSpace d ∈ dual (latticeOf B) → d ≠ 0 →
    IsDistinguisher (D n B d p) (n * p) ∧ ∀ τ > (0 : ℝ),
      let advantage := circuitAdvantage (D n B d p) (digits p) (noiseModLattice B p τ) (uniformLaw _)
      let rounding := π * (∑ i, |(Bᵀ *ᵥ d) i| : ℚ) + 4
      |advantage - exp (-π * τ ^ 2 * ‖toSpace d‖ ^ 2) / 2| ≤ rounding * 2⁻¹ ^ p ∧
        ∀ c : ℝ, ‖toSpace d‖ ≤ c * √(log n) / τ → 4 * rounding * n ^ (π * c ^ 2) ≤ 2 ^ p →
          1 / (4 * n ^ (π * c ^ 2)) ≤ advantage

/-- The second result of the abstract, as Remark 12.3 states it. With Regev's parameters (`q` prime in `[n², 2n²]`,
`m = ⌈(1 + t)(n + 1) log q⌉`, `α = 1/(√n ⌈log n⌉²)`) and for large `n`, from a circuit that breaks the cryptosystem with
advantage `n^(-c)` a quantum program solves CVP in rank `n - 1` within `O(n^(3/2) ln⁴ n)`, with probability
`1 - 2^(-n)` and in polynomial time. It is also given `n`, `m`, `q` and, in unary, `c`. -/
def Abstract_Regev : Prop := ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ (P : Prog Empty Empty) (e : ℕ),
  ∀ (c : ℕ) (t : ℝ), 0 < t → ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [NeZero q] (D : QuantumCircuit 𝒢.Gate),
    let m := ⌈(1 + t) * (n + 1) * logb 2 q⌉₊
    let α2 : ℚ := 1 / (n * Nat.clog 2 n ^ 4)
    q.Prime → n ^ 2 ≤ q → q ≤ 2 * n ^ 2 → BreaksEncryption D n m q √α2 (1 / n ^ c) →
      SolvesInTime P e (n ^ C) (((n, m, q, unary c), D), ·) (CVP (n - 1) (C * n ^ (3 / 2 : ℝ) * log n ^ 4)) n

/-- Theorem B. From a `δ`-solver or a `δ`-distinguisher for LWE with a modulus `q = 2^l`, a quantum algorithm solves
SIVP in rank `n` within `C n^(5/4) √ℓ α^(-1/2)`, if `α q ≥ Q` and `n ≤ ξ (k l / log (Q/α) - C √n)`, where
`ℓ = ln (n m/δ)` and `Q = C n^(5/2) √(ℓ ln n)`. It makes at most `(n m/δ)^C` coherent calls. -/
def Theorem_B : Prop := ∀ ξ ∈ Set.Ico (1 : ℝ) 2, ∃ C ≥ (1 : ℕ), ∀ 𝒢 : GateSet, 𝒢.Standard →
  ∃ (R : PolyOracleProgram) (e : ℕ), ∀ (k m l p n : ℕ) (α δ : ℚ) (solver : Bool) (V : QuantumCircuit 𝒢.Gate),
    let q : ℕ := 2 ^ l; let ℓ := log (n * m / δ); let Q := C * n ^ (5 / 2 : ℝ) * √(ℓ * log n)
    2 ≤ n → Q ≤ α * q → n ≤ ξ * (k * l / logb 2 (Q / α) - C * √n) → AttacksLWE V solver k m q p α δ →
      SolvesByCalls R e (n + m + ⌈1 / δ⌉₊) (k, m, q, p, α, δ, solver) V ((n * m / δ) ^ C)
        (SIVP n (C * n ^ (5 / 4 : ℝ) * √ℓ * α ^ (-1 / 2 : ℝ))) n

/-- Theorem C. A classical polynomial-time algorithm is given `N` samples of LWE, truncated to `p ≥ log (C N/α)` digits,
and a solution `z` of `SIVP_γ` for `Λ^⊥(A)` whose law `Z A`, given the samples, depends on `A` only. It finds every
secret `s` except with probability `ε + 2^(-N/8)`, if `1/α ≥ C γ √(N ln (N/ε)) q^(k/N)`, `N ≥ C`, `k ≤ 3N/4`,
`q^(k/N) ≥ C √N` and `log q ≤ 2^N`. -/
def Theorem_C : Prop :=
  ∃ (C : ℝ) (secret : ∀ {N k q p : ℕ}, Samples (ZMod q) (ZMod (2 ^ p)) N k × (Fin N → RatVector N) → Fin k → ZMod q),
  let Input := Σ N k q p : ℕ, Samples (ZMod q) (ZMod (2 ^ p)) N k × (Fin N → RatVector N)
  FP (ι := {x : Input // 1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ 1 ≤ x.2.2.1}) (·.1.2.2.2.2) (fun x => secret x.1.2.2.2.2) ∧
  ∀ (N k q p : ℕ) [NeZero q] (α γ ε : ℝ), C ≤ N → 1 ≤ k → k ≤ (3 / 4 : ℝ) * N → 2 ≤ q → C * √N ≤ q ^ (k / N : ℝ) →
    logb 2 q ≤ 2 ^ N → 0 < α → 1 ≤ γ → 0 < ε → ε < 1 → C * γ * √(N * log (N / ε)) * q ^ (k / N : ℝ) ≤ 1 / α →
    logb 2 (C * N / α) ≤ p →
    ∀ (s : Fin k → ZMod q) (Z : Matrix (Fin k) (Fin N) (ZMod q) → PMF (Fin N → RatVector N)),
      (∀ A, ∀ z ∈ (Z A).support, IsSIVP γ (kernelLattice A) z) →
      1 - (ε + 2 ^ (-N / 8 : ℝ)) ≤ ((lweTorusAt N q p α s).bind fun x => (Z x.1ᵀ).map fun z => secret (x, z)).prob {s}

/-- The rank `N_* = 2 k log q / log (1/α)`. -/
noncomputable def criticalRank (k q : ℕ) (α : ℝ) : ℝ := 2 * k * logb 2 q / logb 2 (1 / α)

/-- `ϑ = log² (1/α) / (4 k log q)`; `2^ϑ` is the root Hermite factor of the basic dual attack. -/
noncomputable def hermiteExponent (k q : ℕ) (α : ℝ) : ℝ := logb 2 (1 / α) ^ 2 / (4 * k * logb 2 q)

/-- Theorem 20.1, the equivalence of the title. Let `q = 2^l`, `log (1/α) ≥ C log k` and
`log (1/α) + C log k ≤ l ≤ k^K`. In all ranks `n` between `N_*/K` and `K N_*`: (a) SIVP within `2^((1+ε) ϑ n)` from a
`δ`-solver or a `δ`-distinguisher for LWE with `m ≤ k^K` samples, `δ ≥ k^(-K)`; (b) a solver for LWE with `⌈N_*⌉`
samples from a solver for SIVP within `2^((1-ε) ϑ n)`; (c) a solver for LWE with parameters `(k', q', α')`,
`ϑ' ≥ (1+ε) ϑ`, and some number `m' ≤ 5 K N_*` of samples from a circuit as in (a). With `K + 1` for `K` and
`m = ⌈N_*⌉`, (a) and (b) concern the same problem (for `N_* ≤ m ≤ k^(K+1)`: `Equivalence_of_LWE_and_SIVP` in
`PaperDetails/P03`). `C₀` is the constant in the number of digits. Each algorithm calls the circuit at most `k^C` times
and runs in time polynomial in `k`, the bit lengths and the size of the circuit; in (b) the circuit need only be correct
on instances of bit length at most `k^C`. -/
def Theorem_20_1 : Prop := ∃ C₀ : ℕ, ∀ K ≥ (1 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard →
  ∃ (R₁ R₂ R₃ : PolyOracleProgram) (e : ℕ), ∀ (k m l n : ℕ) (α δ : ℚ),
    let q := 2 ^ l; let N := criticalRank k q α; let ϑ := hermiteExponent k q α; let ℓα := logb 2 (1 / α)
    2 ≤ k → 1 ≤ m → m ≤ (k : ℝ) ^ K → 0 < α → α < 1 → (k : ℝ) ^ (-K) ≤ δ → δ ≤ 1 → C * logb 2 k ≤ ℓα →
    ℓα + C * logb 2 k ≤ l → l ≤ (k : ℝ) ^ K → N / K ≤ n → n ≤ K * N →
    (∀ p solver (V : QuantumCircuit 𝒢.Gate), AttacksLWE V solver k m q p α δ →
      SolvesByCalls R₁ e k ((k, m, q, p, α, δ, solver), n) V (k ^ C) (SIVP n (2 ^ ((1 + ε) * ϑ * n))) n) ∧
    (∀ V : QuantumCircuit 𝒢.Gate, IsSolverUpToLength V (SIVP n (2 ^ ((1 - ε) * ϑ * n))) (k ^ C) →
      SolvesLWEByCalls R₂ e k (k, m, q, α, δ, n) V (k ^ C) C₀ k ⌈N⌉₊ q α) ∧
    ∀ (k' q' : ℕ) (α' : ℚ), let ℓα' := logb 2 (1 / α')
      1 ≤ k' → 2 ≤ q' → 0 < α' → α' < 1 → ℓα' ≤ logb 2 q' → logb 2 q' ≤ (k : ℝ) ^ K → ℓα / K ≤ ℓα' → ℓα' ≤ K * ℓα →
      (1 + ε) * ϑ ≤ hermiteExponent k' q' α' →
      ∃ m' : ℕ, m' ≤ 5 * K * N ∧ ∀ p solver (V : QuantumCircuit 𝒢.Gate), AttacksLWE V solver k m q p α δ →
        SolvesLWEByCalls R₃ e k ((k, m, q, p, α, δ, solver), n, k', q', α') V (k ^ C) C₀ k' m' q' α'

/-- Corollary 18.9. From a solver for `SVP_γ` in rank `n + 1` on instances of bit length at most `b`, a quantum
algorithm solves SIVP within `C n √γ` in rank `n`. It makes at most `C n²` calls and a number of further steps that is
polynomial in the bit lengths of the basis and of `γ`. As in Fact 2.2, these steps touch only the `b` input and `C b³`
output qubits that are read, to which the registers of `V` are cut. -/
def Corollary_18_9 : Prop := ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ (R : PolyOracleProgram) (e : ℕ),
  ∀ (n : ℕ) (γ : ℚ) (V : QuantumCircuit 𝒢.Gate), let b := (n + bitSize γ) ^ C; let V' := V.resize b (C * b ^ 3)
    C ≤ n → 1 ≤ γ → IsSolverUpToLength V (SVP (n + 1) γ) b → ∀ B, HasIndependentColumns B →
      R.RunsTemplates 0 (γ, B) (V'.spec 𝒢.Gate) (fun T => T.WellFormed b (C * b ^ 3) ∧ T.Plain) (C * n ^ 2)
        ((bitSize (γ, B) + 2) ^ e) (1 - 2⁻¹ ^ n ≤ (SIVP n (C * n * √γ)).wins B ·)

/-- The last result of the abstract. A polynomial-time black-box reduction to a rank of at most `n + d`, for `n ≥ n₀`
and all rational `γ ∈ [n^c, 2^n]`, from SVP within `n^a γ^θ` to `SIVP_γ` with `θ < 2`, or from SIVP within `n^a γ^θ` to
`SVP_γ` with `θ < 1/2`, gives quasi-polynomial quantum time for SVP within polynomial factors, and also for SIVP, as in
Theorem 21.2. The solver takes instances of the ranks in a set `R(n, γ)`: one rank, or all ranks up to `n + d`. -/
def Abstract_exponents : Prop := ∀ 𝒢 : GateSet, 𝒢.Standard → ∀ (a c θ : ℝ) (d n₀ : ℕ) (R : ℕ × ℚ → ℕ → Prop),
  let dom (i : ℕ × ℚ) := n₀ ≤ i.1 ∧ (i.1 : ℝ) ^ c ≤ i.2 ∧ i.2 ≤ 2 ^ i.1
  (∀ i r, dom i → R i r → 1 ≤ r ∧ r ≤ i.1 + d) →
  (θ < 2 ∧ IsBlackBox 𝒢 dom (fun i => SVP i.1 (i.1 ^ a * i.2 ^ θ)) (fun i => .all (R i) (SIVP · i.2)) ∨
    θ < 1 / 2 ∧ IsBlackBox 𝒢 dom (fun i => SIVP i.1 (i.1 ^ a * i.2 ^ θ)) fun i => .all (R i) (SVP · i.2)) →
  QuasiPolynomialTime

/-! ## Further theorems -/

/-- Theorem 5.1, parts (a), (b), (c). The integer `κ(n, δ) = O(ln(2n/δ))` is computed in polynomial time from `n` in
unary and `δ`. Except with probability `ε`, the first program `P₁` returns a short dual vector, or a sublattice with a
matrix as in (b) and a bit string with which the second program `P₂` decodes as in (c); `H` computes `h` from this
string. Both run the distinguisher at most `u^C` times, where `u` is the sum of `n`, `⌈1/δ⌉` and the number of binary
digits of `⌈1/ε⌉`, for every distinguisher; `P₂` on every string that `P₁` can return. `P₁` is told `u`, and `P₂` is
told `u + p`; both run in time polynomial in this number and the bit length of their input. A run costs the words of
the query and of the answer. The law of the answer on the grid point `y` is `a y`; for a circuit `D`, `a` is
`circuitAnswer D (digits p)`. -/
def Theorem_5_1 : Prop := ∃ (κ : ℕ → ℚ → ℕ) (H : Prog Empty Empty) (P₁ P₂ : PolyOracleProgram) (C : ℕ),
  (∀ n δ, 1 ≤ n → 0 < δ → δ ≤ 1 → κ n δ ≤ C * log (2 * n / δ)) ∧
  FP (fun z : {z : ℕ × ℚ // 1 ≤ z.1 ∧ 0 < z.2 ∧ z.2 ≤ 1} => (unary z.1.1, z.1.2)) (fun z => κ z.1.1 z.1.2) ∧
  ∀ (n p : ℕ) (B : RatMatrix n n) (τ2 δ ε : ℚ) (a : (Fin n → ZMod (2 ^ p)) → PMF Bool),
    1 ≤ n → HasIndependentColumns B → 0 < τ2 → 0 < δ → δ ≤ 1 → 0 < ε → ε < 1 →
    let u := n + ⌈1 / δ⌉₊ + ⌈1 / ε⌉₊.size
    P₁.Runs u (B, τ2, δ, ε, unary p) (asOracle a) ⊤ (u ^ C : ℕ)
      fun μ : PMF (Option (RatVector n ⊕ Σ k, RatMatrix n k × RatMatrix k k × List Bool)) =>
      (∀ k S Γ w, some (.inr ⟨k, S, Γ, w⟩) ∈ μ.support →
        ∀ (a' : (Fin n → ZMod (2 ^ p)) → PMF Bool) (τ'2 : ℚ) (x : RatVector n),
        P₂.Runs (γ := Fin k → ℤ) (u + p) (w, τ'2, x) (asOracle a') ⊤ (u ^ C : ℕ) ⊤) ∧
      (δ ≤ Cryptography.testAdvantage a (noiseModLattice B p √τ2) (uniformLaw _) →
        (1 : ℝ) - ε ≤ μ.prob {o | ∃ y ∈ o, match y with
        | .inl d => ShortDual B (√(κ n δ) / √τ2) d
        | .inr ⟨_, S, Γ, w⟩ => IsDenseSublattice B a √τ2 δ (κ n δ) S Γ ∧ ∃ h : ℕ,
            (∃ T, DeterministicTime H w T (· = h)) ∧ h ≤ (bitSize (B, τ2, δ) + p + 2) ^ C ∧
            DecodesQuotient P₂ (u + p) (u ^ C) B a (√τ2 / κ n δ) S w h})

/-- Corollary 5.2. From a distinguisher for LWE with the fixed matrix `A`, a quantum algorithm finds `x ≠ 0` with
`Aᵀ x ≡ 0 mod q` and `‖x‖ ≤ C √m ln(2m/δ) / α` with probability `1/2`, with at most `C m⁷ δ⁻¹ ln³(2m/δ)` coherent
calls. The time is as in Theorem A. -/
def Corollary_5_2 : Prop := ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ Alg : TwoForms,
  ∀ (m n q g : ℕ) [NeZero q] [NeZero g] (A : Matrix (Fin m) (Fin n) ℤ) (α2 δ : ℚ) (D : QuantumCircuit 𝒢.Gate),
    1 ≤ m → 1 ≤ n → 2 ≤ q → 0 < α2 → 0 < δ → δ ≤ 1 → IsDistinguisher D (m * Nat.clog 2 (g * q)) →
    δ ≤ circuitAdvantage D (digits (Nat.clog 2 (g * q))) (roundedLWE q g √α2 A) (uniformLaw _) →
      Alg.FindsInLinearTime ⌈1 / δ⌉₊ (A, q, g, α2, δ) D (C * m ^ 7 / δ * log (2 * m / δ) ^ 3)
        ((SIS n m q (C * √m * log (2 * m / δ) / √α2)).IsSolution (Aᵀ.map (↑))) (1 / 2)

/-- Corollary 12.1. From a distinguisher for decision LWE (a) or for encryptions in Regev's cryptosystem (b), quantum
programs approximate the filtration by minima in rank `n` and solve CVP in rank `n - 1` within
`γ = C √(n m log (n m/(α δ))) log (m/δ) / α`, with probability `1 - 2^(-n)` and in time polynomial in the bit length of
the input, the size of the circuit, `m`, `1/δ` and `1/α`. A shortest of the vectors that approximate the filtration
solves SVP (`Corollary_12_1_for_SVP` in `PaperDetails/P03`). -/
def Corollary_12_1 : Prop := ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ (P₁ P₂ P₃ P₄ : Prog Empty Empty) (e : ℕ),
  ∀ (n m q : ℕ) [NeZero q] (α2 δ : ℚ) (D : QuantumCircuit 𝒢.Gate), 2 ≤ n → 2 ≤ m → 2 ≤ q → 0 < α2 → α2 < 1 →
    0 < δ → δ ≤ 1 → C * √m * logb 2 (m / δ) ≤ √α2 * q →
    let γ := C * √(n * m * logb 2 (n * m / (√α2 * δ))) * logb 2 (m / δ) / √α2
    let u := m + ⌈1 / δ⌉₊ + ⌈1 / α2⌉₊
    (∀ (g : ℕ) [NeZero g], BreaksDecisionLWE D n m q g √α2 δ →
      SolvesInTime P₁ e u (((n, m, q, g, α2, δ), D), ·) (MinimaFiltration n γ) n ∧
        SolvesInTime P₂ e u (((n, m, q, g, α2, δ), D), ·) (CVP (n - 1) γ) n) ∧
    (BreaksEncryption D n m q √α2 (2 * δ + 2 * √(q ^ (n + 1) / 2 ^ m)) →
      SolvesInTime P₃ e u (((n, m, q, α2, δ), D), ·) (MinimaFiltration n γ) n ∧
        SolvesInTime P₄ e u (((n, m, q, α2, δ), D), ·) (CVP (n - 1) γ) n)

/-- Proposition 13.1. For `n ≥ 6` there are a lattice `L ⊂ ℝⁿ` with a basis `b`, a width `τ` and an acceptance function
on `ℝⁿ/L` (Borel, with values in `[0, 1]`, periodic) with advantage at least `0.72` at width `τ`, such that all nonzero
vectors of `L*` have norm at least `0.07 √n / τ`. -/
def Proposition_13_1 : Prop := ∀ n ≥ 6, ∃ (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (τ : ℝ)
  (a : EuclideanSpace ℝ (Fin n) → ℝ), 0 < τ ∧ Measurable a ∧ (∀ z, a z ∈ Set.Icc 0 1) ∧
    (∀ v ∈ spannedLattice b, a.Periodic v) ∧
    0.72 ≤ |∫ z, a (.toLp 2 z) ∂(.pi fun _ => realGaussian τ) - ⨍ z in ZSpan.fundamentalDomain b, a z| ∧
    ∀ d ∈ Euclid.dual (spannedLattice b), d ≠ 0 → 0.07 * √n / τ ≤ ‖d‖

/-- Proposition 16.5. From a solver or a distinguisher for LWE with `q = 2^l`, a quantum algorithm approximates the
filtration by minima within `C n^(3/2) ℓ / α`, if `α q ≥ C n √ℓ` and `n log (C n √ℓ/α) ≤ k l`, where
`ℓ = ln (n m/δ)`. It makes at most `(n m/δ)^C` coherent calls. For search SVP within the same factor, as Section 14.1
presents the result, see `Proposition_16_5_detailed` in `PaperDetails/P03`. -/
def Proposition_16_5 : Prop := ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ (R : PolyOracleProgram) (e : ℕ),
  ∀ (k m l p n : ℕ) (α δ : ℚ) (solver : Bool) (V : QuantumCircuit 𝒢.Gate), let q : ℕ := 2 ^ l; let ℓ := log (n * m / δ)
    C ≤ n → C * n * √ℓ ≤ α * q → n * logb 2 (C * n * √ℓ / α) ≤ k * l → AttacksLWE V solver k m q p α δ →
      SolvesByCalls R e (n + m + ⌈1 / δ⌉₊) (k, m, q, p, α, δ, solver) V ((n * m / δ) ^ C)
        (MinimaFiltration n (C * n ^ (3 / 2 : ℝ) * ℓ / α)) n

/-- The sentence of the Overview on moduli that are not powers of two, which is the last claim of Remark 18.7. Theorem B
holds for all moduli `q`, with `log (q/n)` in place of `l` and `α q ≥ n Q` in place of `α q ≥ Q`. -/
def Overview_moduli : Prop := ∀ ξ ∈ Set.Ico (1 : ℝ) 2, ∃ C ≥ (1 : ℕ), ∀ 𝒢 : GateSet, 𝒢.Standard →
  ∃ (R : PolyOracleProgram) (e : ℕ), ∀ (k m q p n : ℕ) (α δ : ℚ) (solver : Bool) (V : QuantumCircuit 𝒢.Gate),
    let ℓ := log (n * m / δ); let Q := C * n ^ (5 / 2 : ℝ) * √(ℓ * log n)
    2 ≤ n → n * Q ≤ α * q → n ≤ ξ * (k * logb 2 (q / n) / logb 2 (Q / α) - C * √n) → AttacksLWE V solver k m q p α δ →
      SolvesByCalls R e (n + m + ⌈1 / δ⌉₊) (k, m, q, p, α, δ, solver) V ((n * m / δ) ^ C)
        (SIVP n (C * n ^ (5 / 4 : ℝ) * √ℓ * α ^ (-1 / 2 : ℝ))) n

/-- Corollary 18.10. Let `V` solve SIS with the norm bound `β` with probability `δ`, and let `α ∈ [1/(5β), 1/(4β)]`. (a)
A distinguisher for LWE with advantage `δ/C₀`, which reads `⌈log (25 m/α)⌉` digits and has one output bit, is computed
from `V` in polynomial time (`m` in unary). (b) Under the hypotheses of Theorem B with `δ/C₀` in place of `δ`, a quantum
algorithm solves SIVP within `C n^(5/4) √(β ln (n m/δ))`, with the same `C` as in these hypotheses. -/
def Corollary_18_10 : Prop := ∃ C₀ ≥ (1 : ℕ),
  let solves {𝒢 : GateSet} (V : QuantumCircuit 𝒢.Gate) (k m q : ℕ) (β : ℝ) (α δ : ℚ) :=
    1 ≤ k ∧ 1 ≤ m ∧ 2 ≤ q ∧ 1 ≤ β ∧ 0 < δ ∧ δ ≤ 1 ∧ 1 / (5 * β) ≤ α ∧ α ≤ 1 / (4 * β) ∧ V.WellFormed ∧
      ∃ _ : NeZero q, δ ≤ V.solver.success (SIS k m q β) (uniformLaw _)
  (∀ 𝒢 : GateSet, 𝒢.Standard → ∃ D : ℕ → ℕ → ℕ → ℚ → QuantumCircuit 𝒢.Gate → QuantumCircuit 𝒢.Gate,
    FP (fun z : ℕ × ℕ × ℕ × ℚ × QuantumCircuit 𝒢.Gate => (z.1, unary z.2.1, z.2.2))
      (fun z => D z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) ∧
    ∀ k m q β α δ V, solves V k m q β α δ →
      AttacksLWE (D k m q α V) false k m q (Nat.clog 2 ⌈25 * m / α⌉₊) α (δ / C₀) ∧ (D k m q α V).outputQubits = 1) ∧
  ∀ ξ ∈ Set.Ico (1 : ℝ) 2, ∃ C ≥ (1 : ℕ), ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ (R : PolyOracleProgram) (e : ℕ),
    ∀ (k m l n : ℕ) (β : ℝ) (α δ : ℚ) (V : QuantumCircuit 𝒢.Gate),
      let Q := C * n ^ (5 / 2 : ℝ) * √(log (n * m / (δ / C₀ : ℚ)) * log n)
      solves V k m (2 ^ l) β α δ → 2 ≤ n → Q ≤ α * (2 ^ l : ℕ) → n ≤ ξ * (k * l / logb 2 (Q / α) - C * √n) →
        SolvesByCalls R e (n + m + ⌈1 / δ⌉₊) (k, m, 2 ^ l, α, δ) V ((n * m / δ) ^ C)
          (SIVP n (C * n ^ (5 / 4 : ℝ) * √(log (n * m / δ) * β))) n

/-- Corollary 19.4. In rank `N = ⌈N_*⌉`, a classical polynomial-time program that runs a solver `𝒪` for `SIVP_γ`,
`γ = α^(-1/2) / (C √(N ln N))`, at most three times, each time on a basis of a lattice of rank `N`, is a `1/2`-solver
for `LWE_(k,N,q,α)`, in the printed range of the parameters and for `p ≥ log (C N/α)` digits; `W x` is the law of its
output on the samples `x`. With the algorithm of Theorem C: `Corollary_19_4_detailed` in `PaperDetails/P03`. -/
def Corollary_19_4 : Prop := ∃ C > (0 : ℝ), ∃ P : PolyOracleProgram,
  ∀ (k q p : ℕ) [NeZero q] (α : ℝ), let ℓα := logb 2 (1 / α); let N := ⌈criticalRank k q α⌉₊
  1 ≤ k → 2 ≤ q → 0 < α → α < 1 → C ≤ N → logb 2 (N * log N) + C ≤ ℓα → ℓα ≤ logb 2 q → logb 2 q ≤ 2 ^ N →
  ℓα ^ 2 ≤ 2 * k * logb 2 q → logb 2 (C * N / α) ≤ p →
  ∀ 𝒪 : RandomFunction _ _, 𝒪.Solves (SIVP N (α ^ (-1 / 2 : ℝ) / (C * √(N * log N)))) (2 / 3) →
    ∃ W : RandomFunction (Samples (ZMod q) (ZMod (2 ^ p)) N k) fun _ => Fin k → ZMod q,
      (∀ x, P.Runs 0 x 𝒪.spec HasIndependentColumns 3 (· = W x)) ∧ 1 / 2 ≤ W.finds (uniformLaw _) (lweTorusAt N q p α)

/-- Proposition 20.4. From a solver for SIVP within `2^f` in rank `N`, a quantum algorithm, given an integer
`f₀ ∈ [f, f + 2]`, solves SIVP within `2^((1+ε) f n/N)` in all ranks `r ≤ n`, with probability `1 - 2^(-r)` as in
Definition 20.2; calls and time are as in Theorem 20.1, with `N` for `k`. -/
def Proposition_20_4 : Prop := ∀ K ≥ (1 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard →
  ∃ (R : PolyOracleProgram) (e : ℕ), ∀ (N n f₀ : ℕ) (f : ℝ) (V : QuantumCircuit 𝒢.Gate),
    C ≤ N → C * logb 2 N ≤ f → N / K ≤ n → n ≤ K * N → f ≤ f₀ → f₀ ≤ f + 2 →
    IsSolverUpToLength V (SIVP N (2 ^ f)) (N ^ C) → ∀ r, 1 ≤ r → r ≤ n →
      SolvesByCalls R e N (N, n, f₀) V (N ^ C) (SIVP r (2 ^ ((1 + ε) * (n / N) * f))) r

/-- Theorem 21.2. A reduction linear in the number of gates from SIVP to SIVP that changes the rank `n` by at most the
factor `c` and lowers the ratio `(log γ)/n` by the factor `1 - ε`, up to a factor `poly(n)` in `γ`, for all parameters
in the range of `ImprovesSIVP`, gives quasi-polynomial quantum time for SIVP and SVP within polynomial factors. -/
def Theorem_21_2 : Prop := ∀ 𝒢 : GateSet, 𝒢.Standard →
  ∀ ε c : ℝ, 0 < ε → ε < 1 → 1 ≤ c → ImprovesSIVP 𝒢 ε c → QuasiPolynomialTime

/-- Corollary 21.3, for `n ≥ n₀` and `γ = 2^f` with `c log n ≤ f ≤ K n`. A reduction linear in the number of gates (a)
from SVP within `n^c γ^θ` to `SIVP_γ` or `GapSVP_γ`, `θ K < 2`, or (b) from SIVP within `n^c γ^θ` to `SVP_γ`,
`2 θ K < 1`, in a rank of at most `K n + c`, gives one as in Theorem 21.2, and so the conclusion of that theorem. The
given solver takes instances of the ranks in a set `R(n, f)`: one rank, or all ranks up to `K n + c`; for GapSVP every
`(B, d)` with `d > 0` is an instance. A reduction from `SVP_γ` to `SIVP_γ` or `GapSVP_γ` in the same rank, the second
question of the Overview, has `θ = K = 1` (`Reduction_in_the_same_rank` in `PaperDetails/P03`). -/
def Corollary_21_3 : Prop := ∀ 𝒢 : GateSet, 𝒢.Standard → ∀ (K c θ : ℝ) (n₀ : ℕ) (R : ℕ × ℕ → ℕ → Prop),
  let dom (i : ℕ × ℕ) := n₀ ≤ i.1 ∧ c * logb 2 i.1 ≤ i.2 ∧ i.2 ≤ K * i.1
  let svp (i : ℕ × ℕ) := SVP i.1 (i.1 ^ c * (2 ^ i.2) ^ θ)
  let sivp (i : ℕ × ℕ) := SIVP i.1 (i.1 ^ c * (2 ^ i.2) ^ θ)
  let gap (r : ℕ) (γ : ℝ) : Search (RatMatrix r r × ℚ) fun _ => Bool :=
    ⟨fun x => HasIndependentColumns x.1 ∧ 0 < x.2, (GapSVP r γ).IsSolution⟩
  1 ≤ K → 1 ≤ c → 0 ≤ θ → (∀ i r, dom i → R i r → 1 ≤ r ∧ r ≤ K * i.1 + c) →
  (θ * K < 2 ∧ (IsLinearInGates 𝒢 dom svp (fun i => .all (R i) (SIVP · (2 ^ i.2))) ∨
      IsLinearInGates 𝒢 dom svp fun i => .all (R i) (gap · (2 ^ i.2))) ∨
    2 * θ * K < 1 ∧ IsLinearInGates 𝒢 dom sivp fun i => .all (R i) (SVP · (2 ^ i.2))) →
  (∃ ε c', 0 < ε ∧ ε < 1 ∧ 1 ≤ c' ∧ ImprovesSIVP 𝒢 ε c') ∧ QuasiPolynomialTime

end QL.P03
