/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import CryptoDefs.Notions
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Paper 3, Section 13.2: algorithms without a bound for the time, and the operators that they call. -/

@[expose] public section

namespace QL.P03

open QL.Common Crypto Matrix MeasureTheory Real Filter

variable {n p : ℕ}

/-- A classical program with a coin and an oracle, and its input, without a bound for the running time. When `T` steps
are allowed, it is told `told T`, queries and answers have `width T` bits, and the output is any function of the first
`length T` bits of the result; these numbers grow with `T` if queries or outputs have no bound. -/
structure OracleAlgorithm (Y : Type) : Type 1 where
  program : OracleProgram
  input : List Word
  told : ℕ → List ℕ
  (width length : ℕ → ℕ)
  output : ∀ T, BitVec (length T) → Y

/-- With every oracle of `L`, the probability that `A` halts within `T` steps, with a list of queries in `E` and the
output `y`, tends to `μ y`. So `A` halts with queries in `E` with probability one, and `μ` is the law of its output. -/
def OracleAlgorithm.Ends {Y I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] (A : OracleAlgorithm Y)
    (L : OracleClass I O) (E : List I → Prop) (μ : PMF Y) : Prop :=
  ∀ K : ∀ W, AnswerLaw W, (∀ W, Obeys (K W) L) → ∀ y, Tendsto (fun T => (K (A.width T)).law.prob A.program
    (A.told T) T A.input fun r => QueriesIn E r.side.base.log ∧ A.output T r.out = y) atTop (nhds (μ y))

/-- `a_ε(y) = 1/2 + ε cos 2π⟪x, y⟫`; the grid point `y` is held as `2^p y`. -/
noncomputable def cosineAcceptance (x : Fin n → ℤ) (ε : ℝ) (y : Fin n → ZMod (2 ^ p)) : ℝ :=
  1 / 2 + ε * cos (2 * π * ∑ i, (x i * ((y i).val / 2 ^ p) : ℝ))

/-- The grid point in the first `n p` qubits: `p` binary digits for each coordinate, the lowest first. -/
def gridContent (z : BitVec (n * p + 1)) : Fin n → ZMod (2 ^ p) :=
  fun i => (pick (fun j => (finProdFinEquiv (i, j)).castSucc) z).toNat

/-- The rotation `𝒰_ε` of the last qubit, controlled by the grid point `y` in the other qubits: it maps `|y⟩|0⟩` to
`|y⟩((1 - a_ε(y))^(1/2) |0⟩ + a_ε(y)^(1/2) |1⟩)`. -/
noncomputable def controlledRotation (p : ℕ) (x : Fin n → ℤ) (ε : ℝ) :
    Matrix (BitVec (n * p + 1)) (BitVec (n * p + 1)) ℂ := of fun u v =>
  let a := cosineAcceptance x ε (gridContent v)
  if gridContent u = gridContent v then if u.msb = v.msb then √(1 - a) else (bif u.msb then 1 else -1) * √a else 0

/-- The gates of `𝒢` and the copies `(inverse, c)` of an operator `𝒰` on `k + 1` qubits, or of `𝒰⁻¹`, with `c`
controls. -/
def GateOrCopy (𝒢 : GateSet) (_k : ℕ) : Type := 𝒢.Gate ⊕ Bool × ℕ

variable {𝒢 : GateSet} {k : ℕ}

instance : Enc (GateOrCopy 𝒢 k) := inferInstanceAs (Enc (𝒢.Gate ⊕ Bool × ℕ))

/-- A copy changes only the last qubit of `𝒰`; the `c` controls come after it. -/
noncomputable instance : Gates (GateOrCopy 𝒢 k) where
  arity := Sum.elim Gates.arity fun copy => k + 1 + copy.2
  control
    | .inl g => Gates.control g
    | .inr _ => fun j => j.1 ≠ k

/-- The matrices of these gates when the operator is `U`. -/
@[reducible] noncomputable def GateOrCopy.matrices (U : Matrix (BitVec (k + 1)) (BitVec (k + 1)) ℂ) :
    Gates.Matrices (GateOrCopy 𝒢 k) where
  mat
    | .inl g => 𝒢.mat g
    | .inr (inverse, c) => of fun u v : BitVec (k + 1 + c) =>
      if ∀ j : Fin c, v[Fin.natAdd (k + 1) j] then onQubits (bif inverse then Uᴴ else U) (Fin.castAdd c) u v
      else if u = v then 1 else 0

end QL.P03
