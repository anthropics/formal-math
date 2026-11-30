/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices
public import PaperDefs.Common.Programs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Paper 1: lattices as inputs, programs and their outputs

Module lattices; what programs return, with and without a sampling oracle; integral lattices; lattices in `ℚ^r`. -/

@[expose] public section

/-! ## Module lattices

Module lattices as inputs (Definition 9.3), and numbers in the bounds of Part 2. -/

namespace QL.ModuleLattices

open Matrix Submodule

export Euclid (normalizedDet successiveMinimum smoothingParameter minNormalizedDet
    determinantSmoothing Semistable successiveNormalizedDet IsCanonicalList)

/-- Definition 9.3: a module lattice `(Λ, ζ)` of ring degree `n` and rank `k ≥ 1` in `ℝ^r`, with a basis `b`, its Gram
matrix `G`, and the matrix `Z` by which the isometry `ζ` of `Λ` with `ζⁿ = -1` acts on coordinates. -/
structure ModuleLattice : Type where
  (n k r : ℕ)
  b : Fin r → EuclideanSpace ℝ (Fin r)
  (G Z : Matrix (Fin r) (Fin r) ℚ)
  pow_two : ∃ a, n = 2 ^ a
  one_le : 1 ≤ k
  rank : r = k * n
  isGram : IsGram G b
  integral : ∀ i j, ∃ z : ℤ, Z i j = z
  isometry : Zᵀ * G * Z = G
  root : Z ^ n = -1

/-- How a module lattice is written: the two matrices, which determine `r` and `n` (`2 n` is the order of `Z`). -/
def ModuleLattice.data (Λ : ModuleLattice) : Matrix (Fin Λ.r) (Fin Λ.r) ℚ × Matrix (Fin Λ.r) (Fin Λ.r) ℚ := (Λ.G, Λ.Z)

/-! ### Numbers in the bounds of Theorems A to C -/

/-- `m_* = (2n)^(C k²) 2^(C k⁴)`, for an integer `C`. -/
def samplingRank (C n k : ℕ) : ℕ := (2 * n) ^ (C * k ^ 2) * 2 ^ (C * k ^ 4)

/-- `2^(C ln² m_*) β^C` for an input of `κ` words, `β = 64 κ` bits. -/
noncomputable def steps (C n k κ : ℕ) : ℝ := 2 ^ (C * Real.log (samplingRank C n k) ^ 2) * (64 * κ) ^ C

/-- Definition 11.7: `v_J = (J + 1)^((J + 1)/(2J)) / √J`. -/
noncomputable def decodingRatio (J : ℕ) : ℝ := ((J : ℝ) + 1) ^ (((J : ℝ) + 1) / (2 * J)) / √J

/-- The least integer `J ≥ 1` with `v_J < γ`. It exists for `γ > 1`; else the value is `0`. -/
noncomputable def leastListIndex (γ : ℝ) : ℕ := sInf {J | 1 ≤ J ∧ decodingRatio J < γ}

/-- `k_* = max {k + 1, 2J - 1}` -/
noncomputable def decodingRank (k : ℕ) (γ : ℝ) : ℕ := max (k + 1) (2 * leastListIndex γ - 1)

end QL.ModuleLattices

/-! ## Las Vegas programs, and the number of qubits of Definition A.8 -/

namespace QL

open Crypto Filter Topology

/-- Las Vegas (Definition A.8): `A` terminates with probability one, its output is always `good`, it makes at most `N`
steps on average and holds at most `s` qubits at one time. (`T` is the time at which the run is looked at; a branch
that has not halted has weight 0.) -/
structure LasVegasOn (A : Prog Empty Empty) (ps : List ℕ) (input : List Word) (N s : ℝ) {m : ℕ}
    (good : BitVec m → Prop) : Prop where
  terminates : Tendsto (fun T => outputWeight A ps T input fun _ : BitVec m => True) atTop (𝓝 1)
  correct : ∀ T, ∀ r ∈ runs A ps T input m, r.weight ≠ 0 → good r.out
  steps : ∀ T, Prog.haltedPayoff (fun r => r.cost) (runs A ps T input m) ≤ N
  qubits : QubitsOn A ps input s

namespace P01

/-- Given `x` in `κ` words, `P` halts with probability one, after at most `steps` steps on average and on at most
`qubits` qubits, and its output is always `good`. -/
def LasVegas {α β : Type} [Enc α] [Enc β] (P : Prog Empty Empty) (κ : ℕ) (x : α) (steps qubits : ℝ)
    (good : β → Prop) : Prop :=
  ∀ input, Gives κ input x → ∃ m, LasVegasOn P [κ] input steps qubits fun r : BitVec m => ∃ y, good y ∧ Says r y

/-! ### The number of qubits of a quantum algorithm -/

section

open Prog

/-- The branches after `fuel` transitions from `c`, each with the largest number of qubits of a circuit on it, if
`counted` qubits have been counted for the circuit that is under way. A circuit begins when the machine, holding no
qubit, takes some. Its qubits are all those that are taken until the next one begins, and one more for each measurement
(a step with two outcomes), since a measured qubit that is used again counts as a new one. -/
noncomputable def largestCircuit : (fuel : ℕ) → Cfg Empty Empty (Transcript Arity.empty) → (counted : ℕ) →
    List (Cfg Empty Empty (Transcript Arity.empty) × ℕ)
  | 0, c, counted => [(c, counted)]
  | fuel + 1, c, counted =>
    let outcomes := step Arity.empty nofun nofun c
    outcomes.flatMap fun next =>
      let taken := next.1.bank.W - c.bank.W
      if c.bank.W = 0 ∧ 0 < taken then (largestCircuit fuel next.1 taken).map fun b => (b.1, max counted b.2)
      else largestCircuit fuel next.1 (counted + taken + (outcomes.length - 1))

/-- Definition A.8, the number of qubits: given `x` in `κ` words, `P` executes circuits of at most `qubits` qubits, each
on fresh qubits, on every branch that halts with positive probability. A qubit that is taken and a measurement cost a
step each, so a bound for the steps of every execution (`Returns`) is a bound for this number. -/
def CircuitQubitsAtMost {α : Type} [Enc α] (P : Prog Empty Empty) (κ : ℕ) (x : α) (qubits : ℝ) : Prop :=
  ∀ input, Gives κ input x → ∀ fuel, ∀ b ∈ largestCircuit fuel (P.atStart [κ] input) 0,
    b.1.Final → b.1.bank.qs.trace ≠ 0 → b.2 ≤ qubits

end

/-- A Las Vegas program whose circuits have at most `qubits` qubits, too. -/
def LasVegasCounted {α β : Type} [Enc α] [Enc β] (P : Prog Empty Empty) (κ : ℕ) (x : α) (steps qubits : ℝ)
    (good : β → Prop) : Prop := CircuitQubitsAtMost P κ x qubits ∧ LasVegas P κ x steps qubits good

end P01

end QL

/-! ## Programs with zero error (Part 2) -/

namespace QL.P01

open Crypto

/-- Definition 9.8: given `x` in `κ` words and told `κ`, `P` halts within `N` steps on at most `N` qubits. Its result is
a `good` output or the zero word, which says «failure», and it is good with probability at least `1/2`. -/
def SolvesWithZeroError {α β : Type} [Enc α] [Enc β] (P : Prog Empty Empty) (κ : ℕ) (x : α) (N : ℝ)
    (good : β → Prop) : Prop :=
  ∀ input, Gives κ input x → ∃ m, Within P [κ] input N N fun probability : (BitVec m → Prop) → ℝ =>
    let Good r := ∃ y, good y ∧ Says r y
    probability (fun r => r = 0 ∨ Good r) = 1 ∧ 1 / 2 ≤ probability Good

end QL.P01

/-! ## What a program returns, and on how many qubits

A program is given its input as a string in `κ` machine words, `β = 64 κ` bits, and is told `κ`. It uses the gates
of the machine. The argument `qubits` below is the number that is held at one time (quantum space). The output is read
from the first bits of the result. -/

namespace QL.P01

open Crypto

/-- Given `x` in `κ` words, the quantum program `P` halts within `steps` steps on at most `qubits` qubits, and the
probabilities of the sets of outputs satisfy `Φ`. -/
def Returns {α β : Type} [Enc α] [Enc β] (P : Prog Empty Empty) (κ : ℕ) (x : α) (steps qubits : ℝ)
    (Φ : (Set β → ℝ) → Prop) : Prop :=
  ∀ input, Gives κ input x → ∃ m, Within P [κ] input steps qubits fun probability : (BitVec m → Prop) → ℝ =>
    Φ fun S => probability fun r => ∃ y ∈ S, Says r y

/-- The input `x'` is `x` with an advice string, which the bound does not count: `x` has fewer than `64 κ₀` bits, and
`x'` is padded by at most `κ₀` words. -/
def ReturnsWithAdvice {α α' β : Type} [Enc α] [Enc α'] [Enc β] (P : Prog Empty Empty) (x : α) (x' : α') (bound : ℕ → ℝ)
    (Φ : ℕ → (Set β → ℝ) → Prop) : Prop :=
  ∀ κ₀, bitSize x < 64 * κ₀ → ∀ κ ≤ κ₀ + bitSize x' / 64, Returns P κ x' (bound κ₀) (bound κ₀) (Φ κ₀)

/-- The output is always `ok`, and it is `good` with probability at least `1 - ε`. -/
def OneSided {β : Type} (ok good : β → Prop) (ε : ℚ) (probability : Set β → ℝ) : Prop :=
  probability {y | ok y} = 1 ∧ 1 - ε ≤ probability {y | good y}

end QL.P01

/-! ## Short certificates (Corollary 24.8, Remark 24.10) -/

namespace QL.P01

open Crypto

/-- The string has at most `(2kn)^(C k²) β^C` bits, `β` being the length of `x`, and `verify` accepts `x` and `Y` with
it. -/
def IsShortCertificate {α β : Type} [Enc α] [Enc β] (verify : Prog Empty Empty) (C k n : ℕ) (x : α) (Y : β)
    (string : List Bool) : Prop :=
  string.length ≤ (2 * k * n) ^ (C * k ^ 2) * bitSize x ^ C ∧ Maps verify C (x, Y, string) true

end QL.P01

/-! ## Classical programs with a sampling oracle (Parts 2 and 3) -/

namespace QL.P01

open Crypto Matrix Real Common

/-- Definition 9.5: the Gram matrix of an integral lattice `L`, a form `S`, a center `c`, and whether the error `ε` is
`1/8` (otherwise it is `1/4`). -/
structure SamplingInstance where
  rank : ℕ
  gram : Matrix (Fin rank) (Fin rank) ℤ
  form : Matrix (Fin rank) (Fin rank) ℚ
  center : Fin rank → ℚ
  eighth : Bool

instance : Enc SamplingInstance := ⟨fun I => enc (I.gram, I.form, I.center, I.eighth)⟩

namespace SamplingInstance

variable (I : SamplingInstance)

/-- The error `ε`. -/
def error : ℚ := if I.eighth then 1 / 8 else 1 / 4

/-- Definition 9.5: `L ≠ 0`, both forms are positive definite, and `Tr (S⁻¹ b) ≤ 1 / (4 ln (2/ε))`. -/
def IsValid : Prop :=
  1 ≤ I.rank ∧ (I.gram.map ((↑) : ℤ → ℝ)).PosDef ∧ (I.form.map ((↑) : ℚ → ℝ)).PosDef ∧
    ((I.form.map ((↑) : ℚ → ℝ))⁻¹ * I.gram.map ((↑) : ℤ → ℝ)).trace ≤ 1 / (4 * Real.log (2 / I.error))

/-- The discrete Gaussian on the dual of `L`: a vector `y`, given by the integers `y(e_i)`, has a probability
proportional to `exp (-π S⁻¹(y - c, y - c))`. -/
noncomputable def gaussian : Set (Fin I.rank → ℤ) → ℝ :=
  gaussianShare fun y => (fun i => (y i - I.center i : ℝ)) ⬝ᵥ (I.form.map ((↑) : ℚ → ℝ))⁻¹ *ᵥ fun i =>
    (y i - I.center i : ℝ)

end SamplingInstance

/-- The laws of the answers of Gaussian sampling oracles: within statistical distance `ε` of the discrete Gaussian; an
instance of `β` bits gets an answer of at most `β^c` bits. -/
def gaussianOracles (c : ℕ) : OracleClass SamplingInstance fun I => Fin I.rank → ℤ :=
  fun I => PMF.map some '' {μ | I.IsValid → Samples I.gaussian I.error μ.prob ∧
    ∀ y ∈ μ.support, bitSize y ≤ bitSize I ^ c}

open Letter

/-- A Gaussian sampling oracle with the constant `c`, bit by bit. The law of an answer may depend on all that precedes.
-/
def IsGaussianOracle (c : ℕ) (K : AnswerLaw 64) : Prop :=
  AnswersByLetters K (gaussianOracles c) ∧
    ∀ t, K.law.chance t ≠ 0 → AnswersFit (gaussianOracles c) (bitSize · ^ c) t.base.log

/-- Definition 9.7: given `x`, a classical randomized program with a sampling oracle with the constant `c`. A call costs
steps for all its bits. -/
structure WithSamplingOracle {α β : Type} [Enc α] [Enc β] (program : OracleProgram) (c : ℕ) (x : α)
    (good : β → Prop) (rank bits : ℕ) (steps : ℝ) : Prop where
  classical : program.classical
  /-- For every sampling oracle (an instance of `β` bits gets a vector of at most `β^c` bits), the calls are instances
  of rank at most `rank` and of at most `bits` bits, and the output is `good`. -/
  sure : ∃ m, ∀ 𝒪 T, ∀ r ∈ runsWith (ar := oracleAndCoin 64) program [(wordsOf x).length] T (wordsOf x) 𝒪 m,
    AnswersFit (fun I : SamplingInstance => .range (PMF.map (some : (Fin I.rank → ℤ) → _))) (bitSize · ^ c)
      r.side.base.log →
      QueriesSpelled (fun I : SamplingInstance => I.IsValid ∧ I.rank ≤ rank ∧ bitSize I ≤ bits) r.side.base.log ∧
        (r.halted → ∃ y, good y ∧ Says r.out y)
  /-- If the oracle is Gaussian, the program halts with probability one, after at most `steps` steps on average. An
  oracle after a history is again such an oracle, so the bound holds conditionally on all that precedes
  (`Statement_afterEveryHistory` in `PaperDetails`). -/
  steps : ∀ K, IsGaussianOracle c K → K.law.Terminates program [(wordsOf x).length] (wordsOf x) ∧
    ∀ T, (K.law.mean (m := 0) program [(wordsOf x).length] T (wordsOf x) fun r => r.cost) ≤ .ofReal steps

end QL.P01

/-! ## Integral lattices, their duals, Gaussians and summands (Definitions 1.2 and 1.3)

A lattice is `ℤ^m` with the form `b(x, y) = xᵀ G y`. An element `y` of the dual lattice is written as the integers
`b(y, e_i)`, where the paper mostly gives coordinates (`G` exchanges the two in polynomial time); a sublattice is
written as a list of generators. -/

namespace QL.P01

open Crypto Matrix Real

/-- A square matrix. -/
abbrev Square (m : ℕ) (R : Type := ℤ) : Type := Matrix (Fin m) (Fin m) R

variable {m : ℕ} (G : Square m)

/-- `G` is the Gram matrix of an integral lattice. -/
def IsGramMatrix : Prop := (G.map (↑) : Square m ℚ).PosDef

/-- `b(x, y) = xᵀ G y`, for rational vectors. -/
def form (x y : Fin m → ℚ) : ℚ := x ⬝ᵥ G.map (↑) *ᵥ y

/-- The element `y` of the dual lattice with `b(y, e_i) = n i`. -/
noncomputable def dualVector (n : Fin m → ℤ) : Fin m → ℚ := (G.map (↑))⁻¹ *ᵥ fun i => (n i : ℚ)

/-- The rows of `X` are a full-rank set in the dual lattice, of norm at most `12 m`. -/
def IsShortDualSet (X : Square m) : Prop :=
  X.det ≠ 0 ∧ ∀ i, form G (dualVector G (X i)) (dualVector G (X i)) ≤ (12 * m) ^ 2

/-- The squared distance of the lattice point `v` from `t`. -/
def squaredDistance (t : Fin m → ℚ) (v : Fin m → ℤ) : ℚ := form G ((fun i => (v i : ℚ)) - t) ((fun i => (v i : ℚ)) - t)

/-- Definition 1.3: the probability of `S` under the discrete Gaussian `D_{Λ♯,√Σ,c}` on the dual lattice. -/
noncomputable def gaussian (Sigma : Square m ℚ) (c : Fin m → ℚ) (S : Set (Fin m → ℤ)) : ℝ :=
  gaussianShare (fun n => (form G (dualVector G n - c) (Sigma⁻¹ *ᵥ (dualVector G n - c)) : ℚ)) S

/-- `Σ` is positive definite and symmetric for `b`, and `(Tr Σ⁻¹)^(1/2) + (a ‖Σ⁻¹‖)^(1/2) ≤ w`; the norm is the largest
eigenvalue. -/
def IsWide (Sigma : Square m ℚ) (a w : ℝ) : Prop :=
  let inverse := (Sigma.map (↑) : Square m ℝ)⁻¹
  (G.map Int.cast * Sigma).PosDef ∧ √inverse.trace + √(a * sSup (spectrum ℝ inverse)) ≤ w

/-- The condition (Width). -/
def IsWideEnough (Sigma : Square m ℚ) (ε : ℚ) : Prop := IsWide G Sigma (4 * log (8 / ε)) √(2 * π)

/-- `L` is its own dual: every linear map `L → ℤ` is the inner product with a vector of `L`. -/
def IsUnimodular (L : Submodule ℤ (Fin m → ℤ)) : Prop := ∀ f : L →ₗ[ℤ] ℤ, ∃ u ∈ L, ∀ v : L, f v = v ⬝ᵥ G *ᵥ u

/-- The lists generate pairwise orthogonal unimodular summands. -/
def AreUnimodularSummands (l : List (List (Fin m → ℤ))) : Prop :=
  (∀ g ∈ l, G.toBilin'.IsSummand (.span ℤ {v | v ∈ g}) ⊤ ∧ IsUnimodular G (.span ℤ {v | v ∈ g})) ∧
    l.Pairwise fun g g' => ∀ u ∈ g, ∀ v ∈ g', u ⬝ᵥ G *ᵥ v = 0

/-- The lists generate exactly the indecomposable unimodular summands. -/
def AreAllUnimodularSummands (l : List (List (Fin m → ℤ))) : Prop :=
  ∀ L, (∃ g ∈ l, .span ℤ {v | v ∈ g} = L) ↔
    G.toBilin'.IsSummand L ⊤ ∧ IsUnimodular G L ∧ G.toBilin'.IsIndecomposable L

/-- (1.1): `T(m, β) = m^(4 log m + 4 log log 4m) β^C` for `β = 64 κ`. Each theorem has its own `C`; the largest serves
all. -/
noncomputable def runningTime (C m κ : ℕ) : ℝ :=
  (m : ℝ) ^ (4 * logb 2 m + 4 * logb 2 (logb 2 (4 * m))) * (64 * κ : ℕ) ^ C

/-- A Gaussian sampler with the bound `T m κ₀`, for widths that are `wide`. `A₀` computes an advice string `χ` of
polynomial length from the Gram matrix, namely a set as in Theorem 1.4 (a). Given any such `χ`, `A₁` returns a sample of
polynomial length; so the bound holds conditionally on `χ` and on all earlier executions. The time does not count `χ`.
-/
def IsSampler (A₀ A₁ : Prog Empty Empty) (T : ℕ → ℕ → ℝ) (C : ℕ) (wide : ∀ {m}, Square m → Square m ℚ → ℚ → Prop) :
    Prop :=
  ∀ m ≥ 1, ∀ G : Square m, IsGramMatrix G →
    (∀ κ, LasVegas A₀ κ G (T m κ) (T m κ) fun χ => IsShortDualSet G χ ∧ bitSize χ ≤ (64 * κ) ^ C) ∧
    ∀ χ ε Sigma c, IsShortDualSet G χ → 0 < ε → ε ≤ 1 / 2 → wide G Sigma ε →
      ReturnsWithAdvice A₁ (G, ε, Sigma, c) (G, χ, ε, Sigma, c) (T m) fun κ₀ probability =>
        Samples (gaussian G Sigma c) ε probability ∧ probability {y | bitSize y ≤ (64 * κ₀) ^ C} = 1

end QL.P01

/-! ## Lattices in `ℚ^r`, full-rank sets, orthogonal summands (Part 5)

A lattice of rank `r` is `ℤ^r ⊆ ℚ^r` with a rational Gram matrix; other lattices in its space are subgroups of
`ℚ^r`. -/

namespace QL.P01

open Matrix

variable {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Lattices and isometries -/

/-- The same matrix over `ℚ`. -/
abbrev rational (M : Square r) : Square r ℚ := M.map (↑)

/-- A subgroup of `ℚ^r`. -/
abbrev Sublattice (r : ℕ) : Type := Submodule ℤ (Fin r → ℚ)

/-- The subgroup that these integer vectors generate. -/
def generated (vectors : Set (Fin r → ℤ)) : Sublattice r := .span ℤ ((fun v i => (v i : ℚ)) '' vectors)

/-- All vectors of `P` are orthogonal to all vectors of `P'`. -/
def Orthogonal (G : Matrix ι ι ℚ) (P P' : Submodule ℤ (ι → ℚ)) : Prop := P' ≤ G.toBilin'.perp P

/-- `g L` -/
def image (g : Matrix ι ι ℚ) (L : Submodule ℤ (ι → ℚ)) : Submodule ℤ (ι → ℚ) := linearImage g.mulVecLin L

/-- `g` maps `L` with the form `G` isometrically onto `L'` with the form `G'`. -/
def IsIsometry (G : Matrix ι ι ℚ) (L : Submodule ℤ (ι → ℚ)) (G' : Matrix ι ι ℚ) (L' : Submodule ℤ (ι → ℚ))
    (g : Matrix ι ι ℚ) : Prop :=
  gᵀ * G' * g = G ∧ image g L = L'

/-- The rank modulo two: `dim (N + 2L)/2L` for `L = ℤ^r` and the sublattice `N` with the basis `B` (rows). -/
noncomputable def rankModTwo (B : Square r) : ℕ := (B.map (↑) : Square r (ZMod 2)).rank

/-! ### Full-rank sets -/

/-- The rows of `V` are a full-rank set in `L`, of squared Gram-Schmidt norm at most `bound`: each row is within this
squared distance of the span of the rows before it. -/
def IsFullRankSet (G : Square r ℚ) (L : Sublattice r) (V : Square r ℚ) (bound : ℚ) : Prop :=
  (∀ i, V i ∈ L) ∧ V.det ≠ 0 ∧ ∀ i, ∃ u ∈ Submodule.span ℚ (V '' Set.Iio i), (V i - u) ⬝ᵥ G *ᵥ (V i - u) ≤ bound

/-- The same in the dual lattice, for the vectors `y` that the rows of `X` give by the integers `b(y, e_i)`. -/
def IsDualFullRankSet {m : ℕ} (G X : Square m) (bound : ℚ) : Prop :=
  IsFullRankSet (rational G) ((rational G).toBilin'.dualSubmodule ℤ^m) (of fun i => dualVector G (X i)) bound

/-! ### Orthogonal summands as outputs -/

/-- For a matrix `U` and, for each column, the number of its block: `U ∈ GL_r(ℤ)`, and `Uᵀ G U` is block diagonal. -/
def AreBlocks (G : Square r ℚ) : Square r × (Fin r → ℕ) → Prop := fun (U, block) =>
  IsUnit U ∧ Monotone block ∧ ∀ i j, block i ≠ block j → ((rational U)ᵀ * G * rational U) i j = 0

/-- The blocks are the indecomposable orthogonal summands and, if `G = Bᵀ B` with `B ∈ GL_r(ℤ)`, then `Uᵀ G U = 1` and
`B U` is a signed permutation matrix. -/
def AreIndecomposableBlocks (G : Square r ℚ) : Square r × (Fin r → ℕ) → Prop := fun (U, block) =>
  (∀ Q, G.toBilin'.IsSummand Q ℤ^r ∧ G.toBilin'.IsIndecomposable Q ↔
    ∃ i, Q = generated (U.col '' {j | block j = block i})) ∧
  ∀ B : Square r, IsUnit B → G = rational (Bᵀ * B) → (rational U)ᵀ * G * rational U = 1 ∧
    ∃ (σ : Equiv.Perm (Fin r)) (sign : Fin r → ℤˣ), ∀ i j, (B * U) i j = if i = σ j then (sign j : ℤ) else 0

/-- The output always has the first property, and the second with probability at least `1 - ε`. -/
def BlocksOf (G : Square r ℚ) (ε : ℚ) : (Set (Square r × (Fin r → ℕ)) → ℝ) → Prop :=
  OneSided (AreBlocks G) (AreIndecomposableBlocks G) ε

/-- The output is a list of sublattices, each given by generators: pairwise orthogonal summands of `ℤ^r` that lie in
`N`, and with probability at least `1 - ε` all the indecomposable ones. -/
def SummandsIn (G : Square r ℚ) (N : Sublattice r) (ε : ℚ) : (Set (List (List (Fin r → ℤ))) → ℝ) → Prop :=
  let found (y : List (List (Fin r → ℤ))) := y.map fun vectors => generated {v | v ∈ vectors}
  OneSided (ε := ε)
    (fun y => (∀ Q ∈ found y, G.toBilin'.IsSummand Q ℤ^r ∧ Q ≤ N) ∧ (found y).Pairwise (Orthogonal G))
    fun y => ∀ Q, Q ∈ found y ↔ G.toBilin'.IsSummand Q ℤ^r ∧ G.toBilin'.IsIndecomposable Q ∧ Q ≤ N

end QL.P01
