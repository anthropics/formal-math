/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.PartOne
public import QLStatement.P03.Lemmas.Notions

/-! TRUSTED. Paper 3, Section 13: lower bounds and entropy regularization. -/

public section

namespace QL.P03.Limits

open QL.Common MeasureTheory ProbabilityTheory Module Real
open Euclid (dual)

variable {n p : ℕ}

/-- Nothing is assumed. P03 Proposition 13.1. -/
@[expose] def NormLower : Prop :=
  ∀ n ≥ 6, ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (τ : ℝ) (a : EuclideanSpace ℝ (Fin n) → ℝ),
    Euclid.IsFullRankLattice L ∧ 0 < τ ∧ IsAcceptOn L a ∧ 0.72 ≤ adv L a τ ∧ ∀ d ∈ dual L, d ≠ 0 → 0.07 * √n / τ ≤ ‖d‖

/-- `a_ε(y) = 1/2 + ε cos 2π ⟪x, y⟫`; the grid point `y` is held as `2^p y`. -/
@[expose] noncomputable def bias (x : Fin n → ℤ) (ε : ℝ) (y : Fin n → ZMod (2 ^ p)) : ℝ :=
  1 / 2 + ε * cos (2 * π * ∑ i, (x i * ((y i).val / 2 ^ p) : ℝ))

/-- A classical program with a coin and an oracle, and its input; there is no bound for the running time. When `T` steps
are allowed, it is told `told T`, the words of the oracle have `W T` bits, and the output is any function of the first
`m T` bits of the result. These need not depend on `T`; they grow with `T` if queries or outputs have no bound. -/
structure Algorithm (γ : Type) : Type 1 where
  prog : Crypto.Prog (Crypto.Adjoin (Crypto.Adjoin Empty)) Empty
  input : List Crypto.Word
  told : ℕ → List ℕ
  (W m : ℕ → ℕ)
  read : ∀ T, BitVec (m T) → γ

/-- Oracles of `L` exist. With each of them, the probability that `A` halts within `T` steps, with a list of queries in
`E` and the output `y`, tends to `μ y`. As `μ` has mass one, the probability of halting with queries in `E` tends to
one, and `μ` is the law of the output. -/
@[expose] def Algorithm.Ends {γ I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] (A : Algorithm γ)
    (L : OracleClass I O) (E : List I → Prop) (μ : PMF γ) : Prop :=
  L.Total ∧ ∀ K : ∀ W, AnswerLaw W, (∀ W, Obeys (K W) L) → ∀ y, Filter.Tendsto (fun T => (K (A.W T)).law.prob A.prog
    (A.told T) T A.input fun r => QueriesIn E r.side.base.log ∧ A.read T r.out = y) .atTop (nhds (μ y))

section
open Crypto Matrix

/-- The operators on the states `|y⟩|b⟩`. -/
abbrev GridOp (n p : ℕ) : Type := Matrix ((Fin n → ZMod (2 ^ p)) × Bool) ((Fin n → ZMod (2 ^ p)) × Bool) ℂ

/-- The rotation `𝒰_ε` of one qubit, controlled by `y`. -/
@[expose] noncomputable def rotation (p : ℕ) (x : Fin n → ℤ) (ε : ℝ) : GridOp n p := of fun u v =>
  if u.1 = v.1 then if u.2 = v.2 then √(1 - bias x ε v.1) else (bif u.2 then 1 else -1) * √(bias x ε v.1) else 0

/-- `p` binary digits for each coordinate of `y`, the lowest first; then `b`. -/
@[expose] def point (z : BitVec (n * p + 1)) : (Fin n → ZMod (2 ^ p)) × Bool :=
  (fun i => (pick (fun j => (finProdFinEquiv (i, j)).castSucc) z).toNat, z[Fin.last (n * p)])

variable (G : Type) [Gates G]

/-- A step on `w` qubits: a gate of `G`, or a copy of `𝒰` (of `𝒰⁻¹` if the bit is one) with a list of controls, on
the given qubits. -/
abbrev Step (n p w : ℕ) : Type := Placed w G ⊕ Bool × List (Fin w) × (Fin (n * p + 1) → Fin w)

/-- A circuit: the number of qubits, and the steps and measurements of single qubits. -/
abbrev Circ (n p : ℕ) : Type := Σ w : ℕ, List (Step G n p w ⊕ Fin w)

variable {G}

/-- The number of copies of `𝒰` and `𝒰⁻¹`. -/
@[expose] def Circ.copies (C : Circ G n p) : ℕ := (C.2.filterMap Sum.getLeft?).countP Sum.isRight

/-- The qubits of a copy are distinct and are not controls. -/
@[expose] def Step.WF {w : ℕ} : Step G n p w → Prop
  | .inl _ => True
  | .inr (_, cs, q) => q.Injective ∧ ∀ j, q j ∉ cs

/-- The qubits that are not only controls; a copy rotates the last of its qubits. -/
@[expose] def Step.target {w : ℕ} : Step G n p w → Set (Fin w)
  | .inl g => Common.target g
  | .inr (_, _, q) => {q (.last _)}

/-- A qubit that has been measured is only used as a control. -/
structure Circ.WF (C : Circ G n p) : Prop where
  steps : ∀ s, .inl s ∈ C.2 → s.WF
  measured : C.2.Pairwise fun s s' => ∀ q g, s = .inr q → s' = .inl g → q ∉ g.target

variable [Gates.Matrices G]

/-- The operator of a step. -/
@[expose] noncomputable def Step.mat {w : ℕ} (U : GridOp n p) : Step G n p w → Matrix (BitVec w) (BitVec w) ℂ
  | .inl g => g.operator
  | .inr (inv, cs, q) =>
    of fun u v => if ∀ c ∈ cs, v[c] then onQubits ((bif inv then Uᴴ else U).submatrix point point) q u v
      else if u = v then 1 else 0

/-- The states after the circuit, one for each sequence of outcomes, not normalized. -/
@[expose] noncomputable def branches (U : GridOp n p) {w : ℕ} :
    List (Step G n p w ⊕ Fin w) → (BitVec w → ℂ) → List (BitVec w → ℂ)
  | [], ψ => [ψ]
  | .inl s :: l, ψ => branches U l (s.mat U *ᵥ ψ)
  | .inr q :: l, ψ => [false, true].flatMap fun b => branches U l fun z => if z[q] = b then ψ z else 0

variable (G)

/-- For each circuit the state in which its qubits start: `|0⟩` on fresh qubits, and copies of the advice, if any. A
mixed state is a mixture of unit vectors. -/
abbrev Start (n p : ℕ) : Type := ∀ C : Circ G n p, PMF {ψ : BitVec C.1 → ℂ // ∑ y, ‖ψ y‖ ^ 2 = 1}

/-- The oracle that runs a circuit and measures all qubits at the end; the qubits that were measured before still hold
the outcomes. -/
@[expose] def circuits (σ : Start G n p) (U : GridOp n p) : OracleClass (Circ G n p) fun _ => List Bool := fun C =>
  {μ | C.WF → ∀ y : BitVec C.1, μ (some (.ofFn fun i : Fin C.1 => y[i])) =
    ∑' ψ₀, σ C ψ₀ * .ofReal ((branches U C.2 ψ₀.1).map (‖· y‖ ^ 2)).sum}

/-- Nothing is assumed. P03 Proposition 13.2, part (a), for every program with a coin that generates circuits with at
most `Q` copies of `𝒰` and `𝒰⁻¹` in all and reads their outcomes. -/
@[expose] def PriceQuantum [Enc G] : Prop :=
  ∀ (n p Q : ℕ) (x : Fin n → ℤ) (ε : ℝ) (σ : Start G n p) (γ : Type) (A : Algorithm γ) (μ ν : PMF γ),
    let few (l : List (Circ G n p)) := (∀ C ∈ l, C.WF) ∧ (l.map Circ.copies).sum ≤ Q
    1 ≤ n → 1 ≤ p → x ≠ 0 → 0 ≤ ε → ε ≤ 1 / 4 → A.Ends (circuits G σ (rotation p x ε)) few μ →
      A.Ends (circuits G σ (rotation p x 0)) few ν → μ.totalVariation ν ≤ 1.58 * Q * ε

end

/-- Nothing is assumed. P03 Proposition 13.2, part (b), for every program with a coin that makes at most `Q` queries.
The oracle answers `y` by a fresh bit with the law `a y` or `a₀ y`. -/
@[expose] def PriceClassical : Prop :=
  ∀ (n p Q : ℕ) (x : Fin n → ℤ) (ε : ℝ) (a a₀ : (Fin n → ZMod (2 ^ p)) → PMF Bool) (γ : Type) (A : Algorithm γ)
    (μ ν : PMF γ), 1 ≤ n → 1 ≤ p → x ≠ 0 → 0 ≤ ε → ε ≤ 1 / 4 →
    (∀ y, (a y).prob {true} = bias x ε y) → (∀ y, (a₀ y).prob {true} = bias x 0 y) →
    A.Ends (runs a) (·.length ≤ Q) μ → A.Ends (runs a₀) (·.length ≤ Q) ν → μ.totalVariation ν ≤ 1.16 * ε * √Q

open Euclid (Torus haar)

section
variable {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] {L : Submodule ℤ V}

/-- The density of `μ` with respect to the Haar probability measure `dz`. -/
@[expose] noncomputable def dens (μ : Measure (Torus L)) (z : Torus L) : ℝ := (μ.rnDeriv (haar L) z).toReal

/-- The differential entropy. -/
@[expose] noncomputable def ent (μ : Measure (Torus L)) : ℝ := -∫ z, dens μ z * log (dens μ z) ∂haar L

/-- The Kullback-Leibler divergence. -/
@[expose] noncomputable def kl (μ μ' : Measure (Torus L)) : ℝ := ∫ z, dens μ z * log (dens μ z / dens μ' z) ∂haar L

/-- The function that is maximized in Proposition 13.3. -/
@[expose] noncomputable def gain (a : Torus L → ℝ) (θ : ℝ) (μ : Measure (Torus L)) : ℝ := ∫ z, a z ∂μ + θ * ent μ

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] (L) (τ : ℝ)

/-- The image `μ₀` of `ν_τ`. -/
@[expose] noncomputable def noiseOn : Measure (Torus L) := (gaussianMeasure V τ).map (↑)

/-- The set `𝒦` of the measures `μ₀ * P`. -/
@[expose] def smoothed : Set (Measure (Torus L)) :=
  {μ | ∃ P : Measure (Torus L), IsProbabilityMeasure P ∧ μ = noiseOn L τ ∗ P}

end

/-- Nothing is assumed. P03 Proposition 13.3. Items (a), (b); the last two clauses say that the translates of `μ⋆` and
the measures `μ⋆ * P` satisfy the condition of the second item. -/
@[expose] def EntropyMax : Prop := ∀ (n : ℕ) (b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (τ δ θ : ℝ),
  let L := spannedLattice b
  ∀ a : Torus L → ℝ,
  let μ₀ := noiseOn L τ
  let 𝒦 := smoothed L τ
  let F := gain a θ
  0 < τ → Measurable a → (∀ z, 0 ≤ a z ∧ a z ≤ 1) → 0 < δ → δ ≤ ∫ z, a z ∂μ₀ - ∫ z, a z ∂haar L → 0 < θ →
    (∃ μ ∈ 𝒦, IsMaxOn F 𝒦 μ) ∧ ∀ μ ∈ 𝒦, IsMaxOn F 𝒦 μ →
      δ - θ * log (gaussianMass (1 / τ) (dual L : Set (EuclideanSpace ℝ (Fin n)))) ≤ ∫ z, a z ∂μ - ∫ z, a z ∂haar L ∧
      (∀ μ' ∈ 𝒦, ent μ ≤ ent μ' → θ * kl μ' μ ≤ ∫ z, a z ∂μ - ∫ z, a z ∂μ') ∧
      (∀ y, μ.map (· + y) ∈ 𝒦 ∧ ent μ ≤ ent (μ.map (· + y))) ∧
      ∀ P : Measure (Torus L), IsProbabilityMeasure P → μ ∗ P ∈ 𝒦 ∧ ent μ ≤ ent (μ ∗ P)

end QL.P03.Limits
