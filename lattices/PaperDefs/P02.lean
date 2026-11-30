/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices
public import PaperDefs.Common.Circuits
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Paper 2: Approximate search SVP reduces to SIS and SIVP and, quantumly, to LWE and GapSVP

**What the paper proves.** Worst-case search problems on lattices of rank `n` reduce to average-case and to decision
problems. Most reductions find vectors that approximate the filtration by minima (Definition 1.2); such vectors solve
SVP, SIVP, SMP and SAP within the same factor. Here `δ` bounds the success probability or the advantage from below. The
reductions succeed with probability `1 - 2^(-n)` (17.5: `2/3`), in time polynomial in the length of the input and in the
numbers, such as `1/δ`, that each statement names.

* Theorem A, classical, with an oracle for `SIS_(n,m,q,β)`, `q ≥ C β √(n log n)`: vectors such that every sublattice
  `L' ≠ 0` lies in the span of those of norm at most `C β √n η_ε(L')`, hence the filtration within
  `C β √(n log (n m / δ))`; and CVP in rank `n - 1` within `C β √(n log (n m β / δ))`.
* Theorem B, classical, in the same rank, for `δ ≥ 2^(2-n)`: SIVP within `C √n g` from Hermite-SVP within `g` for a
  random lattice or its dual, with `O(n²/δ)` non-adaptive queries; the filtration within `C n^(3/2) √(log n) γ²` from
  `SIVP_γ`, and within `C n^(3/2) √(log (n / δ)) g²` from Hermite-SVP for a random lattice.
* Theorem C, quantum, with a circuit for search or decision `LWE_(k,m,q,α)`, `α q ≥ 2 √n`, `n ≤ k`: vectors as in
  Theorem A with `(C n / α) η_ε(L')`, hence the filtration within `C n √(log (n m ln (2/α) / δ)) / α`.
* Corollary 18.2, quantum, with a circuit for `GapSVP_γ` in rank `m + 1`, for `m ≥ max {n, 50}`, `γ ≤ 1.1^m` and
  `(7 γ m^(3/2))^(n/m) ≤ 0.2 √m`: the filtration within `O(n √(m log m) γ)`; for `γ ≤ n^c` the rank is `O_c(n)` and the
  factor `O_c(n^(3/2) √(log n) γ)`.
* Further on SIS: for suitable `m = O(n log n)` and `q, β ≤ poly(n)` it is equivalent to SVP, SIVP, SMP, SAP and CVP, up
  to polynomial factors and an increase of the rank (9.1); Theorem A (a) holds for Module-SIS (10.2); every modulus
  `q > β` gives the factor `C β √(n log (n m β_∞ / δ) / (1 - β²/q²))` (11.1), also for collisions of Ajtai's function
  (11.2).
* Further on random lattices: they are within `2^(-4n)` of Haar-random ones (13.5), for which Theorem B (a) holds as
  well (16.6); SIVP within `C n γ` from `SIVP_γ` on them (16.4); the filtration within `C √(n log (n / δ)) g g'` from
  primal-dual pairs (17.2); CVP within `C γ⁴ n^(7/2) log n` from `SIVP_γ` in rank `n + 1` (17.5).
* Further on LWE, for `n ≥ C' ln (n m ln (2/α) / δ)`: a sublattice between the terms of the smoothing filtration at `s`
  and at `C' √n s / α` (18.1), classically if `q ≥ 2^(n/2)` (23.1 (a)).

The statements `Abstract_…` give the consequences that the abstract announces.

**What is assumed.** Nothing. The quantum statements hold for every standard gate set; such sets exist
(`StandardGatesExist`).

**Conventions.** Lattices are given by rational bases and `β` by the integer `β²`. An oracle is a randomized function
without state. Each program is fixed before the sizes and inputs, the gate set before the quantum algorithms. The
equivalence after Corollary 9.1 is stated as its two directions: the problems reduce to SIS by `Abstract_SIS` and
Theorem A (b), and SIS reduces to each by Corollary 9.1 (c); `Corollary_9_1_parameters` gives numbers for which both
apply.

**Where things are.** The definitions stand below and in `Common`. `PaperDetails/P02` has the steps of the proofs
(Theorems 4.5, 6.6, 8.3, 14.4 and 19.6, Corollary 4.6, Proposition 16.1), Proposition 23.1 (b), remarks and the forms
`X_detailed`. For the differences from the printed text see `docs/departures.md`. -/

@[expose] public section

/-! ## The successive minima problem, the subspace avoiding problem and Hermite-SVP, in rank `n` -/

namespace QL.P02

open Common
open Euclid (successiveMinimum)

variable (n : ℕ) (γ : ℝ)

/-- `SMP_γ`, the successive minima problem: linearly independent vectors with `‖v_i‖ ≤ γ λ_i`. -/
def SMP : Search (RatMatrix n n) fun _ => Fin n → RatVector n :=
  ⟨HasIndependentColumns, fun B v => AreIndependentLatticeVectors B v ∧
    ∀ i, ‖toSpace (v i)‖ ≤ γ * successiveMinimum (latticeOf B) (i + 1)⟩

/-- `SAP_γ`, the subspace avoiding problem: a lattice vector outside a subspace, given by generators, that is shortest
up to the factor `γ`. -/
def SAP : Search (RatMatrix n n × List (RatVector n)) fun _ => RatVector n :=
  let S (l : List (RatVector n)) : Set (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (toSpace '' {v | v ∈ l})
  ⟨fun x => HasIndependentColumns x.1 ∧ ¬(latticeOf x.1 : Set _) ⊆ S x.2,
    fun x v => toSpace v ∈ (latticeOf x.1 : Set _) \ S x.2 ∧
    ∀ y ∈ (latticeOf x.1 : Set _) \ S x.2, ‖toSpace v‖ ≤ γ * ‖y‖⟩

/-- Hermite-SVP: a nonzero vector of norm at most `γ nd(L) = γ det(L)^(1/n)`. For `n ≥ 1`. -/
def HSVP : Search (RatMatrix n n) fun _ => RatVector n :=
  ⟨HasIndependentColumns, fun B v => toSpace v ∈ latticeOf B ∧ v ≠ 0 ∧
    ‖toSpace v‖ ≤ γ * Euclid.normalizedDet (latticeOf B)⟩

end QL.P02

/-! ## The vectors that Theorems A and C find, and the smoothing filtration (Section 3) -/

namespace QL.P02

open Common
open Euclid (dual smoothingParameter)

/-- A solution of `MinimaFiltration` (Definition 1.2) such that every sublattice `L' ≠ 0` lies in the span of the
vectors of norm at most `c η_ε(L')`. -/
def AllSublattices (n : ℕ) (γ c ε : ℝ) : Search (RatMatrix n n) fun _ => Fin n → RatVector n :=
  ⟨HasIndependentColumns, fun B v => (MinimaFiltration n γ).IsSolution B v ∧
    ∀ L' ≤ latticeOf B, L' ≠ ⊥ → ∀ x ∈ L',
      x ∈ Euclid.spanOfShort (fun i => toSpace (v i)) (c * smoothingParameter ε L')⟩

/-- Definition 3.1: `Λ` is smooth at `s`, relative to `ε`, if `ρ_(1/s)(W) ≤ (1 + ε)^(rk W)` for every sublattice `W` of
its dual. -/
def _root_.QL.Euclid.IsSmooth {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (ε s : ℝ) (Λ : Submodule ℤ F) :
    Prop :=
  ∀ W ≤ dual Λ, gaussianMass s⁻¹ (W : Set F) ≤ (1 + ε) ^ latticeRank W

/-- Definition 3.4: the largest sublattice of `L` that is smooth at `s`, the term `L_(s)` of the smoothing
filtration. -/
noncomputable def smoothTerm {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (ε : ℝ) (L : Submodule ℤ F)
    (s : ℝ) : Submodule ℤ F :=
  sSup {Λ | Λ ≤ L ∧ Euclid.IsSmooth ε s Λ}

/-- Definition 3.8: independent lattice vectors such that, for all `s > 0`, the term `L_(s)` lies in the span of those
of norm at most `γ s`. -/
def SmoothingFiltration (n : ℕ) (ε γ : ℝ) : Search (RatMatrix n n) fun _ => Fin n → RatVector n :=
  ⟨HasIndependentColumns, fun B v => AreIndependentLatticeVectors B v ∧
    ∀ s > 0, ∀ x ∈ smoothTerm ε (latticeOf B) s,
    x ∈ Euclid.spanOfShort (fun i => toSpace (v i)) (γ * s)⟩

/-- The members of a list as points. -/
noncomputable def points {n : ℕ} (B : List (RatVector n)) : Fin B.length → EuclideanSpace ℝ (Fin n) :=
  fun i => toSpace B[i]

/-- Given a basis of `L` and a rational `s > 0`, a basis `U` of a primitive sublattice of `L` that lies between `L_(s)`
and `L_(γ s)`. -/
def BasisBetween (n : ℕ) (ε γ : ℝ) : Search (RatMatrix n n × ℚ) fun _ => List (RatVector n) :=
  ⟨fun (B, s) => HasIndependentColumns B ∧ 0 < s, fun (B, s) U => let L' := spannedLattice (points U)
    LinearIndependent ℝ (points U) ∧ IsSaturated L' (latticeOf B) ∧
      smoothTerm ε (latticeOf B) s ≤ L' ∧ L' ≤ smoothTerm ε (latticeOf B) (γ * s)⟩

end QL.P02

/-! ## The problems that the oracles solve, beyond those of `Common/Lattices` -/

namespace QL.P02

open Common Matrix
open Euclid (successiveMinimum dual)

/-- Definition 12.1: a short nonzero vector of the lattice or, if the bit is set, of its dual. -/
def HermiteSVPOrDual (n : ℕ) (g : ℝ) : Search (RatMatrix n n) fun _ => RatVector n × Bool :=
  ⟨HasIndependentColumns, fun B (v, inDual) =>
    if inDual then toSpace v ∈ dual (latticeOf B) ∧ v ≠ 0 ∧ ‖toSpace v‖ ≤ g / Euclid.normalizedDet (latticeOf B)
    else (HSVP n g).IsSolution B v⟩

/-- Definition 17.1: a short nonzero vector of the lattice and `n` short independent vectors of its dual. -/
def PrimalDualPair (n : ℕ) (g g' : ℝ) : Search (RatMatrix n n) fun _ => RatVector n × (Fin n → RatVector n) :=
  ⟨HasIndependentColumns, fun B (u, w) => (HSVP n g).IsSolution B u ∧ LinearIndependent ℚ w ∧
    ∀ i, toSpace (w i) ∈ dual (latticeOf B) ∧ ‖toSpace (w i)‖ ≤ g' / Euclid.normalizedDet (latticeOf B)⟩

/-- Definition 10.1: Module-SIS over `ℤ[x]/(x^N + 1)`, on coefficient vectors; the problem of `P01.Theorem_Da`. -/
def ModuleSIS (N d m q : ℕ) (β : ℝ) : Search (Fin m → Fin d → Fin N → ZMod q) fun _ => Fin m → Fin N → ℤ :=
  ⟨fun _ => True,
    fun a z => z ≠ 0 ∧
      (∀ k, ∑ i, Negacyclic.ofCoefficients (fun j => (z i j : ZMod q)) * Negacyclic.ofCoefficients (a i k) = 0) ∧
    √(∑ i, ∑ j, z i j ^ 2 : ℤ) ≤ β⟩

/-- The matrix of `x`, which shifts each block of `N` coordinates cyclically, with `x^N = -1`. -/
def xMatrix (N n : ℕ) : RatMatrix n n := .of fun i j =>
  if (j.1 + 1) % N = 0 then (if i.1 + N = j.1 + 1 then -1 else 0) else if i.1 = j.1 + 1 then 1 else 0

/-- The lattice is closed under `x`. -/
def IsModuleLattice (N : ℕ) {n : ℕ} (B : RatMatrix n n) : Prop := ∀ j, toSpace (xMatrix N n *ᵥ B.col j) ∈ latticeOf B

/-- A nonzero vector of `Λ^⊥(A)` of norm at most `γ λ₁` or at most `γ √m det^(1/m)`. -/
def ShortInKernel (n m q : ℕ) (γ : ℝ) : Search (Matrix (Fin n) (Fin m) (ZMod q)) fun _ => Fin m → ℤ :=
  ⟨fun _ => True, fun A z => let x := Euclid.integerPoint z
    x ∈ kernelLattice A ∧ z ≠ 0 ∧ (‖x‖ ≤ γ * successiveMinimum (kernelLattice A) 1 ∨
      ‖x‖ ≤ γ * √m * Euclid.normalizedDet (kernelLattice A))⟩

/-- Two different strings of bits with the same image under Ajtai's function. -/
def Collision (n m q : ℕ) : Search (Matrix (Fin n) (Fin m) (ZMod q)) fun _ => (Fin m → Bool) × (Fin m → Bool) :=
  ⟨fun _ => True, fun A x => x.1 ≠ x.2 ∧
    A *ᵥ (fun j => ((x.1 j).toNat : ZMod q)) = A *ᵥ fun j => ((x.2 j).toNat : ZMod q)⟩

/-- SVP, SIVP, SMP, SAP and CVP on one type of instances (a basis, a target, generators of a subspace) and of
solutions (one vector or `n` vectors). -/
def latticeProblem (n : ℕ) (γ : ℝ) :
    Fin 5 → Search (RatMatrix n n × RatVector n × List (RatVector n)) fun _ => RatVector n ⊕ (Fin n → RatVector n)
  | 0 => ⟨fun x => HasIndependentColumns x.1, fun x y => ∃ v, y = .inl v ∧ (SVP n γ).IsSolution x.1 v⟩
  | 1 => ⟨fun x => HasIndependentColumns x.1, fun x y => ∃ v, y = .inr v ∧ (SIVP n γ).IsSolution x.1 v⟩
  | 2 => ⟨fun x => HasIndependentColumns x.1, fun x y => ∃ v, y = .inr v ∧ (SMP n γ).IsSolution x.1 v⟩
  | 3 => ⟨fun x => (SAP n γ).IsInstance (x.1, x.2.2), fun x y => ∃ v, y = .inl v ∧ (SAP n γ).IsSolution (x.1, x.2.2) v⟩
  | 4 => ⟨fun x => HasIndependentColumns x.1, fun x y => ∃ v, y = .inl v ∧ (CVP n γ).IsSolution (x.1, x.2.1) v⟩

end QL.P02

/-! ## Random integer lattices (Definition 12.2) and perturbed Haar-random lattices (Definition 16.5) -/

namespace QL.P02

open Haar (columnLattice)
open Common Real Matrix

/-- `S = 2^(14 n)` -/
def dilation (n : ℕ) : ℕ := 2 ^ (14 * n)

/-- `ω(τ) = max {0, 1 - |log τ|}`, for `τ > 0` -/
noncomputable def tent (τ : ℝ) : ℝ := max 0 (1 - |logb 2 τ|)

open Classical in
/-- The weight `m^(-n) ω(m / S^n)` of a sublattice of `ℤ^n` of index `m`, given by its Hermite normal form. -/
noncomputable def latticeWeight (n : ℕ) (H : Matrix (Fin n) (Fin n) ℤ) : ENNReal :=
  if IsHermiteForm H then .ofReal ((H.det : ℝ)⁻¹ ^ n * tent (H.det / dilation n ^ n)) else 0

/-- Definition 12.2, the distribution `𝒲_n`: the probabilities are proportional to these weights. -/
noncomputable def randomLattice (n : ℕ) : PMF (RatMatrix n n) := (PMF.weighted (latticeWeight n) 1).map (·.map (↑))

/-! ### Haar-random lattices -/

open MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-- A lattice of rank `n` is given by its determinant `τ > 0` and a point `Z SL_n(ℤ)`; it is `τ^(1/n) Z ℤ^n`. Here
`T` maps the lattice of the point `Y` onto `Λ`. -/
def MapsOnto (T : Matrix (Fin n) (Fin n) ℝ) (Y : ℝ × Haar.LatticeSpace n) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    Prop :=
  0 < Y.1 ∧ ∃ Z : Haar.SL n, Y.2 = QuotientGroup.mk Z ∧ Λ = columnLattice (T * Y.1 ^ (n : ℝ)⁻¹ • Z.1)

/-- Definitions 13.3 and 16.5: `ν` is the law of a rational basis `Θ` of `T Y`, where `Y` is Haar-random up to scaling
with a determinant in `(1/2, 2)`, and `‖T - Id‖ ≤ 2^(-5n)`; the joint law is otherwise arbitrary. -/
def IsPerturbedHaar (ν : PMF (RatMatrix n n)) : Prop :=
  ∃ (determinant : Measure ℝ) (μ : Measure (Haar.LatticeSpace n))
    (joint : Measure ((ℝ × Haar.LatticeSpace n) × Matrix (Fin n) (Fin n) ℝ × RatMatrix n n)),
    Haar.IsHaarRandom μ ∧ joint.fst = determinant.prod μ ∧ joint.snd.snd = ν.toMeasure ∧
    ∀ᵐ z ∂joint, z.1.1 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ ‖z.2.1 - 1‖ ≤ 2⁻¹ ^ (5 * n) ∧ HasIndependentColumns z.2.2 ∧
      MapsOnto z.2.1 z.1 (latticeOf z.2.2)

/-- `r^(-n²) ρ_r(U - Id)`, the Gaussian density on matrices with center `Id` and width `r`. -/
noncomputable def gaussianDensity (r : ℝ) (U : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  r⁻¹ ^ n ^ 2 * exp (-π * (∑ i, ∑ j, (U - 1) i j ^ 2) / r ^ 2)

end QL.P02

/-! ## What a classical reduction does with an oracle, and a quantum one with a circuit -/

namespace QL.P02

open Common

variable {α I J : Type} {O : I → Type} {O' : J → Type} [Enc α] [Enc I] [Enc J] [∀ x, Enc (O x)] [∀ x, Enc (O' x)]

/-- Given the numbers `a`, an instance of `A` and the oracle `𝒪`, the classical probabilistic program `P` returns a
solution with probability at least `p`, after at most `queries` queries, all `ok`. Whatever the oracle answers, its
time is polynomial in the length of the input and in `u`, a formula in the numbers `a`. -/
def SolvesWith (P : PolyOracleProgram) (u : ℕ) (a : α) (𝒪 : RandomFunction J O') (A : Search I O) (p : ℝ)
    (queries : ℕ∞ := ⊤) (ok : J → Prop := ⊤) : Prop :=
  ∀ x, A.IsInstance x → P.Runs u (a, x) 𝒪.spec ok queries fun μ => p ≤ A.wins x μ

/-- Given the numbers `a` and the oracle `𝒪`, `P₁` approximates the filtration by minima in rank `n` and `P₂` solves CVP
in rank `n - 1`, within `γ` and with probability at least `1 - 2^(-n)`. -/
def FindMinimaAndClosest (P₁ P₂ : PolyOracleProgram) (u₁ u₂ : ℕ) (a : α) (𝒪 : RandomFunction J O') (n : ℕ) (γ : ℝ) :
    Prop :=
  SolvesWith P₁ u₁ a 𝒪 (MinimaFiltration n γ) (1 - 2⁻¹ ^ n) ∧ SolvesWith P₂ u₂ a 𝒪 (CVP (n - 1) γ) (1 - 2⁻¹ ^ n)

/-- A quantum algorithm (Section 19.1) is a classical program `Q` that has circuits over the gate set run on fresh
qubits and on copies of a state. Given the numbers `a`, an instance of `A`, the circuit `D` and copies of its advice
`σ`, it returns a solution with probability at least `p`. Its time is polynomial in `u` and the length of the input,
and so are the sizes of its circuits and the number of copies, which it writes down. A circuit without advice has
`σ = |0⟩⟨0|`. -/
def SolvesWithCircuit {𝒢 : GateSet} (Q : PolyOracleProgram) (u : ℕ) (a : α) (D : QuantumCircuit 𝒢.Gate) (σ : D.State)
    (A : Search I O) (p : ℝ) : Prop :=
  ∀ x, A.IsInstance x → Q.Runs u ((a, x), D) (Density.laboratory σ.1 𝒢.Gate).spec ⊤ ⊤ fun μ => p ≤ A.wins x μ

/-- `𝒪` solves `GapSVP_γ` in rank `m + 1` on the instances of bit length at most `φ(m + b₀)`, where `b₀` is the bit
length of `γ` and `φ(t) = (t + 2)^degree`. -/
def SolvesGapSVP (degree m : ℕ) (γ : ℚ) (𝒪 : RandomFunction (RatMatrix (m + 1) (m + 1) × ℚ) fun _ => Bool) : Prop :=
  ∀ x, bitSize x ≤ (m + bitSize γ + 2) ^ degree → (GapSVP (m + 1) γ).IsInstance x →
    2 / 3 ≤ (GapSVP (m + 1) γ).wins x (𝒪 x)

end QL.P02

namespace QL.P02

open Haar (columnLattice)
open Common Crypto Real Matrix
open Euclid (successiveMinimum)

/-! ## Main theorems -/

/-- Theorem A: with an oracle for SIS of success probability at least `δ` and `q ≥ C β √(n log n)`, two classical
algorithms succeed with probability at least `1 - 2^(-n)`. (a) In rank `n`, independent lattice vectors such that every
sublattice `L' ≠ 0` lies in the span of those of norm at most `C β √n η_ε(L')`, `ε = (δ / (n m))^C`; they approximate
the filtration by minima within `C β √(n log (n m / δ))`. (b) CVP in rank `n - 1` within `C β √(n log (n m β / δ))`.
The time bounds hold for every oracle. -/
def Theorem_A : Prop := ∃ (C : ℕ) (P₁ P₂ : PolyOracleProgram), ∀ (n m q βsq : ℕ) [NeZero q] (δ : ℚ),
  2 ≤ n → 1 ≤ m → 2 ≤ q → 1 ≤ βsq → 0 < δ → δ ≤ 1 → C * √βsq * √(n * logb 2 n) ≤ q →
  let numbers := (n, m, q, βsq, δ)
  let u := m + ⌈1 / δ⌉₊
  let A := AllSublattices n (C * √βsq * √(n * logb 2 (n * m / δ))) (C * √βsq * √n) ((δ / (n * m)) ^ C)
  let A' := CVP (n - 1) (C * √βsq * √(n * logb 2 (n * m * √βsq / δ)))
  (∀ 𝒪, δ ≤ RandomFunction.success 𝒪 (SIS n m q √βsq) (uniformLaw _) →
    SolvesWith P₁ u numbers 𝒪 A (1 - 2⁻¹ ^ n) ∧ SolvesWith P₂ (u + ⌈√βsq⌉₊) numbers 𝒪 A' (1 - 2⁻¹ ^ n)) ∧
  (∀ B, A.IsInstance B → P₁.Halts u (numbers, B)) ∧ ∀ x, A'.IsInstance x → P₂.Halts (u + ⌈√βsq⌉₊) (numbers, x)

/-- Abstract, second sentence, and the text after Definition 1.2: search SVP, and also SMP, SIVP and SAP, reduce to SIS
with the hypotheses and the factor of Theorem A (a). For CVP see Theorem A (b). -/
def Abstract_SIS : Prop := ∃ (C : ℕ) (P₁ P₂ P₃ : PolyOracleProgram), ∀ (n m q βsq : ℕ) [NeZero q] (δ : ℚ) (𝒪),
  2 ≤ n → 1 ≤ m → 2 ≤ q → 1 ≤ βsq → 0 < δ → δ ≤ 1 → C * √βsq * √(n * logb 2 n) ≤ q →
  δ ≤ RandomFunction.success 𝒪 (SIS n m q √βsq) (uniformLaw _) →
    let γ := C * √βsq * √(n * logb 2 (n * m / δ))
    SolvesWith P₁ (m + ⌈1 / δ⌉₊) (n, m, q, βsq, δ) 𝒪 (SVP n γ) (1 - 2⁻¹ ^ n) ∧
    SolvesWith P₂ (m + ⌈1 / δ⌉₊) (n, m, q, βsq, δ) 𝒪 (SMP n γ) (1 - 2⁻¹ ^ n) ∧
    SolvesWith P₂ (m + ⌈1 / δ⌉₊) (n, m, q, βsq, δ) 𝒪 (SIVP n γ) (1 - 2⁻¹ ^ n) ∧
    SolvesWith P₃ (m + ⌈1 / δ⌉₊) (n, m, q, βsq, δ) 𝒪 (SAP n γ) (1 - 2⁻¹ ^ n)

/-- Theorem B, all in rank `n`: (a) SIVP from Hermite-SVP for a random lattice or its dual, with at most `C n²/δ`
non-adaptive queries; (b) the filtration by minima, and SVP, from a solver for SIVP; (c) the filtration from
Hermite-SVP for a random lattice. Each program is given only the numbers of its part. -/
def Theorem_B : Prop := ∃ (C : ℕ) (P₁ P₂ P₂' P₃ : PolyOracleProgram), ∀ n ≥ 2, ∀ g γ δ : ℚ,
  0 < g → 1 ≤ γ → 4 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 →
  ((∀ 𝒪, δ ≤ RandomFunction.success 𝒪 (HermiteSVPOrDual n g) (randomLattice n) →
      SolvesWith P₁ ⌈δ⁻¹⌉₊ (g, δ) 𝒪 (SIVP n (C * √n * g)) (1 - 2⁻¹ ^ n) ⌊C * n ^ 2 / δ⌋₊) ∧
    ∀ B : RatMatrix n n, HasIndependentColumns B → P₁.IgnoresAnswers ⌈δ⁻¹⌉₊ ((g, δ), B)) ∧
  (P₂.Reduces 0 γ (MinimaFiltration n (C * √n ^ 3 * √(logb 2 n) * γ ^ 2)) (SIVP n γ) (1 - 2⁻¹ ^ n) ∧
    P₂'.Reduces 0 γ (SVP n (C * √n ^ 3 * √(logb 2 n) * γ ^ 2)) (SIVP n γ) (1 - 2⁻¹ ^ n)) ∧
  ∀ 𝒪, δ ≤ RandomFunction.success 𝒪 (HSVP n g) (randomLattice n) →
    SolvesWith P₃ ⌈δ⁻¹⌉₊ (g, δ) 𝒪 (MinimaFiltration n (C * √n ^ 3 * √(logb 2 (n / δ)) * g ^ 2)) (1 - 2⁻¹ ^ n)

/-- Abstract, last paragraph: SIVP within `C √n g` and search SVP within the factor of Theorem B (c) reduce to
Hermite-SVP within `g` on random lattices of rank `n`. -/
def Abstract_random_lattices : Prop := ∃ (C : ℕ) (P₁ P₂ : PolyOracleProgram), ∀ n ≥ 2, ∀ g δ : ℚ,
  0 < g → 4 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 → ∀ 𝒪, δ ≤ RandomFunction.success 𝒪 (HSVP n g) (randomLattice n) →
    SolvesWith P₁ ⌈δ⁻¹⌉₊ (g, δ) 𝒪 (SIVP n (C * √n * g)) (1 - 2⁻¹ ^ n) ∧
    SolvesWith P₂ ⌈δ⁻¹⌉₊ (g, δ) 𝒪 (SVP n (C * √n ^ 3 * √(logb 2 (n / δ)) * g ^ 2)) (1 - 2⁻¹ ^ n)

/-- The hypotheses of Theorem C on the numbers. -/
def AdmissibleNumbers (n k m q : ℕ) (α δ : ℚ) : Prop :=
  2 ≤ n ∧ n ≤ k ∧ 1 ≤ m ∧ 2 ≤ q ∧ 0 < α ∧ α < 1 ∧ 0 < δ ∧ δ ≤ 1 ∧ 2 * √n ≤ α * q

/-- The number `ε = (δ / (n m ln (2/α)))^C` of Theorem C. -/
noncomputable def smoothingError (C n m : ℕ) (α δ : ℚ) : ℝ := (δ / (n * m * log (2 / α))) ^ C

/-- The statement of Theorem C for the constant `C`; Theorem 18.1 and Proposition 23.1 take their number `ε` from it.
The algorithm is also given the number `p` of digits that the circuit reads and a bit that says whether it is a solver
(Definition 20.1). -/
def TheoremCWith (C : ℕ) : Prop := ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ Q : PolyOracleProgram,
  ∀ (n k m q p : ℕ) [NeZero q] (α δ : ℚ) (solver) (D : QuantumCircuit 𝒢.Gate) (σ),
    AdmissibleNumbers n k m q α δ → D.WellFormed → AttacksLWE solver k m q p α δ (D.lawWithState σ) →
    SolvesWithCircuit Q ⌈m / δ⌉₊ (solver, k, m, q, p, α, δ) D σ (AllSublattices n
      (C * n * √(logb 2 (n * m * log (2 / α) / δ)) / α) (C * n / α) (smoothingError C n m α δ)) (1 - 2⁻¹ ^ n)

/-- Theorem C: given a `δ`-solver or a `δ`-distinguisher for `LWE_(k,m,q,α)` with `α q ≥ 2 √n` and `n ≤ k` as a circuit,
with copies of its quantum advice, a quantum algorithm finds with probability at least `1 - 2^(-n)` independent lattice
vectors such that every sublattice `L' ≠ 0` lies in the span of those of norm at most `(C n / α) η_ε(L')`, where
`ε = (δ / (n m ln (2/α)))^C`; as in Table 2, they approximate the filtration by minima in rank `n` within
`C n √(log (n m ln (2/α) / δ)) / α`. The time is polynomial in `m/δ` and the length of the input. -/
def Theorem_C : Prop := ∃ C, TheoremCWith C

/-- Abstract, third sentence: search SVP reduces quantumly to search and decision LWE, with the hypotheses, the
probability and the time of Theorem C and its factor for the filtration by minima. -/
def Abstract_LWE : Prop := ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ Q : PolyOracleProgram,
  ∀ (n k m q p : ℕ) [NeZero q] (α δ : ℚ) (solver) (D : QuantumCircuit 𝒢.Gate) (σ),
    AdmissibleNumbers n k m q α δ → D.WellFormed → AttacksLWE solver k m q p α δ (D.lawWithState σ) →
    SolvesWithCircuit Q ⌈m / δ⌉₊ (solver, k, m, q, p, α, δ) D σ
      (SVP n (C * n * √(logb 2 (n * m * log (2 / α) / δ)) / α)) (1 - 2⁻¹ ^ n)

/-- The hypotheses of Corollary 18.2 on the numbers. -/
def GapNumbersAdmissible (n m : ℕ) (γ : ℚ) : Prop :=
  2 ≤ n ∧ max n 50 ≤ m ∧ 1 ≤ γ ∧ γ ≤ 1.1 ^ m ∧ (7 * γ * m ^ (3 / 2 : ℝ)) ^ (n / m : ℝ) ≤ 0.2 * √m

/-- Corollary 18.2: given a circuit that solves `GapSVP_γ` in rank `m + 1` on the instances of polynomial bit length, a
quantum algorithm approximates the filtration by minima in rank `n` within `O(n √(m log m) γ)`, in time polynomial in
`m` and the length of the input. For `γ ≤ n^c` one can take `m = O_c(n)`, here a multiple of `n`, and the factor is
`O_c(n^(3/2) √(log n) γ)`. The circuit may have advice. -/
def Corollary_18_2 : Prop := ∃ C degree : ℕ,
  (∀ 𝒢 : GateSet, 𝒢.Standard → ∃ Q : PolyOracleProgram, ∀ (n m : ℕ) (γ : ℚ) (D : QuantumCircuit 𝒢.Gate) (σ),
    GapNumbersAdmissible n m γ → D.WellFormed → SolvesGapSVP degree m γ (D.deciderWithState σ) →
    SolvesWithCircuit Q m (m, γ) D σ (MinimaFiltration n (C * n * √(m * logb 2 m) * γ)) (1 - 2⁻¹ ^ n)) ∧
  ∀ c : ℕ, ∃ M M' : ℕ, ∀ n ≥ 2, let m := M * n
    C * n * √(m * logb 2 m) ≤ M' * n ^ (3 / 2 : ℝ) * √(logb 2 n) ∧
      ∀ γ : ℚ, 1 ≤ γ → γ ≤ n ^ c → GapNumbersAdmissible n m γ

/-- Abstract, last paragraph: for `γ ≤ n^c`, search SVP within `O_c(n^(3/2) √(log n)) γ` reduces quantumly to
`GapSVP_γ` in rank `m + 1 = O_c(n)`. The number `m` and the circuit are given, as in Corollary 18.2. -/
def Abstract_GapSVP : Prop := ∃ degree : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ Q : PolyOracleProgram,
  ∀ c : ℕ, ∃ M M' : ℕ, ∀ n ≥ 2, let m := M * n
    ∀ (γ : ℚ) (D : QuantumCircuit 𝒢.Gate) (σ),
      1 ≤ γ → γ ≤ n ^ c → D.WellFormed → SolvesGapSVP degree m γ (D.deciderWithState σ) →
      SolvesWithCircuit Q m (m, γ) D σ (SVP n (M' * n ^ (3 / 2 : ℝ) * √(logb 2 n) * γ)) (1 - 2⁻¹ ^ n)

/-! ## Further theorems

### Part 1: SIS -/

/-- After Definition 1.2: ordered by their norms, vectors that approximate the filtration by minima within `γ` solve
`SMP_γ` and `SIVP_γ`, and the first one solves `SVP_γ`; a shortest one outside a subspace solves `SAP_γ`. -/
def Statement_minimaFiltrationSolves : Prop := ∀ (n : ℕ) (γ : ℝ) (B : RatMatrix n n) (v : Fin n → RatVector n),
  1 ≤ γ → HasIndependentColumns B → (MinimaFiltration n γ).IsSolution B v →
  (∀ σ : Equiv.Perm (Fin n), (Monotone fun i => ‖toSpace (v (σ i))‖) → (SMP n γ).IsSolution B (v ∘ σ) ∧
    (SIVP n γ).IsSolution B (v ∘ σ) ∧ ∀ i, i.1 = 0 → (SVP n γ).IsSolution B (v (σ i))) ∧
  ∀ S, (SAP n γ).IsInstance (B, S) → let W := Submodule.span ℝ (toSpace '' {u | u ∈ S})
    (∃ i, toSpace (v i) ∉ W) ∧ ∀ i, toSpace (v i) ∉ W →
      (∀ j, toSpace (v j) ∉ W → ‖toSpace (v i)‖ ≤ ‖toSpace (v j)‖) → (SAP n γ).IsSolution (B, S) (v i)

/-- Corollary 9.1 (a), (b) and the last claim, for `q` prime to 3 and `2^(m-1) ≥ 4 m q^n`: the minima of `Λ^⊥(A)`; an
oracle that solves `SVP_γ` on `Λ^⊥(A)` for a uniform `A`, or Hermite-SVP within `γ √m`, is an oracle for SIS with
`β² = ⌊9 γ² m⌋`; if `q ≥ C γ √(m n log n)`, with it the filtration by minima in rank `n` and CVP in rank `n - 1` are
found within `C γ √(m n log (n m γ / δ))`. -/
def Corollary_9_1ab : Prop := ∃ (C : ℕ) (P₁ P₂ : PolyOracleProgram), ∀ (n m q : ℕ) [NeZero q] (γ δ : ℚ),
  2 ≤ n → 1 ≤ m → 2 ≤ q → q.Coprime 3 → 4 * m * q ^ n ≤ 2 ^ (m - 1) → 1 ≤ γ → 0 < δ → δ ≤ 1 →
    (∀ A : Matrix (Fin n) (Fin m) (ZMod q), successiveMinimum (kernelLattice A) 1 < 2 * √m) ∧
    3 / 4 ≤ (uniformLaw (Matrix (Fin n) (Fin m) (ZMod q))).prob {A | successiveMinimum (kernelLattice A) m < 3 * √m} ∧
    ∀ 𝒪, δ ≤ RandomFunction.success 𝒪 (ShortInKernel n m q γ) (uniformLaw _) →
      δ ≤ RandomFunction.success 𝒪 (SIS n m q √⌊9 * γ ^ 2 * m⌋₊) (uniformLaw _) ∧
      (C * γ * √(m * n * logb 2 n) ≤ q → FindMinimaAndClosest P₁ P₂ (m + ⌈1 / δ⌉₊) (m + ⌈1 / δ⌉₊ + ⌈γ⌉₊)
        (n, m, q, γ, δ) 𝒪 n (C * γ * √(m * n * logb 2 (n * m * γ / δ))))

/-- The statement of Corollary 9.1 (c) and its last claim for the problem `A m γ` in rank `m`: with a solver for it,
`P` is an oracle `𝒪'` for SIS, and `P₁`, `P₂` find the filtration by minima and solve CVP. -/
def SolverYieldsSIS (C : ℕ) {I V : ℕ → Type} [∀ m, Enc (I m)] [∀ m, Enc (V m)]
    (A : ∀ m, ℝ → Search (I m) fun _ => V m) : Prop :=
  ∃ P P₁ P₂ : PolyOracleProgram, ∀ (n m q : ℕ) [NeZero q] (γ : ℚ) (𝒪),
    2 ≤ n → 1 ≤ m → 2 ≤ q → q.Coprime 3 → 4 * m * q ^ n ≤ 2 ^ (m - 1) → 1 ≤ γ →
    RandomFunction.Solves 𝒪 (A m γ) (2 / 3) →
    (∃ 𝒪', (∀ x, P.Runs 0 (γ, x) 𝒪.spec ⊤ m (· = 𝒪' x)) ∧
      1 / 2 ≤ RandomFunction.success 𝒪' (SIS n m q √⌊9 * γ ^ 2 * m⌋₊) (uniformLaw _)) ∧
    (C * γ * √(m * n * logb 2 n) ≤ q →
      FindMinimaAndClosest P₁ P₂ m (m + ⌈γ⌉₊) (n, m, q, γ) 𝒪 n (C * γ * √(m * n * logb 2 (n * m * γ * 2))))

/-- Corollary 9.1 (c) and the last claim with `δ = 1/2`, for numbers as in (a), (b): a solver for SVP, SIVP, SMP, SAP or
CVP within `γ` in rank `m` yields, with at most `m` queries and in polynomial time, an oracle for SIS with
`β² = ⌊9 γ² m⌋` and success probability at least `1/2`; if `q ≥ C γ √(m n log n)`, with the solver the filtration in
rank `n` and CVP in rank `n - 1` are found within `C γ √(m n log (2 n m γ))`. -/
def Corollary_9_1c : Prop := ∃ C, SolverYieldsSIS C SVP ∧ SolverYieldsSIS C SIVP ∧ SolverYieldsSIS C SMP ∧
  SolverYieldsSIS C SAP ∧ SolverYieldsSIS C CVP

/-- After Corollary 9.1, with the parameters of the Overview: for `γ` and `1/δ` polynomial in `n` its hypotheses hold
for some `m = O(n log n)` and `q ≤ poly(n)`, and the factor is `O(γ n log n)`. -/
def Corollary_9_1_parameters : Prop :=
  ∀ C c : ℕ, ∃ K : ℕ, ∀ (n : ℕ) (γ δ : ℚ), 2 ≤ n → 1 ≤ γ → γ ≤ n ^ c → 0 < δ → δ ≤ 1 → 1 / δ ≤ n ^ c →
    ∃ m q : ℕ, 1 ≤ m ∧ 2 ≤ q ∧ q.Coprime 3 ∧ 4 * m * q ^ n ≤ 2 ^ (m - 1) ∧ C * γ * √(m * n * logb 2 n) ≤ q ∧
      m ≤ K * n * logb 2 n ∧ q ≤ n ^ K ∧ C * γ * √(m * n * logb 2 (n * m * γ / δ)) ≤ K * γ * n * logb 2 n

/-- Theorem 10.2: Theorem A (a) for module lattices and Module-SIS over `ℤ[x]/(x^N + 1)`, where `N = 2^a` and `q` is a
prime power. -/
def Theorem_10_2 : Prop := ∃ (C : ℕ) (P : PolyOracleProgram), ∀ (a d m q βsq : ℕ) [NeZero q] (δ : ℚ) (𝒪),
  let n := 2 ^ a * d
  2 ≤ n → 1 ≤ m → IsPrimePow q → 1 ≤ βsq → 0 < δ → δ ≤ 1 → C * √βsq * √(n * logb 2 n) ≤ q →
  δ ≤ RandomFunction.success 𝒪 (ModuleSIS (2 ^ a) d m q √βsq) (uniformLaw _) →
    let A := AllSublattices n (C * √βsq * √(n * logb 2 (n * m / δ))) (C * √βsq * √n) ((δ / (n * m)) ^ C)
    SolvesWith P (m + ⌈1 / δ⌉₊) (2 ^ a, d, m, q, βsq, δ) 𝒪
      ⟨fun B => HasIndependentColumns B ∧ IsModuleLattice (2 ^ a) B, A.IsSolution⟩
      (1 - 2⁻¹ ^ n)

/-- Theorem 11.1: every modulus `q > β`, for an oracle whose solutions have entries of absolute value at most `β_∞`. -/
def Theorem_11_1 : Prop := ∃ (C : ℕ) (P₁ P₂ : PolyOracleProgram), ∀ (n m q βsq βinf : ℕ) [NeZero q] (δ : ℚ) (𝒪),
  2 ≤ n → 2 ≤ m → 2 ≤ q → 1 ≤ βinf → βinf ^ 2 ≤ βsq → βsq < q ^ 2 → 0 < δ → δ ≤ 1 →
  δ ≤ RandomFunction.success 𝒪 (SISIn n m q {z | √(∑ j, z j ^ 2 : ℤ) ≤ √βsq ∧ ∀ j, |z j| ≤ βinf}) (uniformLaw _) →
    let γ := C * √βsq * √(n * logb 2 (n * m * βinf / δ) / (1 - βsq / q ^ 2))
    FindMinimaAndClosest P₁ P₂ (m + βinf + ⌈1 / δ⌉₊) (m + βinf + ⌈1 / δ⌉₊) (n, m, q, βsq, βinf, δ) 𝒪 n γ

/-- Corollary 11.2: the same with an oracle that finds collisions of Ajtai's function, for `q² > m`. -/
def Corollary_11_2 : Prop := ∃ (C : ℕ) (P₁ P₂ : PolyOracleProgram), ∀ (n m q : ℕ) [NeZero q] (δ : ℚ) (𝒪),
  2 ≤ n → 2 ≤ m → 2 ≤ q → m < q ^ 2 → 0 < δ → δ ≤ 1 → δ ≤ RandomFunction.success 𝒪 (Collision n m q) (uniformLaw _) →
    let γ := C * √(n * m * logb 2 (n * m / δ) / (1 - m / q ^ 2))
    FindMinimaAndClosest P₁ P₂ (m + ⌈1 / δ⌉₊) (m + ⌈1 / δ⌉₊) (n, m, q, δ) 𝒪 n γ

/-- After Corollary 11.2, with the parameters of the Overview: for the least `q ≥ 2` with `q² ≥ 2 ⌈2 n log q⌉` and
`m = ⌈2 n log q⌉` we have `q = Θ(√(n log n))`, every matrix has a collision, and the factor is `O(n log n)` if `1/δ`
is polynomial in `n`. -/
def Corollary_11_2_parameters : Prop := ∃ K : ℕ, ∀ c : ℕ, ∃ K' : ℕ, ∀ n ≥ 2, ∃ q m : ℕ,
  IsLeast {q : ℕ | 2 ≤ q ∧ 2 * ⌈2 * (n : ℕ) * logb 2 q⌉₊ ≤ q ^ 2} q ∧ m = ⌈2 * n * logb 2 q⌉₊ ∧
  √(n * logb 2 n) ≤ q ∧ q ≤ K * √(n * logb 2 n) ∧ 2 ≤ m ∧ m < q ^ 2 ∧ (Collision n m q).Total ∧
  ∀ δ : ℝ, 0 < δ → 1 / δ ≤ n ^ c → √(n * m * logb 2 (n * m / δ) / (1 - m / q ^ 2)) ≤ K' * (n * logb 2 n)

/-! ### Part 2: random lattices -/

open MeasureTheory in
open scoped Matrix.Norms.L2Operator in
/-- Proposition 13.5: let `ℒ ∼ 𝒲_n` and let `T` be independent with the Gaussian density of width `2^(-6n)`. Then
`‖T - Id‖ ≤ 2^(-5n)` except with probability `e^(-3^n)`, and `T⁻¹ S⁻¹ ℒ` is within `2^(-4n)` of a lattice that is
Haar-random up to scaling and whose determinant `τ` has the density `ω(τ) / (τ ln 2)`. Here `μ` is the law of
Haar-random lattices, and `point Λ` is the determinant and the class of `Λ`, which a lattice of rank `n` determines. -/
def Proposition_13_5 : Prop := ∃ C, ∀ n ≥ C, (∃! μ : Measure (Haar.LatticeSpace n), Haar.IsHaarRandom μ) ∧
  ∀ μ, Haar.IsHaarRandom μ →
  let noise := (Haar.lebesgue n).withDensity fun T => .ofReal (gaussianDensity (2⁻¹ ^ (6 * n)) T)
  let determinant := (volume.restrict (Set.Ioi 0)).withDensity fun τ => .ofReal (tent τ / (τ * log 2))
  noise.real {T | 2⁻¹ ^ (5 * n) < ‖T - 1‖} ≤ exp (-3 ^ n) ∧
  ∃ point : Submodule ℤ (EuclideanSpace ℝ (Fin n)) → ℝ × Haar.LatticeSpace n,
    (∀ Λ, Euclid.IsFullRankLattice Λ → MapsOnto 1 (point Λ) Λ) ∧
    let law := Measure.sum fun H => randomLattice n H • noise.map fun T =>
      point (columnLattice (T⁻¹ * (dilation n : ℝ)⁻¹ • H.map (↑)))
    ∀ B, MeasurableSet B → |law.real B - (determinant.prod μ).real B| ≤ 2⁻¹ ^ (4 * n)

/-- Corollary 16.4: worst-case SIVP within `C n γ` from SIVP within `γ` on random lattices. -/
def Corollary_16_4 : Prop := ∃ (C : ℕ) (P : PolyOracleProgram), ∀ n ≥ 2, ∀ γ δ : ℚ, 1 ≤ γ → 4 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 →
  ∀ 𝒪, δ ≤ RandomFunction.success 𝒪 (SIVP n γ) (randomLattice n) →
    SolvesWith P ⌈δ⁻¹⌉₊ (γ, δ) 𝒪 (SIVP n (C * n * γ)) (1 - 2⁻¹ ^ n)

/-- Corollary 16.6: for `δ ≥ 2^(3-n)`, SIVP within `C √n g` from an oracle that succeeds on all perturbed Haar-random
lattices, after at most `C n²/δ` queries, which are bases of bit length polynomial in `n`. -/
def Corollary_16_6 : Prop := ∃ (C : ℕ) (P : PolyOracleProgram), ∀ n ≥ 2, ∀ g δ : ℚ, 0 < g → 8 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 →
  ∀ 𝒪, (∀ ν, IsPerturbedHaar ν → δ ≤ RandomFunction.success 𝒪 (HermiteSVPOrDual n g) ν) →
    SolvesWith P ⌈δ⁻¹⌉₊ (g, δ) 𝒪 (SIVP n (C * √n * g)) (1 - 2⁻¹ ^ n) ⌊C * n ^ 2 / δ⌋₊
      fun Θ => HasIndependentColumns Θ ∧ bitSize Θ ≤ n ^ C

/-- Theorem 17.2: from primal-dual pairs, vectors that approximate the filtration by minima and the smoothing
filtration relative to `ε = (δ/n)^C` (Definition 3.8). -/
def Theorem_17_2 : Prop :=
  ∃ (C : ℕ) (P : PolyOracleProgram), ∀ n ≥ 2, ∀ g g' δ : ℚ, 0 < g → 0 < g' → 2 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 →
  ∀ 𝒪, δ ≤ RandomFunction.success 𝒪 (PrimalDualPair n g g') (randomLattice n) →
    SolvesWith P ⌈δ⁻¹⌉₊ (g, g', δ) 𝒪 ⟨HasIndependentColumns, fun B v =>
      (MinimaFiltration n (C * √(n * logb 2 (n / δ)) * g * g')).IsSolution B v ∧
        (SmoothingFiltration n ((δ / n) ^ C) (C * √n * g * g')).IsSolution B v⟩ (1 - 2⁻¹ ^ n)

/-- Corollary 17.5: CVP within `C γ⁴ n^(7/2) log n` in rank `n` reduces to SIVP in rank `n + 1`; the five problems
reduce to each other, with the rank raised by at most one and the factor `γ` replaced by `(n γ)^e`. The reductions
succeed with probability `2/3`, as the solvers do. -/
def Corollary_17_5 : Prop :=
  (∃ (C : ℕ) (P : PolyOracleProgram), ∀ n ≥ 2, ∀ γ : ℚ, 1 ≤ γ →
    P.Reduces 0 γ (CVP n (C * γ ^ 4 * √n ^ 7 * logb 2 n)) (SIVP (n + 1) γ) (2 / 3)) ∧
  ∃ e : ℕ, ∀ i j, ∃ d ≤ 1, ∃ P : PolyOracleProgram, ∀ n ≥ 2, ∀ γ : ℚ, 1 ≤ γ →
    P.Reduces 0 γ (latticeProblem n ((n * γ) ^ e) i) (latticeProblem (n + d) γ j) (2 / 3)

/-! ### Part 3: LWE -/

/-- Theorem 18.1, with the hypotheses and the number `ε` of Theorem C: for `n ≥ C' ln (n m ln (2/α) / δ)` and `s > 0`, a
quantum algorithm finds a basis `U` of a primitive sublattice between `L_(s)` and `L_(C' √n s / α)`, and as many
independent vectors `V` of it of norm at most `(C' n / α) s`. -/
def Theorem_18_1 : Prop := ∃ C C' : ℕ, 1 ≤ C' ∧ TheoremCWith C ∧
  ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ Q : PolyOracleProgram,
  ∀ (n k m q p : ℕ) [NeZero q] (α δ : ℚ) (solver) (D : QuantumCircuit 𝒢.Gate) (σ),
    AdmissibleNumbers n k m q α δ → C' * log (n * m * log (2 / α) / δ) ≤ n →
    D.WellFormed → AttacksLWE solver k m q p α δ (D.lawWithState σ) →
    let A := BasisBetween n (smoothingError C n m α δ) (C' * √n / α)
    SolvesWithCircuit Q ⌈m / δ⌉₊ (solver, k, m, q, p, α, δ) D σ
      (O := fun _ => List (RatVector n) × List (RatVector n)) ⟨A.IsInstance, fun (B, s) (U, V) =>
        A.IsSolution (B, s) U ∧ V.length = U.length ∧ LinearIndependent ℝ (points V) ∧
          ∀ i, points V i ∈ spannedLattice (points U) ∧ ‖points V i‖ ≤ C' * n / α * s⟩
      (1 - 2⁻¹ ^ n)

/-- Proposition 23.1 (a), with the number `ε` of Theorem C and the hypotheses of Theorem 18.1: for `q ≥ 2^(n/2)` and a
`δ`-distinguisher `T` that is given as an oracle, a classical algorithm finds a sublattice as in that theorem, in time
polynomial in `m/δ`, `k + p` and the length of the input. -/
def Proposition_23_1a : Prop := ∃ (C C' : ℕ) (P : PolyOracleProgram), 1 ≤ C' ∧ TheoremCWith C ∧
  ∀ (n k m q p : ℕ) [NeZero q] (α δ : ℚ) (T), AdmissibleNumbers n k m q α δ → C' * log (n * m * log (2 / α) / δ) ≤ n →
    √2 ^ n ≤ q → δ ≤ Cryptography.testAdvantage T (lweTorus k m q p α) (uniformLaw _) →
    SolvesWith P (⌈m / δ⌉₊ + k + p) (k, m, q, p, α, δ) (fun x => (T x).map some)
      (BasisBetween n (smoothingError C n m α δ) (C' * √n / α)) (1 - 2⁻¹ ^ n)

end QL.P02
