/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.PartFour
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.RingTheory.Trace.Basic

/-! # Paper 1, Part 5 (Sections 31 to 42): orthogonal decompositions and isometries

**What the paper proves.** On lattices of rank `m`, quantum programs compute the following with probability at least
`1 - ε`, in `m^(O(log m))` steps times a polynomial in the length of the input.
* Theorems 31.1 and 31.2 (b). The indecomposable orthogonal summands of a lattice with a rational Gram matrix, which
  solves search LIP for `ℤ^m`, and those that lie in a given sublattice.
* Abstract and Theorem 31.5. A linear isometry, if there is one, between integral lattices that are modules of rank
  `u ≤ log m` over a power-of-two cyclotomic ring. For every `u`, with a further factor `2^(u(u+1)/2)`, all linear
  isometries, as cosets of a `2`-group.
* Corollary 39.8. For a connected CM-order `A` and a lattice that is `A`-linearly isometric to `A^u` with the standard
  form, such an isometry.
* Theorem 31.7 and abstract. Generators of the normal `2`-subgroup `P(X♯, X)` of the automorphism group of an integral
  lattice `X`, and all isometries from `X` if this group spans the endomorphisms, as it does for Barnes-Wall lattices
  of rank `4^j` in one scaling; hence all isometries from these lattices in any scaling, which solves search LIP for
  them.

Further bounds and consequences.
* Theorems 31.2 (a) and 31.4. Given full-rank sets, the summands in a sublattice and generators of the `2`-groups
  `O(L; 𝔮)`, in polynomial quantum space and in a time that depends on the Gram-Schmidt norms.
* Theorems 38.3, 38.5 and Corollary 38.4. New bounds for the problems of Parts 1 and 4 on integral lattices and on
  ideals, which are asymptotically smaller on inputs of polynomial length (Table 31.1).
* Section 31.4. The bounds `2^(cn)` for search and distinguishing LIP at polynomial gap fail for certain
  families. How two conjectures of Ducas and van Woerden imply these bounds is stated in `PaperDetails`.
* Theorem 40.3, which contains 31.5: isometries that commute with an endomorphism `π` as in Definition 40.1.
  Proposition 42.1, Corollaries 42.4 and 42.6 (a): applications of the decomposition.

**What is assumed.** Nothing. Sets of gates as in Definition A.8 and Barnes-Wall lattices as in 31.7 (c) exist
(`ElementaryGatesExist` in `PartFour`, `BarnesWallLatticesExist`).

**How to read.** The input is given in `κ` machine words, `β = 64 κ`, and the program is told `κ`. Programs use the
steps and the gates of the machine, and quantum space is the number of qubits held at one time; the circuit in 38.3 (c)
is over any set of gates as in Definition A.8. Each statement has its own exponent `C`. Gram-Schmidt norms enter by
upper bounds for their squares. In 38.3 dual vectors `y` are written as the integers `b(y, e_i)`.

**Where things are.** The definitions stand below, in `Notions`, `PartFour` and `Common`. The steps of the proofs
(32.16, 33.2, 33.7, 34.3, 35.3, 36.3, 36.5, 37.13, 37.14, 38.1, 38.2, 39.3, 39.6, 41.3, 41.6, A.1), Remark 42.2,
Corollary 42.6 (b), all families of Section 31.4 and side sentences are in `PaperDetails/P01/PartFive`. Differences
from the print: `docs/departures.md`. -/

@[expose] public section

/-! ## Genus, gap, lower bounds for LIP, Construction A (Sections 31.4 and 42.3) -/

namespace QL.P01

open Crypto Matrix Real

variable {r : ℕ}

/-- `S` and `S'` are Gram matrices of one lattice over the subring `R` of the field `K`. -/
def EquivalentOver (R K : Type) [CommRing R] [Field K] [Algebra R K] (S S' : Square r ℚ) : Prop :=
  ∃ U : Matrix (Fin r) (Fin r) R, IsUnit U ∧ (U.map (algebraMap R K))ᵀ * S'.map (↑) * U.map (algebraMap R K) = S.map (↑)

/-- The genus: the classes over `ℚ` and over `ℤ_p` for all primes `p`. -/
def SameGenus (S S' : Square r ℚ) : Prop :=
  EquivalentOver ℚ ℚ S S' ∧ ∀ (p : ℕ) [Fact p.Prime], EquivalentOver ℤ_[p] ℚ_[p] S S'

/-- For the lattice with the Gram matrix `S`: the ratio of the Gaussian heuristic, the radius of a ball of volume
`√(det S)`, to the length of a shortest nonzero vector. -/
noncomputable def heuristicRatio (S : Square r ℚ) : ℝ :=
  (√S.det / MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) 1)) ^ (1 / r : ℝ) /
    sInf {l | ∃ x : Fin r → ℤ, x ≠ 0 ∧ l = √((fun i => (x i : ℚ)) ⬝ᵥ S *ᵥ (fun i => (x i : ℚ)) : ℚ)}

/-- Definition 42.5: the gap to the Gaussian heuristic, the larger of the ratios for the lattice and for its dual, which
has the Gram matrix `S⁻¹`. -/
noncomputable def gap (S : Square r ℚ) : ℝ := max (heuristicRatio S) (heuristicRatio S⁻¹)

open Filter in
/-- Integral lattices of growing rank `n i`, of polynomial bit length and polynomial gap. -/
def IsFamily (n : ℕ → ℕ) (Q : ∀ i, Square (n i) ℚ) : Prop :=
  StrictMono n ∧ (∀ i, (Q i).PosDef ∧ ∀ j k, ∃ z : ℤ, Q i j k = z) ∧
    ∃ a : ℕ, ∀ᶠ i in atTop, bitSize (Q i) ≤ n i ^ a ∧ gap (Q i) ≤ n i ^ a

/-- On `x` in at most `words` words the program returns a `good` output with probability `2/3`, within `t` steps and
qubits. -/
def SolvesOnShort {α β : Type} [Enc α] [Enc β] (P : Prog Empty Empty) (words : ℕ) (x : α) (t : ℝ) (good : β → Prop) :
    Prop :=
  ∀ κ ≤ words, Returns P κ x t t fun probability => 2 / 3 ≤ probability {y | good y}

open Filter in
/-- The program solves search LIP for almost all members within `2^(f n)` steps on all inputs of at most `n^a` words. -/
def Searches (P : Prog Empty Empty) (n : ℕ → ℕ) (Q : ∀ i, Square (n i) ℚ) (a : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ Q', EquivalentOver ℤ ℚ Q' (Q i) → SolvesOnShort P (n i ^ a) (Q i, Q') (2 ^ f (n i))
    fun U : Square (n i) => IsUnit U ∧ (rational U)ᵀ * Q i * rational U = Q'

open Filter in
/-- The same for distinguishing LIP: to say whether `Q'` belongs to the first of the two classes. -/
def Distinguishes (P : Prog Empty Empty) (n : ℕ → ℕ) (Q : ∀ i, Fin 2 → Square (n i) ℚ) (a : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ b Q', EquivalentOver ℤ ℚ Q' (Q i b) →
    SolvesOnShort P (n i ^ a) (Q i, Q') (2 ^ f (n i)) (· = decide (b = 0))

/-- The Gram matrices of `g Λ ⊥ (g + 1) Λ` and `Λ ⊥ g (g + 1) Λ`, where `Λ` has the Gram matrix `S`. -/
def scalePair {m : ℕ} (S : Square m ℚ) (g : ℕ) (b : Fin 2) : Square (m + m) ℚ :=
  let sum (a a' : ℕ) := fromBlocks ((a : ℚ) ^ 2 • S) 0 0 ((a' : ℚ) ^ 2 • S)
  (![sum g (g + 1), sum 1 (g * (g + 1))] b).reindex finSumFinEquiv finSumFinEquiv

variable {n : ℕ}

/-- Definition 42.5: the code `C ⊆ (ℤ/q)^n` has trivial hull, `C ∩ C^⊥ = 0`. -/
def HasTrivialHull {q : ℕ} (C : AddSubgroup (Fin n → ZMod q)) : Prop := ∀ y ∈ C, (∀ x ∈ C, x ⬝ᵥ y = 0) → y = 0

/-- Definition 42.5: `S` is a Gram matrix of the Construction A lattice `C + q ℤ^n`. -/
def IsConstructionA {q : ℕ} (C : AddSubgroup (Fin n → ZMod q)) (S : Square n ℚ) : Prop :=
  ∃ B : Square n, (∀ x, x ∈ Submodule.span ℤ (.range B) ↔ (fun i => (x i : ZMod q)) ∈ C) ∧ S = rational (B * Bᵀ)

end QL.P01

/-! ## Groups of isometries, Barnes-Wall lattices, lattices with an endomorphism `π` -/

namespace QL.P01

open Crypto Matrix Real

variable {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Isometries as outputs -/

/-- `H` is a finite `2`-group. -/
def IsFiniteTwoGroup (H : Set (GL (Fin r) ℚ)) : Prop := ∃ K : Subgroup (GL (Fin r) ℚ), H = K ∧ Finite K ∧ IsPGroup 2 K

/-- The matrices in `l` are elements of `H`. -/
def AreElementsOf (H : Set (GL (Fin r) ℚ)) (l : List (Square r ℚ)) : Prop := ∀ g ∈ l, ∃ h ∈ H, h.1 = g

/-- The group that the invertible matrices in `l` generate. -/
def generatedGroup (l : List (Square r ℚ)) : Set (GL (Fin r) ℚ) := Subgroup.closure {h : GL (Fin r) ℚ | h.1 ∈ l}

/-- The output lists elements of `H`, which generate `H` with probability at least `1 - ε`. -/
def GeneratorsOf (H : Set (GL (Fin r) ℚ)) (ε : ℚ) : (Set (List (Square r ℚ)) → ℝ) → Prop :=
  OneSided (AreElementsOf H) (generatedGroup · = H) ε

/-- The `α` generate a finite `2`-group `P`, and every member of `Φ` is `φ_i a` for exactly one `i` and `a ∈ P`. -/
def AreCosets (Φ : Square r ℚ → Prop) (φ α : List (Square r ℚ)) : Prop :=
  let P := generatedGroup α
  IsFiniteTwoGroup P ∧ ∀ g, Φ g → ∃! p : Fin φ.length × P, g = φ[p.1] * p.2.1.1

/-- Two lists `φ` and `α` are put out as one, the members of `φ` marked as right and those of `α` as left. -/
def TwoLists (Φ : List (Square r ℚ) → List (Square r ℚ) → Prop) (l : List (Square r ℚ ⊕ Square r ℚ)) : Prop :=
  Φ (l.filterMap Sum.getRight?) (l.filterMap Sum.getLeft?)

/-- The output lists members of `Φ`, and with probability at least `1 - ε` all of them. -/
def AllOf (Φ : Square r ℚ → Prop) (ε : ℚ) : (Set (List (Square r ℚ)) → ℝ) → Prop :=
  OneSided (∀ g ∈ ·, Φ g) (∀ g, g ∈ · ↔ Φ g) ε

/-- The output is a member of `Φ` or «none», and elements of `H`; with probability at least `1 - ε`, «none» is returned
only if `Φ` is empty, and the elements generate `H`. -/
def OneAndGenerators (Φ : Square r ℚ → Prop) (H : Set (GL (Fin r) ℚ)) (ε : ℚ) :
    (Set (Option (Square r ℚ) × List (Square r ℚ)) → ℝ) → Prop :=
  OneSided (fun y => (∀ φ ∈ y.1, Φ φ) ∧ AreElementsOf H y.2)
    (fun y => (y.1 = none → ∀ φ, ¬Φ φ) ∧ generatedGroup y.2 = H) ε

/-! ### Pairs of nested lattices `N ⊆ L`, endomorphism structures, the groups `O(L; 𝔮)` -/

/-- Definition 31.3: `𝔫 = Hom(L, N)`, the matrices that map `L` into `N`. -/
def homs (L N : Submodule ℤ (ι → ℚ)) : Submodule ℤ (Matrix ι ι ℚ) where
  carrier := {X | ∀ y ∈ L, X *ᵥ y ∈ N}
  zero_mem' y _ := by simp
  add_mem' ha hb y hy := by rw [add_mulVec]; exact N.add_mem (ha y hy) (hb y hy)
  smul_mem' c _ ha y hy := smul_mulVec c _ y ▸ N.smul_mem c (ha y hy)

/-- Definition 31.3: an endomorphism structure `Ω = (Ω_i)_i` is a list of finite sets of matrices; Theorem 31.4 asks
that none is empty. -/
abbrev EndomorphismStructure (r : ℕ) : Type := List (Finset (Square r ℚ))

/-- Definition 31.3: the ring `𝔯 = 𝔫_Ω` of the `X ∈ 𝔫` that commute with each `ω` for which `{ω}` is one of the
`Ω_i`. -/
def operatorRing (L N : Sublattice r) (Ω : EndomorphismStructure r) : Submodule ℤ (Square r ℚ) :=
  homs L N ⊓ (Subalgebra.centralizer ℤ {ω | {ω} ∈ Ω}).toSubmodule

/-- Definition 31.3: `O(L; 𝔮)`, the isometries `h` of `L` with `h Ω_i = Ω_i h` for all `i` and `h - 1 ∈ 𝔮`. -/
def isometryGroup (G : Square r ℚ) (L : Sublattice r) (Ω : EndomorphismStructure r) (𝔮 : Submodule ℤ (Square r ℚ)) :
    Set (GL (Fin r) ℚ) :=
  {h | IsIsometry G L G L h.1 ∧ (∀ A ∈ Ω, (h.1 * ·) '' (A : Set _) = (· * h.1) '' A) ∧ h.1 - 1 ∈ 𝔮}

/-! ### The groups `P(L, X)`; Barnes-Wall lattices -/

open scoped Pointwise in
/-- Definition 31.6: `P(L, X)`, the isometries `h` of `L` with `(h - 1) L ⊆ X` and `(h - 1) X ⊆ 2 L`. -/
def twoStepGroup (G : Matrix ι ι ℚ) (L X : Submodule ℤ (ι → ℚ)) : Set (GL ι ℚ) :=
  {h | IsIsometry G L G L h.1 ∧ h.1 - 1 ∈ homs L X ⊓ homs X ((2 : ℤ) • L)}

/-- `P(X♯, X)` for `X = ℤ^r`. -/
def dualTwoStepGroup (G : Square r ℚ) : Set (GL (Fin r) ℚ) := twoStepGroup G (G.toBilin'.dualSubmodule ℤ^r) ℤ^r

/-- The elements of `H` span all matrices. -/
def SpansMatrices (H : Set (GL ι ℚ)) : Prop := Submodule.span ℚ (Units.val '' H) = ⊤

/-- Definition 41.4: the `l`-th tensor power `M` of the module over `ℤ[√2]` that `(√2, 0)` and `(1, 1)` generate. -/
def balancedBarnesWall (l : ℕ) : Submodule (ℤ√2) ((Fin l → Fin 2) → ℤ√2) :=
  .span _ {z | ∃ x : Fin l → Fin 2 → ℤ√2, (∀ j, x j ∈ Submodule.span (ℤ√2) {![.sqrtd, 0], ![1, 1]}) ∧
    z = fun u => ∏ j, x j (u j)}

/-- Definition 41.4: the Barnes-Wall lattices `L_l = M ∩ ℚ^n` (`s = 1`) and `L'_l = {x | √2 x ∈ M}` (`s = √2`);
their vectors have integer entries, as `M ⊆ ℤ[√2]^n`. -/
def barnesWall (l : ℕ) (s : ℤ√2) : Set ((Fin l → Fin 2) → ℤ) := {z | (fun u => s * z u) ∈ balancedBarnesWall l}

/-- `Q` is a Gram matrix of a Barnes-Wall lattice of rank `4^j ≥ 4`, in any scaling: a positive multiple of the Gram
matrix of a basis of `L_(2j)` or `L'_(2j)`. -/
def IsScaledBarnesWall (Q : Square r ℚ) : Prop := ∃ j ≥ 1, r = 4 ^ j ∧
  ∃ (s : ℤ√2) (b : Fin r → (Fin (2 * j) → Fin 2) → ℤ) (scale : ℚ), (s = 1 ∨ s = .sqrtd) ∧ LinearIndependent ℤ b ∧
    ↑(spannedLattice b) = barnesWall (2 * j) s ∧ 0 < scale ∧ ∀ i k, Q i k = scale * (b i ⬝ᵥ b k : ℤ)

/-- The discriminant group `X♯/X = ℤ^r/G ℤ^r` is isomorphic to `𝔽₂^(r/2)`. -/
def HasBinaryDiscriminant (G : Square r) : Prop :=
  Nonempty (((Fin r → ℤ) ⧸ Submodule.span ℤ (.range G)) ≃+ (Fin (r / 2) → ZMod 2))

/-! ### Linear isometries; the endomorphism `π` -/

/-- `g` is an isometry of `ℤ^r` with `G` onto `ℤ^r` with `G'` that carries the operator `Z` to `Z'`. -/
def IsLinearIsometry (G Z G' Z' : Square r) (g : Square r ℚ) : Prop :=
  IsIsometry (rational G) ℤ^r (rational G') ℤ^r g ∧ g * rational Z = rational Z' * g

section

open scoped Pointwise

/-- Definition 40.1: an integral lattice `Λ = ℤ^r` with the Gram matrix `G` and an endomorphism `π` with the matrix `Z`,
`2Λ ⊆ πΛ` and `π^e Λ ⊆ 2Λ`; `Λ/πΛ` has `2^u` elements. -/
def IsPiPair (G Z : Square r) (e u : ℕ) : Prop :=
  let Λ := ℤ^r
  IsGramMatrix G ∧ 1 ≤ e ∧ (2 : ℤ) • Λ ≤ image (rational Z) Λ ∧ image (rational Z ^ e) Λ ≤ (2 : ℤ) • Λ ∧
    (image (rational Z) Λ).toAddSubgroup.relIndex Λ.toAddSubgroup = 2 ^ u

/-- The sublattices that the rows of the matrices generate. -/
def flagOf (V : List (Square r)) : List (Sublattice r) := V.map fun B => generated (.range B)

/-- Definition 40.1: a complete flag `Λ = V_0 ⊃ ⋯ ⊃ V_u = πΛ` of `Λ/πΛ`; each member has index `2` in the one before. -/
def IsCompleteFlag (Z : Square r) (u : ℕ) (V : List (Sublattice r)) : Prop :=
  V.length = u + 1 ∧ V.getD 0 ⊥ = ℤ^r ∧ V.getD u ⊥ = image (rational Z) ℤ^r ∧ ∀ i < u,
    V.getD (i + 1) ⊥ ≤ V.getD i ⊥ ∧ (V.getD (i + 1) ⊥).toAddSubgroup.relIndex (V.getD i ⊥).toAddSubgroup = 2

/-- The hypotheses of Theorem 40.3 on two such lattices of rank `r`, a flag and `ε`. -/
def ArePiInputs (G Z G' Z' : Square r) (e u : ℕ) (V : List (Square r)) (ε : ℚ) : Prop :=
  IsPiPair G Z e u ∧ IsPiPair G' Z' e u ∧ e ≤ r ∧ IsCompleteFlag Z u (flagOf V) ∧ 0 < ε ∧ ε ≤ 1 / 2

/-- `D`, the rank of the ring of the endomorphisms of `Λ ⊥ Λ'` that commute with `π ⊕ π'`. -/
noncomputable def commutantRank (Z Z' : Square r) : ℕ :=
  Module.finrank ℤ (Subalgebra.centralizer ℤ {(fromBlocks Z 0 0 Z' : Matrix _ _ ℤ)})

/-- `W = D^(2 log m) ∏_(j < ⌈log (2 u e)⌉) min(D, 2^(j+2) u)` -/
noncomputable def flagFactor (D m u e : ℕ) : ℝ :=
  (D : ℝ) ^ (2 * logb 2 m) * (∏ j ∈ Finset.range (Nat.clog 2 (2 * u * e)), min D (2 ^ (j + 2) * u) : ℕ)

/-- The group `P` of the isometries that commute with `π` and map each member of the flag onto itself. -/
def flagGroup (G Z : Square r) (V : List (Sublattice r)) : Set (GL (Fin r) ℚ) :=
  {α | IsLinearIsometry G Z G Z α.1 ∧ ∀ W ∈ V, image α.1 W = W}

/-- The group `P₁` of the isometries that commute with `π` and induce the identity on `Λ/πΛ`. -/
def residueGroup (G Z : Square r) : Set (GL (Fin r) ℚ) :=
  {α | IsLinearIsometry G Z G Z α.1 ∧ ∀ x ∈ ℤ^r, α.1 *ᵥ x - x ∈ image (rational Z) ℤ^r}

end

end QL.P01

/-! ## The bounds `T_k` and `T_(k,R)` for the number of steps -/

namespace QL.P01

open Real

/-- (31.1): `T_k(m, β) = (k m)^(2 log m) β^C` for `k ≥ 1` and `β = 64 κ`; `T_0 = β^C` is written out. Each theorem has
its own `C`; the largest serves all. -/
noncomputable def sharperTime (C k m κ : ℕ) : ℝ := ((k * m : ℕ) : ℝ) ^ (2 * logb 2 m) * (64 * κ : ℕ) ^ C

/-- `T_(k,R) = (k m)^(log R) β^C` with `R = max(R₁², min(1/τ, 10 m))`; for `R₁ = 12 m` and `τ = 0` the smaller bound
`T_k(m, β)` of the last sentence of Theorem 38.3. Here `k - 1` is the rank of the Gram matrix modulo two. -/
noncomputable def radiusTime {m : ℕ} (G : Square m) (C : ℕ) (R₁sq τ : ℚ) (κ : ℕ) : ℝ :=
  if R₁sq = (12 * m) ^ 2 ∧ τ = 0 then sharperTime C (rankModTwo G + 1) m κ else
    let R : ℚ := max R₁sq (if τ = 0 then 10 * m else min (1 / τ) (10 * m))
    (((rankModTwo G + 1) * m : ℕ) : ℝ) ^ logb 2 R * (64 * κ : ℕ) ^ C

end QL.P01

namespace QL.P01

open Crypto Matrix Real
open scoped Pointwise

/-! ## Main theorems -/

/-- Theorem 31.1: orthogonal decomposition. The output is a matrix `U ∈ GL_m(ℤ)` with `Uᵀ G U` block diagonal and the
number of the block of each column. With probability at least `1 - ε` the blocks are the indecomposable summands and, if
`G = Bᵀ B` with `B ∈ GL_m(ℤ)`, then `Uᵀ G U = 1` and `B U` is a signed permutation matrix. -/
def Theorem_31_1 : Prop := ∃ P C, ∀ m ≥ 1, ∀ (G : Square m ℚ) (ε : ℚ), G.PosDef → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
  Returns P κ (G, ε) (sharperTime C m m κ) (sharperTime C 1 m κ) (BlocksOf G ε)

/-- Theorem 31.2 (a): the indecomposable orthogonal summands of `L` that lie in `N`, given full-rank sets in `L` and in
`N♯` whose Gram-Schmidt norms `R₁`, `R₂` have squares at most `R₁sq`, `R₂sq`; `R = max(1, R₁ R₂)`. -/
def Theorem_31_2a : Prop := ∃ P, ∃ C : ℕ, ∀ r ≥ 1, ∀ (G V' : Square r ℚ) (B V : Square r) (ε R₁sq R₂sq : ℚ),
  let N := generated (.range B)
  let k := max 1 (rankModTwo B)
  let R := max 1 √(R₁sq * R₂sq : ℚ)
  G.PosDef → B.det ≠ 0 → 0 < ε → ε ≤ 1 / 2 → IsFullRankSet G ℤ^r (rational V) R₁sq →
  IsFullRankSet G (G.toBilin'.dualSubmodule N) V' R₂sq → ∀ κ, Returns P κ (G, B, V, V', ε)
    (min ((r : ℝ) ^ 2 + 1) (C * (k * r + √(k * r) * logb 2 (4 * r * R))) ^ (logb 2 R + C) * (64 * κ : ℕ) ^ C)
    ((64 * κ : ℕ) ^ C) (SummandsIn G N ε)

/-- Theorem 31.2 (b): the same without the full-rank sets. -/
def Theorem_31_2b : Prop := ∃ P C, ∀ r ≥ 1, ∀ (G : Square r ℚ) (B : Square r) (ε : ℚ),
  G.PosDef → B.det ≠ 0 → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
    Returns P κ (G, B, ε) (sharperTime C (max 1 (rankModTwo B)) r κ) (sharperTime C 1 r κ)
      (SummandsIn G (generated (.range B)) ε)

/-- Theorem 31.4: `O(L; 𝔮)` is a finite `2`-group (35.3 (c)); generators, given full-rank sets as in 31.2 (a) and
generators (printed: a basis) of a subgroup `𝔮` of `𝔯` with (31.2); the sets `Ω_i` are given as lists. -/
def Theorem_31_4 : Prop := ∃ P, ∃ C : ℕ, ∀ r ≥ 1, ∀ (G V' : Square r ℚ) (B V : Square r) (ε R₁sq R₂sq : ℚ)
  (Ω : List (List (Square r ℚ))) (generators : List (Square r ℚ)) (f : ℕ),
  let N := generated (.range B)
  let 𝔯 := operatorRing ℤ^r N (Ω.map List.toFinset)
  let 𝔮 := Submodule.span ℤ {X | X ∈ generators}
  let H := isometryGroup G ℤ^r (Ω.map List.toFinset) 𝔮
  let R := max 1 √(R₁sq * R₂sq : ℚ)
  let D := Module.finrank ℤ 𝔯
  let w := if f = 1 then D + 1 else D + ⌈C * logb 2 (4 * r * R) ^ 2⌉₊
  G.PosDef → B.det ≠ 0 → 0 < ε → ε ≤ 1 / 2 → IsFullRankSet G ℤ^r (rational V) R₁sq →
  IsFullRankSet G (G.toBilin'.dualSubmodule N) V' R₂sq → [] ∉ Ω →
  𝔮 ≤ 𝔯 → (2 : ℤ) • 𝔯 ≤ 𝔮 → 𝔮 * 𝔮 ≤ 𝔮 → 1 ≤ f → 𝔮 ^ f ≤ (2 : ℤ) • 𝔯 → IsFiniteTwoGroup H ∧ ∀ κ,
    Returns P κ (G, B, V, V', ε, Ω, generators) ((w : ℝ) ^ (logb 2 (R * f) + C) * (64 * κ : ℕ) ^ C)
      ((64 * κ : ℕ) ^ C) (GeneratorsOf H ε)

/-- Theorem 31.5: for integral lattices of rank `m = u e`, `e = 2^a`, on which a root of unity of order `2 e` acts by
`Z` and `Z'`, linear isometries `φ_i : Λ → Λ'` and `α_j : Λ → Λ` that describe all linear isometries. -/
def Theorem_31_5 : Prop := ∃ P C, ∀ u ≥ 1, ∀ (a m : ℕ) (G G' Z Z' : Square m) (ε : ℚ), m = u * 2 ^ a →
  IsGramMatrix G → IsGramMatrix G' → Z ^ 2 ^ a = -1 → Z' ^ 2 ^ a = -1 → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
    Returns P κ (G, G', Z, Z', ε)
      (sharperTime C 1 m κ +
        (2 ^ (u * (u + 1) / 2) : ℕ) * (u : ℝ) ^ (3 * logb 2 m) * (m : ℝ) ^ (5 / 2 * logb 2 m) * (64 * κ : ℕ) ^ C)
      (sharperTime C 1 m κ) <| OneSided (ε := ε)
      (TwoLists fun φ α => (∀ g ∈ φ, IsLinearIsometry G Z G' Z' g) ∧ ∀ g ∈ α, IsLinearIsometry G Z G Z g)
      (TwoLists (AreCosets (IsLinearIsometry G Z G' Z')))

/-- Abstract (module-LIP), and the first paragraph of Section 31: for modules of rank `u ≤ log m` as in Theorem 31.5, a
linear isometry or `none`, in `m^(O(log m)) β^C` steps; with probability at least `1 - ε`, `none` only if there is no
linear isometry. -/
def Abstract_moduleIsometries : Prop := ∃ P, ∃ C d : ℕ, ∀ u ≥ 1, ∀ (a m : ℕ) (G G' Z Z' : Square m) (ε : ℚ),
  m = u * 2 ^ a → u ≤ logb 2 m → IsGramMatrix G → IsGramMatrix G' → Z ^ 2 ^ a = -1 → Z' ^ 2 ^ a = -1 →
  0 < ε → ε ≤ 1 / 2 → ∀ κ,
    let IsWanted := IsLinearIsometry G Z G' Z'
    Returns P κ (G, G', Z, Z', ε) ((m : ℝ) ^ (d * logb 2 m) * (64 * κ : ℕ) ^ C) (sharperTime C 1 m κ)
      (OneSided (∀ g ∈ ·, IsWanted g) (fun o : Option _ => o = none → ∀ g, ¬IsWanted g) ε)

/-- Corollary 39.8. Let `A` be a connected CM-order with the basis `b` and the conjugation `bar`, acting by `ρ` on the
lattice `ℤ^m` with the Gram matrix `G`. If this is isometric to `A^u` with the form `∑ Tr(x_i ȳ_i)`: the matrix `Φ` of
an `A`-linear isometry in the basis `b`, with probability at least `1 - ε`, in `T_u(m, β)` steps and quantum space
`T_1(m, β)`. -/
def Corollary_39_8 : Prop := ∃ P C, ∀ u ≥ 1, ∀ (n m : ℕ) (A : Type) [CommRing A] [IsReduced A] [Nontrivial A]
  (b : Module.Basis (Fin n) ℤ A) (bar : A ≃+* A) (G : Square m) (ρ : A →+* Square m) (ε : ℚ),
  let IsStandard (Φ : Matrix (Fin u × Fin n) (Fin m) ℤ) :=
    let φ (x : Fin m → ℤ) (i : Fin u) := ∑ k, (Φ *ᵥ x) (i, k) • b k
    φ.Bijective ∧ (∀ a x, φ (ρ a *ᵥ x) = a • φ x) ∧
      ∀ x y, ∑ i, Algebra.trace ℤ A (φ x i * bar (φ y i)) = x ⬝ᵥ G *ᵥ y
  m = u * n → (∀ (ψ : A →+* ℂ) x, ψ (bar x) = starRingEnd ℂ (ψ x)) → (∀ e : A, e * e = e → e = 0 ∨ e = 1) →
  IsGramMatrix G → (∀ a, (ρ a)ᵀ * G = G * ρ (bar a)) → (∃ Φ, IsStandard Φ) → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
    Returns P κ
      (fun k => Algebra.leftMulMatrix b (b k), of fun l k => b.repr (bar (b k)) l, G, fun k => ρ (b k), ε)
      (sharperTime C u m κ) (sharperTime C 1 m κ) (OneSided (fun _ => True) IsStandard ε)

/-- Theorem 31.7 (a): `P(X♯, X)` is a `2`-subgroup of `O(X)` that isometries carry along (so it is normal);
generators. -/
def Theorem_31_7a : Prop := ∃ P C, ∀ n ≥ 2, ∀ G : Square n, IsGramMatrix G →
  let X := ℤ^n
  IsFiniteTwoGroup (dualTwoStepGroup (rational G)) ∧
  (∀ h ∈ dualTwoStepGroup (rational G), IsIsometry (rational G) X (rational G) X h.1) ∧
  (∀ (G' : Square n ℚ) (φ : GL (Fin n) ℚ), IsIsometry (rational G) X G' X φ.1 →
    (fun h => φ * h * φ⁻¹) '' dualTwoStepGroup (rational G) = dualTwoStepGroup G') ∧
  ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 2 → ∀ κ, Returns P κ (G, ε) (sharperTime C n n κ) (sharperTime C 1 n κ)
    (GeneratorsOf (dualTwoStepGroup (rational G)) ε)

/-- Theorem 31.7 (b): if `P(X♯, X)` spans the endomorphisms, all isometries `X → X'` (none unless the ranks agree). -/
def Theorem_31_7b : Prop := ∃ P C, ∀ n ≥ 2, ∀ (n' : ℕ) (G : Square n) (G' : Square n' ℚ) (ε : ℚ), IsGramMatrix G →
  G'.PosDef → 0 < ε → ε ≤ 1 / 2 → SpansMatrices (dualTwoStepGroup (rational G)) → ∀ κ,
    Returns P κ (G, G', ε) (sharperTime C n n κ) (sharperTime C 1 n κ) <| AllOf (ε := ε)
      fun g => ∃ h : n = n', IsIsometry (rational G) ℤ^n (G'.submatrix (.cast h) (.cast h)) ℤ^n g

/-- Theorem 31.7 (c): the hypothesis of (b) holds for Barnes-Wall lattices of rank `n = 4^j ≥ 4` with
`X♯/X ≅ 𝔽₂^(n/2)`. -/
def Theorem_31_7c : Prop := ∀ n (G : Square n), IsScaledBarnesWall (rational G) → HasBinaryDiscriminant G →
  SpansMatrices (dualTwoStepGroup (rational G))

/-- For each rank `4^j ≥ 4` there is a lattice as in 31.7 (c) (Lemma 41.5). -/
def BarnesWallLatticesExist : Prop :=
  ∀ j ≥ 1, ∃ G : Square (4 ^ j), IsScaledBarnesWall (rational G) ∧ HasBinaryDiscriminant G

/-- Abstract, and the text after Theorem 31.7: all isometries `X → X'`, hence search LIP, for Barnes-Wall lattices `X`
of rank `4^j` in any scaling, within the bounds of Theorem 31.7 (b). -/
def Abstract_barnesWall : Prop := ∃ P C, ∀ n n' (G : Square n ℚ) (G' : Square n' ℚ) (ε : ℚ), IsScaledBarnesWall G →
  G'.PosDef → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
    Returns P κ (G, G', ε) (sharperTime C n n κ) (sharperTime C 1 n κ) <| AllOf (ε := ε)
      fun g => ∃ h : n = n', IsIsometry G ℤ^n (G'.submatrix (.cast h) (.cast h)) ℤ^n g

/-- Theorem 38.3 (a): short dual vectors and a dual basis of Gram-Schmidt norm at most `12 m`. -/
def Theorem_38_3a : Prop := ∃ P C, ∀ m ≥ 1, ∀ G : Square m, IsGramMatrix G → ∀ κ,
  LasVegas P κ G (sharperTime C 1 m κ) (sharperTime C 1 m κ) fun y : Square m × Square m =>
    IsShortDualSet G y.1 ∧ IsUnit y.2 ∧ IsDualFullRankSet G y.2 ((12 * m) ^ 2)

/-- The hypotheses of Theorem 38.3 (b) to (d). -/
def IsDualInput {m : ℕ} (G X : Square m) (R₁sq ε : ℚ) : Prop :=
  IsGramMatrix G ∧ 1 ≤ R₁sq ∧ R₁sq ≤ (12 * m) ^ 2 ∧ IsDualFullRankSet G X R₁sq ∧ 0 < ε ∧ ε ≤ 1 / 2

/-- Theorem 38.3 (b): all lattice points within distance `1 - τ` of `t`, in polynomial quantum space. -/
def Theorem_38_3b : Prop := ∃ P C, ∀ m ≥ 1, ∀ (G X : Square m) (R₁sq ε τ : ℚ) (t : Fin m → ℚ),
  IsDualInput G X R₁sq ε → 0 ≤ τ → τ ≤ 1 / 2 → ∀ κ,
    Returns P κ (G, X, R₁sq, τ, ε, t) (radiusTime G C R₁sq τ κ) ((64 * κ) ^ C) (PointsWithin G t (1 - τ) ε)

/-- The hypotheses of Theorem 38.3 (c), with (Width for radius `1 - τ`). -/
def IsRadiusInput {m : ℕ} (G X : Square m) (R₁sq ε τ : ℚ) (Sigma : Square m ℚ) : Prop :=
  IsDualInput G X R₁sq ε ∧ 0 ≤ τ ∧ τ ≤ 1 / 2 ∧ HasWidthForRadius G Sigma ε (1 - τ)

/-- Theorem 38.3 (c): a sample of the discrete Gaussian on the dual lattice. And, over every set of gates as in
Definition A.8, a unitary circuit that prepares the Gaussian state. -/
def Theorem_38_3c : Prop :=
  (∃ P C, ∀ m ≥ 1, ∀ (G X : Square m) R₁sq ε τ Sigma (c : Fin m → ℚ), IsRadiusInput G X R₁sq ε τ Sigma → ∀ κ,
    Returns P κ (G, X, R₁sq, τ, ε, Sigma, c) (radiusTime G C R₁sq τ κ) (radiusTime G C R₁sq τ κ)
      (Samples (gaussian G Sigma c) ε)) ∧
  ∀ gates : GateSet, gates.Elementary → ∃ W C C', ∀ m ≥ 1, ∀ (G X : Square m) R₁sq ε τ Sigma (c : Fin m → ℚ),
    IsRadiusInput G X R₁sq ε τ Sigma → ∀ κ,
      WritesPreparation gates W C' κ (G, X, R₁sq, τ, ε, Sigma, c) (radiusTime G C R₁sq τ κ)
        (fun y => gaussian G Sigma c {y}) ε

/-- Theorem 38.3 (d): the indecomposable unimodular summands, in `(k m)^(log R₁²) β^C` steps (for `R₁ = 12 m` in
`T_k(m, β)` steps, which is less) and in polynomial quantum space. -/
def Theorem_38_3d : Prop := ∃ P C, ∀ m ≥ 1, ∀ (G X : Square m) (R₁sq ε : ℚ), IsDualInput G X R₁sq ε → ∀ κ,
  let k := rankModTwo G + 1
  let steps := if R₁sq = (12 * m) ^ 2 then sharperTime C k m κ else ((k * m : ℕ) : ℝ) ^ logb 2 R₁sq * (64 * κ : ℕ) ^ C
  Returns P κ (G, X, R₁sq, ε) steps ((64 * κ) ^ C)
    (OneSided (AreUnimodularSummands G) (AreAllUnimodularSummands G) ε)

/-- Corollary 38.4: the Gaussian sampler with the bound `T₁`, under (Width for radius `1/√2`). As in Corollary 1.5,
the advice string is a set of short dual vectors. -/
def Corollary_38_4 : Prop :=
  ∃ A₀ A₁ C, IsSampler A₀ A₁ (sharperTime C 1) C fun G Sigma ε => HasWidthForRadius G Sigma ε (1 / √2)

/-- Theorem 38.5, for a number field `K` of degree `n` that is Galois over a totally real subfield and has `k` complex
conjugations; `Z = k + ln 2n`. Las Vegas programs compute (a) an integral form on an ideal `𝔪` that lies between
`a ‖x‖²/3` and `a ‖x‖²` for a number `a ≤ C n Z Nm(𝔪)^(-2/n)`, (b) `n` independent elements of an ideal `I` of norm at
most `C n Z^(1/2) rd_K λ₁(I)`, (c) for an ideal of a subfield, as many as its degree, with its root discriminant in
the bound, and (d) an advice string, from which `I₁` samples discrete Gaussians on `I`. They take `k^(log n) T₁(n, β)`
steps on average, `I₁` always at most `T₁(n, β)` steps, and the quantum space is `T₁(n, β)`, which also bounds
the number of qubits of Definition A.8. -/
def Theorem_38_5 : Prop := ∃ C C',
  let T := sharperTime C' 1
  (∃ P, FindsForms C T P) ∧ (∃ P, FindsShortVectors C T P) ∧ (∃ P, FindsShortVectorsInSubfields C T P) ∧
    ∃ I₀ I₁, SamplesFromIdeals C T I₀ I₁

/-- Section 31.4, second half: the bound for search LIP fails for `ℤ^n`, that for distinguishing
LIP for `2ℤ^m ⊥ 3ℤ^m` and `ℤ^m ⊥ 6ℤ^m`, each by one program for all `c` and all bounds `n^a` for the length of the
input. -/
def Abstract_lowerBoundsFail : Prop :=
  (IsFamily (· + 1) (fun _ => 1) ∧ ∃ P, ∀ c > (0 : ℝ), ∀ a, Searches P (· + 1) (fun _ => 1) a (c * ·)) ∧
  let n (i : ℕ) := (i + 1) + (i + 1)
  let Q (i : ℕ) : Fin 2 → Square (n i) ℚ := scalePair 1 2
  (∀ b, IsFamily n (Q · b)) ∧ (∀ i, SameGenus (Q i 0) (Q i 1)) ∧
    ∃ P, ∀ c > (0 : ℝ), ∀ a, Distinguishes P n Q a (c * ·)

/-! ## Further theorems -/

open Filter in
/-- Table 31.1: if `β` is bounded by a fixed polynomial in `m`, then `T_k(m, β) < T(m, β)` for `1 ≤ k ≤ m + 1` and all
large `m`, whatever the two exponents of `β` are. -/
def Statement_smallerBounds : Prop := ∀ C C' a : ℕ, ∀ᶠ m : ℕ in atTop, ∀ k ∈ Set.Icc 1 (m + 1), ∀ κ ≥ 1,
  64 * κ ≤ m ^ a → sharperTime C k m κ < runningTime C' m κ

/-- Theorem 40.3 (a): `P` is a `2`-group; generators of `P`, and an isometry that commutes with `π`, `π'` and maps the
flag `(V_i)` onto a given flag `(V'_i)`, or «none». -/
def Theorem_40_3a : Prop := ∃ P C, ∀ m ≥ 1, ∀ (G Z G' Z' : Square m) (e u : ℕ) (V : List (Square m)) (ε : ℚ),
  ArePiInputs G Z G' Z' e u V ε → IsFiniteTwoGroup (flagGroup G Z (flagOf V)) ∧
    ∀ V', IsCompleteFlag Z' u (flagOf V') → ∀ κ, Returns P κ (G, G', Z, Z', e, V, ε, V')
      (sharperTime C 1 m κ + flagFactor (commutantRank Z Z') m u e * (64 * κ : ℕ) ^ C) (sharperTime C 1 m κ)
      (OneAndGenerators (fun φ => IsLinearIsometry G Z G' Z' φ ∧ (flagOf V).map (image φ) = flagOf V')
        (flagGroup G Z (flagOf V)) ε)

/-- Theorem 40.3 (b): isometries `φ_i` that map the flag to distinct flags, and elements of `P`; with probability at
least `1 - ε` these generate `P`, and every isometry that commutes with `π`, `π'` is `φ_i α` for exactly one `i` and
`α ∈ P`. -/
def Theorem_40_3b : Prop := ∃ P C, ∀ m ≥ 1, ∀ (G Z G' Z' : Square m) (e u : ℕ) (V : List (Square m)) (ε : ℚ),
  let H := flagGroup G Z (flagOf V)
  ArePiInputs G Z G' Z' e u V ε → ∀ κ, Returns P κ (G, G', Z, Z', e, V, ε)
    (sharperTime C 1 m κ + (2 ^ (u * (u + 1) / 2) : ℕ) * flagFactor (commutantRank Z Z') m u e * (64 * κ : ℕ) ^ C)
    (sharperTime C 1 m κ) <| OneSided (ε := ε)
    (TwoLists fun φ α => (∀ g ∈ φ, IsLinearIsometry G Z G' Z' g) ∧
      (φ.Pairwise fun g g' => (flagOf V).map (image g) ≠ (flagOf V).map (image g')) ∧ AreElementsOf H α)
    (TwoLists fun φ α => generatedGroup α = H ∧ AreCosets (IsLinearIsometry G Z G' Z') φ α)

/-- Theorem 40.3 (c): `P₁` is a `2`-group; generators of `P₁`, and an isometry that commutes with `π`, `π'` and induces
a given isomorphism `Λ/πΛ → Λ'/π'Λ'`, or «none». The isomorphism is given by a matrix `Θ` that induces it. -/
def Theorem_40_3c : Prop := ∃ P C, ∀ m ≥ 1, ∀ (G Z G' Z' : Square m) (e u : ℕ) (V : List (Square m)) (ε : ℚ),
  let Λ := ℤ^m
  ArePiInputs G Z G' Z' e u V ε → IsFiniteTwoGroup (residueGroup G Z) ∧ ∀ Θ : Square m,
    (∀ x ∈ Λ, rational Θ *ᵥ x ∈ image (rational Z') Λ ↔ x ∈ image (rational Z) Λ) →
    (∀ y ∈ Λ, ∃ x ∈ Λ, rational Θ *ᵥ x - y ∈ image (rational Z') Λ) → ∀ κ,
      Returns P κ (G, G', Z, Z', e, V, ε, Θ)
        (sharperTime C 1 m κ + (commutantRank Z Z' : ℝ) ^ logb 2 (m ^ 2 * e) * (64 * κ : ℕ) ^ C) (sharperTime C 1 m κ)
        (OneAndGenerators
          (fun φ => IsLinearIsometry G Z G' Z' φ ∧ ∀ x ∈ Λ, rational Θ *ᵥ x - φ *ᵥ x ∈ image (rational Z') Λ)
          (residueGroup G Z) ε)

/-- Proposition 42.1: for `G₁ = Uᵀ G₂ U` and `c ≥ 3`, the form `b` is integral on `𝖬 = {(u, w) | w ≡ U u mod c}`, and
`𝖬` is the orthogonal sum of the graph of `U`, with the form `G₁`, and of the `(-(c - 1) z, U z)`, with the form
`(c - 1) G₁`. -/
def Proposition_42_1 : Prop := ∀ (m : ℕ) (G₁ G₂ U : Square m) (c : ℤ),
  IsGramMatrix G₁ → IsGramMatrix G₂ → IsUnit U → G₁ = Uᵀ * G₂ * U → 3 ≤ c →
  let b (u w u' w' : Fin m → ℤ) : ℚ := (u ⬝ᵥ G₁ *ᵥ u' + (c - 1) * w ⬝ᵥ G₂ *ᵥ w' : ℤ) / c
  let InM (u w : Fin m → ℤ) := ∀ i, w i ≡ (U *ᵥ u) i [ZMOD c]
  (∀ u w u' w', InM u w → InM u' w' → ∃ z : ℤ, b u w u' w' = z) ∧
  (∀ u w, InM u w ↔ ∃ x z, u = x + -(c - 1) • z ∧ w = U *ᵥ x + U *ᵥ z) ∧
  ∀ x z, b x (U *ᵥ x) (-(c - 1) • z) (U *ᵥ z) = 0 ∧ b x (U *ᵥ x) z (U *ᵥ z) = (x ⬝ᵥ G₁ *ᵥ z : ℤ) ∧
    b (-(c - 1) • x) (U *ᵥ x) (-(c - 1) • z) (U *ᵥ z) = ((c - 1) * x ⬝ᵥ G₁ *ᵥ z : ℤ)

/-- Corollary 42.4: the output of Theorem 31.1 for an integer Gram matrix, in polynomial quantum space, if the
Gram-Schmidt norm of the standard basis is at most `√g`. -/
def Corollary_42_4 : Prop := ∃ P, ∃ C : ℕ, ∀ m ≥ 1, ∀ (G : Square m) (ε g : ℚ), IsGramMatrix G → 0 < ε → ε ≤ 1 / 2 →
  IsFullRankSet (rational G) ℤ^m 1 g → ∀ κ,
    Returns P κ (G, ε) (((m : ℝ) ^ 2 + 1) ^ (logb 2 g + C) * (64 * κ : ℕ) ^ C) ((64 * κ : ℕ) ^ C)
      (BlocksOf (rational G) ε)

/-- Corollary 42.6 (a): for the Construction A lattice `L` of a code with trivial hull, an isometry `L → L'` or `none`;
with probability at least `1 - ε`, `none` only if there is no isometry. The program is given `q`, not the code. -/
def Corollary_42_6a : Prop := ∃ P, ∃ C : ℕ, ∀ m ≥ 1, ∀ q ≥ 2, ∀ (code : AddSubgroup (Fin m → ZMod q))
  (G G' : Square m ℚ) (ε : ℚ), HasTrivialHull code → IsConstructionA code G → G'.PosDef → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
    let IsWanted := IsIsometry G ℤ^m G' ℤ^m
    Returns P κ (q, G, G', ε) (sharperTime C m m κ + 2 ^ logb 2 (2 * m) ^ C * (64 * κ : ℕ) ^ C)
      (sharperTime C 1 m κ) (OneSided (∀ φ ∈ ·, IsWanted φ) (fun o : Option _ => o = none → ∀ φ, ¬IsWanted φ) ε)

end QL.P01
