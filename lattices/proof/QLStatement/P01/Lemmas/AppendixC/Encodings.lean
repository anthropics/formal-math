/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Quotients
public import QLStatement.Base.Tie.Run.Trace
public import QLStatement.P01.Data.Modules
public import QLStatement.P01.Lemmas.AppendixC.Bits
public import QLStatement.P01.Text.Three.Tests

/-! TRUSTED. Appendix C of paper 1: what is computed or decided in polynomial time. Nothing is assumed. Inputs have
positive rank `r + 1` and are written as in Definition C.2, except in Lemmas C.1 (c) and C.3 (b), which say how their
lattices are given; `N = 2^k`. -/

public section

namespace QL

open Crypto Matrix Module Real
open scoped MatrixOrder

namespace AppC

variable (P : Prog Empty Empty) (C : ℕ)

/-- LEMMA C.1 (c), second assertion; for a lattice without `ζ` take `ζ = 1`. -/
@[expose] def Sublattices : Prop :=
  FPBy P C (ι := Σ r, Given (r + 1) × Submodule ℤ (Fin (r + 1) → ℤ)) (fun x => (x.2.1, hnfOf x.2.2))
    (fun x => (x.2.1.sub x.2.2, x.2.1.quot x.2.2, x.2.1.dual)) ∧
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] r (q : Given r) (b : Fin r → F)
    X ζ W, q.Realizes b X ζ → Euclid.IsSubmod ζ (latOf b W) X → (∃ b', (q.sub W).Realizes b' (latOf b W) ζ) ∧
      (∃ b', (q.quot W).Realizes b' (Euclid.quotientLattice (latOf b W) X) ζ) ∧
        ∃ b', q.dual.Realizes b' (Euclid.dual X) ζ

/-- Lattices over the rings `𝓞_N`. -/
abbrev Lattice : Type := Σ k r, LatData (EN k) (Fin (r + 1))

/-- Vectors over `E`. -/
abbrev Lattice.Vec (U : Lattice) : Type := Fin (U.2.1 + 1) → EN U.1

/-- Matrices over `E`. -/
abbrev Lattice.Form (U : Lattice) : Type := Matrix (Fin (U.2.1 + 1)) (Fin (U.2.1 + 1)) (EN U.1)

/-- The same, as tables of their entries. -/
abbrev Lattice.Table (U : Lattice) : Type := Fin (U.2.1 + 1) × Fin (U.2.1 + 1) → EN U.1

/-! ## Lemma C.3 -/

/-- The pseudo-basis of `W''`, then the Gram matrix of the components of its vectors orthogonal to `G₀ = W'_E`. -/
@[expose] noncomputable def quotientText {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι]
    {S : Interface} (T : Matrix ι ι (EN k)) (G₀ : Submodule (EN k) (ι → EN k)) (W : Submodule (ON k) (ι → EN k)) :
    Alg S ((ι → FractionalIdealOf (EN k)) × (ι → ι → EN k) × Matrix ι ι (EN k)) := do
  let p ← pseudoText G₀ fun _ : Unit => W
  return (p.1 (), p.2 (), ← Alg.step [103, 3, 10] (gramOn T.bilin fun i => orthPart G₀ T (p.2 () i)))

/-- A lattice with saturated submodules `W' ⊆ W`, given by bases or generators `l'`, `l` of `W'_E`, `W_E`. -/
structure Nested : Type where
  U : Lattice
  (l' l : List U.Vec)
  le : U.2.2.given l' ≤ U.2.2.given l

/-- The `(𝔟_i, f_i)` with `𝔟_i ≠ 0` are a pseudo-basis of a saturated `W''` with `W = W' ⊕ W''`, and with `H` they give
the encoding of `W / W'`. -/
structure Complements {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {U : LatData (EN k) ι} (W' W : U.lat.Saturated)
    (𝔟 : ι → FractionalIdealOf (EN k)) (f : ι → ι → EN k) (H : Matrix ι ι (EN k)) : Prop where
  basis : ∃ W'' : U.lat.Saturated, W'.1 ⊓ W''.1 = ⊥ ∧ W'.1 ⊔ W''.1 = W.1 ∧ (W' = ⊥ → W'' = W) ∧
    IsPseudoBasis W''.1 (fun i : {i // 𝔟 i ≠ 0} => 𝔟 i) fun i => f i
  gram : ∃ g : ι → ι → EN k, H = gramOn U.T.bilin g ∧ ∀ i, f i - g i ∈ W'.span ∧ ∀ s ∈ W'.span, s ⬝ᵥ U.T *ᵥ g i = 0
  quotient : ∀ [Fintype {i // 𝔟 i ≠ 0}], ∃ Q : LatData (EN k) {i // 𝔟 i ≠ 0}, (∀ i, Q.ideal i = 𝔟 i) ∧
    (∀ i j, Q.T i j = H i j) ∧ Q.lat.Isometric (U.lat.subquotient W' W)

/-- LEMMA C.3 (a). -/
@[expose] def PseudoBases : Prop := ∃ y, FPByText P C (fun x : Nested => (x.U.2.2, x.l', x.l))
    (fun x => quotientText x.U.2.2.T (x.U.2.2.given x.l').span (x.U.2.2.given x.l).1) y ∧
  ∀ x, Complements (x.U.2.2.given x.l') (x.U.2.2.given x.l) (y x).1 (y x).2.1 (y x).2.2

/-- A lattice `M` that is given by a `ℤ`-basis `b`, its Gram matrix `q.G` with respect to `tr ∘ h'` and the matrix `q.T`
of multiplication by `θ_1`. -/
structure Based : Type where
  (k n r : ℕ)
  M : HermitianLattice (EN k) (Fin n)
  b : Fin (r + 1) → Fin n → EN k
  q : ZGiven (r + 1)
  indep : LinearIndependent ℤ b
  span : Submodule.span ℤ (Set.range b) = M.carrierModule.restrictScalars ℤ
  gram : ∀ i j, (mean fun v => M.metric.bilinearAt v (b i) (b j)) = q.G i j
  mul : ∀ j, theta k 1 • b j = ∑ i, q.T i j • b i

/-- LEMMA C.3 (b). The output holds the encoding of `M` in the pseudo-basis. -/
@[expose] def ZBases : Prop := (∃ y, FPByText P C Based.q (fun x => x.q.text x.k rfl) y ∧ ∀ x,
    IsPseudoBasis x.M.carrierModule (y x).1.ideal (pseudoCols (y x) x.b).col ∧
      (y x).1.lat.IsIsometryOnto (pseudoCols (y x) x.b) x.M) ∧
  ∀ k n (h : Metric (EN k) (Fin n)) x y v, h.bilinearAt v x y =
    ∑ j : Fin (2 ^ k), (mean fun w => h.bilinearAt w (theta k j • x) y) * v (theta k j) / (tr (theta k j ^ 2) : ℚ)

/-! ## Lemma C.4 -/

/-- Symmetric matrices over `E`. -/
abbrev Symmetric (k r : ℕ) : Type := {F : Matrix (Fin (r + 1)) (Fin (r + 1)) (EN k) // F.IsSymm}

open Classical in
/-- LEMMA C.4 (a), of three programs. -/
structure Definiteness (P' P'' : Prog Empty Empty) : Prop where
  trace : ∀ k r (F : Symmetric k r), (TotPos F.1 ↔ (trMat F.1).PosDef) ∧
    ((∀ v : Place (EN k), (F.1.map v).PosSemidef) ↔ (trMat F.1).PosSemidef)
  definite : FPByText P C (ι := Σ k r, Symmetric k r) (·.2.2.1) (fun x => Test.positive true fun _ : Unit => x.2.2.1)
    fun x => decide (TotPos x.2.2.1)
  semidefinite : FPByText P' C (ι := Σ k r, Symmetric k r) (·.2.2.1)
    (fun x => Test.positive false fun _ : Unit => x.2.2.1)
    fun x => decide (∀ v : Place (EN x.1), (x.2.2.1.map v).PosSemidef)
  le : FPByText P'' C (ι := Σ k r, Symmetric k r × Symmetric k r) (fun x => (x.2.2.1.1, x.2.2.2.1))
    (fun x => Test.le (fun _ : Unit => x.2.2.1.1) fun _ => x.2.2.2.1) fun x => decide (TotLe x.2.2.1.1 x.2.2.2.1)

/-- LEMMA C.4 (b). -/
@[expose] def Eigenvalues : Prop :=
  FPByText P C (ι := Σ k r, Symmetric k r) (·.2.2.1) (fun x => tauText x.2.2.1) (fun x => tau0 x.2.2.1) ∧
  ∃ c : ℕ, ∀ k r (F : Symmetric k r) β, TotPos F.1 → bitLength F.1 ≤ β →
    IsPow2 (tau0 F.1) ∧ (2 ^ β ^ c)⁻¹ ≤ tau0 F.1 ∧ ∀ v : Place (EN k), (tau0 F.1 : ℝ) • (1 : Matrix _ _ ℝ) ≤ F.1.map v

/-- Real numbers `x` that are given by the rational numbers `e^(2x)`. -/
abbrev Logarithm : Type := {p : ℝ × ℚ // exp (2 * p.1) = p.2}

/-- The data of an inequality `∑ a_i deg W_i > a₀ x`; `c` lists the `a_i` with bases or generators of the `W_(i,E)`. -/
structure Inequality : Type where
  U : Lattice
  a₀ : ℤ
  x : Logarithm
  c : List (ℤ × List U.Vec)
  small : |a₀| ≤ max 2 U.2.2.lat.rank ^ 2 ∧ ∀ b ∈ c, |b.1| ≤ max 2 U.2.2.lat.rank ^ 2

/-- `∑ a_i deg W_i` -/
@[expose] noncomputable def Inequality.sum (z : Inequality) : ℝ :=
  (z.c.map fun b => b.1 * z.U.2.2.lat.metric.degree (z.U.2.2.given b.2).1).sum

/-- Whether `∑ a_j deg X_j > a₀ x` and whether `≥` holds, after multiplication by `-2N` and exponentiation;
`q = e^(2x)`. -/
@[expose] noncomputable def compareText {k : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι]
    [Fintype κ] [Enumeration κ] [Enc κ] {S : Interface} (T : Matrix ι ι (EN k)) (X : κ → Submodule (ON k) (ι → EN k))
    (a : κ → ℤ) (a₀ : ℤ) (q : ℚ) : Alg S (Bool × Bool) := do
  let e ← Test.degrees T X
  let p ← Alg.step [103, 4, 3, 5] (∏ j, e j ^ a j, q ^ (-((2 ^ k : ℕ) * a₀)))
  Alg.step [103, 4, 3, 6] (decide (p.1 < p.2), decide (p.1 ≤ p.2))

open Classical in
/-- LEMMA C.4 (c), of three programs; the tests for `>` and for `≥` are answered together. -/
structure Degrees (P' P'' : Prog Empty Empty) : Prop where
  numbers : ∃ e, FPByText P C (ι := Σ U : Lattice, List U.Vec) (fun x => (x.1.2.2, x.2))
      (fun x => Test.degrees x.1.2.2.T fun _ : Unit => (x.1.2.2.given x.2).1) e ∧
    ∀ x, exp (-(2 * 2 ^ x.1.1 * x.1.2.2.lat.metric.degree (x.1.2.2.given x.2).1)) = e x ()
  slope : FPByText P' C (ι := Σ U : Lattice, List U.Vec × Logarithm) (fun x => (x.1.2.2, x.2.1, x.2.2.1.2))
    (fun x => compareText x.1.2.2.T (fun b : Bool => bif b then (x.1.2.2.given x.2.1).1 else x.1.2.2.lat.carrierModule)
      (bif · then x.1.2.1 + 1 else -1) (x.1.2.1 + 1) x.2.2.1.2) fun x =>
    let U := x.1.2.2
    let d := U.lat.metric.degree (U.given x.2.1).1
    (decide (d > U.lat.slopeOfLattice + x.2.2.1.1), decide (d ≥ U.lat.slopeOfLattice + x.2.2.1.1))
  sums : FPByText P'' C (fun z : Inequality => (z.U.2.2, z.a₀, z.x.1.2, z.c))
    (fun z => compareText z.U.2.2.T (fun j => (z.U.2.2.given (z.c.get j).2).1) (fun j => (z.c.get j).1) z.a₀ z.x.1.2)
    fun z => (decide (z.sum > z.a₀ * z.x.1.1), decide (z.sum ≥ z.a₀ * z.x.1.1))

/-! ## Lemma C.6 (a) -/

/-- The family `g` generates the group of the `x` with `p x`. -/
@[expose] def Generates {V : Type} [AddCommGroup V] (g : List V) (p : V → Prop) : Prop :=
  ∀ x, x ∈ Submodule.span ℤ {y | y ∈ g} ↔ p x

/-- The HNF bases of `𝓞^♯ M = ⨁ 𝓞^♯ 𝔞_i e_i`, of `M^∨`, of the group of the forms with `F(e_i, e_l) ∈ (𝔞_i 𝔞_l)⁻¹`, and
of its subgroup of symmetric forms. -/
@[expose] noncomputable def moduleText {S : Interface} (U : Lattice) :
    Alg S (List U.Vec × List U.Vec × List U.Table × List U.Table) := do
  let 𝔰 ← Alg.step [103, 6, 4, 1] fun i => sharp (EN U.1) * U.2.2.ideal i
  let 𝔡 ← Alg.step [103, 6, 4, 2] fun i => (U.2.2.ideal i)⁻¹
  let 𝔣 ← Alg.step [103, 6, 4, 3] fun p : _ × _ => (U.2.2.ideal p.1 * U.2.2.ideal p.2)⁻¹
  let symmetric := LinearMap.ker (.id - .funLeft (EN U.1) (EN U.1) Prod.swap : U.Table →ₗ[EN U.1] U.Table)
  Alg.step [103, 6, 4, 4] (.ofFn (zb (directSumOfIdeals 𝔰)), .ofFn (zb (directSumOfIdeals 𝔡)),
    .ofFn (zb (directSumOfIdeals 𝔣)), .ofFn (zb (directSumOfIdeals 𝔣 ⊓ symmetric.restrictScalars (ON U.1))))

open Classical in
/-- LEMMA C.6 (a), of four programs. Functionals and forms are given by their matrices, and `y` by its values `z` on the
`ℤ`-basis of `𝓞^♯ M`. -/
structure Integrality (P₁ P₂ P₃ : Prog Empty Empty) : Prop where
  functional : FPByText P C (ι := Σ U : Lattice, U.Vec) (fun x => (x.1.2.2, x.2))
    (fun x => .step [103, 6, 2] (decide (∀ i, x.2 i ∈ (x.1.2.2.ideal i)⁻¹)))
    fun x => decide (x.2 ∈ dualModule x.1.2.2.lat.carrierModule)
  form : FPByText P₁ C (ι := Σ U : Lattice, U.Form) (fun x => (x.1.2.2, x.2))
    (fun x => Test.valued (fun _ : Unit => x.1.2.2) fun _ => x.2) fun x => decide (x.1.2.2.lat.HasIntegralValues x.2)
  generators : ∃ g : ∀ U : Lattice, List U.Vec × List U.Table × List U.Table,
    FPByText P₂ C (fun U : Lattice => U.2.2) moduleText (fun U => (.ofFn U.2.2.lat.sharpBasis, g U)) ∧ ∀ U,
      LinearIndependent ℤ U.2.2.lat.sharpBasis ∧
        Generates (.ofFn U.2.2.lat.sharpBasis) (· ∈ sharpMod U.2.2.lat.carrierModule) ∧
      Generates (g U).1 (· ∈ dualModule U.2.2.lat.carrierModule) ∧
        Generates (g U).2.1 (fun F => U.2.2.lat.HasIntegralValues (of F.curry)) ∧
      Generates (g U).2.2 fun F => U.2.2.lat.HasIntegralValues (of F.curry) ∧ (of F.curry).IsSymm
  dual : FPByText P₃ C (ι := Σ U : Lattice, Fin (zrk (sharpMod U.2.2.lat.carrierModule)) → ℤ) (fun x => (x.1.2.2, x.2))
      (fun x => Test.functional x.1.2.2.lat x.2) (fun x => x.1.2.2.lat.ofCoords x.2) ∧
    ∀ (U : Lattice) (y : (sharpMod U.2.2.lat.carrierModule).restrictScalars ℤ →ₗ[ℤ] ℤ) z,
      (∀ j mem, y ⟨U.2.2.lat.sharpBasis j, mem⟩ = z j) → ∀ χ, χ = U.2.2.lat.ofCoords z ↔
        χ ∈ dualModule U.2.2.lat.carrierModule ∧ ∀ x : (sharpMod U.2.2.lat.carrierModule).restrictScalars ℤ,
          tr (χ ⬝ᵥ x) = y x

end AppC

end QL
