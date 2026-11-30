/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! # Paper 1, Part 3: lattices over the ring of integers of a number field; polygons, Weyl modules, certificates

A lattice is a finitely generated submodule of `E^ι` with a metric at each place. A metric is given on all of `E^ι`;
only its restriction to the span of the module matters. Degrees and slopes have their meaning if all embeddings of `E`
have values in `𝕜`, slopes for nonzero modules. -/

@[expose] public section

namespace QL

open NumberField Module Matrix

/-! ## Places -/

section

/-- The embeddings of `E` in `𝕜`: the real places for `𝕜 = ℝ`, all complex embeddings for `𝕜 = ℂ`. -/
abbrev Place (E : Type) [Field E] (𝕜 : Type := ℝ) [RCLike 𝕜] := E →+* 𝕜

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] [NumberField E]

/-- `mean_v x_v` (Definition 10.3); a complex place occurs twice among the embeddings in `ℂ`. -/
noncomputable def mean (x : Place E 𝕜 → ℝ) : ℝ := (∑ v, x v) / finrank ℚ E

end

/-! ## Metrics; rank and degree -/

section

open scoped ComplexOrder

/-- A metric on `E^ι` (Definition 10.3 (a)): a positive definite matrix `G_v` at every place, invariant under
conjugation. The form is `h_v(x, y) = ȳᵀ G_v x`. -/
structure Metric (E : Type) [Field E] (ι : Type) (𝕜 : Type := ℝ) [RCLike 𝕜] where
  /-- the Gram matrix of `h_v` -/
  gram : Place E 𝕜 → Matrix ι ι 𝕜
  posDef : ∀ v, (gram v).PosDef
  gram_star : ∀ v, gram (star v) = (gram v)ᵀ

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] {ι κ : Type}

/-- The metric `h` is defined over `E`, by the matrix `G` (Definition 15.4). -/
def Metric.Over (h : Metric E ι) (G : Matrix ι ι E) : Prop := ∀ v, h.gram v = G.map v

/-- The rank of a submodule of `E^ι`. -/
noncomputable def moduleRank (X : Submodule (𝓞 E) (ι → E)) : ℕ := finrank E (Submodule.span E (X : Set (ι → E)))

/-- The module `𝔞 x`. -/
noncomputable def idealLine (𝔞 : FractionalIdealOf E) (x : ι → E) : Submodule (𝓞 E) (ι → E) :=
  (𝔞 : Submodule (𝓞 E) E).map ((LinearMap.toSpanSingleton E (ι → E) x).restrictScalars (𝓞 E))

/-- `(𝔞_i, e_i)` is a pseudo-basis of `X`. -/
structure IsPseudoBasis (X : Submodule (𝓞 E) (ι → E)) (𝔞 : κ → FractionalIdealOf E) (e : κ → ι → E) : Prop where
  ne : ∀ i, 𝔞 i ≠ 0
  indep : LinearIndependent E e
  eq : X = ⨆ i, idealLine (𝔞 i) (e i)

namespace Metric

variable [Fintype ι] [Fintype κ] (h : Metric E ι 𝕜)

/-- The Gram determinant `det (h_v(e_i, e_l))`, a real number. -/
noncomputable def gramDeterminant [DecidableEq κ] (v : Place E 𝕜) (e : κ → ι → E) : ℝ :=
  RCLike.re (of fun i l => star (v ∘ e l) ⬝ᵥ h.gram v *ᵥ (v ∘ e i)).det

variable [NumberField E]

/-- The degree of a finitely generated submodule `X`: the right side of (10.2) for a pseudo-basis; the set has one
element. -/
noncomputable def degree (X : Submodule (𝓞 E) (ι → E)) : ℝ :=
  sInf {d | ∃ (r : ℕ) (𝔞 : Fin r → FractionalIdealOf E) (e : Fin r → ι → E), IsPseudoBasis X 𝔞 e ∧
    d = -(∑ i, Real.log (FractionalIdeal.absNorm (𝔞 i))) / finrank ℚ E -
      (mean fun v => Real.log (h.gramDeterminant v e)) / 2}

/-- The slope of `X` (Definition 10.4). -/
noncomputable def submoduleSlope (X : Submodule (𝓞 E) (ι → E)) : ℝ := h.degree X / moduleRank X

end Metric

end

/-! ## Lattices and saturated submodules -/

section

/-- Definition 10.3: a lattice over the ring of integers of a number field, in coordinates. -/
structure HermitianLattice (E : Type) [Field E] (ι : Type) (𝕜 : Type := ℝ) [RCLike 𝕜] where
  /-- the module -/
  carrierModule : Submodule (𝓞 E) (ι → E)
  finitelyGenerated : carrierModule.FG
  /-- the metric -/
  metric : Metric E ι 𝕜

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] {ι : Type}

namespace HermitianLattice

variable (M : HermitianLattice E ι 𝕜)

/-- The rank. -/
noncomputable abbrev rank : ℕ := QL.moduleRank M.carrierModule

/-- The saturated submodules of `M` (Definition 10.3): `W = M ∩ W_E`. -/
abbrev SaturatedSubmodule : Type := {W // IsSaturated W M.carrierModule E}

end HermitianLattice

end

/-! ## Integral forms and their bounds -/

namespace HermitianLattice

variable {E : Type} [Field E] {ι : Type} [Fintype ι] (M : HermitianLattice E ι)

omit [Fintype ι] in
/-- The space `M_v` of Definition 10.3 at a real place. -/
def spaceAt (v : Place E) : Submodule ℝ (ι → ℝ) := .span ℝ ((v ∘ ·) '' M.carrierModule)

/-- Definition 15.8: a totally positive definite integral form on `M`. -/
structure IsIntegralForm (φ : Matrix ι ι E) : Prop where
  symm : φ.IsSymm
  val : ∀ x ∈ M.carrierModule, ∀ y ∈ M.carrierModule, IsIntegral ℤ (x ⬝ᵥ φ *ᵥ y)
  pos : ∀ v : Place E, ∀ x ∈ M.spaceAt v, x ≠ 0 → 0 < x ⬝ᵥ φ.map v *ᵥ x

/-- `F ≤ G` on `M_v`, for real forms. -/
def IsAtMostAt (v : Place E) (F G : Matrix ι ι ℝ) : Prop :=
  ∀ x ∈ M.spaceAt v, x ⬝ᵥ F *ᵥ x ≤ x ⬝ᵥ G *ᵥ x

/-- Definition 15.8: the operator norm `‖φ‖_h`, the least `x ≥ 0` with `φ ≤ x h` at every place. -/
noncomputable def formOperatorNorm (φ : Matrix ι ι E) : ℝ :=
  sInf {x | 0 ≤ x ∧ ∀ v : Place E, M.IsAtMostAt v (φ.map v) (x • M.metric.gram v)}

end HermitianLattice

end QL

/-! ## Polygons and the canonical filtration of a lattice; the fields `E_N` -/

namespace QL.P01

open NumberField Module Matrix

variable {E 𝕜 ι : Type} [Field E] [NumberField E] [RCLike 𝕜] [Fintype ι] (M : HermitianLattice E ι 𝕜)

/-! ### The maximal slope, polygons, the canonical filtration -/

/-- `μ_max(M)`, the maximal slope of a nonzero saturated submodule; `-∞` for `M = 0`. -/
noncomputable def maxSlope : EReal := ⨆ W : M.SaturatedSubmodule, ⨆ _ : W.1 ≠ ⊥, (M.metric.submoduleSlope W.1 : EReal)

/-- Definition 10.12: the least function on `0, …, rk M` that is concave (its second differences are nonpositive) and
lies above the points `(rk W, deg W)`, `W ∈ 𝒲`, for sets `𝒲` that contain `0` and `M`. -/
noncomputable def polygonOf (𝒲 : Set M.SaturatedSubmodule) (g : ℕ) : ℝ :=
  sInf {y | ∃ u : ℕ → ℝ, (∀ j, j + 2 ≤ M.rank → u j + u (j + 2) ≤ 2 * u (j + 1)) ∧
    (∀ W ∈ 𝒲, M.metric.degree W.1 ≤ u (moduleRank W.1)) ∧ y = u g}

/-- Definition 10.9: the canonical polygon. -/
noncomputable abbrev canonicalPolygon : ℕ → ℝ := polygonOf M .univ

/-- Definition 10.9: `W` is a term of the canonical filtration. By (Characterization) of Corollary 10.8 the terms are
the saturated submodules whose points `(rk W, deg W)` are vertices of the canonical polygon. -/
def IsTerm (W : M.SaturatedSubmodule) : Prop :=
  let p := canonicalPolygon M; let g := moduleRank W.1
  M.metric.degree W.1 = p g ∧ (g = 0 ∨ g = M.rank ∨ p (g - 1) + p (g + 1) < 2 * p g)

/-! ### The fields `E_N` -/

/-- Definition 15.1: `E` is `ℚ(z + z⁻¹)` for a primitive `4N`-th root of unity `z`, with the basis `θ₀ = 1`,
`θ_j = z^j + z^(-j)`. -/
def IsCosineBasis {N : ℕ} (θ : Basis (Fin N) ℚ E) : Prop :=
  ∃ (σ : E →+* ℂ) (z : ℂ), IsPrimitiveRoot z (4 * N) ∧ ∀ j, σ (θ j) = if j.1 = 0 then 1 else z ^ j.1 + z⁻¹ ^ j.1

/-- The statement holds for the fields `E_N`, `N = 2^k`. Field and basis are unique up to an isomorphism, which keeps
coordinates. -/
def ForCosineFields
    (statement : ∀ (k : ℕ) (E : Type) [Field E] [NumberField E], Basis (Fin (2 ^ k)) ℚ E → Prop) : Prop :=
  ∀ k, ∃ (E : Type) (_ : Field E) (_ : NumberField E) (θ : Basis (Fin (2 ^ k)) ℚ E), IsCosineBasis θ ∧ statement k E θ

end QL.P01

/-! ## Weyl modules (Definition 15.10) and certificates (Definition 15.13)

A shape is an antitone vector `ν : Fin δ → ℕ`; a lattice `U` of rank `δ` lies in `E^δ`. -/

namespace QL.P01

open Matrix Real NumberField Module Finset

variable {δ : ℕ} (ν : Fin δ → ℕ)

/-- The fundamental weight `ω_g = (1, …, 1, 0, …, 0)` with `g` ones. -/
def fundamentalWeight (δ g : ℕ) : Fin δ → ℕ := fun a => if (a : ℕ) < g then 1 else 0

/-- The number `a_g` of columns of length `g ≥ 1`. -/
def columnCount (g : ℕ) : ℕ := extendByZero ν (g - 1) - extendByZero ν g

/-- The lengths of the `ν₁` columns, in increasing order, that is, from right to left. -/
def columnLength (i : Fin (extendByZero ν 0)) : ℕ := #{a | (i.rev : ℕ) < ν a}

/-- The column-increasing tableaux of shape `ν` (Definition 20.1); they index the basis of `𝒯_ν`. -/
abbrev Tableau : Type := ∀ i, Set.powersetCard (Fin δ) (columnLength ν i)

/-- The entries of a column, in increasing order. -/
abbrev Tableau.column {ν : Fin δ → ℕ} (A : Tableau ν) (i) : Fin (columnLength ν i) ↪o Fin δ :=
  Set.powersetCard.ofFinEmbEquiv.symm (A i)

/-- `u(ν) = ∑ a_g u(g)`. -/
noncomputable def weightedSum (u : ℕ → ℝ) : ℝ := ∑ g ∈ Icc 1 δ, columnCount ν g * u g

/-- `𝖽(ν) = ∏_(a<b) (ν_a - ν_b + b - a)`. -/
def dimensionProduct : ℤ := ∏ a, ∏ b ∈ Ioi a, (ν a - ν b + b - a : ℤ)

/-- The tensor `⨂_i (x_(i,1) ∧ … ∧ x_(i,c_i))` in the basis of `𝒯_ν`; the vectors `x_(i,r)` are the rows of `x i`. -/
def wedgeTensor {R : Type} [CommRing R] (x : ∀ i, Matrix (Fin (columnLength ν i)) (Fin δ) R) : Tableau ν → R :=
  fun A => ∏ i, ((x i).submatrix id (A.column i)).det

/-- `V_ν(F)`, the span of the flag vectors `⨂_i (x_1 ∧ … ∧ x_(c_i))` for the bases `(x_a)` of `F^δ`. -/
def flagSpace (F : Type) [Field F] : Submodule F (Tableau ν → F) :=
  .span F {y | ∃ x : ℕ → Fin δ → F, LinearIndependent F (fun a : Fin δ => x a) ∧ y = wedgeTensor ν fun _ r => x r}

/-- The matrix by which `γ` acts on `𝒯_ν`: products of minors. -/
def tensorMatrix {R : Type} [CommRing R] (γ : Matrix (Fin δ) (Fin δ) R) : Matrix (Tableau ν) (Tableau ν) R :=
  of fun A B => ∏ i, (γ.submatrix (A.column i) (B.column i)).det

/-- Definition 20.7: the columns, each in increasing order, give rows that increase weakly from left to right. -/
def IsSemistandard {ν : Fin δ → ℕ} (A : Tableau ν) : Prop :=
  ∀ i j, i.1 + 1 = j.1 → ∀ k l, k.1 = l.1 → A.column j l ≤ A.column i k

variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜]

/-- `L` is the Weyl module `L_ν(U) = 𝒯_ν(U) ∩ V_ν(E)`, with the induced metric. -/
def IsWeylModule (U : HermitianLattice E (Fin δ) 𝕜) (L : HermitianLattice E (Tableau ν) 𝕜) : Prop :=
  L.carrierModule = .span (𝓞 E) {y | ∃ x, (∀ i r, x i r ∈ U.carrierModule) ∧ y = wedgeTensor ν x} ⊓
    (flagSpace ν E).restrictScalars (𝓞 E) ∧ ∀ v, L.metric.gram v = tensorMatrix ν (U.metric.gram v)

/-- A chain of saturated submodules, one of rank `g` for every `g` with `a_g > 0`. -/
def IsChainFor {U : HermitianLattice E (Fin δ) 𝕜} (W : ℕ → U.SaturatedSubmodule) : Prop :=
  (∀ g, columnCount ν g ≠ 0 → moduleRank (W g).1 = g) ∧
    ∀ g g', columnCount ν g ≠ 0 → columnCount ν g' ≠ 0 → (W g).1 ≤ (W g').1 ∨ (W g').1 ≤ (W g).1

/-- Definition 15.13: the forms `φ_g`, `0 < g < δ`, are a certificate that `p_U ≤ p_𝒲 + η`, with exponent `m`. -/
def IsCertificate (U : HermitianLattice E (Fin δ)) (𝒲 : Set U.SaturatedSubmodule) (η : ℝ) (m : ℕ)
    (φ : ∀ g, Matrix (Tableau (m • fundamentalWeight δ g)) (Tableau (m • fundamentalWeight δ g)) E) : Prop :=
  2 ≤ δ ∧ 𝒲.Finite ∧ (∃ W ∈ 𝒲, W.1 = ⊥) ∧ (∃ W ∈ 𝒲, W.1 = U.carrierModule) ∧ 0 < η ∧ η ≤ 1 ∧ 1 ≤ m ∧
    ∀ g, 0 < g → g < δ → ∃ L, IsWeylModule _ U L ∧ L.IsIntegralForm (φ g) ∧
      ∀ v, L.IsAtMostAt v ((φ g).map v) (exp (2 * m * (polygonOf U 𝒲 g + η)) • L.metric.gram v)

end QL.P01
