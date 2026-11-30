/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.Hermitian
public import PaperDefs.P01.Notions

/-! # Paper 1, Part 3 (Sections 14 to 25): computation of the canonical filtration; slopes of Weyl modules

**What the paper proves.** Let `𝓞_N` be the ring of integers of the maximal real subfield `E_N` of the `4N`-th
cyclotomic field, `N` a power of two.
* Theorem 14.1: a classical algorithm with a sampling oracle finds terms of the canonical filtration of a lattice `U`
  of rank `δ` over `𝓞_N` whose polygon is within `3η/16` of the canonical polygon `p_U`, with a certificate, and an
  integral form `F` on `U` with `(3/(10δ)) a h ≤ F ≤ (1/δ) a h` and `ln a ≤ 2 μ_max(U) + 4 ln Θ₀(N) + C δ²`, in
  `2^(C log² 2N) (m_* β)^C` steps on average, where `m_* = ⌈(2N/η)^(C δ²) 2^(C δ⁴)⌉`.
* Theorem 25.1: let `ν` have `a_g` columns of length `g`, `p_U(ν) = ∑ a_g p_U(g)` and
  `𝖽(ν) = ∏_(a<b) (ν_a - ν_b + b - a)`. Over any number field the maximal slope of the Weyl module `L_ν(U)` satisfies
  `∑ a_g deg W_g ≤ μ_max(L_ν(U)) ≤ p_U(ν) + (ln 𝖽(ν))/2`; over `𝓞_N` the least `ln ‖φ‖_T` of an integral form lies
  between `2 μ_max(L_ν(U))` and `2 p_U(ν) + ln (4 N³ r³ 𝖽(ν))`, where `r` is the rank.
* Certificates are sound (Corollary 15.14) and exist for the canonical filtration (Corollary 25.17).
* Remark 24.10: Theorem A and Corollary 24.8 hold for these lattices. Theorem A and Corollaries 24.8 and 24.9, which
  this part proves for module lattices, stand in `PartTwo`.

**What is assumed.** Nothing. The programs work with every sampling oracle; their steps are bounded for the Gaussian
ones, which exist if the constant `c` of the oracle is at least `5` (`GaussianOraclesExist` in `PartTwo`).

**How to read.** A lattice of rank `δ` lies in `E^δ`; without a third argument, `HermitianLattice E ι` has
metrics at the real places, which are all places of `E_N`. Statements over `E_N` are made for one copy of the field
with its basis, which is unique up to isomorphism (`ForCosineFields`). The terms of the canonical filtration are
defined by the vertices of the polygon (`IsTerm`). Forms on a Weyl module are matrices on the whole of `𝒯_ν`, read on
the module. Maximal slopes are extended reals. Lean's `log` is `ln`. Time is counted in steps of the machine, and a call
of the oracle costs steps for all its bits. Inputs, calls and answers are measured by the lengths of their strings
(`bitSize`).

**Where things are.** `Hermitian` has lattices over number fields, polygons, the fields `E_N`, Weyl modules and
certificates; `Notions` has their strings and sampling oracles; below, how inputs and outputs are written. In
`PaperDetails/P01/PartThree`: Theorems 15.12, 17.16, 20.16, 21.2, 22.4 and 24.5 and Propositions 16.6, 21.14 and
23.5, which are steps of the proofs, with their constructions; the example of Remark 24.10; `IsTerm` by semistable
quotients. Differences from the print: `docs/departures.md`. -/

@[expose] public section

/-! ## Inputs and outputs of the programs of Theorem 14.1 and Remark 24.10

An element of `E_N` is written by its coordinates in the basis `θ` (Definition C.2). -/

namespace QL.P01

open Matrix Real NumberField Module

/-! ### How lattices, submodules and forms are written -/

/-- A lattice `⨁ 𝔞_i e_i` of rank `δ` as it is written: for each ideal `𝔞_i` a number `d` and a basis of `d 𝔞_i`, and
the Gram matrix of the metric. -/
abbrev WrittenLattice (N δ : ℕ) : Type :=
  (Fin δ → ℕ × Matrix (Fin N) (Fin N) ℤ) × Matrix (Fin δ) (Fin δ) (Fin N → ℚ)

variable {N δ : ℕ} {E : Type} [Field E] [NumberField E] (θ : Basis (Fin N) ℚ E) (x : WrittenLattice N δ)

/-- The `j`-th vector of the written `ℤ`-basis of `𝔞_i`. -/
noncomputable def idealVector (i : Fin δ) (j : Fin N) : E := θ.equivFun.symm fun t => (x.1 i).2 j t / (x.1 i).1

/-- Definition C.2: `x` is the encoding of `U`; each `d` is least with `d 𝔞_i ⊆ 𝓞`, and the bases are in Hermite normal
form. -/
def IsEncodingOf (U : HermitianLattice E (Fin δ)) : Prop :=
  (∀ i, IsHNF (x.1 i).2 ∧
    IsLeast {d : ℕ | 1 ≤ d ∧ ∀ j, IsIntegral ℤ (d * idealVector θ x i j)} (x.1 i).1) ∧
    (∀ y, y ∈ U.carrierModule ↔ ∀ i, y i ∈ Submodule.span ℤ (Set.range (idealVector θ x i))) ∧
    U.metric.Over (x.2.map θ.equivFun.symm)

/-- The vector whose coordinates in the written `ℤ`-basis of the lattice form the list `row`; missing entries count as
`0`, and entries after the first `δ N` are not read. -/
noncomputable def rowVector (row : List ℤ) (i : Fin δ) : E := ∑ j : Fin N, row.getD (i * N + j) 0 • idealVector θ x i j

/-- The vectors with these coordinates generate `W` over `ℤ`. -/
def Generate {U : HermitianLattice E (Fin δ)} (rows : List (List ℤ)) (W : U.SaturatedSubmodule) : Prop :=
  W.1.restrictScalars ℤ = .span ℤ {y | y ∈ rows.map (rowVector θ x)}

/-- The rows of a matrix with `n` columns in Hermite normal form. -/
def AreHNFRows (n : ℕ) (rows : List (List ℤ)) : Prop :=
  ∃ (r : ℕ) (H : Matrix (Fin r) (Fin n) ℤ), IsHNF H ∧ rows = List.ofFn fun i => List.ofFn (H i)

/-- The semistandard tableaux of shape `ν`; their coordinates determine a vector of `V_ν` (Lemma 20.10). -/
abbrev SemistandardTableau (ν : Fin δ → ℕ) : Type := {A : Tableau ν // IsSemistandard A}

noncomputable instance {ν : Fin δ → ℕ} : Enc (SemistandardTableau ν) := inferInstance

open Classical in
/-- The form `∑ φ_(Q,Q') x_Q y_Q'` in the coordinates at the semistandard tableaux, as a form on `𝒯_ν`
(Definition C.7). -/
noncomputable def onTableaux {ν : Fin δ → ℕ} (φ : Matrix (SemistandardTableau ν) (SemistandardTableau ν) E) :
    Matrix (Tableau ν) (Tableau ν) E :=
  of fun A B => if h : IsSemistandard A ∧ IsSemistandard B then φ ⟨A, h.1⟩ ⟨B, h.2⟩ else 0

/-! ### The output in Theorem 14.1 -/

/-- What the algorithm returns: a chain `𝒲`, an exponent `m`, forms `φ_g` on the `L_(m ω_g)`, a form `F`, a number
`a`. The rows of `φ_g` are listed in an order of the program's choice, each with its tableau. -/
structure Approximation (N δ : ℕ) where
  chain : List (List (List ℤ))
  exponent : ℕ
  forms : ∀ g : {g : Fin δ // 0 < g.1}, Matrix (SemistandardTableau (exponent • fundamentalWeight δ g.1))
    (SemistandardTableau (exponent • fundamentalWeight δ g.1)) (Fin N → ℚ)
  form : Matrix (Fin δ) (Fin δ) (Fin N → ℚ)
  scale : ℚ
  order : ∀ g : {g : Fin δ // 0 < g.1}, Enumeration (SemistandardTableau (exponent • fundamentalWeight δ g.1))

noncomputable instance : Enc (Approximation N δ) :=
  ⟨fun o => letI := o.order; enc (o.chain, o.exponent, o.forms, o.form, o.scale)⟩

/-- The number `Θ₀(N) = 17 N ln^(1/2)(2 N²)` of Theorem 14.1 (c). -/
noncomputable def roundingFactor (N : ℝ) : ℝ := 17 * N * √(log (2 * N ^ 2))

/-- Theorem 14.1 (a) to (c), where `𝒲` is the chain that the output writes. -/
structure Approximates (U : HermitianLattice E (Fin δ)) (η : ℚ) (C : ℕ) (o : Approximation N δ)
    (𝒲 : List U.SaturatedSubmodule) : Prop where
  /-- (a) the members of `𝒲` are written by their HNF bases (Definition C.2) -/
  written : List.Forall₂ (fun rows W => AreHNFRows (δ * N) rows ∧ Generate θ x rows W) o.chain 𝒲
  /-- (a) they increase strictly -/
  chain : 𝒲.Pairwise (·.1 < ·.1)
  /-- (a) they are terms of the canonical filtration -/
  terms : ∀ W ∈ 𝒲, IsTerm U W
  /-- (a) a term of rank `g` with `μ_g - μ_(g+1) > 3η/8` is among them, where `μ_g = p_U(g) - p_U(g - 1)` -/
  gaps : ∀ W, IsTerm U W → W.1 ≠ ⊥ → W.1 ≠ U.carrierModule → let p := canonicalPolygon U; let g := moduleRank W.1
    3 / 8 * η < p g - p (g - 1) - (p (g + 1) - p g) → W ∈ 𝒲
  /-- (b) `δ² ≤ m ≤ m♯` -/
  exponent : δ ^ 2 ≤ o.exponent ∧ o.exponent ≤ ⌈C * δ ^ 2 * log (2 * δ * N / η) / η⌉₊
  /-- (b) the forms `φ_g` certify that `p_U ≤ p_𝒲 + 3η/16` -/
  certificate : ∃ φ, IsCertificate U {W | W ∈ 𝒲} (3 / 16 * η) o.exponent φ ∧
    ∀ g, φ g.1 = onTableaux ((o.forms g).map θ.equivFun.symm)
  /-- (c) `F` is an integral form with `(3/(10δ)) a h ≤ F ≤ (1/δ) a h` -/
  form : U.IsIntegralForm (o.form.map θ.equivFun.symm) ∧ ∀ v,
    U.IsAtMostAt v ((3 / (10 * δ) * o.scale : ℝ) • U.metric.gram v) ((o.form.map θ.equivFun.symm).map v) ∧
    U.IsAtMostAt v ((o.form.map θ.equivFun.symm).map v) ((1 / δ * o.scale : ℝ) • U.metric.gram v)
  /-- (c) `ln a ≤ 2 p_𝒲(1) + 4 ln Θ₀(N) + C δ²` -/
  scale : log o.scale ≤ 2 * polygonOf U {W | W ∈ 𝒲} 1 + 4 * log (roundingFactor N) + C * δ ^ 2
  /-- (c) `p_𝒲(1) ≤ μ_max(U)` -/
  slope : polygonOf U {W | W ∈ 𝒲} 1 ≤ maxSlope U

/-- The number `m_* = ⌈(2N/η)^(C δ²) 2^(C δ⁴)⌉`. -/
noncomputable def rankBound (C N δ : ℕ) (η : ℚ) : ℕ := ⌈(2 * N / η : ℝ) ^ (C * δ ^ 2) * 2 ^ (C * δ ^ 4)⌉₊

/-! ### The output in Remark 24.10 -/

/-- The chain `Y` of sublattices, each given by generators over `ℤ` in coordinates, is the canonical filtration of `U`:
its members are saturated submodules, they increase, and they are the terms. -/
def IsFiltrationOver (U : HermitianLattice E (Fin δ)) (Y : List (List (List ℤ))) : Prop :=
  ∃ 𝒲 : List U.SaturatedSubmodule, List.Forall₂ (Generate θ x) Y 𝒲 ∧ 𝒲.Pairwise (·.1 < ·.1) ∧ ∀ W, W ∈ 𝒲 ↔ IsTerm U W

end QL.P01

namespace QL.P01

open Crypto Matrix Real

/-! ## Main theorems -/

/-- Theorem 14.1. One classical program with a sampling oracle is given a lattice `U` of rank `δ ≥ 2` over `𝓞_N` whose
metric is defined over `E_N`, and `0 < η ≤ 1`, in `β` bits; let `m_* = ⌈(2N/η)^(C δ²) 2^(C δ⁴)⌉`
(`rankBound`). For every sampling oracle, every execution that ends returns (`Approximates`) (a) a chain `𝒲` of
terms of the canonical filtration that contains every term at which the slope falls by more than `3η/8`, (b) a
certificate that `p_U ≤ p_𝒲 + 3η/16` (which says that `0` and `U` belong to `𝒲`), and (c) an integral form on `U` that
is nearly a multiple of the metric. (d) The calls have rank at most `m_*` and at most `(m_* β)^C` bits. (e) The
program takes at most `2^(C log² 2N) (m_* β)^C` steps on average if the oracle is Gaussian. The constant `C` may depend
on the constant `c` of the oracle. -/
def Theorem_14_1 : Prop := ∃ program, ∀ c, ∃ C : ℕ, ForCosineFields fun k E _ _ θ =>
  ∀ (δ : ℕ) (x : WrittenLattice (2 ^ k) δ) (U : HermitianLattice E (Fin δ)) (η : ℚ),
    2 ≤ δ → IsEncodingOf θ x U → 0 < η → η ≤ 1 →
    let β := bitSize (x, η)
    let m := rankBound C (2 ^ k) δ η
    WithSamplingOracle program c (x, η) (fun o => ∃ 𝒲, Approximates θ x U η C o 𝒲) m ((m * β) ^ C)
      (2 ^ (C * log (2 * 2 ^ k) ^ 2) * (m * β) ^ C)

/-- Theorem 25.1 (a). For a lattice `U` of rank `δ` over any number field, a shape `ν ≠ 0` and a chain `W` for `ν`:
`∑ a_g deg W_g ≤ μ_max(L_ν(U)) ≤ p_U(ν) + (ln 𝖽(ν)) / 2`. The metrics stand at all complex embeddings; a totally real
field with real forms is the case of real entries (over the real places: `Theorem_25_1a_detailed` in `PaperDetails`). -/
def Theorem_25_1a : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (δ : ℕ) (U : HermitianLattice E (Fin δ) ℂ) (ν : Fin δ → ℕ)
    (W : ℕ → U.SaturatedSubmodule), U.rank = δ → Antitone ν → ν ≠ 0 → IsChainFor ν W →
    ∃ L, IsWeylModule ν U L ∧
      weightedSum ν (fun g => U.metric.degree (W g).1) ≤ maxSlope L ∧
      maxSlope L ≤ (weightedSum ν (canonicalPolygon U) + log (dimensionProduct ν) / 2 : ℝ)

/-- Theorem 25.1 (b). Over `E_N`, `N = 2^k`, the minimum `t` of `ln ‖φ‖_T` over the integral forms `φ` on `L_ν(U)` has
`2 ∑ a_g deg W_g ≤ 2 μ_max(L_ν(U)) ≤ t ≤ 2 p_U(ν) + ln (4 N³ r³ 𝖽(ν))`, where `r` is the rank of `L_ν(U)`. -/
def Theorem_25_1b : Prop := ForCosineFields fun k E _ _ _ =>
  ∀ (δ : ℕ) (U : HermitianLattice E (Fin δ)) (ν : Fin δ → ℕ) (W : ℕ → U.SaturatedSubmodule), U.rank = δ → Antitone ν →
    ν ≠ 0 → IsChainFor ν W →
    ∃ (L : HermitianLattice _ _) (t : ℝ),
      IsWeylModule ν U L ∧ IsLeast {x | ∃ φ, L.IsIntegralForm φ ∧ x = log (L.formOperatorNorm φ)} t ∧
      (2 * weightedSum ν fun g => U.metric.degree (W g).1 : ℝ) ≤ 2 * maxSlope L ∧ 2 * maxSlope L ≤ t ∧
      t ≤ 2 * weightedSum ν (canonicalPolygon U) + log (4 * (2 ^ k) ^ 3 * L.rank ^ 3 * dimensionProduct ν)

/-! ## Further theorems -/

/-- Corollary 15.14 (soundness). A certificate that `p_U ≤ p_𝒲 + η` proves `p_𝒲 ≤ p_U ≤ p_𝒲 + η`. -/
def Corollary_15_14 : Prop := ForCosineFields fun _ E _ _ _ =>
  ∀ (δ m : ℕ) (U : HermitianLattice E (Fin δ)) 𝒲 η φ, U.rank = δ → IsCertificate U 𝒲 η m φ →
    ∀ g ≤ δ, polygonOf U 𝒲 g ≤ canonicalPolygon U g ∧ canonicalPolygon U g ≤ polygonOf U 𝒲 g + η

/-- Remark 24.10, first sentence. Theorem A and Corollary 24.8 hold for the lattices of rank `δ` over `𝓞_N` whose
metrics are defined over `E_N`, with `N` and `δ` in place of `n` and `k`. Theorem A (b): `verify` rejects every chain of
sublattices other than the canonical filtration. Corollary 24.8: the canonical filtration, its terms given by any
generators, has a certificate. Theorem A (a), (c): `find` returns the canonical filtration, by HNF bases, and a
certificate. The constant `C₀` of `verify` and of the certificate does not depend on the constant `c` of the oracle
(Remark 24.7). -/
def Remark_24_10a : Prop := ∃ verify C₀ find, PolyTime verify C₀ ∧ ∀ c, ∃ C : ℕ, ForCosineFields fun k E _ _ θ =>
  ∀ (δ : ℕ) (x : WrittenLattice (2 ^ k) δ) (U : HermitianLattice E (Fin δ)), 1 ≤ δ → IsEncodingOf θ x U →
    (∀ Y (string : List Bool), ¬IsFiltrationOver θ x U Y → Maps verify C₀ (x, Y, string) false) ∧
    (∀ Y, IsFiltrationOver θ x U Y → ∃ string, IsShortCertificate verify C₀ δ (2 ^ k) x Y string) ∧
    let β := bitSize x
    let m := rankBound C (2 ^ k) δ 1
    WithSamplingOracle find c x
      (fun (Y, string) => IsFiltrationOver θ x U Y ∧ (∀ rows ∈ Y, AreHNFRows (δ * 2 ^ k) rows) ∧
        IsShortCertificate verify C₀ δ (2 ^ k) x Y string)
      m ((m * β) ^ C) (2 ^ (C * log (2 * 2 ^ k) ^ 2) * (m * β) ^ C)

/-- Corollary 25.17. Over `E_N`, `N = 2^k`, let `δ ≥ 2`, `0 < η ≤ 1`, and let `𝒲` consist of the terms of the canonical
filtration of `U`. For every `m ≥ 1` with `3 ln 2N + (5/4) δ² ln (m + δ) ≤ 2 η m`, and for every
`m ≥ 3 δ² ln (2 δ N / η) / η`, there is a certificate that `p_U ≤ p_𝒲 + η` with the exponent `m`. -/
def Corollary_25_17 : Prop := ForCosineFields fun k E _ _ _ =>
  ∀ (δ m : ℕ) (U : HermitianLattice E (Fin δ)) (η : ℝ), U.rank = δ → 2 ≤ δ → 0 < η → η ≤ 1 →
    1 ≤ m ∧ 3 * log (2 * 2 ^ k) + 5 / 4 * δ ^ 2 * log (m + δ) ≤ 2 * η * m ∨
      3 * δ ^ 2 * log (2 * δ * 2 ^ k / η) / η ≤ m → ∃ φ, IsCertificate U {W | IsTerm U W} η m φ

end QL.P01
