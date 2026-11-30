/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.PartThree
public import PaperDetails.P01.CanonicalFiltration
public import PaperDetails.P01.Modifications
public import PaperDetails.P01.RankTwo

/-! # Paper 1, Part 3: the steps toward Theorem 14.1 and Theorem A

Beyond `PaperDefs/P01/PartThree`, with its conventions: 15.12 (weak duality), 16.6 (the bootstrap argument), 17.16 (the
algorithm Approx, with most of D.4), 20.16 and 21.2 (tensor products of Weyl modules), 21.14 (the square-root step),
22.4 (the improvement procedure), 23.5 (the rank-two algorithms), 24.5 (the canonical filtration from approximations),
the example of Remark 24.10, 25.1 (a) over the real places, and the two descriptions of the terms of the canonical
filtration in Corollary 10.8. Constructions 17.12, 17.13 and 17.15 (`Approx`), 22.10 and 22.16 (`Descent`) and 23.4
(`RankTwo`) are written out, as procedures that call oracles (`Procedures`); the algorithms in the proofs of 19.7, 21.14
and 22.6 enter by their printed properties.
Differences from the print: `docs/departures.md`. -/

@[expose] public section

namespace QL.P01

open Crypto Matrix Real NumberField Module

/-! ### The terms of the canonical filtration -/

/-- Corollary 10.8 (Characterization): the vertices of the canonical polygon (`IsTerm`) are the points of the members of
the chain with semistable quotients of decreasing slopes. -/
def Corollary_10_8_terms : Prop :=
  ∀ (E 𝕜 ι : Type) [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] [Fintype ι] [DecidableEq ι]
    (M : HermitianLattice E ι 𝕜) (W : M.Saturated), IsTerm M W ↔ IsTerm_byQuotients M W

/-! ### Sections 15 to 17 -/

/-- Definition 15.10: `V_ν(F)` is the span of the multiples of the flag vectors for the invertible matrices, the form in
which this folder reads it. -/
def Statement_flagSpace : Prop :=
  ∀ (δ : ℕ) (ν : Fin δ → ℕ) (F : Type) [Field F], flagSpace ν F = flagSpan δ (columnLength ν) F

/-- Theorem 15.12 (weak duality). If an integral form `φ` on `L_ν(U)` is at most `e^(Ω_v)` at the real unit flag
vectors at every place `v`, then `2 ∑ a_g deg W_g ≤ mean_v Ω_v` for every chain `W` for `ν`; in particular
`2 ∑ a_g deg W_g ≤ ln ‖φ‖_T`. -/
def Theorem_15_12 : Prop := ForCosineFields fun _ E _ _ _ =>
  ∀ (δ : ℕ) (U : HermitianLattice E (Fin δ)) (ν : Fin δ → ℕ) L φ (W : ℕ → U.Saturated), U.Full → Antitone ν →
    IsWeylModule ν U L → L.IsIntegralForm φ → IsChainFor ν W →
    (∀ Ω : Place E → ℝ, (∀ v (p : Tableau ν → ℝ), IsUnitFlagVector ν (U.metric.gram v) (fun A => p A) →
      p ⬝ᵥ φ.map v *ᵥ p ≤ exp (Ω v)) → 2 * weightedSum ν (fun g => U.metric.degree (W g).1) ≤ mean Ω) ∧
    2 * weightedSum ν (fun g => U.metric.degree (W g).1) ≤ log (L.formOperatorNorm φ)

/-- Proposition 16.6, with the parameters of Section 16.2, where `τ = ⌊δ²/4⌋`; the constants are chosen in the order
`C_z`, `C_c`, the constant `C_Q` in the bound for `c_Q`, and `C_M`, which is any large number. A function `H` on the
shapes with these four properties satisfies (Shape bound) for `η / (4τ)` and the concave function `p` (Definition
16.5): `H(ν) ≤ 2 p(ν) + η / (4τ) f(ν) + c(ν₁)` for the shapes `ν ≠ 0` with `a_δ = 0` and at most `D` columns. -/
def Proposition_16_6 : Prop := ∀ Cz > (0 : ℝ), ∃ Cc : ℝ, ∀ CQ ≥ (0 : ℝ), ∃ C₀ : ℝ, ∀ CM ≥ C₀,
  ∀ (k δ M : ℕ) (η : ℚ) (cQ : ℝ) (w : ∀ g j, EvenPartition δ g j → ℝ) (p : ℕ → ℝ) (H : (Fin δ → ℕ) → ℝ),
    let ϑ₀ := log (roundingFactor (2 ^ k)); let τ : ℕ := δ ^ 2 / 4; let D := 16 * τ * M
    2 ≤ δ → 0 < η → η ≤ 1 → IsPowerOfTwoNear M (exp (CM * (log (2 * 2 ^ k) + δ ^ 2 + log (1 / η)))) →
    0 ≤ cQ → cQ ≤ CQ * (log (2 * 2 ^ k) + δ ^ 2 + log (log D)) →
    (∀ g j, 0 < g → g < δ → M < 2 * j → 2 * j ≤ D → (∀ α, 0 < w g j α) ∧ HasSmallSums (w g j)) →
    ConcaveUpTo δ p → p 0 = 0 → HasShapeRules M D ϑ₀ Cz cQ w p H →
    ∀ ν, Antitone ν → columnCount ν δ = 0 → ν ≠ 0 → let l := extendByZero ν 0
      l ≤ D → H ν ≤ 2 * weightedSum ν p + η / (4 * τ) * weightedSum ν (fun g => g * (δ - g)) +
        (4 * ϑ₀ + Cc * δ ^ 2 * (1 + log l))

/-- Theorem 17.16, with Proposition D.4 (b), (c) and the lengths of calls in (a). For all numbers that Convention 17.6
allows, `D` satisfies (16.4), every output of Construction 17.15 has the properties (a) to (c) of Theorem 14.1 and
(17.5), whatever the oracles answer, and every execution has at most `C₀ δ² log(2β/η)` outer iterations and at most
`δ - 1` first stages that return submodules. One program carries the construction out, with numbers `M`, `m_c` that
depend on `N`, `δ`, `η` only, `Θ` on `N`, `δ`, `D` only, `a₀` on `N` only, and `w_α` on `δ`, `g`, `m`, `α` only; the
other powers of two (`A₀`, `s`, `e^(Ω_sum)`, and `λ^(1/2)` of Proposition 22.6) are free in each execution. The bounds
of D.4 for the calls are stated of the program. -/
def Theorem_17_16 : Prop := ∃ program, ∃ (C₀ : ℕ) (M m : ℕ → ℕ → ℚ → ℕ) (Θ : ℕ → ℕ → ℕ → ℚ) (a₀ : ℕ → ℚ)
  (w : ∀ δ g j, EvenPartition δ g j → ℝ), ∀ c, ∃ C : ℕ,
  ForCosineFields fun k E _ _ θ => ∀ (δ : ℕ) (η : ℚ), 2 ≤ δ → 0 < η → η ≤ 1 →
    let n₀ : ApproxNumbers δ := ⟨M k δ η, m k δ η, Θ k δ (16 * (δ ^ 2 / 4) * M k δ η), a₀ k, w δ⟩
    n₀.IsAllowed (2 ^ k) η ∧
    (∀ n : ApproxNumbers δ, n.IsAllowed (2 ^ k) η → log n.D ≤ C₀ * (log (2 * 2 ^ k) + δ ^ 2 + log (1 / η))) ∧
    ∀ (x : WrittenLattice (2 ^ k) δ) (U : HermitianLattice E (Fin δ)) (β : ℕ),
      IsEncodingOf θ x U → bitSize (x, η) ≤ β →
      let good (o : Approximation (2 ^ k) δ) := ∃ 𝒲, Approximates θ x U η C₀ o 𝒲 ∧
        log o.scale ≤ 2 * polygonOf U {W | W ∈ 𝒲} 1 + 1 + 4 * log (roundingFactor (2 ^ k)) + 38 * δ ^ 2
      (∀ n : ApproxNumbers δ, n.IsAllowed (2 ^ k) η → ∀ l o, approx θ x U (.called _) η n l o →
        (∀ output ∈ o, good output) ∧
        l.count .outerIteration ≤ C₀ * δ ^ 2 * log (2 * β / η) ∧ l.count .newSubmodule ≤ δ - 1) ∧
      let X := 2 ^ k * (2 * n₀.D + 1) ^ δ ^ 2 * β
      CarriesOut program (x, η) (twoOracles θ (samplingOracles c) (IsPlaneAnswer θ)) (approx θ x U (.called _) η n₀) ∧
      WithTwoOracles θ program c (a₀ k) (x, η) good ⊤ (2 ^ k * (2 * n₀.D + 1) ^ (δ * (δ - 1) / 2)) (X ^ C) (X ^ C)

/-! ### Sections 20 and 21 -/

section

open scoped Kronecker

/-- Theorem 20.16. The triples `(λ(α), R_α, π_α)` of Definition 20.14, in the order defined there, satisfy the
hypotheses (i) to (iii) of Proposition 20.6 and form a weak Weyl filtration of `V_ν ⊗ V_ν'`, with (a) bounds for the
shapes and their number and (b) `‖R_α‖² = Π_α ≤ Π(α)`, `‖R_α‖² ≤ 𝖽(ν)`, where `R_α R_α* = Π_α`. In (iii), `A ≍ R α''`
says that `A` is `R α''`, read as a map to `𝒯_λ(α)`. -/
def Theorem_20_16 : Prop :=
  ∀ (δ : ℕ) (ν ν' : Fin δ → ℕ), Antitone ν → Antitone ν' → ν' ≠ 0 →
    let naturalMap (α : DominantTableau ν ν') : Matrix _ _ ℚ := (pathMap α.shape ν α.1).map (↑)
    ∃ (_ : LinearOrder (DominantTableau ν ν'))
      (R : ∀ α : DominantTableau ν ν', Matrix (Tableau α.shape) (Tableau ν × Tableau ν') ℚ),
      (∀ α α' : DominantTableau ν ν', α < α' ↔
        toLex α'.shape < toLex α.shape ∨ α.shape = α'.shape ∧ Precedes α'.1 α.1) ∧ ArePathComponents ν ν' R ∧
      IsWeakWeylFiltration (pairAction ν ν') (pairSpace ν ν' ℚ) (d := Sum.elim (columnLength ν) (columnLength ν'))
        (Equiv.sumPiEquivProdPi _) (· < ·) (fun α : DominantTableau ν ν' => columnLength α.shape) R naturalMap ∧
      (∀ α, R α ≠ 0 ∧ ∀ α', α ≠ α' → R α * (R α')ᵀ = 0) ∧ (∀ x ∈ pairSpace ν ν' ℚ, (∀ α, R α *ᵥ x = 0) → x = 0) ∧
      (∀ α α' : DominantTableau ν ν', IsDominatedBy α'.shape α.shape → α'.shape ≠ α.shape → α < α') ∧
      (∀ α : DominantTableau ν ν', ∃ B ∈ Submodule.span ℚ {A | ∃ α'' > α, α''.shape = α.shape ∧ A ≍ R α''},
        ∀ x ∈ pairSpace ν ν' ℚ, ∀ y ∈ flagSpan δ (columnLength α.shape) ℚ, y ⬝ᵥ (naturalMap α - R α - B) *ᵥ x = 0) ∧
      (∀ α : DominantTableau ν ν', IsDominatedBy α.shape (ν + ν') ∧
        extendByZero α.shape 0 ≤ extendByZero ν 0 + extendByZero ν' 0) ∧
      Nat.card (DominantTableau ν ν') ≤ Module.finrank ℚ (flagSpan δ (columnLength ν') ℚ) ∧
      ∀ α : DominantTableau ν ν', ∃ squaredNorm : ℚ,
        (∀ y ∈ flagSpan δ (columnLength α.shape) ℚ, (R α * (R α)ᵀ) *ᵥ y = squaredNorm • y) ∧
        operatorNormOn (pairSpace ν ν' ℝ) (R α) ^ 2 = squaredNorm ∧ squaredNorm ≤ pathProduct ν α.1 ∧
        operatorNormOn (pairSpace ν ν' ℝ) (R α) ^ 2 ≤ dimensionProduct ν

/-- Theorem 21.2 (a). The `R_α` and `π_α` form a weak Weyl filtration; the `R_α` are not zero and satisfy (i), (ii) of
Proposition 20.6; (iii) holds by their definition. The shapes `ν(α)` are distinct, the `I_α` are orthogonal, and a
bilinear form `f` on `V_m(F)` is `∑ u_α ∘ R_α` exactly for `u_α = f ∘ R_α* / Π_α`, where `Π_α` (`squaredNorm α`) is the
number with `R_α R_α* = Π_α` on `V_ν(α)`. -/
def Theorem_21_2a : Prop :=
  ∀ δ g m, 0 < g → g < δ → 1 ≤ m → ∃ R, AreSquareMaps (δ := δ) (g := g) (m := m) R ∧
    IsWeakWeylFiltration (fun γ => tensorPower (fun _ => g) γ ⊗ₖ tensorPower (fun _ => g) γ) (squareSpace δ g m ℚ)
      (d := Sum.elim (fun _ : Fin m => g) fun _ : Fin m => g) (Equiv.sumPiEquivProdPi _) SquareIndex.Before
      SquareIndex.columns R SquareIndex.exchange ∧
    (∀ α, R α ≠ 0) ∧ (∀ α β, α ≠ β → R α * (R β)ᵀ = 0) ∧
    (∀ x ∈ squareSpace δ g m ℚ, (∀ α, R α *ᵥ x = 0) → x = 0) ∧
    (∀ α β : SquareIndex δ g m, α ≠ β → IsDominatedBy β.shape α.shape → α.Before β) ∧
    Function.Injective (SquareIndex.shape (δ := δ) (g := g) (m := m)) ∧
    ∃ squaredNorm : SquareIndex δ g m → ℚ,
      (∀ α, 0 < squaredNorm α ∧ ∀ y ∈ flagSpan δ α.columns ℚ, R α *ᵥ (R α)ᵀ *ᵥ y = squaredNorm α • y) ∧
      ∀ (F : Type) [Field F] [CharZero F],
        (∀ α β, α ≠ β → ∀ x ∈ squarePiece R F α, ∀ y ∈ squarePiece R F β, x ⬝ᵥ y = 0) ∧
        ∀ (f : PairIndex δ g m → F) (u : ∀ α : SquareIndex δ g m, TensorIndex δ α.columns → F),
          (∀ x ∈ squareSpace δ g m F, f ⬝ᵥ x = ∑ α, u α ⬝ᵥ (R α).map (↑) *ᵥ x) ↔
            ∀ α : SquareIndex δ g m, ∀ y ∈ flagSpan δ α.columns F,
              u α ⬝ᵥ y = f ⬝ᵥ (R α)ᵀ.map (↑) *ᵥ y / squaredNorm α

/-- Theorem 21.2 (b). `R_α(y ⊗ x) = (-1)^|α| R_α(x ⊗ y)`; for the empty partition, `I_∅ = V_(2m)` and `R_∅` is the
orthogonal projection onto it. -/
def Theorem_21_2b : Prop :=
  ∀ δ g m, 0 < g → g < δ → 1 ≤ m → ∃ R, AreSquareMaps (δ := δ) (g := g) (m := m) R ∧
    (∀ (F : Type) [Field F] [CharZero F],
      (∀ α, ∀ x ∈ flagSpan δ (fun _ : Fin m => g) F, ∀ y ∈ flagSpan δ (fun _ : Fin m => g) F,
        (R α).map (↑) *ᵥ tensorOfTwo y x = (-1 : F) ^ α.size • (R α).map (↑) *ᵥ tensorOfTwo x y) ∧
      (squarePiece R F .empty : Set _) = cartanSpace δ g m F) ∧
    ∃ P, IsProj (squarePiece R ℚ .empty) P ∧
      ∀ B p, R .empty B p = P (fun i => B (.inl i), fun i => B (.inr i)) p

/-- Theorem 21.2 (c). Let `U` be a lattice of rank `δ` in `E^δ`, `y ≠ 0` in `V_m(E)` and `y ⊗ y ∈ V_(2m)(E)`. Then
`y = z w^m` with `w ≠ 0` in `∧^g W_E` for a saturated submodule `W` of rank `g`, and the line `L_(m,g) ∩ E y`, where
`L_(m,g) = (∧^g U)^(⊗ m) ∩ V_m(E)`, is `(∧^g W)^(⊗ m)`. This holds over every number field. -/
def Theorem_21_2c : Prop :=
  ∀ δ g m, 0 < g → g < δ → 1 ≤ m → ∀ (E : Type) [Field E] [NumberField E] (U : HermitianLattice E (Fin δ)), U.Full →
    ∀ y ∈ flagSpan δ (fun _ : Fin m => g) E, y ≠ 0 → tensorOfTwo y y ∈ cartanSpace δ g m E →
      ∃ (W : U.Saturated) (z : E) (w : IndexSubset δ g → E), moduleRank W.1 = g ∧ w ≠ 0 ∧
        w ∈ Submodule.span E (exteriorPowerModule g W.1 : Set (IndexSubset δ g → E)) ∧ y = z • tensorPowerVector w m ∧
        tensorPowerSpan (exteriorPowerModule g U.carrierModule) m ⊓
          (flagSpan δ (fun _ : Fin m => g) E).restrictScalars (𝓞 E) ⊓
          (Submodule.span E {y}).restrictScalars (𝓞 E) = tensorPowerSpan (exteriorPowerModule g W.1) m

end

/-- Proposition 21.14, that is, (Square root) of Proposition 17.9 for the shapes `λ(α)`, `α ∈ 𝒜(ν,ν)`. Let `ν` have
`l ≥ 1` columns. The `λ(α)` are at most `2ν` and have at most `2l` columns. From a majorized form on `L_λ(α)` for each
`α`, with logarithms of the bounds at most `Ω`, one program with a sampling oracle computes a majorized form on `L_ν`
with (17.2). The bounds for the calls and the number of steps are from the proof of Proposition D.4. -/
def Proposition_21_14 : Prop := ∃ program, ∀ c, ∃ C : ℕ, ForCosineFields fun k E _ _ θ =>
  ∀ (δ : ℕ) (ν : Fin δ → ℕ), 2 ≤ δ → Antitone ν → let l := extendByZero ν 0
    1 ≤ l → (∀ α : DominantTableau ν ν, IsDominatedBy α.shape (2 • ν) ∧ extendByZero α.shape 0 ≤ 2 * l) ∧
    ∀ (x : WrittenLattice (2 ^ k) δ) (U : HermitianLattice E (Fin δ))
      (forms : ∀ α : DominantTableau ν ν, WrittenTriple (2 ^ k) α.shape) (Ω : ℝ) (β : ℕ), IsEncodingOf θ x U →
      (∀ α, IsMajorized θ U (forms α) ∧ log (forms α).2.2 ≤ Ω) → bitSize (x, ν, forms) ≤ β →
      let size := (1 + l) ^ δ ^ 2 * β
      WithSamplingOracle program c (x, ν, forms) (IsSquareRoot θ U Ω (ν := ν)) (size ^ C) (size ^ C) (size ^ C)

/-! ### Sections 22 and 23 -/

/-- Theorem 22.4, with (Improvement) of Proposition 17.9. The construction has the printed properties for all numbers
`Θ`, `a₀` and `w_α` that Convention 17.6 allows. One program with a sampling oracle and a rank-two oracle is given `D`
and carries it out with numbers `Θ` and `a₀` that depend on `N`, `δ`, `D` and on `N` only; a second program is given any
allowed `Θ` and `a₀`. Both programs are promised (17.3) for one choice of the `w_α`, which depends on `δ`, `g`, `m`, `α`
only; all allowed `w_α` satisfy (16.5) for `m ≥ 2^(δ²)`. The powers of two `λ^(1/2)` of Proposition 22.6 are free in
each execution. Here `182` and `2^880` are values of `C_Θ` (Definition 22.2) and `C_a` (Proposition 23.5), and `C₁` is
the constant in `c_Q = O(·)`. -/
def Theorem_22_4 : Prop :=
  ∃ program second, ∃ (C₁ C₂ : ℕ) (Θ : ℕ → ℕ → ℕ → ℚ) (a₀ : ℕ → ℚ) (w : ∀ δ g j, EvenPartition δ g j → ℝ),
    ∀ c, ∃ C : ℕ, ForCosineFields fun k _ _ _ θ => ∀ δ g j D : ℕ, 0 < g → g < δ → 4 ≤ 2 * j → 2 * j ≤ D →
      let allowed (Θ a₀ : ℚ) := IsPowerOfTwoNear Θ ((2 ^ δ ^ 2 * 2 ^ k * logb 2 D) ^ 182) ∧
        IsPowerOfTwoNear a₀ (2 ^ 880 * roundingFactor (2 ^ k) ^ 4)
      (∀ w : EvenPartition δ g j → ℝ, (∀ α, EvenPartition.IsWeight α (w α)) →
        (2 ^ δ ^ 2 ≤ 2 * j → HasSmallSums w) ∧ ∀ Θ a₀, allowed Θ a₀ → DescentHolds θ Θ a₀ w) ∧
      (∀ α : EvenPartition δ g j, α.IsWeight (w δ g j α)) ∧
      allowed (Θ k δ D) (a₀ k) ∧ Descends θ program D c C C₂ D (Θ k δ D) (a₀ k) (w δ g j) ∧
      ∀ Θ a₀, allowed Θ a₀ → 22 * log Θ ≤ C₁ * (log (2 * 2 ^ k) + δ ^ 2 + log (log D)) ∧
        Descends θ second (Θ, a₀) c C C₂ D Θ a₀ (w δ g j)

/-- Proposition 23.5. (a) For all numbers that Convention 17.6 allows, every output of RankTwo_N is a correct answer for
every `a₀ ≥ C_a Θ₀⁴`, whatever the sampling oracle answers, and in its executions of Approx the numbers `D` are at most
`(2N)^C₀`; `2^880` is a value of `C_a`. (b) One classical program carries out all RankTwo_N, with one choice `n₀` of
the numbers, whose `w_α` do not depend on `N`. On an input of at most `β` bits it calls the oracle on instances of
rank at most `(2N)^C` and of at most `(2Nβ)^C` bits, and takes at most `2^(C log² 2N) β^C` steps on average if the
oracle is Gaussian; `C` may depend on the constant `c` of the oracle. -/
def Proposition_23_5 : Prop := ∃ program, ∃ (𝒯 : CosineTower) (C₀ : ℕ) (n₀ : ℕ → ApproxNumbers 4),
  let allowed (n : ℕ → ApproxNumbers 4) := ∀ k, (n k).IsAllowed (2 ^ k) 1
  allowed n₀ ∧ (∀ k, (n₀ k).w = (n₀ 0).w) ∧
  ∀ c, ∃ C : ℕ, ∀ (k : ℕ) (q : PlaneQuery (2 ^ k)) (U : HermitianLattice (𝒯.E k) (Fin 2)) (β : ℕ),
    IsPlaneQuery (𝒯.θ k) q U → bitSize q ≤ β →
    let correct y := ∀ a₀ : ℚ, 2 ^ 880 * roundingFactor (2 ^ k) ^ 4 ≤ a₀ → IsCorrectAnswer (𝒯.θ k) a₀ q U y
    (∀ n, allowed n → ∀ l o, rankTwo 𝒯 n k q l o → (∀ y ∈ o, correct y) ∧ ∀ D, .approx D ∈ l → D ≤ (2 * 2 ^ k) ^ C₀) ∧
    CarriesOut program q (samplingOracles c) (rankTwo 𝒯 n₀ k q) ∧
    WithSamplingOracle program c q correct ((2 * 2 ^ k) ^ C) ((2 * 2 ^ k * β) ^ C)
      (2 ^ (C * log (2 * 2 ^ k) ^ 2) * β ^ C)

/-! ### Section 24 -/

/-- Theorem 24.5. Let `U` have rank at least `2` over the integers of a number field of degree `N`, let `𝔭` be a prime
with `q` residues and `0 ≤ η < (log q) / (2 N)`. For `0 ≠ S ⊊ U/𝔭U` let `𝒲 S` be a finite set of saturated submodules
of `U_S`, with `0` and `U_S`, and `p_(U_S) ≤ p_(𝒲 S) + η`. Then the graph of the canonical polygon of `U`, at the
integers and between them, is the upper boundary of the convex hull of the points `(rk Y, deg Y)` of the candidates, and
the terms of the canonical filtration of `U` are the candidates whose points are vertices of this graph. -/
def Theorem_24_5 : Prop :=
  ∀ (E 𝕜 ι : Type) [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] [Fintype ι] [DecidableEq ι]
    (U : HermitianLattice E ι 𝕜)
    (p : Ideal (𝓞 E)) [p.IsMaximal] (η : ℝ) (𝒲 : ∀ S, Finset (modification U p S).Saturated),
    2 ≤ U.rank → 0 ≤ η → η < log (Nat.card (𝓞 E ⧸ p)) / Module.finrank ℚ E / 2 →
    (∀ S, S ≠ ⊥ → S ≠ ⊤ → ⊥ ∈ 𝒲 S ∧ ⊤ ∈ 𝒲 S ∧ ∀ g ≤ U.rank,
      canonicalPolygon (modification U p S) g ≤
        polygonOf (modification U p S) (𝒲 S : Set (modification U p S).Saturated) g + η) →
    let boundary := upperBoundary (U.plotPoint '' candidates U p 𝒲)
    (∀ g ≤ U.rank, canonicalPolygon U g = boundary g) ∧ Set.EqOn (upperBoundary U.plot) boundary (Set.Icc 0 U.rank) ∧
      ∀ W, IsTerm U W ↔ W ∈ candidates U p 𝒲 ∧ U.plotPoint W ∈ upperVertices U.plot

/-- Remark 24.10, second sentence. The lattice `U = 𝓞₂ = ℤ[√2]` with the metric `x²` has rank one and is semistable. Its
Euclidean lattice (Definition 15.4), the image under `φ`, has the Gram matrix `diag(1, 2)` in the basis `1, √2` and is
not semistable. -/
def Remark_24_10b : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (θ : Basis (Fin 2) ℚ E) (U : HermitianLattice E Unit)
    (φ : (Unit → E) →ₗ[ℤ] EuclideanSpace ℝ (Place E × Unit)),
    IsCosineBasis θ ∧ θ 1 ^ 2 = 2 ∧ (∀ y, y ∈ U.carrierModule ↔ ∃ a b : ℤ, y () = a + b * θ 1) ∧
    (∀ v, U.metric.gram v = 1) ∧ U.rank = 1 ∧ IsSemistable U ∧
    (∀ y, ‖φ y‖ ^ 2 = mean fun v => U.metric.squaredNormAt v y) ∧
    (∀ i j, (mean fun v => U.metric.bilinearAt v (fun _ => θ i) fun _ => θ j) = Matrix.diagonal ![1, 2] i j) ∧
    ¬Euclid.Semistable ((U.carrierModule.restrictScalars ℤ).map φ)

/-! ### Section 25 -/

/-- Theorem 25.1 (a), also for metrics at the real places of a totally real field. -/
def Theorem_25_1a_detailed : Prop :=
  ∀ (E 𝕜 : Type) [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] (δ : ℕ) (U : HermitianLattice E (Fin δ) 𝕜)
    (ν : Fin δ → ℕ) (W : ℕ → U.Saturated), U.Full → Antitone ν → ν ≠ 0 → IsChainFor ν W →
    ∃ L, IsWeylModule ν U L ∧
      weightedSum ν (fun g => U.metric.degree (W g).1) ≤ maxSlope L ∧
      maxSlope L ≤ (weightedSum ν (canonicalPolygon U) + log (dimensionProduct ν) / 2 : ℝ)

end QL.P01
