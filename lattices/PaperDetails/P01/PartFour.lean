/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.PartFive
public import PaperDetails.P01.IdealFactors
public import PaperDetails.P01.PartTwo
public import Mathlib.NumberTheory.NumberField.CMField

/-! # Paper 1, Part 4, details: widths; fields and approximation factors for ideals

The text on widths after Theorem 26.1; the circuits of 26.1 (b) and 38.3 (c) in detail; Remark 26.4, the texts after
Definition 26.2 and after Proposition 30.6, and the abstract and the Overview on ideals, with Lemma 11.5 (b). What the
paper says of the outputs and the bounds of «the algorithm of Theorem X» is stated for every program that has the
properties in Theorem X. Of the appendices, Lemma A.1 is in `PartFive`, and most of Proposition D.4 is part of
`Theorem_17_16` in `PartThree`.
Differences from the print: `docs/departures.md`. -/

@[expose] public section

namespace QL.P01

/-! ## Widths; the circuits for Gaussian states -/

section

open Crypto Matrix Real

open Filter Topology Asymptotics in
/-- The text after Theorem 26.1 (that the short dual vectors can be computed is `Theorem_1_4a`) and the sentence on
widths in the first paragraph of Section 26. For `Σ = s²` the conditions (Width for radius `1`) and (Width) are lower
bounds for `s`. If `ln(1/ε) = o(m)`, the first is `((8π)^(-1/2) + o(1)) √m`, the second is `((2π)^(-1/2) + o(1)) √m`,
and the first is asymptotically half of the second; for `ε = 2^(-m)` and large `m` the first is the larger one. -/
def Statement_after_26_1 : Prop :=
  let radiusOne (m : ℕ) (ε : ℝ) := (√m + √(28 * log (2 / ε))) / √(8 * π)
  let radiusHalf (m : ℕ) (ε : ℝ) := (√m + √(4 * log (8 / ε))) / √(2 * π)
  (∀ m ≥ 1, ∀ (G : Square m) (ε widthSquared : ℚ), IsGramMatrix G → 0 < widthSquared →
    (HasWidthForRadius G (widthSquared • 1) ε 1 ↔ radiusOne m ε ≤ √widthSquared) ∧
      (IsWideEnough G (widthSquared • 1) ε ↔ radiusHalf m ε ≤ √widthSquared)) ∧
  (∀ ε : ℕ → ℝ, (∀ m, 0 < ε m) → (fun m => log (1 / ε m)) =o[atTop] (fun m => (m : ℝ)) →
    Tendsto (fun m => radiusOne m (ε m) / √m) atTop (𝓝 (√(8 * π))⁻¹) ∧
      Tendsto (fun m => radiusHalf m (ε m) / √m) atTop (𝓝 (√(2 * π))⁻¹) ∧
      Tendsto (fun m => radiusOne m (ε m) / radiusHalf m (ε m)) atTop (𝓝 (1 / 2))) ∧
  ∀ᶠ m in atTop, radiusHalf m (2 ^ m)⁻¹ < radiusOne m (2 ^ m)⁻¹

/-- As `WritesPreparation`; moreover the classical program `L` writes `words` in unary within `β^C` steps. -/
def WritesPreparationAndWidth {α : Type} [Enc α] {m : ℕ} (gates : GateSet) (W L : Prog Empty Empty) (C κ : ℕ) (x : α)
    (bound : ℝ) (p : (Fin m → ℤ) → ℝ) (ε : ℝ) : Prop :=
  ∀ input, Gives κ input x →
    ∃ (further words steps : ℕ) (circuit : List (Placed (further + wordBits * words * m) gates.Gate)),
      Prints L [κ] input ((64 * κ) ^ C) (unary words) ∧ steps ≤ bound ∧ words ≤ (64 * κ) ^ C ∧
        Prints W [κ] input steps (further, words, circuit) ∧ circuit.length ≤ bound ∧
          (further + wordBits * words * m : ℕ) ≤ bound ∧ Prepares circuit p ε

/-- Theorem 26.1 (b), the circuit: the width of the register for a sample is computed in polynomial time. -/
def Theorem_26_1b_detailed : Prop := ∀ gates : GateSet, gates.Elementary → ∃ W L C C',
  ∀ m ≥ 1, ∀ (G X : Square m) ε Sigma (c : Fin m → ℚ), IsRadiusOneInput G X ε Sigma → ∀ κ,
    WritesPreparationAndWidth gates W L C' κ (G, X, ε, Sigma, c) (runningTime C m κ) (fun y => gaussian G Sigma c {y}) ε

/-- Theorem 38.3 (c), the circuit: the same. -/
def Theorem_38_3c_detailed : Prop := ∀ gates : GateSet, gates.Elementary → ∃ W L C C',
  ∀ m ≥ 1, ∀ (G X : Square m) R₁sq ε τ Sigma (c : Fin m → ℚ), IsRadiusInput G X R₁sq ε τ Sigma → ∀ κ,
    WritesPreparationAndWidth gates W L C' κ (G, X, R₁sq, τ, ε, Sigma, c) (radiusTime G C R₁sq τ κ)
      (fun y => gaussian G Sigma c {y}) ε

end

/-! ## Ideals -/

open Crypto Euclid Filter FractionalIdeal Module ModuleLattices NumberField NumberFields Real Topology

/-- Remark 26.4 (a) to (c), the first sentence of (d), and the Overview on the algorithm of Theorem 26.3 (b): every
program that computes short vectors as in Theorem 26.3 (b), with the constant `C`, has the factors of
`ApproximatesOnIdeals` (with `2 C` for `C` in (b) to (d)), whatever the bound `T` is. -/
def Remark_26_4 : Prop := ∀ C T P,
  FindsShortVectors C T P → ApproximatesOnIdeals C (fun n k κ => k ^ logb 2 n * T n κ) T P

/-- The row on ideals of Table 1 and the abstract, in detail: there is a program as in Theorem 26.3 (b), and one as in
Theorem 38.5 (b), with the factors of `ApproximatesOnIdeals`. With the bound `T` of the theorem, it takes
`k^(log n) T(n, β)` steps (Table 1), hence `n^(log n) T(n, β)` steps, which is quasi-polynomial in `n` (abstract). -/
def Abstract_ideals_detailed : Prop :=
  let solved (T : ℕ → ℕ → ℝ) := ∃ C P, FindsShortVectors C T P ∧
    ApproximatesOnIdeals C (fun n k κ => k ^ logb 2 n * T n κ) T P ∧
    ApproximatesOnIdeals C (fun n _ κ => n ^ logb 2 n * T n κ) T P
  (∃ C', solved (runningTime C')) ∧ ∃ C', solved (sharperTime C' 1)

/-- Remark 26.4 (b) to (d) and the text after Definition 26.2, on fields. `K` is Galois over a totally real subfield
exactly if every embedding `σ` has its conjugation `c_σ`, which is unique; `c_σ` exists exactly if `σ(K)` is closed
under complex conjugation. Totally real fields, CM fields and Galois extensions of `ℚ` have this property; `k ≤ n`, and
`k = 1` exactly for the first two kinds; for a Galois extension `K ≠ ℚ` the conjugations are a conjugacy class and
`k ≤ n/2`. The field `ℚ[x]/(xⁿ + 1)` has `k = 1` and `rd_K = n`, and its canonical norm is `√n` times the Euclidean norm
of the vector of coefficients, which is the norm of Part 2. -/
def Remark_26_4_fields : Prop := ∀ (K : Type) [Field K] [NumberField K],
  (GaloisOverReal K ↔ ∀ σ : K →+* ℂ, ∃! c : K ≃ₐ[ℚ] K, ∀ x, σ (c x) = starRingEnd ℂ (σ x)) ∧
  (∀ σ : K →+* ℂ, (∃ c : K ≃ₐ[ℚ] K, ∀ x, σ (c x) = starRingEnd ℂ (σ x)) ↔ ∀ z ∈ σ.range, starRingEnd ℂ z ∈ σ.range) ∧
  (IsTotallyReal K ∨ IsCMField K ∨ IsGalois ℚ K → GaloisOverReal K) ∧
  (GaloisOverReal K → conjugationCount K ≤ finrank ℚ K ∧ (conjugationCount K = 1 ↔ IsTotallyReal K ∨ IsCMField K)) ∧
  (IsGalois ℚ K → finrank ℚ K ≠ 1 → 2 * conjugationCount K ≤ finrank ℚ K ∧
    ∀ c : Conjugation K, Set.range (fun c' : Conjugation K => c'.1) = conjugatesOf c.1) ∧
  ∀ ζ, IsPowerOfTwoCyclotomic K ζ → GaloisOverReal K ∧ conjugationCount K = 1 ∧ rootDiscr K = finrank ℚ K ∧
    ∀ x : Fin (finrank ℚ K) → ℚ, canonicalNorm (∑ i, x i • ζ ^ (i : ℕ)) = √(finrank ℚ K) * √(∑ i, (x i : ℝ) ^ 2)

/-- Remark 26.4 (b), second sentence: for `k = 1` a form as in Theorem 26.3 (a) is `Tr(θ_c x c(y))`, and all conjugates
of `θ_c` are real and lie in `[a/3, a]`. -/
def Remark_26_4b : Prop := ∀ (K : Type) [Field K] [NumberField K], GaloisOverReal K → conjugationCount K = 1 →
  ∀ (c : Conjugation K) (θ : Conjugation K → K) (a : ℝ), c.1 (θ c) = θ c →
    (∀ x, a / 3 * canonicalNorm x ^ 2 ≤ traceForm θ x x ∧ traceForm θ x x ≤ a * canonicalNorm x ^ 2) →
      (∀ x y, traceForm θ x y = Algebra.trace ℚ K (θ c * x * c.1 y)) ∧
        ∀ σ : K →+* ℂ, (σ (θ c)).im = 0 ∧ a / 3 ≤ (σ (θ c)).re ∧ (σ (θ c)).re ≤ a

/-- Remark 26.4 (d), second sentence, the text after Proposition 30.6, and the Overview on the algorithm of
Theorem B (b). A module lattice `M` of rank one is semistable (Lemma 11.5 (b)), so that its canonical filtration is
`0 ⊊ M` and `nd_max(M) = nd(M)`. With `n^(-1/2)` times the canonical norm, an ideal `I` of `ℚ[x]/(xⁿ + 1)` is such a
lattice, and `nd(I) = Nm(I)^(1/n)`. On it every program as in Theorem B (b) solves approximate SVP and SIVP with the
factor `Φ_n = (1 + o(1)) n/(2π)`, within the bounds of that theorem for rank one. -/
def Remark_26_4d : Prop :=
  Tendsto (fun n : ℕ => approximationFactor n / (n / (2 * π))) atTop (𝓝 1) ∧
  (∀ Λ : ModuleLattice, Λ.k = 1 →
    let M := spannedLattice Λ.b
    Semistable M ∧ IsCanonicalList M [⊥, M] ∧ determinantSmoothing M = normalizedDet M) ∧
  ∀ (K : Type) [Field K] [NumberField K] (ζ : K) (I : FractionalIdealOf K) (e : Basis (Fin (finrank ℚ K)) ℚ K),
    IsPowerOfTwoCyclotomic K ζ → IsIdealBasis I e →
      let n := finrank ℚ K
      (∃ Λ : ModuleLattice, Λ.k = 1 ∧ enc Λ.data = enc (idealData ζ e) ∧
        normalizedDet (spannedLattice Λ.b) = (absNorm I : ℝ) ^ (1 / n : ℝ)) ∧
      ∀ P C, MeetsTheoremBb P C → ∀ κ ≥ 1,
        SolvesWithZeroError P κ (idealData ζ e) (steps C n 2 κ) fun list : List (Fin n → ℤ) =>
          ∃ y : Fin n → K, List.ofFn y = list.map (fun z => ∑ j, z j • e j) ∧
            SolvesSvpAndSivp (approximationFactor n) I y

/-- The text after Proposition 30.6, and the Overview: every program as in Theorem B (d), given `s²/n`, returns a
sample within `ε` of `D_(I,s,u)` for every `s` from this width on, with the bounds of that theorem for rank one. -/
def Remark_26_4_samples : Prop := ∀ P C, MeetsTheoremBd P C →
  ∀ (K : Type) [Field K] [NumberField K] (ζ : K) (I : FractionalIdealOf K) (e : Basis (Fin (finrank ℚ K)) ℚ K),
    IsPowerOfTwoCyclotomic K ζ → IsIdealBasis I e →
      let n := finrank ℚ K
      ∀ (u : Fin n → ℚ) (ε widthSquared : ℚ) (s : ℝ), 0 < ε → ε ≤ 1 / 2 → s ^ 2 = widthSquared → leastWidth I ε ≤ s →
        ∀ κ ≥ 1, Returns P κ (idealData ζ e, u, ε, widthSquared / n) (steps C n 2 κ) (steps C n 2 κ)
          (Samples (gaussianShare fun z : Fin n → ℤ => canonicalNorm (∑ j, z j • e j - ∑ j, u j • e j) ^ 2 / s ^ 2) ε)

/-- The text after Proposition 30.6 and Remark 26.4 (d), last sentence. The least width in Proposition 30.6, with the
constant `C`, is of order `n^(3/2) (ln 2n)^(1/2) (n + ln(1/ε))^(1/2) Nm(I)^(1/n)`; the number `ς_ε(n)` is of order
`(n + ln(1/ε))^(1/2)`; the least width in Theorem B (d) is smaller by a factor of order `n (ln 2n)^(1/2)`. -/
def Remark_26_4_widths : Prop := ∀ C > (0 : ℝ), ∃ c₁ > (0 : ℝ), ∃ c₂ : ℝ,
  ∀ (K : Type) [Field K] [NumberField K] (ζ : K) (I : FractionalIdealOf K) (ε : ℝ),
    IsPowerOfTwoCyclotomic K ζ → I ≠ 0 → 0 < ε → ε ≤ 1 / 2 →
      let n := finrank ℚ K
      let width := √(C * n * conjugationTerm K * (n + log (1 / ε)) * rootDiscr K ^ 2 * (absNorm I : ℝ) ^ (2 / n : ℝ))
      let isOfOrder (x y : ℝ) := c₁ * y ≤ x ∧ x ≤ c₂ * y
      isOfOrder width ((n : ℝ) ^ (3 / 2 : ℝ) * √(log (2 * n)) * √(n + log (1 / ε)) * (absNorm I : ℝ) ^ (1 / n : ℝ)) ∧
        isOfOrder (widthFactor ε n) √(n + log (1 / ε)) ∧ isOfOrder (width / leastWidth I ε) (n * √(log (2 * n)))

end QL.P01
