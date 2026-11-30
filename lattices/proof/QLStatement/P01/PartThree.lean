/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Classical
public import QLStatement.P01.Lemmas.Descent.Oracles
public import QLStatement.P01.Slopes

/-! TRUSTED. Part 3 of paper 1: Definitions 15.1, 15.13 and C.7 for encodings; Theorem 14.1 and Proposition 23.5.
Nothing is assumed. -/

public section

namespace QL.Part3

open NumberField Module Matrix Real Crypto ModuleLattices Shape
open scoped MatrixOrder

/-- Definition 15.1: `E` is `ℚ(z + z⁻¹)` for a primitive `4N`-th root of unity `z`, with the basis `θ₀ = 1`,
`θ_j = z^j + z^(-j)`. -/
@[expose] def IsCosineBasis {E : Type} [Field E] [NumberField E] {N : ℕ} (θ : Basis (Fin N) ℚ E) : Prop :=
  ∃ (σ : E →+* ℂ) (z : ℂ), IsPrimitiveRoot z (4 * N) ∧ ∀ j, σ (θ j) = if j.1 = 0 then 1 else z ^ j.1 + z⁻¹ ^ j.1

/-! ## Certificates and terms of the canonical filtration -/

section
variable [DegreeFacts] [Apps] [WeylFacts] {k δ : ℕ}

/-- Definition C.7, with Lemma 20.10 (b): the encoding `U.weyl ν` is `L_ν(U)` in the basis `(y_Q)` of `V_ν`. -/
@[expose] def EncodesWeyl (U : LatData (EN k) (Fin δ)) (ν : Shape δ) : Prop :=
  ∃ L, IsWeyl ν U.lat L ∧ imageUnder (yM ν _) (U.weyl ν).lat.carrierModule = L.carrierModule ∧
    ∀ v, (U.weyl ν).lat.metric.gram v = ((yM ν _).map v)ᵀ * L.metric.gram v * (yM ν _).map v

/-- The claim is a certificate that `p_U ≤ p_𝒲 + η` (Definition 15.13), its forms being given by their matrices in the
bases `(y_Q)` (Definition C.7). What a certificate proves: `HermitianLattice.IntegralForms.sound`. -/
@[expose] def Certifies (c : Claim (EN k) δ) (U : LatData (EN k) (Fin δ)) (η : ℝ) : Prop :=
  ∃ φ, U.lat.IsCertificate (U.lat.satSet c.𝒲) η c.m φ ∧ ∀ g : Inner δ, c.φ g = (yM _ _)ᵀ * φ g.1 * yM _ _

/-- `U ∩ S` is a term of the canonical filtration (Definition 10.9; `isStep_iff_term`): its point is a vertex of
`p_U`. -/
@[expose] def IsStep (U : LatData (EN k) (Fin δ)) (S : Submodule (EN k) (Fin δ → EN k)) : Prop :=
  IsVertex δ U.lat.degree.polygon (moduleRank (U.lat.intersection S)) ∧
    U.lat.metric.degree (U.lat.intersection S) = U.lat.degree.polygon (moduleRank (U.lat.intersection S))

/-- The successive slope `μ_g(U)` (Theorem 14.1 (a)). -/
@[expose] noncomputable def slope (U : LatData (EN k) (Fin δ)) (g : ℕ) : ℝ :=
  U.lat.degree.polygon g - U.lat.degree.polygon (g - 1)

end

/-! ## Theorem 14.1 and Proposition 23.5

The classical randomized algorithms Approx and RankTwo_N with a sampling oracle. Inputs are written as in Definition
C.2; of a saturated submodule the algorithms write the HNF basis. The length `bitSize` of a string, twice its
`leafCount` less one, and the bit length `bits` of Definition C.2 bound each other polynomially (`bitLength_strings`,
`bitLength_strings_calls`). Inputs are measured by `bits`, queries and answers by `bitSize`. -/

variable [Facts] [Apps] {k δ : ℕ}

/-- The number `m_♯` of Theorem 14.1. -/
@[expose] noncomputable def mSharp (C k δ : ℕ) (η : ℚ) : ℕ := ⌈C * δ ^ 2 * log (2 * δ * 2 ^ k / η) / η⌉₊

/-- Theorem 14.1 (a) to (c); `Θ₀(N) = Θ₀(N, N)`. -/
structure Approximates (C : ℕ) (U : LatData (EN k) (Fin δ)) (η : ℚ) (o : Approx.Output U) : Prop where
  /-- (a) -/
  chain : ⊥ ∈ o.𝒲 ∧ ⊤ ∈ o.𝒲 ∧ o.𝒲.Pairwise (· < ·)
  /-- (a) -/
  terms : ∀ S ∈ o.𝒲, IsStep U S
  /-- (a) -/
  gaps : ∀ S, IsStep U S → S ≠ ⊥ → S ≠ ⊤ →
    3 / 8 * η < slope U (finrank (EN k) S) - slope U (finrank (EN k) S + 1) → S ∈ o.𝒲
  /-- (b) -/
  exponent : δ ^ 2 ≤ o.m ∧ o.m ≤ mSharp C k δ η
  /-- (b) -/
  certificate : o.claim.𝒲 = o.𝒲 ∧ Certifies o.claim U (3 / 16 * η)
  /-- (c) -/
  form : U.lat.IsIntegralForm o.F ∧ ∀ v : Place (EN k),
    U.lat.IsAtMostAt v ((3 / (10 * δ) * o.a : ℝ) • U.T.map v) (o.F.map v) ∧
    U.lat.IsAtMostAt v (o.F.map v) ((1 / δ * o.a : ℝ) • U.T.map v)
  /-- (c) -/
  scale : log o.a ≤ 2 * U.lat.polygonOf (U.lat.satSet o.𝒲) 1 + 4 * log (Theta0 (2 ^ k) (2 ^ k)) + C * δ ^ 2
  /-- (c) -/
  slope : U.lat.polygonOf (U.lat.satSet o.𝒲) 1 ≤ U.lat.muMax

/-- The number `m_*` of Theorem 14.1. -/
@[expose] noncomputable def mStarOver (C k δ : ℕ) (η : ℚ) : ℕ :=
  ⌈(2 * 2 ^ k / η : ℝ) ^ (C * δ ^ 2) * 2 ^ (C * δ ^ 4)⌉₊

variable (F : Prog (Adjoin (Adjoin Empty)) Empty)

/-- Theorem 14.1 for the constant `c_s`, with `C₀` for `C` in (b) and (c); the bit length of the input is that of
Definition C.2. -/
@[expose] def Approximator (cs C₀ C : ℕ) : Prop :=
  ∀ k δ (U : LatData (EN k) (Fin δ)) (η : ℚ) β, 2 ≤ δ → 0 < η → η ≤ 1 → bits (U, η) ≤ β →
    let m := mStarOver C k δ η
    Samples F cs (U, η) (Approx.approxN k δ U η) (Approximates C₀ U η) m ((m * β) ^ C)
      (2 ^ (C * log (2 * 2 ^ k) ^ 2) * (m * β) ^ C)

/-- Proposition 23.5 for the constant `c_s`. The outputs are correct answers (Definition 17.7) for every
`a₀ ≥ C_a Θ₀(N)⁴`, hence for every `a₀ ≃ C_a Θ₀(N)⁴` (Convention 17.6). -/
@[expose] def Answerer (cs C : ℕ) : Prop :=
  ∀ k (q : RankTwo.Query (EN k)) β, q.bits ≤ β →
    Samples F cs q (RankTwo.rankTwo k q)
      (fun y => ∀ a₀ : ℚ, Const.Ca * Theta0 (2 ^ k) (2 ^ k) ^ 4 ≤ a₀ → q.Correct a₀ y)
      ((2 * 2 ^ k) ^ C) ((2 * 2 ^ k * β) ^ C) (2 ^ (C * log (2 * 2 ^ k) ^ 2) * β ^ C)

/-- Proof of Lemma 23.6, Step 1, last part: RankTwo_1 takes at most `β'^C` steps, in every run with a sampling oracle;
the oracle has words of 64 bits, which carry one bit each. -/
@[expose] def AnswersAtOnce (cs C : ℕ) : Prop :=
  ∀ (q : RankTwo.Query (EN 0)) β, q.bits ≤ β → ∀ O T,
    ∀ r ∈ runsWith (ar := oracleAndCoin (64 * 1)) F [(wordsOf q).length] T (wordsOf q) O 0,
      Common.Letter.AnswersFit (samplers cs) (bitSize · ^ cs) r.side.base.log → r.cost ≤ β ^ C

/-- THEOREM 14.1, for the fields `E_N`, `N = 2^k`, of the program `F`. The constant `C₀` in `m_♯` and in (c) does not
depend on `c_s` (Remarks 23.7 and 24.7). Not printed: `ring` says that `EN k` is `E_N`, and `gaussian` that the clauses
on oracles are not empty. -/
structure TheoremR (C₀ : ℕ) (C : ℕ → ℕ) : Prop where
  ring : ∀ k, IsCosineBasis (thetaBasis k)
  approximator : ∀ cs, C₀ ≤ C cs ∧ Approximator F cs C₀ (C cs)
  gaussian : GaussianExists

/-- PROPOSITION 23.5, of the program `F`, with a sentence of the proof of Lemma 23.6 (`base`); `ring` and `gaussian` as
in `TheoremR`. -/
structure RankTwo (C : ℕ → ℕ) : Prop where
  ring : ∀ k, IsCosineBasis (thetaBasis k)
  six_le : 6 ≤ Const.Ca
  answerer : ∀ cs, Answerer F cs (C cs)
  base : ∀ cs, AnswersAtOnce F cs (C cs)
  /-- (a), last sentence: RankTwo_N executes Approx over the rings `𝓞_(2^j)`, `2^j < N`, for `δ = 4` and `η = 1` -/
  columns : ∀ cs k, ∀ j < k, Approx.DOf (2 ^ j) 4 1 ≤ (2 * 2 ^ k) ^ C cs
  gaussian : GaussianExists

end QL.Part3
