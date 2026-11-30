/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Objects
public import QLStatement.P02.Text.Five

/-! TRUSTED. Paper 2, Part 2: the dimension-preserving reductions. -/

public section

namespace QL.P02.End

open Common Real Rand Five

/-! ## The reductions

Part 2: the dimension-preserving reductions, for the dimensions `n ≥ n₀`. The paper states them for `n₀ = C` and remarks
(first paragraph of Part 2) that this is no restriction: `n₀ = 2`. (For `n = 1` the printed factors of Theorem B (b) and
of the first claim of Corollary 17.5 are `0`.) The oracles may be stateful (after Theorem B). Each program is given the
rational numbers of the statement and the instance; its time is polynomial in the length of the input and in `⌈1/δ⌉`,
if there is a `δ`, for every oracle; the number `⌈1/δ⌉` is not handed to it (`Follows`). It executes the printed
algorithm in the dimensions `n ≥ nZero`. For smaller ones the paper cites exact algorithms, and the statements do not
fix the method. -/

/-- Given `a`, `P` solves `A` with probability at least `p`: with every oracle of `𝒮`, and with every stateful oracle in
the sense of P02 Remark 8.6: its answers depend on the earlier queries and answers only, and it is a member of `𝒮` in
each state. With every oracle, `P` makes at most `Q` queries, all `ok`. -/
@[expose] def Finds {β I J : Type} {O : I → Type} {O' : J → Type} [Enc β] [Enc I] [Enc J] [∀ x, Enc (O x)]
    [∀ x, Enc (O' x)] (P : PolyOracleProgram) (u : ℕ) (a : β) (𝒮 : Set (RandomFunction J O')) (A : Search I O) (p : ℝ)
    (ok : J → Prop := ⊤) (Q : ℕ∞ := ⊤) : Prop :=
  ∀ x, A.IsInstance x → (∀ 𝒪 ∈ 𝒮, P.Runs u (a, x) 𝒪.spec ok Q fun μ => p ≤ A.wins x μ) ∧
    (P.RunsLog u (a, x) 𝒮 fun μ => p ≤ A.wins x μ) ∧
    P.Asks (O := O') u (a, x) (fun _ => .univ) fun l => l.length ≤ Q ∧ ∀ y ∈ l, ok y

/-- The same with the solvers of `B`, which exist. -/
@[expose] def FindsWith {β I J : Type} {O : I → Type} {O' : J → Type} [Enc β] [Enc I] [Enc J] [∀ x, Enc (O x)]
    [∀ x, Enc (O' x)] (P : PolyOracleProgram) (u : ℕ) (a : β) (B : Search J O') (A : Search I O) (p : ℝ) : Prop :=
  let 𝒮 := {𝒪 | RandomFunction.Solves 𝒪 B (2 / 3)}
  𝒮.Nonempty ∧ Finds P u a 𝒮 A p

variable (n₀ : ℕ) (P : PolyOracleProgram) (C : ℕ)

/-- No assumption. For `δ ≥ c 2^(-n)`. With `c = 2`: P02 Proposition 16.1. With `c = 4`: P02 Theorem B (a), and the last
sentence of the theorem. -/
@[expose] def SivpFromHsvp (c : ℚ) : Prop := ∃ (_ : Draw.Reals) (_ : Logs), ∀ n ≥ n₀, ∀ g δ : ℚ, 0 < g →
  c * 2⁻¹ ^ n ≤ δ → δ ≤ 1 →
  Finds P ⌈δ⁻¹⌉₊ (g, δ) {𝒪 | δ ≤ RandomFunction.success 𝒪 (HermiteSVPOrDual n g) (randomLattice n)}
    (SIVP n (C * √n * g)) (1 - 2⁻¹ ^ n) ⊤ ⌊C * n ^ 2 / δ⌋₊ ∧
  (∀ B : RatMatrix n n, HasIndependentColumns B → P.NonAdaptive ⌈δ⁻¹⌉₊ ((g, δ), B)) ∧
  Follows P ⌈δ⁻¹⌉₊ (g, δ) (leafCount g) (sivpText (n := n) g δ)

/-- No assumption. P02 abstract, second paragraph: Theorem B (a) with an oracle for `HSVP_g`, which returns a vector of
the lattice and no bit; for `δ ≥ 2^(1-n)`, without the claims on the queries. -/
@[expose]
def SivpFromPrimal : Prop := ∃ (_ : Draw.Reals) (_ : Logs), ∀ n ≥ n₀, ∀ g δ : ℚ, 0 < g → 2 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 →
  Finds P ⌈δ⁻¹⌉₊ (g, δ) {𝒪 | δ ≤ RandomFunction.success 𝒪 (HSVP n g) (randomLattice n)} (SIVP n (C * √n * g))
    (1 - 2⁻¹ ^ n) ∧
  Follows P ⌈δ⁻¹⌉₊ (g, δ) (leafCount g) (primalText (n := n) g δ)

/-- Vectors that approximate the filtration by minima within `γ`; a shortest one among them solves `SVP_γ`. -/
@[expose] def MinimaSvp (n : ℕ) (γ : ℝ) : Search (RatMatrix n n) fun _ => Fin n → QVec n :=
  ⟨HasIndependentColumns, fun B v => (MinimaFiltration n γ).IsSolution B v ∧
    ∀ i, (∀ j, ‖toSpace (v i)‖ ≤ ‖toSpace (v j)‖) → (SVP n γ).IsSolution B (v i)⟩

/-- No assumption. P02 Theorem B (b); P03 Theorem 4.7. -/
@[expose] def MinimaFromSivp : Prop := ∃ (_ : Draw.Reals) (_ : Logs) (_ : Reals), ∀ n ≥ n₀, ∀ γ : ℚ, 1 ≤ γ →
  FindsWith P 0 γ (SIVP n γ) (MinimaSvp n (C * √n ^ 3 * √(logb 2 n) * γ ^ 2)) (1 - 2⁻¹ ^ n) ∧
  Follows P 0 γ (leafCount γ) (sameText (n := n) γ)

/-- No assumption. P02 Theorem B (b), last sentence; P03 Theorem 4.7, last sentence: the algorithm of Theorem B (b),
then the choice of a shortest vector. -/
@[expose] def SvpFromSivp : Prop := ∃ (_ : Draw.Reals) (_ : Logs) (_ : Reals), ∀ n ≥ n₀, ∀ γ : ℚ, 1 ≤ γ →
  FindsWith P 0 γ (SIVP n γ) (SVP n (C * √n ^ 3 * √(logb 2 n) * γ ^ 2)) (1 - 2⁻¹ ^ n) ∧
  Follows P 0 γ (leafCount γ) (svpSivp (n := n) γ)

/-- No assumption. P02 Theorem B (c). -/
@[expose] def MinimaFromHsvp : Prop := ∃ (_ : Draw.Reals) (_ : Logs) (_ : Reals), ∀ n ≥ n₀, ∀ g δ : ℚ, 0 < g →
  4 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 →
  Finds P ⌈δ⁻¹⌉₊ (g, δ) {𝒪 | δ ≤ RandomFunction.success 𝒪 (HSVP n g) (randomLattice n)}
    (MinimaFiltration n (C * √n ^ 3 * √(logb 2 (n / δ)) * g ^ 2)) (1 - 2⁻¹ ^ n) ∧
  Follows P ⌈δ⁻¹⌉₊ (g, δ) (leafCount g) (hsvpText (n := n) g δ)

/-- No assumption. P02 Theorem B, for the programs `P` of (a), `P'` of (b) and `P''` of (c); each needs only the numbers
that occur in its part. -/
@[expose] def TheoremB (P' P'' : PolyOracleProgram) : Prop :=
  SivpFromHsvp n₀ P C 4 ∧ MinimaFromSivp n₀ P' C ∧ MinimaFromHsvp n₀ P'' C

/-- No assumption. P02 Corollary 16.4. -/
@[expose]
def SelfReduction : Prop := ∃ (_ : Draw.Reals) (_ : Logs), ∀ n ≥ n₀, ∀ γ δ : ℚ, 1 ≤ γ → 4 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 →
  Finds P ⌈δ⁻¹⌉₊ (γ, δ) {𝒪 | δ ≤ RandomFunction.success 𝒪 (SIVP n γ) (randomLattice n)} (SIVP n (C * n * γ))
    (1 - 2⁻¹ ^ n) ∧
  Follows P ⌈δ⁻¹⌉₊ (γ, δ) (leafCount γ) (selfText (n := n) γ δ)

/-- No assumption. P02 Corollary 16.6; P03 Corollary 4.4. -/
@[expose]
def SivpFromHaar : Prop := ∃ (_ : Draw.Reals) (_ : Logs), ∀ n ≥ n₀, ∀ g δ : ℚ, 0 < g → 8 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 →
  Finds P ⌈δ⁻¹⌉₊ (g, δ) {𝒪 | ∀ ν, Perturbed ν → δ ≤ RandomFunction.success 𝒪 (HermiteSVPOrDual n g) ν}
    (SIVP n (C * √n * g)) (1 - 2⁻¹ ^ n)
    (fun Θ => HasIndependentColumns Θ ∧ (bitsOf Θ).length ≤ n ^ C) ⌊C * n ^ 2 / δ⌋₊ ∧
  Follows P ⌈δ⁻¹⌉₊ (g, δ) (leafCount g) (haarText (n := n) g δ)

/-- No assumption. P02 Theorem 17.2; `g'` is `g_*`. -/
@[expose]
def FiltrationFromPairs : Prop := ∃ (_ : Draw.Reals) (_ : Logs) (_ : Reals), ∀ n ≥ n₀, ∀ g g' δ : ℚ, 0 < g → 0 < g' →
  2 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 →
  Finds P ⌈δ⁻¹⌉₊ (g, g', δ) {𝒪 | δ ≤ RandomFunction.success 𝒪 (PrimalDualPair n g g') (randomLattice n)}
    ⟨HasIndependentColumns, fun B v => (SmoothingFiltration n ((δ / n) ^ C) (C * √n * g * g')).IsSolution B v ∧
      (MinimaFiltration n (C * √(n * logb 2 (n / δ)) * g * g')).IsSolution B v⟩ (1 - 2⁻¹ ^ n) ∧
  Follows P ⌈δ⁻¹⌉₊ (g, g', δ) (leafCount g + leafCount g') (pairsText (n := n) g g' δ)

/-- No assumption. The oracles for random lattices in the statements above exist if their factor `g` is large enough;
proved for `n₀ = nZero`. -/
@[expose] def OraclesExist : Prop := ∀ n ≥ n₀, ∀ g : ℚ,
  (1 ≤ g → ∃ 𝒪, 1 ≤ RandomFunction.success 𝒪 (SIVP n g) (randomLattice n)) ∧
    (√n ≤ g → ∃ 𝒪, 1 ≤ RandomFunction.success 𝒪 (HSVP n g) (randomLattice n)) ∧
  (√n ≤ g → ∃ 𝒪, 1 ≤ RandomFunction.success 𝒪 (HermiteSVPOrDual n g) (randomLattice n) ∧
    ∀ ν, Perturbed ν → 1 ≤ RandomFunction.success 𝒪 (HermiteSVPOrDual n g) ν) ∧
  (11 * √n ≤ g → ∃ 𝒪, 1 - 2 ^ (-1.2 * n : ℝ) ≤ RandomFunction.success 𝒪 (PrimalDualPair n g g) (randomLattice n))

/-- No assumption. P02 Corollary 17.5, first claim; `e` are the programs of the cited reductions. -/
@[expose] def CvpFromSivp (e : Bounds) : Prop :=
  ∃ (_ : ∀ r ν, (smithTask r ν).Method) (_ : Draw.Reals) (_ : Logs) (_ : Reals),
  ∀ n ≥ n₀, ∀ γ : ℚ, 1 ≤ γ →
  FindsWith P 0 γ (SIVP (n + 1) γ) (CVP n (C * γ ^ 4 * √n ^ 7 * logb 2 n)) (2 / 3) ∧
  (nZero ≤ n → ∀ x : RatMatrix n n × QVec n, HasIndependentColumns x.1 →
    (cvpSivp γ x).ExecutedBy e P 0 (γ, x) (solBd (ceilLog γ)))

/-- No assumption. P02 Corollary 17.5, second claim: SVP, SIVP, SMP, SAP and CVP reduce to each other; here `n₀ = 1` is
possible. -/
@[expose] def FiveProblems (R : Fin 5 → Fin 5 → PolyOracleProgram) (e : Bounds) : Prop :=
  ∃ (_ : ∀ r ν, (smithTask r ν).Method) (_ : Draw.Reals) (_ : Logs) (_ : Reals),
  ∀ i j, ∀ n ≥ n₀, ∀ γ : ℚ, 1 ≤ γ →
  FindsWith (R i j) 0 γ (latticeProblem (n + (raises i j).toNat) γ j) (latticeProblem n ((n * γ) ^ C) i) (2 / 3) ∧
  (nZero ≤ n → ∀ x, (latticeProblem n ((n * γ) ^ C) i).IsInstance x →
    (reduction i j γ x (raises i j)).ExecutedBy e (R i j) 0 (γ, x) (solBd (ceilLog γ)))

/-! ### Claims of Section 12.1 on `𝒲_n`, proved for `n₀ = nZero` -/

open MeasureTheory in
open scoped Matrix.Norms.L2Operator in
/-- No assumption. P02, after Definition 12.2: `τ` is the distribution of `T`, `ν` that of the number `τ` and `μ` that
of `Y'`; the point `Y H T` is the lattice `T⁻¹ S⁻¹ ℒ`. -/
@[expose] def NearHaar : Prop := ∀ n ≥ n₀, ∀ μ, Haar.IsHaarRandom μ →
  ∃ (τ : Measure (Matrix (Fin n) (Fin n) ℝ)) (ν : Measure ℝ) (Y : IMat n → Matrix (Fin n) (Fin n) ℝ → Lats n),
    IsProbabilityMeasure τ ∧ IsProbabilityMeasure ν ∧ τ.real {T | 2⁻¹ ^ (5 * n) < ‖T - 1‖} ≤ exp (-3 ^ n) ∧
    (∀ᵐ t ∂ν, t ∈ Set.Ioo (1 / 2 : ℝ) 2) ∧ (∀ H, Measurable (Y H)) ∧
    (∀ H T, IsHermiteForm H → T.det ≠ 0 →
      (Y H T).lat = (Common.latticeOf ((dilation n : ℚ)⁻¹ • ratM H)).map
        ((Matrix.toEuclideanLin T⁻¹).restrictScalars ℤ)) ∧
    ∀ E, MeasurableSet E →
      |∑' H, (WnZ n).real H * τ.real {T | Y H T ∈ E} - (ν.prod μ).real E| ≤ 2⁻¹ ^ (4 * n)

/-- No assumption. P02, after Definition 12.2, by Remark 14.3: rejection sampling from `𝒲_n`, with exact samples, and by
`P` with random bits and the precision `p`. -/
@[expose] def SamplesWn : Prop := P.Untold ∧ ∃ (_ : Draw.Reals) (_ : Logs), ∀ n ≥ n₀,
  (∃ c > (0.17 : ℝ), ∀ H, (sampleWn (exact n)).real (some H) = c * (WnZ n).real H) ∧ ∀ p ≥ 8,
    P.Executes (n + p) (n, p) (fun _ => 0) (sampleWn (coinDraws (askSig Empty fun _ => Unit) n p)) ∧
    P.Returns (n + p) (n, p) fun μ => μ.totalVariation (sampleWn (exact n)) ≤ C * (n ^ 2 * 2⁻¹ ^ p)

/-- No assumption. P02, after Theorem B: the partial converse to part (a). -/
@[expose] def PartialConverse : Prop := ∀ n ≥ n₀, 1 - 2⁻¹ ^ n ≤
  (randomLattice n).prob
    {B | ∀ γ : ℝ, 0 ≤ γ → ∀ v, (SIVP n γ).IsSolution B v → ∀ i, (HSVP n (C * √n * γ)).IsSolution B (v i)}

/-! ### First paragraph of Part 2

In a fixed dimension the worst-case problems can be solved exactly in polynomial time. -/

/-- No assumption. P02 Section 12. In the dimensions `1 ≤ n < C`, the program `R i` solves the problem `i` (SVP, SIVP,
SMP, SAP, CVP) exactly, without oracle and without coins, in polynomial time. -/
@[expose] def SmallRank (C : ℕ) (R : Fin 5 → PolyOracleProgram) : Prop := ∀ i n, 1 ≤ n → n < C →
  (R i).Solves 0 () (latticeProblem n 1 i) 1 ∧ ∀ x, (latticeProblem n 1 i).IsInstance x → (R i).NoCoin 0 ((), x)

/-- No assumption. For P02 Section 12: an exact solution of SMP approximates the filtration by minima within `1`. -/
@[expose]
def ExactMinima : Prop := ∀ (n : ℕ) (B : RatMatrix n n) (v : Fin n → QVec n), (SMP n 1).IsSolution B v →
  (MinimaFiltration n 1).IsSolution B v

end QL.P02.End
