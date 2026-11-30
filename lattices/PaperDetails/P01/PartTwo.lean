/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.Conjugation
public import PaperDetails.P01.FiltrationTexts
public import PaperDetails.P01.ModulePrograms
public import PaperDetails.P01.SlopeFiltration
public import PaperDetails.Common.Lattice
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Norm.Defs

/-! # Paper 1, Part 2: steps of the proofs, remarks, and detailed forms of the theorems

The conventions are those of `PaperDefs.P01.PartTwo`. A statement `X_detailed` stands beside the statement `X` there: it
names the construction, or has clauses from the proof or from the text around the theorem.
Differences from the print: `docs/departures.md`. -/

@[expose] public section

namespace QL.P01

open Crypto Matrix Real

/-! ## Section 10: slopes -/

open Euclid in
/-- Definition 9.3: `(X, ζ)` is a module lattice of ring degree `2^a` and rank `k`; the inner products need not be
rational. -/
def IsModuleLattice {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (a k : ℕ) (X : Submodule ℤ F)
    (ζ : F ≃ₗᵢ[ℝ] F) : Prop :=
  IsDiscreteLattice X ∧ latticeRank X = k * 2 ^ a ∧ ζ '' X = X ∧ ∀ x ∈ X, (ζ ^ 2 ^ a) x = -x

open Euclid in
/-- Theorem 10.1, also for module lattices with irrational inner products. Every Euclidean lattice `X` has exactly one
chain of primitive sublattices with semistable quotients of increasing normalized determinants. Isometries of `X`
preserve its terms. If `X` is a module lattice of ring degree `n` and rank `k`, with `x` acting as `ζ`, the terms are
submodules and `s ≤ k`. The chain is the canonical filtration. -/
def Theorem_10_1_detailed : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (X : Submodule ℤ F),
    IsDiscreteLattice X → ∃ Y s, IsStableChain X Y s ∧ (∀ Y' s', IsStableChain X Y' s' → s' = s ∧ ∀ i ≤ s, Y' i = Y i) ∧
      (∀ f : F →ₗ[ℝ] F, linearImage f X = X → (∀ x ∈ linearSpan X, ‖f x‖ = ‖x‖) → ∀ i ≤ s, linearImage f (Y i) = Y i) ∧
      (∀ a k ζ, IsModuleLattice a k X ζ → (∀ i ≤ s, ζ '' Y i = Y i) ∧ s ≤ k) ∧
      IsCanonical X Y s

/-- Theorem 10.7, the slope filtration. (a) There is exactly one `F = M^{≥ t}`. (b) It contains the sublattices with
`μ_min ≥ t`, lies in the saturated `B` with `μ_max(M / B) < t`, and is the largest sublattice at which `deg - t rk` is
maximal. (c) A map `f` with `mean_v log ‖f‖_v ≤ c` (`-∞` for `f = 0`) sends it into `M'^{≥ t - c}`; it decreases as `t`
grows, and isometries preserve it. (d) The slopes of `M` lie between those of the quotients of any chain. -/
def Theorem_10_7 : Prop :=
  ∀ (E 𝕜 : Type) [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] (r : ℕ) (M : HermitianLattice E (Fin r) 𝕜),
    (∀ t : ℝ, ∃ F : M.Saturated, (∀ W, IsSlopeTerm M t W ↔ W = F) ∧
      (∀ Y (le : Y ≤ M.carrierModule), t ≤ minSlope (M.sublattice Y le) → Y ≤ F.1) ∧
      (∀ B : M.Saturated, maxSlope (M.quotient B) < t → F ≤ B) ∧
      IsGreatest {W | W ≤ M.carrierModule ∧ ∀ W' ≤ M.carrierModule, M.metric.degree W' - t * moduleRank W' ≤
        M.metric.degree W - t * moduleRank W} F.1 ∧
      (∀ (r' : ℕ) (M' : HermitianLattice E (Fin r') 𝕜) (f : Matrix (Fin r') (Fin r) E) (c : ℝ) (F' : M'.Saturated),
        M.MapsTo f M' →
        ((∃ x ∈ M.carrierModule, f *ᵥ x ≠ 0) → (mean fun v => log (M.operatorNorm f M'.metric v)) ≤ c) →
          IsSlopeTerm M' (t - c) F' → imageUnder f F.1 ≤ F'.1) ∧
      (∀ t' ≤ t, ∀ F', IsSlopeTerm M t' F' → F ≤ F') ∧ ∀ f, M.IsIsometryOnto f M → imageUnder f F.1 = F.1) ∧
    ∀ (Y : ℕ → M.Saturated) (p : ℕ), IsFlag Y p → maxSlope M ≤ ⨆ i < p, maxSlope (M.subquotient (Y i) (Y (i + 1))) ∧
      ⨅ i < p, minSlope (M.subquotient (Y i) (Y (i + 1))) ≤ minSlope M

/-- Corollary 10.8, the canonical filtration. The `M^{≥ t}` form a chain `Y`, the only one with semistable quotients of
decreasing slopes `μ i = μ(Y_(i+1) / Y_i)`, `0 ≤ i < s`. (a) `μ_max(M / Y_i) = μ i = μ_min(Y_(i+1)) =
-μ_max(Y_(i+1)^∨)`. (b) `M^{≥ t} = Y_i` exactly for `t` between the neighboring slopes. (c) The chain for `M^∨` consists
of the `Y_i^⊥`, with the dual quotients, and that for `Y_b / Y_a` of the `Y_i / Y_a`. The points `(rk Y_i, deg Y_i)` are
the vertices of the upper boundary of the convex hull of all points `(rk W, deg W)`, and only `Y_i` has this point. -/
def Corollary_10_8 : Prop :=
  ∀ (E 𝕜 : Type) [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] (r : ℕ) (M : HermitianLattice E (Fin r) 𝕜),
    M.carrierModule ≠ ⊥ → ∃ (Y : ℕ → M.Saturated) (s : ℕ), let μ i := (M.subquotient (Y i) (Y (i + 1))).slopeOfLattice
      (∀ W, (∃ t, IsSlopeTerm M t W) ↔ ∃ i ≤ s, W = Y i) ∧ IsCanonicalFiltration M Y s ∧
      (∀ Y' s', IsCanonicalFiltration M Y' s' → s' = s ∧ ∀ i ≤ s, Y' i = Y i) ∧
      (∀ i < s, maxSlope (M.quotient (Y i)) = μ i ∧ minSlope (Y (i + 1)).asLattice = μ i ∧
        ∃ (r' : ℕ) (A : _) (N : HermitianLattice E (Fin r') 𝕜), IsDualIn (Y (i + 1)).asLattice A N ∧
          -maxSlope N = μ i) ∧
      (∀ t, ∀ i ≤ s, IsSlopeTerm M t (Y i) ↔ (i = 0 ∨ t ≤ μ (i - 1)) ∧ (i = s ∨ μ i < t)) ∧
      (∃ (r' : ℕ) (A : _) (N : HermitianLattice E (Fin r') 𝕜) (V : ℕ → N.Saturated), IsDualIn M A N ∧
        (∀ i ≤ s, ∀ u ∈ N.carrierModule, u ∈ (V i).1 ↔ ∀ x, A *ᵥ x ∈ (Y (s - i)).1 → u ⬝ᵥ x = 0) ∧
        (∀ W, (∃ t, IsSlopeTerm N t W) ↔ ∃ i ≤ s, W = V i) ∧ ∀ i < s,
          ∃ (r'' : ℕ) (B : _) (Q : HermitianLattice E (Fin r'') 𝕜),
          IsDualIn (M.subquotient (Y (s - (i + 1))) (Y (s - i))) B Q ∧ (N.subquotient (V i) (V (i + 1))).Isometric Q) ∧
      (∀ a b, a < b → b ≤ s → ∀ V : (M.subquotient (Y a) (Y b)).Saturated, (∃ t, IsSlopeTerm _ t V) ↔
        ∃ i ∈ Set.Icc a b, V.1 = imageUnder (quotientMatrix (Y a).span) (Y i).1) ∧
      upperVertices M.plot = {p | ∃ i ≤ s, M.plotPoint (Y i) = p} ∧
      ∀ W, ∀ i ≤ s, M.plotPoint W = M.plotPoint (Y i) → W = Y i

/-! ## Euclidean lattices and module lattices -/

section

open Euclid

/-- Equation (11.1), with Definition 11.1: `nd_max X`, the maximum of `nd (X / W)` over the saturated `W ≠ X`, is
`η_det(X) = 1 / nd_min X*`, and `nd_min X ≤ nd X ≤ nd_max X`. -/
def Equation_11_1 : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (X : Submodule ℤ F),
    IsDiscreteLattice X → X ≠ ⊥ →
    IsGreatest {x | ∃ W, IsSaturated W X ∧ W ≠ X ∧ x = normalizedDet (quotientLattice W X)} (determinantSmoothing X) ∧
      determinantSmoothing X = 1 / minNormalizedDet (dual X) ∧
      normalizedDet X ∈ Set.Icc (minNormalizedDet X) (determinantSmoothing X)

/-- Proposition 11.11: for a module lattice `(Λ, ζ)`, `w = nd_min(Λ) / 2` and `x ∈ Λ` with `‖t - x‖ < w`, the first
nonzero term of the canonical filtration (Theorem 10.1) of the embedding lattice `X` is the line `X ∩ K (t - x, 1)`. -/
def Proposition_11_11 : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (a k : ℕ) (Λ : Submodule ℤ F)
    (ζ : F ≃ₗᵢ[ℝ] F), 1 ≤ k → IsModuleLattice a k Λ ζ →
    ∀ t ∈ linearSpan Λ, ∀ x ∈ Λ, let w := minNormalizedDet Λ / 2
      ‖t - x‖ < w → ∀ Y s, IsCanonical (embeddingLattice (2 ^ a) Λ ζ t w) Y s → ∀ u, u ∈ Y 1 ↔
        u ∈ embeddingLattice (2 ^ a) Λ ζ t w ∧ u ∈ Submodule.span ℝ (Set.range (shifts (2 ^ a) ζ w (t - x)))

/-- Proposition 12.7, for `n = 2^a`, `k = d + m`, a scaling factor `ω` and `t₀` as in (12.2): if `(q/ω)^(dm/k) ≥ θ_q
t₀^k`, then `e^(-η) λ_q < nd_1(Λ_A^ω) ≤ nd_(kn)(Λ_A^ω) < e^η λ_q` for all matrices `A` but a fraction of at most `12
(3/2)^k log(2q) e^(-η n)`. -/
def Proposition_12_7 : Prop :=
  ∀ (a d m q : ℕ) (ω t₀ η : ℝ), let n : ℕ := 2 ^ a; let k : ℕ := d + m
    let lambdaQ := ModuleLWE.latticeScale d m q ω
    1 ≤ d → 1 ≤ m → 2 ≤ q → 1 ≤ ω → (∃ r : ℚ, ω ^ 2 = r) → 1 ≤ t₀ →
    (∀ 𝔞 : Ideal (Negacyclic ℤ n), 𝔞 ∣ Ideal.span {(q : Negacyclic ℤ n)} → let root := (𝔞.cardQuot : ℝ) ^ (n : ℝ)⁻¹
      gaussianMass (root / t₀) (SetLike.coe (coefficientLattice 𝔞)) ≤ 3 / 2 ∧
        gaussianMass (1 / (root * t₀)) (SetLike.coe (dual (coefficientLattice 𝔞))) ≤ 3 / 2) →
    ModuleLWE.idealCountRoot n q * t₀ ^ k ≤ (q / ω) ^ ((d * m : ℝ) / k) → 0 < η →
    (Nat.card {A : Matrix (Fin m) (Fin d) (NegacyclicMod n q) | let Λ := congruenceLattice ω A
        ¬(exp (-η) * lambdaQ < successiveNormalizedDet Λ 1 ∧
          successiveNormalizedDet Λ 1 ≤ successiveNormalizedDet Λ (k * n) ∧
          successiveNormalizedDet Λ (k * n) < exp η * lambdaQ)} /
      Nat.card (Matrix (Fin m) (Fin d) (NegacyclicMod n q)) : ℝ) ≤ 12 * (3 / 2) ^ k * log (2 * q) * exp (-η * n)

end

/-! ## The program Verify of Theorem A -/

section

open ModuleLattices

/-- Corollary 9.9: a quantum program computes the canonical filtration and a certificate for the program `verify` of
Theorem A with zero error, within `2^(C log² m_*) β^C` steps and qubits. -/
def Corollary_9_9_detailed : Prop :=
  ∃ verify C₀, IsVerifierOfTheoremA verify C₀ ∧ ∃ program C, ComputesFiltration program verify C

/-- Corollary 24.8. The canonical filtration of every module lattice, its terms given by any generators, has a string of
at most `(2kn)^(C k²) β^C` bits that the program `verify` of Theorem A accepts. -/
def Corollary_24_8_detailed : Prop :=
  ∃ verify C₀, IsVerifierOfTheoremA verify C₀ ∧
    ∀ (Λ : ModuleLattice) Y, IsFiltrationOf Λ Y → ∃ string, IsCertificateFor verify C₀ Λ Y string

end

/-! ## Algorithms with a filtration oracle

The printed bounds hold for all steps, the calls included. The number `β` is the bit length of the input plus two; for
the quantum programs `P` of Corollary 9.11 and Theorem B (a), the input has `κ` words and `β = 64 κ`. -/

section FiltrationOracle

open ModuleLattices Common Common.Letter

/-- Corollary 9.11, for the program `verify` of Theorem A and every `program` that meets Corollary 9.9 with it; there is
such a program. For every algorithm `t` with a filtration oracle that asks at most `q₀ ≥ 1` queries: (a) the algorithm
`queried`, whose calls are executions of `program`, returns the output of `t` or, with probability at most `1/2`,
«failure»; (b) the verification `check` accepts the output with the answers and certificates that are returned, and
accepts no other output.

The last clause adds bounds for time and string, those of Corollary 9.9 and Theorem A (a). For every program `A` with a
filtration oracle, a quantum program `P` with zero error returns the output of `A` and a string with the answers and
certificates, and a classical program `V`, which does not depend on `program`, verifies the output with the string. If
the queries and the output of `A` are those of a text `t`, the output of `P` has the law of the output of `reported`
(`queried`, with the record as a string), and `V` gives the verdict of `check` on every record of at most `q₀` entries.
The programs are also given `q₀` and a bound `T` for the steps of `A` and the length of its output, both in unary, and
bounds `n`, `k` for the ring degrees and ranks of the queries. -/
def Corollary_9_11 : Prop :=
  ∃ verify C₀, IsVerifierOfTheoremA verify C₀ ∧ (∃ program C₁, ComputesFiltration program verify C₁) ∧
  let call (x : FiltQuery) : Alg certSig (certSig.Answer x) := .ask (S := certSig) x
  (∀ program C₁, ComputesFiltration program verify C₁ → (∃ O, AnswersByExecutions program O) ∧
    ∀ O, AnswersByExecutions program O → ∀ (β : Type) (t : Alg filtSig β) (queries : List ModuleLattice) (y : β) q₀,
    1 ≤ q₀ → queries.length ≤ q₀ → ReturnsAfter t queries y →
    let Verified z := (check (verdictOf verify C₀) t z).Out ⊤ true
    (queried call q₀ t).chance O {none} ≤ 1 / 2 ∧
      (queried call q₀ t).chance O {o | ∀ z ∈ o, z.1 = y ∧ Verified z} = 1 ∧ ∀ z, Verified z → z.1 = y) ∧
  ∀ A : OracleProgram, ∃ V C', ∀ program C₁, ComputesFiltration program verify C₁ →
    ∃ P C, ∀ (x : BinaryTree) (T q₀ n k κ : ℕ) (good : BinaryTree → Prop) (asked : List ModuleLattice → Prop),
    1 ≤ q₀ → 1 ≤ n → 2 ≤ k → 1 ≤ κ →
    SurelyWithFiltrationOracle A x T
      (fun queries => asked queries ∧ queries.length ≤ q₀ ∧ ∀ X ∈ queries, X.n ≤ n ∧ X.k ≤ k)
      (fun y => good y ∧ bitSize y < T) →
    let input := ((x, unary T, unary q₀), n, k)
    let verdict (o : BinaryTree × List Bool) (b : Bool) :=
      DeterministicTime V (input, o) ((bitSize (input, o) + 2) ^ C' : ℕ) (· = b)
    SolvesWithin P κ input (steps C n k κ) (fun o =>
        (good o.1 ∧ o.2.length ≤ (2 * k * n) ^ (C * k ^ 2) * (64 * κ) ^ C ∧ verdict o true) ∧
        ∃ queries, asked queries ∧ ListsCertifiedAnswers verify C₀ q₀ queries o.2) ∧
      (∀ o, ∃ b, verdict o b ∧ (b → good o.1)) ∧
      ∀ (t : Alg filtSig BinaryTree) queries y, ReturnsAfter t queries y → asked = (· = queries) → good = (· = y) →
        (∀ O, AnswersByExecutions program O → Returns P κ input (steps C n k κ) (steps C n k κ)
          fun probability => ∀ S, probability S = (reported call q₀ t).chance O (some '' S)) ∧
        ∀ y' record b, record.length ≤ q₀ → (check (verdictOf verify C₀) t (y', record)).Out ⊤ b →
          verdict (y', bitsOf record) b

/-- Theorem 11.14: the output and the queries of Construction 11.13, for every choice of the reduced bases; for one
choice, a program computes the construction within the printed number of steps. -/
def Theorem_11_14 : Prop :=
  ∃ C : ℕ,
    (∀ reduce, ReducesBases reduce → ∀ (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) (radiusSq : ℚ) (J : ℕ),
      0 < radiusSq → 1 ≤ J → ∃ queries output, ReturnsAfter (listDecoding reduce Λ t radiusSq J) queries output ∧
        ListsOrDense Λ t √radiusSq (decodingRatio J * √radiusSq) output ∧
        (decodingRatio J * √radiusSq < minNormalizedDet (spannedLattice Λ.b) →
          ∃ list, output = .inl list ∧ (list.length : ℝ) ≤ (1 + 2 / decodingRatio J) ^ (J - 1)) ∧
        AreDecodingQueries Λ.n Λ.k J ((bitSize (Λ.data, t, radiusSq, J) + 2) ^ C) queries) ∧
    ∃ reduce P, ReducesBases reduce ∧ ∀ (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) (radiusSq : ℚ) (J : ℕ),
      0 < radiusSq → 1 ≤ J → ComputesText P (Λ.data, t, radiusSq, J)
        (2 ^ (J + 1) ^ 2 * (bitSize (Λ.data, t, radiusSq, J) + 2) ^ C) (listDecoding reduce Λ t radiusSq J)

/-- Corollary 11.15: Construction 11.13 for `J = 1` decodes uniquely, with one query; a program that is given
`(Λ, t, ϱ²)` computes it in polynomial time. -/
def Corollary_11_15 : Prop :=
  ∃ (P : OracleProgram) (C : ℕ), ∀ reduce, ReducesBases reduce →
    ∀ (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) (radiusSq : ℚ), 0 < radiusSq →
      let β := bitSize (Λ.data, t, radiusSq) + 2
      (∃ X output, ReturnsAfter (listDecoding reduce Λ t radiusSq 1) [X] output ∧
        X.n = Λ.n ∧ X.k = Λ.k + 1 ∧ bitSize X.data ≤ β ^ C ∧ ListsOrDense Λ t √radiusSq (2 * √radiusSq) output ∧
        (2 * √radiusSq < minNormalizedDet (spannedLattice Λ.b) → ∃ list, output = .inl list ∧ list.length ≤ 1)) ∧
      ComputesText P (Λ.data, t, radiusSq) (β ^ C) (listDecoding reduce Λ t radiusSq 1)

/-- Corollary 11.17: list decoding at a radius `ϱ ≥ nd_min(Λ)/γ`; the input is `(Λ, t, γ)`, the output is `ϱ²` and the
list. The queries are `Λ` and then those of Theorem 11.14 (b), which Construction 11.13 asks on `(Λ, t, ϱ², J)` in its
instructions 1 to 5 (`decodeLoop`). -/
def Corollary_11_17 : Prop :=
  ∃ P C, ∀ (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) (γ : ℚ) (J : ℕ), 1 < γ →
    IsLeast {J | 1 ≤ J ∧ decodingRatio J < γ} J → let β := bitSize (Λ.data, t, γ) + 2
    ∃ radiusSq list others passedOn, ReturnsAfter (decodeLoop Λ.n Λ.query.q t radiusSq J) others passedOn ∧
      SurelyWithFiltrationOracle P (Λ.data, t, γ) (2 ^ (C * (J + 1) ^ 2) * β ^ C) (· = others ++ [Λ])
        (· = (radiusSq, list)) ∧
      minNormalizedDet (spannedLattice Λ.b) / γ ≤ √radiusSq ∧ ListsNear Λ t √radiusSq list ∧
      list.length ≤ (1 + 2 / decodingRatio J) ^ (J - 1) ∧
      bitSize Λ.data ≤ (J * β) ^ C ∧ AreDecodingQueries Λ.n Λ.k J ((J * β) ^ C) others

/-- Theorem B (a): list decoding up to the distance `nd_min(Λ)/γ`; the output is `ϱ²` and the list, followed by a
string. The clauses on the string and on `V` are from the text after the proof. The string, of at most
`(2 k_* n)^(C k_*²) β^C` bits, `β = 64 κ`, lists the at most `2 + lg n` answers to the queries of Corollary 11.17, with
certificates for the program `verify` of Theorem A. The classical program `V` accepts the output with this string, and
accepts no wrong output, in time polynomial in `2^((J+1)²)` (the steps of Theorem 11.14) and the lengths of the input,
the output and the string. -/
def Theorem_Ba_detailed : Prop :=
  ∃ verify C₀, IsVerifierOfTheoremA verify C₀ ∧ ∃ P V C, ∀ γ : ℚ, 1 < γ → let J := leastListIndex γ
    IsLeast {J | 1 ≤ J ∧ decodingRatio J < γ} J ∧ (γ ≤ 2 → J < 1 + 3 / (2 * (γ - 1 : ℝ)) * log (exp 1 / (γ - 1))) ∧
    ∀ (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) κ, 1 ≤ κ →
      let right : ℚ × List (Fin Λ.r → ℤ) → Prop := fun (radiusSq, list) =>
        minNormalizedDet (spannedLattice Λ.b) / γ ≤ √radiusSq ∧ ListsNear Λ t √radiusSq list ∧
          list.length ≤ (1 + 2 / decodingRatio J) ^ (J - 1) ∧ (2 < γ → list.length ≤ 1)
      let verdict (o : (ℚ × List (Fin Λ.r → ℤ)) × List Bool) (b : Bool) :=
        let time : ℕ := (2 ^ (J + 1) ^ 2 * (bitSize ((Λ.data, t, γ), o) + 2)) ^ C
        DeterministicTime V ((Λ.data, t, γ), o) time (· = b)
      let rank := decodingRank Λ.k γ
      SolvesWithin P κ (Λ.data, t, γ) (steps C Λ.n rank κ) (fun o =>
          (right o.1 ∧ o.2.length ≤ (2 * rank * Λ.n) ^ (C * rank ^ 2) * (64 * κ) ^ C ∧ verdict o true) ∧
          ∃ others passedOn, ReturnsAfter (decodeLoop Λ.n Λ.query.q t o.1.1 J) others passedOn ∧
            ListsCertifiedAnswers verify C₀ (2 + Λ.n.log2) (others ++ [Λ]) o.2) ∧
        ∀ o, ∃ b, verdict o b ∧ (b → right o.1)

open ModuleLWE in
/-- Corollary 12.2: the list of all solutions `(s, e)` of Module-LWE with `‖(ω s, e)‖ ≤ ϱ`, or generators of a
sublattice `W ≠ 0` of `Λ_A^ω = {(ω x, y) : y ≡ A x}` with `nd(W) ≤ v_J ϱ`. The input is `(q, A, u, ω², J, ϱ²)`,
after the rank `d`. The queries are those of Theorem 11.14 (b), which Construction 11.13 asks in its instructions 1 to 5
for `Λ_A^ω`, given in a basis `b`, and the point `t = (0, u')`, where `u'` represents `u`. -/
def Corollary_12_2_detailed : Prop :=
  ∃ P C, ∀ (a d m q : ℕ) (A : Rows (m * d) (2 ^ a)) (u : Rows m (2 ^ a)) (ωsq : ℚ) (J : ℕ) (radiusSq : ℚ),
    1 ≤ d → 1 ≤ m → 2 ≤ q → 1 ≤ ωsq → 1 ≤ J → 0 < radiusSq →
    let β := bitSize (d, q, A, u, ωsq, J, radiusSq) + 2
    ∃ X : Given ((d + m) * 2 ^ a), ∃ b t u' queries passedOn,
      IsGivenIn X b ∧ spannedLattice b = congruenceLattice √ωsq (reduceMatrix q A) ∧
      reduce q u' = reduce q u ∧ rationalPoint b t = scaledPoint √ωsq (0, u') ∧
      ReturnsAfter (decodeLoop (2 ^ a) X t radiusSq J) queries passedOn ∧
      AreDecodingQueries (2 ^ a) (d + m) J (β ^ C) queries ∧
      SurelyWithFiltrationOracle P (d, q, A, u, ωsq, J, radiusSq) (2 ^ (J + 1) ^ 2 * β ^ C) (· = queries)
        (IsDecoding q √ωsq A u √radiusSq (decodingRatio J * √radiusSq))

end FiltrationOracle

/-! ## Module-LWE -/

section ModuleLWE

open MeasureTheory ProbabilityTheory ModuleLWE ModuleLattices

/-- Theorem C, the assertions on the program, with a verifier of its outputs. -/
def Theorem_C_detailed : Prop := ∃ P V C radius, IsProgramOfTheoremC P V C radius

/-- Remark 9.2, on the two inequalities of Theorem 9.1: when they hold for `m = d`, and for which ratios `σ/q` they
hold with a suitable `m`; these ratios correspond to numbers `α = (2π/n)^(1/2) σ/q < 1/n`. -/
def Remark_9_2_inequalities : Prop := ∀ n d q : ℕ, 1 ≤ d → 4 * 10 ^ 4 * (log n + 2) ^ 4 ≤ q →
  let Applies (m : ℕ) (σ : ℝ) : Prop := let k := d + m
    2 * (10 * (log n + 2)) ^ k ≤ (q : ℝ) ^ ((d * m : ℝ) / k) ∧ 3 * σ * √(k * n) ≤ (q : ℝ) ^ ((m : ℝ) / k)
  (∀ σ : ℝ, 18 * d * σ ^ 2 * n ≤ q → Applies d σ) ∧
  ∀ a > (0 : ℝ), q ≤ (n : ℝ) ^ a → ∃ m : ℕ, 1 ≤ m ∧ m ≤ a * d * log n / 6 ∧
    ∀ σ ≥ (0 : ℝ), σ / q ≤ (√n)⁻¹ / (2450 * √(a * d * log n) * (log n + 2) ^ 3) →
      Applies m σ ∧ √(2 * π / n) * (σ / q) < 1 / n

/-- Remark 9.2, on the bound for the probability in Theorem 9.1: when it is less than `1`. -/
def Remark_9_2_probability : Prop := ∀ (n d m q : ℕ) (B : ℝ), 1 ≤ n → 1 ≤ d → 2 ≤ q → 1 ≤ B →
  let k := d + m
  let BelowOne : Prop := 13 * (3 / 2) ^ k * log (2 * q) * exp (-n / (10 * B ^ 4)) < 1
  (BelowOne ↔ 10 * B ^ 4 * log (13 * (3 / 2) ^ k * log (2 * q)) < n) ∧
  ∀ σ : ℝ, 1 ≤ B * σ → 3 * σ * √(k * n) ≤ (q : ℝ) ^ ((m : ℝ) / k) → BelowOne →
    810 * k ^ 2 * n < q ^ 4 ∧ (m = d → 100 * d * √n < q)

/-- Corollary 12.10, for `σ_s = σ_e = σ`, so `ω = 1` and `α_e = σ/q`; `c` is `c'`. (a) Both hypotheses of Theorem C
hold if and only if `α_e` is at most the printed bound. -/
def Corollary_12_10 : Prop := ∀ (x : Numbers) (σ B₀ a : ℝ) (c : ℕ), x.Valid → x.ωsq = 1 → 0 < σ → 1 ≤ B₀ → 0 < a →
  let θ := idealCountRoot x.n x.q
  let t₀ := 10 * (log x.n + 2)
  let bound := (x.q : ℝ) ^ (-1 / (c : ℝ)) / (2 ^ (x.η : ℝ) * x.γ₀ * √(c * x.d * x.n))
  2 ≤ c → x.m = (c - 1) * x.d → θ * t₀ ^ c ≤ √x.q →
    θ * t₀ ^ x.k ≤ (x.q / x.ω) ^ ((x.d * x.m : ℝ) / x.k) ∧ (x.Admits σ σ B₀ ↔ σ / x.q ≤ bound) ∧
    (x.q ≤ (x.n : ℝ) ^ a → c ≤ 1 / 6 * a * log x.n ∧
      (c = 2 → σ / x.q ≤ (√(8 * x.γ₀ ^ 2 * x.d * x.n * x.q))⁻¹ → σ / x.q ≤ bound) ∧
      (∀ ε > (0 : ℝ), c = ⌈a / ε⌉₊ + 1 → σ / x.q ≤ (x.n : ℝ) ^ (-1 / 2 - ε) →
        4 * x.γ₀ ^ 2 * c * x.d ≤ (x.n : ℝ) ^ (2 * ε ^ 2 / (a + ε)) → σ / x.q ≤ bound) ∧
      ((∀ c', θ * t₀ ^ c' ≤ √x.q → c' ≤ c) →
        σ / x.q ≤ (√x.n)⁻¹ / (x.γ₀ * θ * t₀ ^ 3 * √(a * x.d * log x.n)) → σ / x.q ≤ bound))

/-- Lemma 12.13: for most matrices `A`, every instance has at most one solution with bounded coefficients. -/
def Lemma_12_13 : Prop := ∀ a d m q Bs Be : ℕ, 2 * Be < q →
  ambiguity d m (2 ^ a) q Bs Be ≤ ((4 * Bs + 1) ^ d * (2 * Bs * (4 * Be + 1) * √(2 ^ a) / q) ^ m) ^ 2 ^ a

/-- Sections 9.6 and 12.5, with Table 12.1: Theorem C applies to the parameter families. The algorithm of Theorem C (a)
is any program `P` of which Theorem C holds, in the form `IsProgramOfTheoremC`. -/
def Statement_parameterFamilies : Prop :=
  ∀ F ∈ KEM.families, SolvesFamily F ∧ ∀ P V C radius, IsProgramOfTheoremC P V C radius → IdentifiesInFamily P C F

/-- Section 12.5: each parameter set of the standards is a member of its family, so that the conditions of Table 12.1
hold in it, and the second moment of its rounding errors is the number that the family names. -/
def Statement_parameterSets : Prop :=
  List.Forall₂ (fun F ⟨q, χ⟩ => F.Member 8 χ ∧ ∑ y ∈ Finset.range q, χ y ^ 2 = F.moment * q) KEM.families KEM.standards

/-- Sections 9.6 and 12.5: not all members of the families meet the hypotheses of Theorem 9.1. For `m = d` and `q` below
four times its lower bound (the print: close to it) the second inequality fails, if `σ²` bounds the second moment of
the error with the rounding error of the standard. The parameter sets with `m = d` are such members, and the families of
the keys of ML-KEM have such members in every degree `n ≥ 256`. -/
def Statement_familiesBeyondNormalForm : Prop :=
  (∀ F ∈ KEM.families, F.m = F.d → ∀ (n q : ℕ) (σ : ℝ), q < 4 * F.ratio * n → 0 ≤ σ →
    ∫ x : ℤ, (x : ℝ) ^ 2 ∂F.lawE + F.moment ≤ σ ^ 2 →
      ¬3 * σ * √((F.d + F.m) * n) ≤ (q : ℝ) ^ ((F.m : ℝ) / (F.d + F.m))) ∧
  ∀ F ∈ KEM.families.take 3, ∀ a ≥ 8, ∃ q < 4 * F.ratio * 2 ^ a, F.Member a (0 : ZMod q → ℤ)

end ModuleLWE

/-! ## Short and close vectors, rank two, NTRU -/

section

open ModuleLattices

/-- Corollary 13.2 (a): for `λ = l ≥ nd_max(Λ)`, given by `a` in unary and `λ^(2a)`, independent vectors of norm at most
`Φ_r λ / κ_r`, where `κ_r = 1 + 1/(30 r)`. -/
def Corollary_13_2a : Prop :=
  ∃ P C, ∀ (Λ : ModuleLattice) (a : ℕ) (power : ℚ) (l : ℝ) κ, 1 ≤ a → l ^ (2 * a) = power →
    determinantSmoothing (spannedLattice Λ.b) ≤ l → 1 ≤ κ →
    SolvesWithin P κ (Λ.data, unary a, power) (steps C Λ.n (Λ.k + 1) κ) fun list =>
      SpansFully Λ list ∧ ∀ y ∈ list, ‖latticePoint Λ.b y‖ ≤ approximationFactor Λ.r * l / (1 + 1 / (30 * Λ.r))

/-- Corollary 13.2 (b): for the same data and a target `t`, a vector within `Φ_r λ / κ_r` of `t`. -/
def Corollary_13_2b : Prop :=
  ∃ P C, ∀ (Λ : ModuleLattice) (a : ℕ) (power : ℚ) (l : ℝ) (t : Fin Λ.r → ℚ) κ, 1 ≤ a → l ^ (2 * a) = power →
    determinantSmoothing (spannedLattice Λ.b) ≤ l → 1 ≤ κ →
      SolvesWithin P κ (Λ.data, unary a, power, t) (steps C Λ.n (Λ.k + 1) κ) fun y =>
        ‖rationalPoint Λ.b t - latticePoint Λ.b y‖ ≤ approximationFactor Λ.r * l / (1 + 1 / (30 * Λ.r))

/-- Proposition 13.5 (a), for `Λ` of rank `d = Λ.k` and `N = n d = Λ.r ≥ 9`. Let `f(n) = ω(√(log n))`, `α ∈ (0, 1)`,
`α q > 2 √d f(n)` and `γ = √(8 N d) f(n) / α`. If `α ≤ f(n)/√n`, then `γ ≥ √8 N ≥ (3/2) Φ_N`, and every program `P` of
which Theorem B (b) holds solves Mod-GIVP: it computes `N` linearly independent vectors of norm at most `γ η_ε(Λ)`.
Here `ε` is any number in `(0, 1/2]`; the printed conditions on `q`, on the growth of `f` and `α < 1` are not needed. -/
def Proposition_13_5a_detailed : Prop :=
  ∀ P C, MeetsTheoremBb P C →
    ∀ f, GrowsFasterThanRootLog f → ∀ (Λ : ModuleLattice) (q κ : ℕ) (α ε : ℝ),
    let γ := √(8 * Λ.r * Λ.k) * f Λ.n / α
    0 < α → α < 1 → 2 * √Λ.k * f Λ.n < α * q → 9 ≤ Λ.r → 0 < ε → ε ≤ 1 / 2 → 1 ≤ κ → α ≤ f Λ.n / √Λ.n →
      √8 * Λ.r ≤ γ ∧ 3 / 2 * approximationFactor Λ.r ≤ √8 * Λ.r ∧
        SolvesWithZeroError P κ Λ.data (steps C Λ.n (Λ.k + 1) κ) fun y : List (Fin Λ.r → ℤ) =>
          SpansFully Λ y ∧ ∀ v ∈ y, ‖latticePoint Λ.b v‖ ≤ γ * smoothingParameter ε (spannedLattice Λ.b)

/-- Corollary 13.6, for a module lattice `M` of rank two. (a) `M` is semistable if and only if it has no line `L` with
`nd L < nd M`, and it is not if some `z ≠ 0` has `nd (R z) < nd M` or `‖z‖ < nd M`. (b) If it is not, the canonical
filtration is `0 ⊊ L ⊊ M`, where `L = M^(≤ λ)` for `nd L ≤ λ < nd(M)²/nd L` is the only line with `nd L < nd M` and
contains the lines, cyclic modules and vectors that are listed. If it is, the canonical filtration is `0 ⊊ M`. -/
def Corollary_13_6 : Prop :=
  ∀ Λ : ModuleLattice, Λ.k = 2 →
    let M := spannedLattice Λ.b
    (Semistable M ↔ ¬∃ L, IsSaturatedRankOne Λ L ∧ normalizedDet L < normalizedDet M) ∧
    (∀ x ≠ 0, normalizedDet (cyclicModule Λ x) < normalizedDet M ∨ ‖latticePoint Λ.b x‖ < normalizedDet M →
      ¬Semistable M) ∧ (¬Semistable M → ∃ L, IsCanonicalList M [⊥, L, M] ∧
      (∀ l, normalizedDet L ≤ l → l < normalizedDet M ^ 2 / normalizedDet L → Euclid.IsBelow M l L) ∧
        (∀ L', IsSaturatedRankOne Λ L' ∧ normalizedDet L' < normalizedDet M ↔ L' = L) ∧
      (∀ L', IsSaturatedRankOne Λ L' → normalizedDet L' < normalizedDet M ^ 2 / normalizedDet L → L' ≤ L) ∧
      (∀ x ≠ 0, normalizedDet (cyclicModule Λ x) < normalizedDet M ^ 2 / normalizedDet L → latticePoint Λ.b x ∈ L) ∧
        ∀ z ∈ M, ‖z‖ ≤ normalizedDet M → z ∈ L) ∧
    (Semistable M → IsCanonicalList M [⊥, M])

/-- Corollary 13.6 (c). Every chain that the program `verify` of Theorem A accepts with some string, so the chain in
every output of Find, is `0 ⊊ L ⊊ M` for the line `L` of (b), or it is `0 ⊊ M`, and then `nd L' ≥ nd M` for all lines
`L'`: the string is a certificate of this. -/
def Corollary_13_6c : Prop :=
  ∀ verify C₀, IsVerifierOfTheoremA verify C₀ → ∀ Λ : ModuleLattice, Λ.k = 2 →
    let M := spannedLattice Λ.b
    ∀ (chain : List (List (Fin Λ.r → ℤ))) (string : List Bool), Maps verify C₀ (Λ.data, chain, string) true →
      (∃ L, chain.map (sublattice Λ.b) = [⊥, L, M] ∧
        ∀ L', IsSaturatedRankOne Λ L' ∧ normalizedDet L' < normalizedDet M ↔ L' = L) ∨
        chain.map (sublattice Λ.b) = [⊥, M] ∧ ∀ L', IsSaturatedRankOne Λ L' → normalizedDet M ≤ normalizedDet L'

/-- Corollary 13.8. If `0 ≠ (f, g) ∈ M_h` and `Nm(f f̄ + g ḡ)^(1/n) < q`, then the canonical filtration of `M_h` is
`0 ⊊ L ⊊ M_h`, with the submodule `L` that contains `(f, g)`. -/
def Corollary_13_8 : Prop :=
  ∀ (a q : ℕ) (h : NegacyclicMod (2 ^ a) q) (f g : Negacyclic ℤ (2 ^ a)),
    2 ≤ q → (f, g) ≠ 0 → Negacyclic.reduceCoefficients q g = Negacyclic.reduceCoefficients q f * h →
    ((Algebra.norm ℤ (f * Negacyclic.conjugate f + g * Negacyclic.conjugate g) : ℤ) : ℝ) ^ (1 / (2 ^ a : ℕ) : ℝ) < q →
      IsCanonicalList (ntruLattice h) [⊥, ntruSubmodule h f g, ntruLattice h]

/-- Theorem D (b): module lattices of rank two. The program is one that meets Corollary 9.9, as in the proof; so in both
cases the string is a certificate for the program `verify` of Theorem A, as the Overview says of every filtration that
is returned. -/
def Theorem_Db_detailed : Prop :=
  ∃ verify C₀, IsVerifierOfTheoremA verify C₀ ∧ ∃ P C, ComputesFiltration P verify C ∧ FindsDenseLine P verify C

/-- The text after Theorem D: the algorithm of (b) computes the line `L` of `M_h` that contains `(f, g) ≠ 0` (a secret
key, for instance), if `nd L < √q`. First, for every program `P` of which (b) holds: given a module lattice `Λ` of rank
two onto which an isometry `φ` maps `M_h`, it returns the chain `0 ⊊ φ L ⊊ Λ`. Second, given `n`, `q` and the
coefficients of `h`, a quantum program computes `L` with zero error; its output, which on other inputs may be `none`,
lists the coefficients of `u₁, v₁, u₂, v₂, …`, and the `n` pairs `(uᵢ, vᵢ)` generate `L`. -/
def Theorem_D_NTRU_detailed : Prop :=
  (∀ P verify C, FindsDenseLine P verify C →
    ∀ (a q : ℕ) (h : NegacyclicMod (2 ^ a) q) (f g : Negacyclic ℤ (2 ^ a)), let L := ntruSubmodule h f g
    2 ≤ q → (f, g) ≠ 0 → Negacyclic.reduceCoefficients q g = Negacyclic.reduceCoefficients q f * h →
      normalizedDet L < √q → ∀ (Λ : ModuleLattice) (φ : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin Λ.r)), Λ.k = 2 →
        linearImage φ (ntruLattice h) = spannedLattice Λ.b →
        (∀ x ∈ linearSpan (ntruLattice h), ‖φ x‖ = ‖x‖) → ∀ κ ≥ 1,
          SolvesWithin P κ Λ.data (steps C Λ.n 2 κ) fun ((chain, _) : List (List (Fin Λ.r → ℤ)) × List Bool) =>
            chain.map (sublattice Λ.b) = [⊥, linearImage φ L, spannedLattice Λ.b]) ∧
  ∃ (P : Prog Empty Empty) (C : ℕ), ∀ (a q : ℕ) (h : Fin (2 ^ a) → ℤ) (f g : Negacyclic ℤ (2 ^ a)) (κ : ℕ),
    let L := ntruSubmodule (Negacyclic.reduceCoefficients q (Negacyclic.ofCoefficients h)) f g
    2 ≤ q → 1 ≤ κ → (f, g) ≠ 0 → Negacyclic.reduceCoefficients q g =
      Negacyclic.reduceCoefficients q (f * Negacyclic.ofCoefficients h) →
      normalizedDet L < √q → SolvesWithin P κ (2 ^ a, q, h) (steps C (2 ^ a) 2 κ) fun output =>
        ∃ u v : Fin (2 ^ a) → Negacyclic ℤ (2 ^ a),
          output = some (List.ofFn fun i => [(u i).coefficients, (v i).coefficients]).flatten ∧
            L = .span ℤ (.range fun i => pairPoint (u i) (v i))

end

open ModuleLattices in
/-- Abstract, Module-SIS, with the arithmetic of its last clause: a solution within a factor `O(√(k n))` of the bound
`√(k n) q^(d/k)` in Minkowski's first theorem, for all moduli `q ≥ 2`; it is shorter than `q` if `q^(1 - d/k) > K k n`.
-/
def Abstract_moduleSIS_detailed : Prop :=
  ∃ (P : Prog Empty Empty) (K : ℝ),
    (∀ b, ∃ c, ∀ a ≥ 1, ∀ (d k q : ℕ) (A : Matrix (Fin d) (Fin k) (NegacyclicMod (2 ^ a) q)),
    1 ≤ d → d < k → k ≤ a ^ b → 2 ≤ q → ∀ κ ≥ 1, SolvesWithin P κ (q, A) (quasiPolynomial c a κ)
      fun y : Fin k → Negacyclic ℤ (2 ^ a) => y ≠ 0 ∧ A *ᵥ Negacyclic.reduceVector q y = 0 ∧
        Negacyclic.vectorNorm y ≤ K * √(k * (2 ^ a : ℕ)) * (√(k * (2 ^ a : ℕ)) * (q : ℝ) ^ ((d : ℝ) / k))) ∧
    ∀ d k n q : ℕ, 1 ≤ q → K * (k * n) < (q : ℝ) ^ (1 - (d : ℝ) / k) →
      K * √(k * n) * (√(k * n) * (q : ℝ) ^ ((d : ℝ) / k)) < q

/-- Definition 9.7 and Convention 17.8, «conditionally on its history»: the bound for the steps of a program with a
sampling oracle holds for a run that begins after any history of exchanges with the oracle; and for all classes of
oracles, the two facts hold that the conditional bounds on a call, or on a part of a run, use. -/
def Statement_afterEveryHistory : Prop :=
  (∀ (α β : Type) [Enc α] [Enc β] program c (x : α) (good : β → Prop) rank bits steps,
    WithSamplingOracle program c x good rank bits steps →
      AfterEveryHistory program x (gaussianOracles c) (bitSize · ^ c) steps) ∧
  ∀ (I : Type) (O : I → Type) [Enc I] [∀ q, Enc (O q)] (L : Common.OracleClass I O) length,
    ConditionallyOnHistory L length

end QL.P01
