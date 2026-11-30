/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.Matrix.Order
public import PaperDefs.P01.PartTwo
public import PaperDetails.P01.Families
public import PaperDetails.P01.Letters
public import PaperDetails.P01.SamplingOracles
public import PaperDetails.P01.Tables
public import PaperDetails.P01.ZeroError
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Paper 1, Part 2: what the main theorems say of their programs; parameter families; further lattices

What the paper says of «the algorithm of Theorem X» is stated for every program that has the properties in Theorem X.
These properties are named here or, for Theorem B (b) and (d), in `PaperDefs.P01.PartTwo`. -/

@[expose] public section

namespace QL.P01

open Crypto Matrix Real

/-! ## The programs of Theorems A and D and of Corollary 9.9 -/

section

open ModuleLattices

/-- `WithSamplingOracle` in the form in which programs are composed: the output comes between two messages, and the
bound for the steps is stated after every history. -/
def ComposesWithSamplingOracle {α β : Type} [Enc α] [Enc β] (program : OracleProgram) (c : ℕ) (x : α)
    (good : β → Prop) (rank bits : ℕ) (steps : ℝ) : Prop :=
  Common.SolvesByLetters program x (samplingOracles c) (gaussianOracles c) (bitSize · ^ c)
    (fun I => I.IsValid ∧ I.rank ≤ rank ∧ bitSize I ≤ bits) good (.ofReal steps) ∧
  AfterEveryHistory program x (gaussianOracles c) (bitSize · ^ c) steps

/-- What Theorem A says of the deterministic polynomial-time program `verify`. (b) It rejects every chain other than the
canonical filtration. (a), (c) One classical program `find` returns the canonical filtration and a certificate for every
sampling oracle, calls it on instances of rank at most `m_*` and of at most `(m_* β)^C` bits, and takes at most
`2^(C ln² 2n) (m_* β)^C` steps on average if the oracle is Gaussian; only `C` depends on the constant `c_s`; the
constant `C₀` of the certificate does not (Remark 24.7). -/
def IsVerifierOfTheoremA (verify : Prog Empty Empty) (C₀ : ℕ) : Prop :=
  PolyTime verify C₀ ∧
  (∀ (Λ : ModuleLattice) Y (string : List Bool), ¬IsFiltrationOf Λ Y → Maps verify C₀ (Λ.data, Y, string) false) ∧
  ∃ find, ∀ cs, ∃ C : ℕ, ∀ (Λ : ModuleLattice) β, bitSize Λ.data ≤ β → let m := samplingRank C Λ.n Λ.k
    ComposesWithSamplingOracle find cs Λ.data
      (fun (Y, string) => IsWrittenFiltration Λ Y ∧ IsCertificateFor verify C₀ Λ Y string) m ((m * β) ^ C)
      (2 ^ (C * log (2 * Λ.n) ^ 2) * (m * β) ^ C)

/-- What Corollary 9.9 says of the quantum program: it computes the canonical filtration and a certificate for `verify`
with zero error, within `2^(C log² m_*) β^C` steps and qubits, for an input of `κ` words, `β = 64 κ`. -/
def ComputesFiltration (program verify : Prog Empty Empty) (C : ℕ) : Prop :=
  ∀ (Λ : ModuleLattice) κ, 1 ≤ κ → SolvesWithin program κ Λ.data (steps C Λ.n Λ.k κ) fun (Y, string) =>
    IsWrittenFiltration Λ Y ∧ IsCertificateFor verify C Λ Y string

/-- What Theorem D (b) says of its programs, as printed; the programs of `Theorem_Db_detailed` have these properties.
For a module lattice `M` of rank two, the quantum program `P` returns with zero error a chain of sublattices, each given
by generators, and a string. The chain is `0 ⊊ L ⊊ M` with the unique line `L` with `nd L < nd M`, if there is such a
line. Otherwise it is `0 ⊊ M`, and the string certifies that `M` is semistable: the polynomial-time program `verify`
accepts it, while it rejects every chain of two terms if `M` is not semistable. -/
def FindsDenseLine (P verify : Prog Empty Empty) (C : ℕ) : Prop :=
  PolyTime verify C ∧ ∀ Λ : ModuleLattice, Λ.k = 2 →
    let M := spannedLattice Λ.b
    (∀ κ, 1 ≤ κ → SolvesWithin P κ Λ.data (steps C Λ.n 2 κ)
      fun ((chain, string) : List (List (Fin Λ.r → ℤ)) × List Bool) =>
      (∃ L, chain.map (sublattice Λ.b) = [⊥, L, M] ∧
        ∀ L', IsSaturatedRankOne Λ L' ∧ normalizedDet L' < normalizedDet M ↔ L' = L) ∨
        chain.map (sublattice Λ.b) = [⊥, M] ∧ (∀ L', IsSaturatedRankOne Λ L' → normalizedDet M ≤ normalizedDet L') ∧
          IsCertificateFor verify C Λ chain string) ∧
    ∀ (chain : List (List (Fin Λ.r → ℤ))) (string : List Bool), chain.length = 2 → ¬Semistable M →
      Maps verify C (Λ.data, chain, string) false

/-- The module `R z` of the vector `z` with the coordinates `x`: the group that the `ζⁱ z` generate. -/
def cyclicModule (Λ : ModuleLattice) (x : Fin Λ.r → ℤ) : Submodule ℤ (EuclideanSpace ℝ (Fin Λ.r)) :=
  .span ℤ (.range fun i : ℕ => rationalPoint Λ.b (Λ.Z ^ i *ᵥ fun j => x j))

end

section ModuleLWE

open MeasureTheory ProbabilityTheory ModuleLWE ModuleLattices

/-- `λ_q = ω^(d/k) q^(m/k)`, `k = d + m`, the normalized determinant of `Λ_A^ω`. -/
noncomputable def ModuleLWE.latticeScale (d m q : ℕ) (ω : ℝ) : ℝ :=
  ω ^ ((d : ℝ) / (d + m : ℕ)) * (q : ℝ) ^ ((m : ℝ) / (d + m : ℕ))

/-- As `Numbers.Computes`, given also `n` and the ranks; the `good` output is followed by a string. -/
def ModuleLWE.Numbers.ComputesWithString (x : Numbers) {Input Output : Type} [Enc Input] [Enc Output]
    (P : Prog Empty Empty) (C : ℕ) (z : Input) (good : Output → Prop) : Prop :=
  ∀ κ, SolvesWithin P κ ((x.n, x.d, x.m, x.q, x.γ₀, x.η, x.ωsq), z) (steps C x.n (decodingRank x.k x.γ₀) κ)
    fun o : Output × List Bool => good o.1

/-- (Small ratio) and (Large modulus). -/
structure ModuleLWE.Numbers.Admits (x : Numbers) (σs σe B₀ : ℝ) : Prop extends x.HasSmallRatio σs σe B₀ where
  large : x.HasLargeModulus

section
variable (P : Prog Empty Empty) (C : ℕ) (x : Numbers)

/-- On every instance, whatever the modulus (the text after Theorem C), `P` returns the list of all solutions of norm at
most `ϱ`, or generators `(x, y)`, `y ≡ A x`, of a dense sublattice of `Λ_A^ω`. The clauses on `V` come from the proof of
the theorem, by Corollary 9.11 (b): the classical program `V` accepts the output with the string that follows it, of at
most `(2 k_* n)^(C k_*²) β^C` bits, `β = 64 κ`, and accepts no wrong output, in time polynomial in `2^((J+1)²)` (the
steps of Corollary 12.2) and the lengths of the input, the output and the string. -/
def ListsOrFindsDense (V : Prog Empty Empty) (ϱ : ℝ) : Prop := ∀ A u κ, 1 ≤ κ →
  let input := ((x.n, x.d, x.m, x.q, x.γ₀, x.η, x.ωsq), A, u)
  let right := IsDecoding x.q x.ω A u ϱ (x.γ₀ * ϱ)
  let verdict (o : (List x.Pair ⊕ List x.Pair) × List Bool) (b : Bool) :=
    let time : ℕ := (2 ^ (leastListIndex x.γ₀ + 1) ^ 2 * (bitSize (input, o) + 2)) ^ C
    DeterministicTime V (input, o) time (· = b)
  let rank := decodingRank x.k x.γ₀
  SolvesWithin P κ input (steps C x.n rank κ)
      (fun o => right o.1 ∧ o.2.length ≤ (2 * rank * x.n) ^ (C * rank ^ 2) * (64 * κ) ^ C ∧ verdict o true) ∧
    ∀ o, ∃ b, verdict o b ∧ (b → right o.1)

variable (σs σe B₀ : ℝ) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Theorem C (a): on random instances `P` returns a short list with `(s, e)`. -/
def DecodesSamples : Prop :=
  ∀ A s e (u : Ω → Rows x.m x.n), x.Drawn μ σs σe A s e →
    (∀ ω, Solves x.q (A ω).rows (u ω) (s ω) (e ω)) →
    μ.real {ω | ¬x.ComputesWithString P C ((A ω).rows, u ω) fun y : _ ⊕ List x.Pair => x.Listed (s ω, e ω) y} ≤
      x.failing μ σs σe B₀ s e

/-- Theorem C (b): the same on the matrix `A' ≡ -A A₁⁻¹` and the vector `u' ≡ u + A' u₁` that come from samples
`u₁ ≡ A₁ s₀ + s`, `u ≡ A s₀ + e`, conditionally on an invertible `A₁`. The secret may depend on the other choices. -/
def DecodesArbitrarySecrets : Prop :=
  ∀ A s e (A₁ : Ω → Residues (x.d * x.d) x.n x.q) (s₀ u₁ : Ω → Rows x.d x.n) (u u' : Ω → Rows x.m x.n)
    (A' : Ω → Rows (x.m * x.d) x.n), x.Drawn μ σs σe A s e → HasLaw A₁ (uniformOn Set.univ) μ →
    IndepFun A₁ (fun ω => (A ω, coefficient (s ω) (e ω))) μ →
    (∀ ω, Solves x.q (A₁ ω).rows (u₁ ω) (s₀ ω) (s ω)) → (∀ ω, Solves x.q (A ω).rows (u ω) (s₀ ω) (e ω)) →
    (∀ ω, reduceMatrix x.q (A' ω) = -(reduceMatrix x.q (A ω).rows * (reduceMatrix x.q (A₁ ω).rows)⁻¹)) →
    (∀ ω, Solves x.q (A' ω) (u' ω) (u₁ ω) (u ω)) →
    ∀ B : Residues (x.d * x.d) x.n x.q, IsUnit (reduceMatrix x.q B.rows) →
      (μ[|A₁ ⁻¹' {B}]).real {ω | ¬x.ComputesWithString P C (A' ω, u' ω)
        fun y : _ ⊕ List x.Pair => x.Listed (s ω, e ω) y} ≤
        x.failing μ σs σe B₀ s e

/-- Theorem C (c): the same on rounded samples; for `v ≡ A s + e'` the error is `e' + χ(v)`, the sample `v + χ(v)`. -/
def DecodesRoundedSamples : Prop :=
  ∀ (A : Ω → Residues (x.m * x.d) x.n x.q) (s : Ω → Rows x.d x.n) (e' v : Ω → Rows x.m x.n) (χ : ZMod x.q → ℤ),
    let rounding ω := (v ω).map fun c => χ c
    x.DrawnRounded μ σs σe B₀ A s e' χ → (∀ ω, Solves x.q (A ω).rows (v ω) (s ω) (e' ω)) →
      μ.real {ω | ¬x.ComputesWithString P C ((A ω).rows, v ω + rounding ω)
        fun y : _ ⊕ List x.Pair => x.Listed (s ω, e' ω + rounding ω) y} ≤ x.failingRounded μ B₀ s

end

/-- What Theorem C says of the program `P`, with a verifier `V` of its outputs; the radius depends on `d`, `m`, `q`,
`ω`, `γ₀`, `η` only. -/
def IsProgramOfTheoremC (P V : Prog Empty Empty) (C : ℕ) (radius : ℕ → ℕ → ℕ → ℚ → ℚ → ℚ → ℝ) : Prop :=
  ∀ x : Numbers, x.Valid → let ϱ := radius x.d x.m x.q x.ωsq x.γ₀ x.η
  x.IsRadius ϱ ∧ ListsOrFindsDense P C x V ϱ ∧
  ∀ σs σe B₀, x.Admits σs σe B₀ → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    DecodesSamples P C x σs σe B₀ μ ∧ DecodesArbitrarySecrets P C x σs σe B₀ μ ∧ DecodesRoundedSamples P C x σs σe B₀ μ

/-! ## Solutions with bounded coefficients; the parameter families (Sections 9.6 and 12.5)

«All sufficiently large `n`» is `n ≥ 2^30`. The keys of ML-KEM, which are not rounded, are the case `χ = 0`. -/

/-- The coefficients of `s` have absolute values at most `Bs`, those of `e` at most `Be`. -/
def ModuleLWE.BoundedBy {d m n : ℕ} (Bs Be : ℕ) (p : Rows d n × Rows m n) : Prop :=
  (∀ i t, |p.1 i t| ≤ Bs) ∧ ∀ i t, |p.2 i t| ≤ Be

/-- The probability, over a uniform `A`, that some instance `(A, u)` has more than one solution within the bounds. -/
noncomputable def ModuleLWE.ambiguity (d m n q Bs Be : ℕ) : ℝ :=
  (uniformOn Set.univ).real {A : Residues (m * d) n q |
    ∃ u, ¬{p | Solves q A.rows u p.1 p.2 ∧ BoundedBy Bs Be p}.Subsingleton}

section Families
variable (P : Prog Empty Empty) (C : ℕ) (F : KEM.Family)

section
variable (x : Numbers) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → Residues (x.m * x.d) x.n x.q)
  (s : Ω → Rows x.d x.n) (e' v : Ω → Rows x.m x.n)

/-- `A` is uniform, the coefficients of `s` and `e'` have the laws of the family, all are independent, and
`v ≡ A s + e'`. -/
structure DrawnInFamily : Prop where
  uniform : HasLaw A (uniformOn Set.univ) μ
  secret : ∀ i t, HasLaw (s · i t) F.lawS μ
  error : ∀ i t, HasLaw (e' · i t) F.lawE μ
  independent : Independent μ s e'
  apart : IndepFun A (fun ω => coefficient (s ω) (e' ω)) μ
  sample : ∀ ω, Solves x.q (A ω).rows (v ω) (s ω) (e' ω)

/-- The probability that, on the samples `v + χ(v)`, `P` does not return a short list in which `(s, e' + χ(v))` is the
only member within the bounds of the family. -/
noncomputable def notIdentified (χ : ZMod x.q → ℤ) : ℝ :=
  let rounding ω := (v ω).map fun c => χ c
  let solution ω : x.Pair := (s ω, e' ω + rounding ω)
  μ.real {ω | ¬x.ComputesWithString P C ((A ω).rows, v ω + rounding ω) fun y : _ ⊕ List x.Pair =>
    x.Listed (solution ω) y ∧ ∀ l, y = .inl l → ∀ p, p ∈ l ∧ BoundedBy F.Bs F.Be p ↔ p = solution ω}

end

/-- There are `γ₀`, `η`, `ω`, `σ_s`, `σ_e`, `B₀` such that all members of the family meet the conditions of Table 12.1
and the hypotheses of Theorem C (c) on the coefficients, and, for large `n`, (Large modulus) and (Small ratio). If
also `log q ≤ n` (the print: `q ≤ n^O(1)`), the solution is identified in the list of every program `P` of which
Theorem C holds, except with probability `2^(-c n)` (the print: with high probability). -/
def SolvesFamily : Prop :=
  F.d ≤ F.m ∧ ∃ (γ₀ η ωsq : ℚ) (σs σe B₀ : ℝ), ∃ c > (0 : ℝ), ∀ (a q : ℕ) (χ : ZMod q → ℤ), F.Member a χ →
    let x : Numbers := ⟨a, F.d, F.m, q, γ₀, η, ωsq⟩
    x.Valid ∧ B₀ * σs ≤ √(q / x.n) ∧
    x.meanWidth σs σe * √(x.k * x.n) ≤ (if F.ratio = 13 then 0.86 else 0.95) * (q : ℝ) ^ ((x.m : ℝ) / x.k) ∧
    (30 ≤ a → x.Admits σs σe B₀) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] A s e' v,
      DrawnInFamily F x μ A s e' v → x.DrawnRounded μ σs σe B₀ A s e' χ ∧
        (30 ≤ a → q.log2 ≤ x.n → ∀ P V C radius, IsProgramOfTheoremC P V C radius →
          notIdentified P C F x μ A s e' v χ ≤ 2 ^ (-c * x.n))

/-- The text before Table 12.1 and after Lemma 12.13, for large `n`. Except with probability `2^(-n)` over `A`, no two
solutions lie within the bounds of the family (the members of a list are solutions, by `ListsOrFindsDense`). Under
(Small ratio) the solution is identified in the list, except with probability `2^(-n)` plus the bound in
Theorem C (a) or, for rounded samples, (c); (Large modulus) is not assumed. -/
def IdentifiesInFamily : Prop := ∀ (a q : ℕ) (χ : ZMod q → ℤ), F.Member a χ → 30 ≤ a →
  ambiguity F.d F.m (2 ^ a) q F.Bs F.Be ≤ (1 / 2) ^ 2 ^ a ∧
  ∀ (γ₀ η ωsq : ℚ) (σs σe B₀ : ℝ), let x : Numbers := ⟨a, F.d, F.m, q, γ₀, η, ωsq⟩
    x.Valid → x.HasSmallRatio σs σe B₀ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] A s e' v, DrawnInFamily F x μ A s e' v →
      (χ = 0 → x.Drawn μ σs σe A s e' →
        notIdentified P C F x μ A s e' v χ ≤ (1 / 2) ^ x.n + x.failing μ σs σe B₀ s e') ∧
      (x.DrawnRounded μ σs σe B₀ A s e' χ →
        notIdentified P C F x μ A s e' v χ ≤ (1 / 2) ^ x.n + x.failingRounded μ B₀ s)

end Families

end ModuleLWE

/-! ## The embedding lattice; ideals as lattices; the lattices of Module-LWE -/

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- The vectors `ζⁱ (y, 1) = (ζⁱ y, ζⁱ)`, `i < n`, in `F × ℝⁿ`, where the last coordinate is multiplied by `w`. -/
noncomputable def shifts (n : ℕ) (ζ : F ≃ₗᵢ[ℝ] F) (w : ℝ) (y : F) (i : Fin n) :
    WithLp 2 (F × EuclideanSpace ℝ (Fin n)) := .toLp 2 ((ζ ^ (i : ℕ)) y, w • EuclideanSpace.single i 1)

/-- Definition 11.9: the embedding lattice `(Λ × 0) + R (t, 1)` with the embedding factor `w`. -/
noncomputable def embeddingLattice (n : ℕ) (Λ : Submodule ℤ F) (ζ : F ≃ₗᵢ[ℝ] F) (t : F) (w : ℝ) :
    Submodule ℤ (WithLp 2 (F × EuclideanSpace ℝ (Fin n))) :=
  .span ℤ ((fun x => .toLp 2 (x, 0)) '' Λ ∪ Set.range (shifts n ζ w t))

/-- Definition 12.1: `Λ_A^ω = {(ω x, y) : y ≡ A x mod q}`, by coefficients. -/
noncomputable def congruenceLattice {n d m q : ℕ} [NeZero n] (ω : ℝ)
    (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) : Submodule ℤ (EuclideanSpace ℝ ((Fin d ⊕ Fin m) × Fin n)) :=
  .span ℤ ((fun z => .toLp 2 fun p => Sum.elim (fun _ => ω) (fun _ => 1) p.1 * ((z p.1).coefficients p.2 : ℝ)) ''
    {z : Fin d ⊕ Fin m → Negacyclic ℤ n | Negacyclic.reduceVector q (z ∘ .inr) =
      A *ᵥ Negacyclic.reduceVector q (z ∘ .inl)})

variable [NeZero n]

/-- An ideal of `R = ℤ[X]/(Xⁿ + 1)` with the norm of the vector of coefficients. -/
noncomputable def coefficientLattice (𝔞 : Ideal (Negacyclic ℤ n)) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  .span ℤ ((fun x : Negacyclic ℤ n => .toLp 2 fun j => (x.coefficients j : ℝ)) '' 𝔞)

end QL.P01
