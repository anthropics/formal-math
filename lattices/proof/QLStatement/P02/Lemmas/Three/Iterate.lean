/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Lemmas.Notions
public import QLStatement.P02.Lemmas.Three.Search
public import QLStatement.P02.Text.Three.Algorithms

/-! TRUSTED; no machine here. Paper 2: Algorithm 22.1 and Proposition 22.2 with exact numbers and exact samples. -/

public section

namespace QL.P02

open Euclid Real Alg MeasureTheory
open scoped ENNReal

variable {n k m q p r : ℕ}

section
variable {K : Type} [Field K] [LinearOrder K] [Emb K]

/-- P02 Proposition 22.2: the hypotheses, but for the test. -/
structure Iter.Ok (I : Iter K n) (k m q : ℕ) : Prop extends Nums n m q (re I.α) (re I.δ) (re I.ε) (re I.ε₁) where
  ne : I.B ≠ []
  indep : Indep I.B
  rank : I.B.length ≤ k
  ϱ_pos : 0 < I.ϱ

/-- The number `b = lg (4 + ‖B̃‖/ϱ)`. -/
@[expose] noncomputable def Iter.bits (I : Iter K n) : ℝ := logb 2 (4 + maxGramSchmidtNorm (fam I.B) / re I.ϱ)

/-- P02 Proposition 22.2 (a): the outputs that are allowed. -/
@[expose] def Iter.Right (I : Iter K n) : IterOut K n → Prop
  | none => False
  | some (.inl U) => IsFull (latL I.B) (fam U) ∧ ∀ u ∈ U, ‖toSpace u‖ ≤ 2 * n * re I.ϱ / re I.α
  | some (.inr a) => a ≠ 0 ∧ vecK a ∈ spanL I.B ∧
    NearOrth (vecK a) (linearSpan (smoothTerm (re I.ε) (latL I.B) (re I.ϱ / 2)))

end

/-- The real parameters of Algorithm 22.1 for the input `I`. -/
@[expose] noncomputable def Iter.reals (I : Iter ℝ n) (m q : ℕ) : Iter ℝ n :=
  { I with
    A := .exact n m I.α I.δ
    floor := √(log (2 * n + 4) / π) * maxGramSchmidtNorm (fam I.B)
    sigmaUp := √2 * integerSmoothing I.ε * maxGramSchmidtNorm (fam I.B)
    rhoUp := I.exactUp m q }

/-- P02 Algorithm 22.1: all numbers for the input `I`; the constant of Corollary 19.7 is `54`. -/
@[expose] noncomputable def Iter.printed (I : Iter ℝ n) (m q : ℕ) : Iter ℝ n :=
  let J := { I.reals m q with count := sSup {N | (I.reals m q).Drawn m N} }
  { J with
    tests := ⌈2 * (log (5 / J.ε₀ q) + 2.1 * n) / J.f₀⌉₊
    runs := ⌈54 * (I.B.length + log (1 / J.ε₀ q))⌉₊ }

/-- The calls of Section 21, and coefficient vectors with a law that is the query. -/
abbrev idealSig (n k m q p r : ℕ) : Interface := callSig ℝ n k m q p r ⊞ ⟨PMF (Coefficients r), fun _ => Coefficients r⟩

/-- Exact samples, and runs of the test. -/
@[expose] def idealDraws : Draws (idealSig n k m q p r) ℝ k m q p :=
  ⟨fun h => (call (.factor h)).inl, fun χ => (call (.noise χ)).inl, (call .bit).inl, (call .rerand).inl,
    fun y => (call (.run y)).inl⟩

/-- A coefficient vector with the law `μ`. -/
abbrev pickCoef (μ : PMF (Coefficients r)) : Alg (idealSig n k m q p r) (Coefficients r) :=
  ask (S := idealSig ..) (.inr μ)

/-- Exact samples and QSample; `U l ϱ ω` is the decoder `Dec_ω` (Lemma 19.4). -/
@[expose] noncomputable def idealGauss {B : List (QVec n)} {Z : ℕ → ℝ → Omega ℝ n k m q → Type}
    [∀ l ϱ ω, Fintype (Z l ϱ ω)] [∀ l ϱ ω, DecidableEq (Z l ϱ ω)] (U : ∀ l ϱ ω, Decoder B.length l (Z l ϱ ω)) :
    Gauss (idealSig n k m q p B.length) ℝ n k m q B.length where
  onX r := pickCoef (pointGaussian (fam B) r)
  onG l s := pickCoef (gridGaussian (fam B) l s)
  write _ _ _ := .nil
  qs l ϱ ω _ s r := pickCoef ((U l ϱ ω).qsample (fam B) s √r)

variable [NeZero q] (B : List (QVec n)) (T : Test k m q p)

/-- The calls are valued by expectations. -/
@[expose] noncomputable def idealFn : ∀ x, ((idealSig n k m q p B.length).Answer x → ℝ≥0∞) → ℝ≥0∞
  | .inl x => @upper _ (callSets x) (callMeasure B T (fun _ => .pure 0) x)
  | .inr μ => @upper _ ⊤ (@PMF.toMeasure _ ⊤ μ)

/-- The probabilities for these values. -/
@[expose] noncomputable def idealChances : Chances (idealSig n k m q p B.length) :=
  ⟨fun t A => (t.mean (idealFn B T) 0 (A.indicator 1)).toReal⟩

end QL.P02
