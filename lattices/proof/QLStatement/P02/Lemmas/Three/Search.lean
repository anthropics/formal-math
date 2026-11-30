/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Mean
public import PaperDetails.Common.Alg.Outer
public import QLStatement.P02.Lemmas.Three.Segments
public import QLStatement.P02.Precision
public import QLStatement.P02.Smoothing

/-! TRUSTED; no machine here. Paper 2: the claims of Lemma 21.8 and Propositions 21.10 and 21.12, for the texts of
`Text/Three/Decoder` over `ℝ` with exact samples, and (Proposition B.2) over `ℚ`, where the vectors that they return are
rational. -/

public section

namespace QL.P02

open Euclid Real Alg MeasureTheory

variable {K : Type} {n k m q p r : ℕ}

/-! ## Executions -/

/-- What the algorithms of Section 21 draw or run. -/
inductive Call (K : Type) (k m q p : ℕ) : Type
  | factor (h : K)
  | noise (χ : K)
  | bit
  | rerand
  | run (y : Query k m q p)
  /-- the sampler for `Y` -/
  | sample (σ : K)
  /-- an error vector, from `D_(𝔾, s)` with `R = 2^l` -/
  | error (l : ℕ) (s : K)

/-- The answers; `r` is the rank of `X`. -/
@[expose, reducible] def callSig (K : Type) (n k m q p r : ℕ) : Interface := ⟨Call K k m q p, fun
  | .factor _ | .noise _ => K
  | .bit | .run _ => Bool
  | .rerand => Rerand k m q
  | .sample _ => QVec n
  | .error .. => Coefficients r⟩

/-- The call `x`. -/
abbrev call (x : Call K k m q p) : Alg (callSig K n k m q p r) ((callSig K n k m q p r).Answer x) :=
  ask (S := callSig ..) x

/-- The random choices and the runs of the test are calls. -/
@[expose] def Draws.calls : Draws (callSig K n k m q p r) K k m q p :=
  ⟨fun h => call (.factor h), fun χ => call (.noise χ), call .bit, call .rerand, fun y => call (.run y)⟩

/-- For each text, the probability that it ends with an output in a given set. -/
structure Chances (S : Interface) : Type 1 where
  pr : ∀ {α : Type}, Alg S α → Set α → ℝ

/-- The text ends with probability one, and its output is `good` except with probability `x`. -/
@[expose] def Chances.Except {S : Interface} {α : Type} (C : Chances S) (t : Alg S α) (x : ℝ) (good : α → Prop) :
    Prop :=
  C.pr t .univ = 1 ∧ C.pr t {a | ¬good a} ≤ x

/-- The probabilities, if the sampler answers a call at the width `σ` after the history `h` by the law `law h σ`. -/
abbrev Execution (K : Type) (n k m q p r : ℕ) : Type 1 :=
  (law : History (callSig K n k m q p r) → K → PMF (QVec n)) → Chances (callSig K n k m q p r)

/-- Finite precision: the laws are `μ` for the random choices, `T` for the runs, `law` for the sampler. -/
@[expose] noncomputable def callLaw (μ : Lots PMF k m q r) (T : Test k m q p) (law : ℚ → PMF (QVec n)) :
    ∀ x, PMF ((callSig ℚ n k m q p r).Answer x)
  | .factor h => μ.factor h
  | .noise χ => μ.noise χ
  | .bit => μ.bit
  | .rerand => μ.rerand
  | .run y => T.law y
  | .sample σ => law σ
  | .error l s => μ.onG l s

/-- The executions with these laws. -/
@[expose] noncomputable def drawnBy (μ : Lots PMF k m q r) (T : Test k m q p) : Execution ℚ n k m q p r :=
  fun law => ⟨Alg.chance fun h => callLaw μ T (law h)⟩

/-- Real numbers have the Borel sets; all other answers are discrete. -/
@[expose, reducible] def callSets : ∀ x, MeasurableSpace ((callSig ℝ n k m q p r).Answer x)
  | .factor _ | .noise _ => borel ℝ
  | .bit | .rerand | .run _ | .sample _ | .error .. => ⊤

attribute [local instance] callSets in
/-- Exact samples; the lengths `h` and the widths `χ` that occur are positive. -/
@[expose] noncomputable def callMeasure [NeZero q] (B : List (QVec n)) (T : Test k m q p) (law : ℝ → PMF (QVec n)) :
    ∀ x, Measure ((callSig ℝ n k m q p B.length).Answer x)
  | .factor h => if 0 < h then (unifSeg h).map exp else .dirac 1
  | .noise χ => gaussianMeasure ℝ χ
  | .bit => @PMF.toMeasure _ ⊤ (uniformLaw _)
  | .rerand => @PMF.toMeasure _ ⊤ (uniformLaw _)
  | .run y => @PMF.toMeasure _ ⊤ (T.law y)
  | .sample σ => @PMF.toMeasure _ ⊤ (law σ)
  | .error l s => @PMF.toMeasure _ ⊤ (gridGaussian (fam B) l s)

/-- The executions with exact samples; the worst of the laws `law h` is taken at each call. -/
@[expose] noncomputable def drawnExactly [NeZero q] (B : List (QVec n)) (T : Test k m q p) :
    Execution ℝ n k m q p B.length := fun law =>
  ⟨fun t A => (t.mean (fun x f => ⨆ h, @upper _ (callSets x) (callMeasure B T (law h) x) f) 0 (A.indicator 1)).toReal⟩

/-- Every call of the sampler returns a vector of `Y`. (With the small probability that the change (iv) allows, a width
lies outside the interval on which the sampler is accurate.) -/
@[expose] def SamplesIn (Y : Submodule ℤ (Vec (Fin n))) (law : K → PMF (QVec n)) : Prop :=
  ∀ σ, ∀ z ∈ (law σ).support, toSpace z ∈ Y

/-! ## The claims -/

namespace Setup

variable [Field K] [LinearOrder K] [FloorRing K] [Emb K] [Enc K] [NeZero q] {X : Submodule ℤ (Vec (Fin n))}
  {O : Over X k q} (P : Setup K n O.k' q) (T : Test k m q p) (W : Execution K n k m q p P.B.length) (ε : ℝ)

/-- The claim of Lemma 21.8; `R = 2^l`, and `e` is given by its coefficients. -/
@[expose] def DecodesOrSticks : Prop := ∀ law ϱ p₀ l e, SamplesIn O.Y law → P.AccDec m O.Y law ϱ → 0 < ϱ → 0 < p₀ →
  p₀ < 1 → let x : Fin n → K := toK (gptQ P.B l e)
  ‖vecK x‖ ≤ re (P.d ϱ 0) → (W fun _ => law).Except
    ((P.drawOmega .calls (call <| .sample ·) ϱ p₀).bind fun ω =>
      (P.decode p l ϱ ω (Ket.residueOf (2 ^ l) e)).subst (call <| .run ·))
    (P.stages ϱ * re p₀) fun y => y.1 = e ∨ (∃ i < P.stages ϱ, P.Far ϱ x y.2 i) ∧ P.Stuck T (P.segment ϱ x y.2)

/-- The input of TestDecoder (Algorithm 21.9), and the hypothesis of Proposition 21.10. -/
structure RoundInput (l : ℕ) (ϱ ε₀ : K) (f₀ : ℝ) (N₁ : ℕ) : Prop where
  pos : 0 < ϱ
  fine : Fine (fam P.B) l n (1 / re (P.s ϱ))
  ε₀_mem : 0 < ε₀ ∧ ε₀ ≤ 1 / 4
  f₀_mem : 0 < f₀ ∧ f₀ ≤ 1 / 4
  many : 2 * log (5 / re ε₀) / f₀ ≤ N₁
  large : 0.18 ^ n ≤ f₀ / 2

/-- TestDecoder; the output `.inl ω` is the decoder `Dec_ω`. -/
noncomputable abbrev roundCalls (m p l : ℕ) (ϱ ε₀ : K) (N₁ : ℕ) :=
  P.round (k := k) (m := m) (p := p) .calls (call <| .sample ·) (call (.error l (P.s ϱ))) l ϱ ε₀ N₁

/-- The claims of Proposition 21.10 (a). -/
@[expose] def TestsDecoder : Prop := ∀ law l ϱ ε₀ f₀ N₁, P.RoundInput l ϱ ε₀ f₀ N₁ → SamplesIn O.Y law →
  P.AccDec m O.Y law ϱ → let Returns := (W fun _ => law).Except (P.roundCalls m p l ϱ ε₀ N₁) (re ε₀)
  Returns (Sum.elim (P.failure T l ϱ · ≤ f₀) fun x => ϱ ≤ x.1 ∧ P.Stuck T x) ∧
    (Euclid.IsSmooth ε (re ϱ / 2) X → Returns (Sum.elim (P.failure T l ϱ · ≤ f₀) ⊥))

/-- The claim of Proposition 21.10 (b): the law of a vector may depend on all that precedes the call. -/
@[expose] def TestsSoundly : Prop := ∀ law l ϱ ε₀ f₀ N₁, P.RoundInput l ϱ ε₀ f₀ N₁ → (∀ h, SamplesIn O.Y (law h)) →
  (W law).pr (P.roundCalls m p l ϱ ε₀ N₁) {y | ∃ ω, y = .inl ω ∧ f₀ < P.failure T l ϱ ω} ≤ exp (-f₀ * N₁ / 2) ∧
    exp (-f₀ * N₁ / 2) ≤ re ε₀ / 5

/-- The claim of Proposition 21.12, with `σ⁺ = σ'` and a sampler for the widths in `[σ₀, c max {e^h σ₀, σ⁺}]`. -/
@[expose] def FindsDirection (c : ℝ) (σ₀ σ' : K) : Prop := ∀ law u ε₀, P.Stuck T (σ₀, u) →
  √2 * integerSmoothing ε * maxGramSchmidtNorm (fam P.B) ≤ re σ' → 0 < ε₀ → ε₀ ≤ 1 / 4 → SamplesIn O.Y law →
  P.AccDir m O.Y law (.Icc (re σ₀) (c * max (exp (re P.h) * re σ₀) (re σ'))) σ₀ u σ' →
  (W fun _ => law).Except (P.direction .calls (call <| .sample ·) σ₀ u σ' ε₀) (re ε₀) fun a =>
    a ≠ 0 ∧ vecK a ∈ linearSpan X ∧
      ∀ w ∈ linearSpan (smoothTerm ε X (re σ₀ / 2)), |inner ℝ (vecK a) w| ≤ 1 / (8 * n) * ‖vecK a‖ * ‖w‖

/-- The three results; the last one for the inputs with `ok σ₀ σ⁺`. -/
@[expose] def Searches (c : ℝ) (ok : K → K → Prop) : Prop := P.TestsSoundly T W ∧ (IsDist T (re P.α) (re P.δ) →
  P.DecodesOrSticks T W ∧ P.TestsDecoder T W ε ∧ ∀ σ₀ σ', ok σ₀ σ' → P.FindsDirection T W ε c σ₀ σ')

/-- The number `p₁ = j` is large enough; the test reads `p₀ = p` digits. Of the input only a bound `b` for `lg (σ⁺/σ₀)`
enters. -/
@[expose] def _root_.QL.P02.Enough (p n : ℕ) (ε : ℝ) (b j : ℕ) : Prop :=
  ∃ ε' : ℚ, 0 < ε' ∧ ε' ≤ ε ∧ precFor p n ε' (b + 1) ≤ j

/-- Convention 21.1 but for the test, with the changes (i)–(iv) for such a number `p₁ = j`. -/
structure Finite (P : Setup ℚ n O.k' q) (μ : Lots PMF k m q P.B.length) (ε : ℝ) (p b j : ℕ) : Prop
    extends P.Ok O m ε where
  real : ChangeReal P.A n m P.α P.δ j
  lots : μ.AllowedFor O.k' j
  large : Enough p n ε b j

end Setup

end QL.P02
