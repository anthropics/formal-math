/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Text.Three.Rounding

/-! TRUSTED. Paper 2, Appendix B.2: the roundings and the laws of the draws that are allowed, and what it means that
programs make these choices. -/

public section

namespace QL.P02

open Euclid Real Submodule MeasureTheory Matrix Common

variable {K : Type} [Field K] [LinearOrder K] {n k m q : ℕ}

namespace Iter

variable [FloorRing K] [Emb K]

/-- `N` vectors of `Y` are drawn for a batch in TestDecoder, or in a run of NearOrthogonal with `h_μ ≤ ln (ϱ⁺/ϱ)`. -/
@[expose] def Drawn (I : Iter K n) (m N : ℕ) : Prop :=
  (∃ c ∈ [240, 24000 * (n : K) ^ 2], N = I.A.vecs m (I.A.size (K0 m n ^ 2 : K) (theta0 I.δ I.A.h / c)) 2) ∨
    ∃ x, 1 < x ∧ re (I.A.path x) ≤ log (re I.rhoUp / re I.ϱ) ∧ N = I.A.pathCount n m I.δ (I.A.path x)

end Iter

/-! ## The changes (iii) and (iv): numbers -/

/-- `x` differs from `y` by a factor in `[1 - β, 1 + β]`. -/
@[expose] def Within (β x y : ℝ) : Prop := x ∈ Set.Icc ((1 - β) * y) ((1 + β) * y)

/-- The same, rounded up. -/
@[expose] def Above (β x y : ℝ) : Prop := x ∈ Set.Icc y ((1 + β) * y)

/-- The same, rounded down. -/
@[expose] def Under (β x y : ℝ) : Prop := x ∈ Set.Icc ((1 - β) * y) y

/-- `N` is an integer in `[x, 2x]` for the number `x = ⌈y⌉`. -/
@[expose] def Count (N : ℕ) (y : ℝ) : Prop := N ∈ Set.Icc ⌈y⌉₊ (2 * ⌈y⌉₊)

/-- The number `φ` replaces `e^μ`: it lies in `[1, 1 + β] · e^ν`, where `ν` is the truncation of `μ` to `j` digits, or
`μ` itself, or a number in between. -/
@[expose] def Factor (j : ℕ) (φ μ : ℝ) : Prop := ∃ ν ∈ Set.Icc (⌊2 ^ j * μ⌋₊ / 2 ^ j : ℝ) μ, Above (2⁻¹ ^ j) φ (exp ν)

section
variable [Emb K]

/-- The numbers `2π`, `s(ϱ)` and `h_μ` have relative errors at most `η`, and each number `x` of batches, vectors or
experiments is replaced by an integer in `[x, 2x]`. -/
structure Arith.Rounded (A : Arith K) (n : ℕ) (α η : ℝ) : Prop where
  τ : Within η (re A.τ) (2 * π)
  s : ∀ ϱ, 0 < ϱ → Above η (re (A.s ϱ)) (α / (√(2 * n) * re ϱ))
  path : ∀ x, 1 < x → Above η (re (A.path x)) (log (re x))
  batches : ∀ p, 0 < p → p < 1 → Count (A.batches p) (32 * log (1 / re p))
  size : ∀ v e, 0 ≤ v → Count (A.size v e) (5 * re v / re e ^ 2)
  tries : ∀ N, A.tries N ∈ Set.Icc (Nat.clog 2 (32 * N)) (2 * Nat.clog 2 (32 * N))

/-- Each of the numbers `x = N, N₁` and the number of runs (Corollary 19.7, with the constant `54`) is replaced by an
integer in `[x, 2x]`. -/
structure Iter.Counts (I : Iter K n) (m q : ℕ) : Prop where
  count : ∃ x, IsGreatest {N | I.Drawn m N} x ∧ I.count ∈ Set.Icc x (2 * x)
  tests : Count I.tests (2 * (log (5 / re (I.ε₀ q)) + 2.1 * n) / re I.f₀)
  runs : Count I.runs (54 * (I.B.length + log (1 / re (I.ε₀ q))))

/-- P02 Appendix B.2, (iii), for Section 21, with the numbers `e^(μ₀)`, `e^h`, `h_μ` and `2π` of (iv); in `e^h` the
number `h` is the exact or the rounded one. -/
structure ChangeReal (A : Arith K) (n m : ℕ) (α δ : ℝ) (j : ℕ) : Prop extends A.Rounded n α (2⁻¹ ^ j) where
  χ₀ : Under (2⁻¹ ^ j) (re A.χ₀) (α / √2)
  h : Within (2⁻¹ ^ j) (re A.h) (lenH m δ α)
  start : ∀ t ∈ Set.Icc 0 1, Factor j (re (A.start t)) (log √(2 / (1 + re t)))
  top : Factor j (re A.top) (lenH m δ α) ∨ Factor j (re A.top) (re A.h)

/-- Appendix B.2, (iii), for Section 22. -/
structure ChangeRealIter (I : Iter K n) (m q j : ℕ) : Prop
    extends ChangeReal I.A n m (re I.α) (re I.δ) j, I.Counts m q where
  floor : Above (2⁻¹ ^ j) (re I.floor) (√(log (2 * n + 4) / π) * maxGramSchmidtNorm (fam I.B))
  sigmaUp : Above (2⁻¹ ^ j) (re I.sigmaUp) (√2 * integerSmoothing (re I.ε) * maxGramSchmidtNorm (fam I.B))
  rhoUp : Within (2⁻¹ ^ j) (re I.rhoUp) (I.exactUp m q)

end

/-! ## The changes (i), (ii) and (iv): samples -/

/-- The widths for which the error vectors are drawn: (Discretization) holds for `r = 1/s`, and so does the hypothesis
of Lemma A.2. -/
@[expose] def WideG (B : List (QVec n)) (l : ℕ) (s : ℚ) : Prop :=
  0 < s ∧ ∀ b ∈ dualL B, 16 * n * (1 / s ^ 2) * normSq b ≤ 4 ^ l

/-- P02 Appendix B.2, (i), (ii), (iv): the laws for Section 21 are allowed, with `p₁ = j`; the overlattice maps onto
`ℤ_q^k'`. -/
structure Lots.AllowedFor [NeZero q] {B : List (QVec n)} (μ : Lots PMF k m q B.length) (k' j : ℕ) : Prop where
  bit : μ.bit.totalVariation (.uniformOfFintype _) ≤ 2⁻¹ ^ j
  rerand : μ.rerand.totalVariation ((PMF.uniformOfFintype _).map fun x : _ × _ => .of k' x.1 x.2) ≤ 2⁻¹ ^ j
  onG : ∀ l s, WideG B l s → (μ.onG l s).totalVariation (gaussianLaw fun e => normSq (gptQ B l e) / s ^ 2) ≤ 2⁻¹ ^ j
  /-- `χ̂ x̂`, where `x̂ ∼ ν` is coupled with `x ∼ ν₁` as in Lemma A.2 (b) -/
  noise : ∀ χ : ℚ, 0 < χ → ∃ (χ' : ℚ) (ν : PMF ℚ) (γ : Measure (ℚ × ℝ)), Above (2⁻¹ ^ j) χ' χ ∧
    μ.noise χ = ν.map (χ' * ·) ∧ IsProbabilityMeasure γ ∧ γ.map Prod.fst = ν.toMeasure ∧
    γ.map Prod.snd = gaussianMeasure ℝ 1 ∧ γ.real {z | 2⁻¹ ^ j < |z.2 - z.1|} ≤ 2⁻¹ ^ j
  /-- a number in `[1, 1 + 2^(-j)] · e^μ̂`, where `2^j μ̂ ∼ ν`, and `ν₀` is the exact law of `2^j μ̂` -/
  factor : ∀ h : ℚ, 0 < h → ∃ (ν ν₀ : PMF ℕ) (f : ℕ → ℚ), μ.factor h = ν.map f ∧
    (∀ a, Above (2⁻¹ ^ j) (f a) (exp (a / 2 ^ j))) ∧ ν₀.toMeasure = (unifSeg h).map (⌊2 ^ j * ·⌋₊) ∧
      ν.totalVariation ν₀ ≤ 2⁻¹ ^ j

/-- The laws for Section 22; `g` is the rounded value of `P₁ ‖B̃‖`. -/
structure Lots.Allowed [NeZero q] {B : List (QVec n)} (μ : Lots PMF k m q B.length) (g : ℚ) (j : ℕ) : Prop
    extends μ.AllowedFor B.length j where
  onX : ∀ r, g ≤ r → (μ.onX r).totalVariation (gaussianLaw fun y => normSq (xptQ B y) / r ^ 2) ≤ 2⁻¹ ^ j

/-! ## Choices for all inputs, made by programs -/

section
variable {A : Type} [Enc A]

/-- The deterministic program `V.1` computes `f J a` in polynomial time, with the exponent `V.2`. -/
@[expose] def Calculates (V : Crypto.Prog Empty Empty × ℕ) {β : Type} [Enc β] (f : ∀ {n}, Job n → A → β) : Prop :=
  FPBy V.1 V.2 (fun z : Request A => (unary z.J.told, z.J.written, z.arg)) fun z => f z.J z.arg

/-- The program `W` draws from `μ J a`, in time polynomial also in `u a`. -/
@[expose] def DrawsFrom (W : PolyOracleProgram) (u : A → ℕ) {β : ∀ {n}, Job n → Type} [∀ {n} (J : Job n), Enc (β J)]
    (μ : ∀ {n} (J : Job n), A → PMF (β J)) : Prop :=
  ∀ z : Request A, W.Returns (z.J.told + u z.arg) (z.J.written, z.arg) (· = (μ z.J z.arg).map some)

end

namespace Precision

variable (R : Precision)

/-- The changes (i)–(iv) allow the numbers and the laws of `R`. -/
@[expose] def Allowed : Prop := ∀ {n} (J : Job n), J.Ok →
  ChangeRealIter (J.iterWith (R.figures J)) J.m J.q J.j ∧ (R.laws J).Allowed (R.figures J).floor J.j

/-- The programs `W` compute the numbers and draw the samples in polynomial time. -/
structure ComputedBy (W : Makers) : Prop where
  reals : Calculates W.reals fun J (_ : Unit) =>
    let c := R.figures J; [c.A.χ₀, c.A.h, c.A.τ, c.A.top, c.floor, c.sigmaUp, c.rhoUp]
  counts : Calculates W.counts fun J (_ : Unit) => let c := R.figures J; [c.count, c.tests, c.runs]
  s : Calculates W.s fun J => (R.figures J).A.s
  start : Calculates W.start fun J => (R.figures J).A.start
  path : Calculates W.path fun J => (R.figures J).A.path
  batches : Calculates W.batches fun J p => unary ((R.figures J).A.batches p)
  size : Calculates W.size fun J (x : ℚ × ℚ) => (R.figures J).A.size x.1 x.2
  tries : Calculates W.tries fun J N => unary ((R.figures J).A.tries N)
  factor : DrawsFrom W.factor (⌈·⌉₊) fun J => (R.laws J).factor
  noise : DrawsFrom W.noise 0 fun J => (R.laws J).noise
  bit : DrawsFrom W.bit 0 fun J (_ : Unit) => (R.laws J).bit
  rerand : DrawsFrom W.rerand 0 fun J (_ : Unit) => (R.laws J).rerand
  onX : DrawsFrom W.onX 0 fun J => (R.laws J).onX
  onG : DrawsFrom W.onG (·.1) fun J (x : ℕ × ℚ) => (R.laws J).onG x.1 x.2

end Precision

end QL.P02
