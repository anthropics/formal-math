/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Laws, samples, advantage; the samples and tests of LWE -/

@[expose] public section

/-! ## Probabilities as real numbers; laws with given weights; the uniform law -/

namespace PMF

open scoped ENNReal

variable {α : Type*}

/-- The probability of an event, as a real number. -/
noncomputable def prob (μ : PMF α) (A : Set α) : ℝ := (μ.toOuterMeasure A).toReal

/-- The distribution with probabilities proportional to `w`; the point mass at `d` if the sum is `0` or `∞`. -/
noncomputable def weighted (w : α → ℝ≥0∞) (d : α := by exact Classical.arbitrary _) : PMF α :=
  if h : tsum w ≠ 0 ∧ tsum w ≠ ∞ then normalize w h.1 h.2 else pure d

end PMF

namespace QL

/-- The uniform distribution: `uniformLaw α` for a finite nonempty type `α`. -/
scoped notation "uniformLaw" => PMF.uniformOfFintype

end QL

/-! ## Independent samples -/

namespace PMF

open scoped ENNReal

variable {ι : Type*}

private theorem tsum_prod_fin : ∀ {n : ℕ} {α : Fin n → Type*} (f : ∀ i, α i → ℝ≥0∞),
    ∑' x : ∀ i, α i, ∏ i, f i (x i) = ∏ i, ∑' a, f i a
  | 0, _, f => by simp
  | n + 1, α, f => by
    rw [← (Fin.consEquiv α).tsum_eq, ENNReal.tsum_prod', Fin.prod_univ_succ, ← tsum_prod_fin]
    simp [Fin.prod_univ_succ, Fin.consEquiv, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

variable [Fintype ι] {α : ι → Type*}

/-- The weights of independent samples add up to the product of the sums. -/
theorem tsum_prod (f : ∀ i, α i → ℝ≥0∞) : ∑' x : ∀ i, α i, ∏ i, f i (x i) = ∏ i, ∑' a, f i a := by
  have e := (Fintype.equivFin ι).symm
  rw [← (e.piCongrLeft α).tsum_eq, ← e.prod_comp, ← tsum_prod_fin]
  exact tsum_congr fun x => by rw [← e.prod_comp]; simp

/-- The law of independent samples, the `i`-th with the law `μ i`. -/
noncomputable def pi (μ : ∀ i, PMF (α i)) : PMF (∀ i, α i) :=
  ⟨fun x => ∏ i, μ i (x i), by
    exact ENNReal.summable.hasSum_iff.2 (by simp [tsum_prod fun i a => μ i a])⟩

end PMF

/-- `m` independent draws. -/
noncomputable abbrev QL.Common.iid {α : Type} (μ : PMF α) (m : ℕ) : PMF (Fin m → α) := PMF.pi fun _ => μ

/-! ## The advantage of a test -/

namespace QL.Cryptography

/-- The probability of the output `1`. -/
noncomputable def acceptProbability (μ : PMF Bool) : ℝ := μ.prob {true}

/-- The probability that the test `D` accepts a sample of `P`, minus that for `P'`. -/
noncomputable abbrev signedAdvantage {X : Type} (D : X → PMF Bool) (P P' : PMF X) : ℝ :=
  acceptProbability (P.bind D) - acceptProbability (P'.bind D)

/-- The advantage of `D` in distinguishing `P` from `P'`. -/
noncomputable def testAdvantage {X : Type} (D : X → PMF Bool) (P P' : PMF X) : ℝ :=
  |signedAdvantage D P P'|

end QL.Cryptography

/-! ## LWE samples over `ℤ_q` -/

namespace QL.Common

open Matrix

/-- `m` samples `(aᵢ, bᵢ)`: the rows of a matrix, and a vector. -/
abbrev Samples (R T : Type) (m k : ℕ) : Type := Matrix (Fin m) (Fin k) R × (Fin m → T)

section

variable {q k m : ℕ} [NeZero q]

/-- `(A, A s + e)` with uniform `A`, the secret `s` and an error vector `e` with the joint law `χ`. -/
noncomputable def lweSamplesAt (χ : PMF (Fin m → ZMod q)) (s : Fin k → ZMod q) :
    PMF (Samples (ZMod q) (ZMod q) m k) :=
  (uniformLaw (Matrix (Fin m) (Fin k) (ZMod q))).bind fun A => χ.map fun e => (A, A *ᵥ s + e)

/-- The same with a secret of law `σ`. Uniform samples have the law `uniformLaw _`. -/
noncomputable def lweSamples (σ : PMF (Fin k → ZMod q)) (χ : PMF (Fin m → ZMod q)) :
    PMF (Samples (ZMod q) (ZMod q) m k) :=
  σ.bind (lweSamplesAt χ)

end

/-- `m` independent errors with the law `χ` on `ℤ`, modulo `q`. -/
noncomputable def errors (q m : ℕ) (χ : PMF ℤ) : PMF (Fin m → ZMod q) := iid (χ.map (↑)) m

/-- `m` samples in dimension `n` with a uniform secret and independent errors with the law `χ` on `ℤ`. -/
noncomputable abbrev lweInteger (n m q : ℕ) [NeZero q] (χ : PMF ℤ) : PMF (Samples (ZMod q) (ZMod q) m n) :=
  lweSamples (uniformLaw _) (errors q m χ)

/-- The same with the `aᵢ` as columns: `(A, sᵀ A + eᵀ)`. -/
noncomputable def lweColumns (n m q : ℕ) [NeZero q] (χ : PMF ℤ) :
    PMF (Matrix (Fin n) (Fin m) (ZMod q) × (Fin m → ZMod q)) :=
  (lweInteger n m q χ).map fun x => (x.1ᵀ, x.2)

end QL.Common

/-! ## LWE with errors from a continuous Gaussian, rounded or given by binary digits -/

namespace QL.Common

open Real MeasureTheory ProbabilityTheory Matrix

/-- The continuous Gaussian `ν_s` of width `s` on `ℝ`, with density `ρ_s(x)/s` and variance `s²/(2π)`. -/
noncomputable def realGaussian (s : ℝ) : Measure ℝ := gaussianReal 0 (s ^ 2 / (2 * π)).toNNReal

/-- It is a probability measure. -/
instance (s : ℝ) : IsProbabilityMeasure (realGaussian s) := by unfold realGaussian; infer_instance

/-- The law of `⌊c + e⌋` for `e ∼ ν_s`. The integer nearest to `e` has the law `floorLaw s (1/2)`. -/
noncomputable def floorLaw (s c : ℝ) : PMF ℤ := ((realGaussian s).map fun e => ⌊c + e⌋).toPMF

/-- `LWE_(k,m,q,α)`: a uniform secret, and as errors the integers nearest to Gaussians of width `α q`. -/
noncomputable def lweRounded (k m q : ℕ) [NeZero q] (α : ℝ) : PMF (Samples (ZMod q) (ZMod q) m k) :=
  lweSamples (uniformLaw _) (errors q m (floorLaw (α * q) (1 / 2)))

/-- LWE with continuous errors: `bᵢ = ⟨aᵢ, s⟩/q + eᵢ mod 1` with `eᵢ ∼ ν_α`, given by its first `p` binary digits
`⌊2^p bᵢ⌋`. -/
noncomputable def lweTorusAt {k : ℕ} (m q p : ℕ) [NeZero q] (α : ℝ) (s : Fin k → ZMod q) :
    PMF (Samples (ZMod q) (ZMod (2 ^ p)) m k) :=
  (iid ((uniformLaw (Fin k → ZMod q)).bind fun a =>
    (floorLaw (2 ^ p * α) (2 ^ p * ((a ⬝ᵥ s).val / q))).map fun b => (a, (b : ZMod (2 ^ p)))) m).map
      fun z => (.of fun i => (z i).1, fun i => (z i).2)

/-- The same with a uniform secret. Uniform samples have the law `uniformLaw (Samples (ZMod q) (ZMod (2 ^ p)) m k)`. -/
noncomputable def lweTorus (k m q p : ℕ) [NeZero q] (α : ℝ) : PMF (Samples (ZMod q) (ZMod (2 ^ p)) m k) :=
  (uniformLaw (Fin k → ZMod q)).bind (lweTorusAt m q p α)

end QL.Common

/-! ## Tests for decision LWE and their advantage -/

namespace QL.Common

/-- A stateless test for lists of `m` pairs in `ℤ_q^dimension × ℤ_q`. -/
abbrev LWETest (dimension m q : ℕ) : Type := Samples (ZMod q) (ZMod q) m dimension → PMF Bool

/-- The absolute difference of the probabilities with which the test accepts LWE samples with rounded Gaussian errors of
rate `α` and uniform pairs. -/
noncomputable def LWETest.advantage {dimension m q : ℕ} [NeZero q] (test : LWETest dimension m q) (α : ℝ) : ℝ :=
  Cryptography.testAdvantage test (lweRounded dimension m q α) (uniformLaw _)

end QL.Common
