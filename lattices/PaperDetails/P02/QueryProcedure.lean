/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.GramSchmidt
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperDefs.P02
public import PaperDetails.Common.Probability
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! # Paper 2: the query procedure (Algorithm 14.1, steps 1 to 4, with exact samples) -/

@[expose] public section

namespace QL.P02

open Common Real Matrix

variable {n : ℕ}

/-- `‖B̃‖`, the largest Gram-Schmidt norm of the columns. -/
noncomputable def gramSchmidtNorm (B : RatMatrix n n) : ℝ := Euclid.maxGramSchmidtNorm fun j => toSpace (B.col j)

open Classical in
/-- A matrix `U` with columns in `B ℤ^n` has probability proportional to `ρ_s(U - C)`. -/
noncomputable def gaussianColumns (B : RatMatrix n n) (s : ℝ) (C : Matrix (Fin n) (Fin n) ℝ) : PMF (RatMatrix n n) :=
  .weighted (fun U => if ∀ j, toSpace (U.col j) ∈ latticeOf B then
    .ofReal (exp (-π * (∑ i, ∑ j, (U i j - C i j) ^ 2) / s ^ 2))
    else 0) 0

/-- Step 2: `d_2, …, d_n` with `Pr[d_j = d] = d^(-j)/ζ(j)`; `d_1` uniform among the `c` integers strictly between
`0.49 x` and `2.05 x` for `x = m₀ / (d_2 ⋯ d_n)`, kept with probability `c / (4 d_1)`; a uniform Hermite
normal form with the diagonal `(d_1, …, d_n)`. Failure is `none`. -/
noncomputable def sparsification (m₀ : ℚ) : PMF (Option (Matrix (Fin n) (Fin n) ℤ)) := do
  let d ← PMF.pi fun i : Fin n => if i.1 = 0 then .pure 1 else
    .weighted (fun d : ℕ => if d = 0 then 0 else (d : ENNReal)⁻¹ ^ (i.1 + 1)) 1
  let x := m₀ / (∏ i, d i : ℕ)
  let least := ⌊49 / 100 * x⌋₊ + 1
  let c := ⌈205 / 100 * x⌉₊ - least
  if c = 0 then pure none else
  let j ← uniformBelow c
  let kept ← PMF.bernoulliReal (c / (4 * (least + j : ℕ)) : ℚ)
  if !kept then pure none else
  let diagonal (i : Fin n) := if i.1 = 0 then least + j else d i
  let entry ← PMF.pi fun place : Fin n × Fin n => if place.1 < place.2 then uniformBelow (diagonal place.1) else
    .pure (if place.1 = place.2 then diagonal place.1 else 0)
  pure (some (of fun i k => entry (i, k)))

/-- Step 2 for `B = Id` and `m₀ = S^n`, followed by a rejection step with acceptance probability `ω(det H / S^n)`. -/
noncomputable def rejectionSampling (n : ℕ) : PMF (Option (Matrix (Fin n) (Fin n) ℤ)) := do
  let some H ← sparsification (n := n) (dilation n ^ n) | pure none
  let kept ← PMF.bernoulliReal (tent (H.det / dilation n ^ n : ℚ))
  pure (if kept then some H else none)

/-- `c_𝒲`, the sum of the weights of `𝒲_n` divided by `ζ(2) ⋯ ζ(n)`. -/
noncomputable def weightConstant (n : ℕ) : ℝ :=
  (∏ k ∈ Finset.Icc 2 n, (riemannZeta k).re)⁻¹ * ∑' H, (latticeWeight n H).toReal

variable (reduce : RatMatrix n n → RatMatrix n n)

open Classical in
/-- Steps 1 to 4 on `(B, s, σ)`, where `reduce` computes Siegel-reduced bases: `U₁ ∈ 2^(-12n) s ℤ^(n × n)` of width
`r σ`, `r = 1 / (10 √n)`; the reduced basis `B'` of `B H`; the matrix `Ũ` and the integer matrix `N` with
`Ũ = S⁻¹ B' N`. The query is `ℒ = Nᵀ ℤ^n`; the last test, that `ℒ` is eligible, is left to the theorem. -/
noncomputable def queryLaw (B : RatMatrix n n) (s : ℚ) (σ : ℝ) :
    PMF (Option (RatMatrix n n × Matrix (Fin n) (Fin n) ℤ)) := do
  let U₁ ← gaussianColumns (((2⁻¹ ^ (12 * n) * s : ℚ)) • 1) (σ / (10 * √n)) (σ • 1)
  if U₁.det = 0 then pure none else
  let some H ← sparsification (n := n) (|U₁.det| / |B.det|) | pure none
  let B' := reduce (B * H.map Int.cast)
  let s₀ : ℝ := 2⁻¹ ^ (9 * n) * s
  if s₀ * dilation n < 4 * n * gramSchmidtNorm B' then pure none else
  let U ← gaussianColumns ((dilation n : ℚ)⁻¹ • B') s₀ (U₁.map (↑))
  if U.det = 0 then pure none else
  let N := (((dilation n : ℚ)⁻¹ • B')⁻¹ * U).map Rat.num
  let kept ← PMF.bernoulliReal (tent (|N.det| / dilation n ^ n : ℚ))
  pure (if kept then some (U, N) else none)

/-- Definition 13.6: the lattice with the Hermite normal form `H` is eligible. -/
def IsEligible (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsHermiteForm H ∧ (H.det : ℝ) ∈ Set.Ioo (dilation n ^ n / 2 : ℝ) (2 * dilation n ^ n) ∧
    gramSchmidtNorm (reduce (H.map (↑))) ≤ 2 ^ n * dilation n ∧
    gramSchmidtNorm (reduce (H.map (↑))⁻¹ᵀ) ≤ 2 ^ n / dilation n

end QL.P02
