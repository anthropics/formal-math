/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Ideals.Ideals

/-! TRUSTED; no machine here. The inequalities (30.1); the inputs and outputs of the algorithms of Lemma 30.2 and
Algorithm 30.3 of paper 1. `C₂` is the constant of Lemma 29.11, and `ω` is the family of Definition 29.9. -/

public section

namespace QL.NumberFields

open Module FractionalIdeal

variable {K : Type} [Field K] [NumberField K] (C₂ : ℕ) (ω : Conjugation K → K)

local notation "n" => finrank ℚ K
local notation "k" => conjugationCount K

variable (K) in
/-- `A_K`, defined before (30.1). -/
@[expose] noncomputable def bigA : ℕ := 2 ^ 9 * C₂ ^ 2 * (k + jOne n) * (n + 15 * jOne n)

variable (K) in
/-- The inequalities (30.1), with `C = 2¹⁵ C₂²`. -/
structure BigABounds : Prop where
  le_two_pow : 2 * n + 2 ≤ 2 ^ jOne n
  two_pow_le : 2 ^ jOne n ≤ 4 * n
  logb_le : Real.logb 2 (2 * n) ≤ jOne n
  one_le : 1 ≤ bigA K C₂
  le : (bigA K C₂ : ℝ) ≤ 2 ^ 15 * C₂ ^ 2 * n * conjugationTerm K

namespace PosQuery

variable (q : PosQuery K)

/-- The lattice `Λ_c`. -/
@[expose] def lat (c : Conjugation K) : Submodule ℤ K := Submodule.span ℤ (Set.range (q.P c).e)

/-- The hypotheses of Lemma 30.2; `le` says that `b_c ≤ α b_ω` on `K^c`. -/
structure Fits : Prop where
  basis : ∀ c : Conjugation K, c.IsBasis (q.P c).e
  form : ∀ c, (ratM (q.P c).G).PosDef
  le : ∀ c, (q.α • gram ω (q.P c).e - ratM (q.P c).G).PosSemidef

/-- The output `(T, θ)` of the algorithm of Lemma 30.2. -/
structure SolvedBy (r : Scaled K) : Prop where
  pow : ∃ i : ℤ, r.1 = 2 ^ i
  le : q.α ≤ r.1 ^ 2
  lt : 2 * r.1 ^ 2 < bigA K C₂ * q.α
  mem : ∀ c, r.2 c ∈ c.traceDual (q.lat c)
  twoSided : TwoSided ω r.1 r.2

end PosQuery

/-- Proposition 30.4: `ν = max_c Nm(𝔳_c)^(-1/n)`. -/
@[expose] noncomputable def nuMax (𝔳 : Conjugation K → FractionalIdealOf K) :
    ℝ := ⨆ c, (absNorm (𝔳 c) : ℝ) ^ (-1 / n : ℝ)

/-- Proposition 30.4 (a): the output `(T, θ)` of Algorithm 30.3. -/
structure FormOut (𝔳 : Conjugation K → FractionalIdealOf K) (j : ℕ) (r : Scaled K) : Prop where
  pow : ∃ i : ℤ, r.1 = 2 ^ i
  mem : ∀ c, r.2 c ∈ c.traceDual (c.cut (𝔳 c))
  twoSided : TwoSided ω r.1 r.2
  le : r.1 ≤ (bigA K C₂ : ℝ) ^ (1 - (1 / 2 : ℝ) ^ (j + 1)) * (2 ^ n * n ^ 2 : ℝ) ^ ((1 / 2 : ℝ) ^ (j + 1)) * nuMax 𝔳

end QL.NumberFields
