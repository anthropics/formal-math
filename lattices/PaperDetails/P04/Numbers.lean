/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Paper 4, Sections 3.2, 3.3, 5.2, 6.2 and 7: the numbers that Algorithms 5.5, 6.2, 7.11 and 7.14 read, with `2^30`
and `2^80` for the sufficiently large constants `C₁` and `C₂`. -/

@[expose] public section

namespace QL.P04

open Real

/-- The absolute constant `C₁`. -/
def C₁ : ℕ := 2 ^ 30

/-- The absolute constant `C₂`. -/
def C₂ : ℕ := 2 ^ 80

/-- The numbers that are fixed at the beginning of Section 3, and `ε = 2^(-lg)`. -/
structure Par : Type where
  (k m p n q : ℕ)
  α : ℝ
  lg : ℕ
  one_le_k : 1 ≤ k
  one_le_m : 1 ≤ m
  one_le_p : 1 ≤ p
  two_le_n : 2 ≤ n
  two_le_q : 2 ≤ q
  α_pos : 0 < α
  α_lt : α < 1
  /-- `false`: Definition 3.7. `true`: a smaller number `T₁`, for Remark 1.5. -/
  sharp : Bool

/-- The least exponent `j` with `x ≤ 2^j`. -/
noncomputable def lgUp (x : ℝ) : ℕ := sInf {j : ℕ | x ≤ 2 ^ j}

/-- The largest power of 2 that is at most `x > 0`. -/
noncomputable def powBelow (x : ℝ) : ℚ := 2 ^ Int.log 2 x

namespace Par

variable (P : Par)

instance : NeZero P.q := ⟨by have := P.two_le_q; omega⟩

/-! ### Definition 3.5 -/

/-- `c_*` -/
def cs : ℕ := 4 * P.m * P.p
/-- `r_*` -/
def rs : ℕ := 32 * P.p ^ 2 * Nat.clog 2 (16 * (P.cs + 2))
/-- `m_*` -/
def ms : ℕ := (P.cs + 1) * P.rs * P.m

/-! ### Definition 3.7 -/

/-- `log₂ M` -/
noncomputable def lgM : ℕ := lgUp (C₁ * P.n * P.k * logb 2 (4 / P.α))
/-- `M` -/
noncomputable def M : ℕ := 2 ^ P.lgM
/-- `ε` -/
def eps : ℚ := 1 / 2 ^ P.lg
/-- The first summand of `T₁`. With `sharp` it is the number that a bound of the order in Remark 1.5 allows. -/
noncomputable def lead : ℕ :=
  if P.sharp then ⌈√((200 * (Nat.clog 2 P.n + 1) : ℕ) : ℝ)⌉₊ else 20 * (Nat.clog 2 P.n + 1)
/-- `T₁` -/
noncomputable def T₁ : ℝ := P.lead + √(Nat.clog 2 (8 * P.ms * 2 ^ P.lg))
/-- `T` -/
noncomputable def T : ℕ := 2 ^ lgUp P.T₁
/-- `s` -/
noncomputable def s : ℕ := 2 ^ lgUp (3 * √(P.k * P.n))
/-- `α̂` -/
noncomputable def ah : ℚ := powBelow P.α
/-- `g` -/
noncomputable def g : ℕ := 2 ^ lgUp ((8 * P.T * P.s / (P.ah * √P.n)) ^ (1 / P.k : ℝ))
/-- `R` -/
def R : ℕ := 11 * P.k * P.n
/-- `κ` -/
noncomputable def κ : ℚ := 1 / P.s ^ 2
/-- `F` -/
noncomputable def F : ℝ := 3 * P.q * P.T / √P.n
/-- The approximation factor `γ`. -/
noncomputable def γ : ℕ := 8 * P.T * P.s * P.g
/-- The widths `e_i`. -/
noncomputable def e (i : ℕ) : ℚ :=
  if P.k ≤ i then P.ah * P.q / P.s else P.ah * P.q / P.s / (8 * P.T * P.s) * P.g ^ (P.k - 1 - i)
/-- The widths `σ_i`. -/
noncomputable def σ (i : ℕ) : ℚ := P.s * P.e i

/-- The condition (Large rank). -/
def LargeRank : Prop := C₁ * logb 2 (P.ms / P.eps) ≤ P.n

/-! ### (5.2), for the threshold `θ` -/

/-- `τ` -/
noncomputable def τ (θ : ℚ) : ℚ := θ / P.M ^ 4
/-- `ω` -/
noncomputable def ω (θ : ℚ) : ℚ := θ / P.M ^ 6
/-- `δ` -/
noncomputable def δ (θ : ℚ) : ℚ := θ / P.M ^ 8

/-! ### (6.1) -/

/-- `ε = M^(-22k)` -/
def Fine : Prop := P.lg = 22 * P.k * P.lgM
/-- The thresholds `θ_l` of the first reduction. -/
noncomputable def θf (l : ℕ) : ℚ := 1 / 2 / P.M ^ (11 * (P.k - l))
/-- `J = log₂(1/ε)` -/
def J : ℕ := P.lg

/-! ### (7.1) and (7.5) -/

/-- `h` -/
noncomputable def h : ℕ := ⌈logb 2 (200 * P.n * P.k / P.α)⌉₊
/-- `log₂ W` -/
noncomputable def lgW : ℕ := Nat.clog 2 (C₂ * P.h ^ 12)
/-- `W` -/
noncomputable def W : ℕ := 2 ^ P.lgW
/-- `ε = M^(-20) W^(-2k)` -/
def Coarse : Prop := P.lg = 20 * P.lgM + 2 * P.k * P.lgW
/-- The thresholds `θ_l` of the second reduction. -/
noncomputable def θc (l : ℕ) : ℚ := 1 / 2 / P.W ^ (P.k - l)
/-- `η_l` -/
noncomputable def η (l : ℕ) : ℚ := 2 * P.θc (l - 1)

end Par

end QL.P04
