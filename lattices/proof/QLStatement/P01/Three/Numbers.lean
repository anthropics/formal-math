/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tasks.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import QLStatement.Base.Math.Approx

/-! TRUSTED. No machine here. The numbers and constants of Part 3 of paper 1 (Sections 16.2, 17.3, 19.2, 22.2). -/

public section

namespace QL

open Real

/-! ## Numbers -/

/-- A power of two, with an integer exponent. -/
@[expose] def IsPow2 (x : ℝ) : Prop := ∃ k : ℤ, x = 2 ^ k

theorem IsPow2.pos {x : ℝ} (h : IsPow2 x) : 0 < x := by
  obtain ⟨k, rfl⟩ := h; positivity

/-- Convention 17.6: x ≃ B, a power of two in [B, 4B]. Statements hold for every such x. -/
structure Near (x B : ℝ) : Prop where
  pow : IsPow2 x
  le : B ≤ x
  le_four : x ≤ 4 * B

/-- (19.2): Θ₀(N, m_Z) = 17 N log^{1/2}(2 N m_Z). -/
@[expose] noncomputable def Theta0 (N mZ : ℝ) : ℝ := 17 * N * √(log (2 * N * mZ))

/-- Section 16.2: ϑ₀ = log Θ₀(N), where Θ₀(N) = Θ₀(N, N). -/
@[expose] noncomputable def theta0 (N : ℕ) : ℝ := log (Theta0 N N)

/-! ## The parameters of Section 16.2 -/

/-- Section 16.2, Proposition 19.7: c_φ = 2 ϑ₀ + 12. -/
@[expose] noncomputable def cphi (N : ℕ) : ℝ := 2 * theta0 N + 12

namespace Boot

/-- Section 16.2: z(l) = C_z δ² log(1 + l). -/
@[expose] noncomputable def zErr (Cz : ℝ) (δ l : ℕ) : ℝ := Cz * δ ^ 2 * log (1 + l)

/-- Section 16.2: c(l) = 4 ϑ₀ + C_c δ² (1 + log l). -/
@[expose] noncomputable def cErr (Cc : ℝ) (N δ l : ℕ) : ℝ := 4 * theta0 N + Cc * δ ^ 2 * (1 + log l)

/-- Section 16.2: the number x = C_m δ² log(2 δ N / η) / η with m_c ≃ x. -/
@[expose] noncomputable def mcBound (Cm : ℝ) (N δ : ℕ) (η : ℝ) : ℝ := Cm * δ ^ 2 * log (2 * δ * N / η) / η

/-- Section 16.2: 𝖫 = log 2N + δ² + log(1/η). -/
@[expose] noncomputable def bigL (N δ : ℕ) (η : ℝ) : ℝ := log (2 * N) + δ ^ 2 + log (1 / η)

end Boot

/-! ## The number Δ and the constants (Remark 23.7; C_z and the constant in (22.1) are in `Lemmas/Three/Slack`) -/

/-- Definition 22.2: Δ = 2^{δ²} N lg D. -/
@[expose] noncomputable def Delta (N δ D : ℕ) : ℝ := 2 ^ δ ^ 2 * N * logb 2 D

namespace Const

/-- C_c, in c(l). -/
def Cc : ℕ := 38

/-- C_a, in a_0 (Definition 17.7; Proposition 23.5). -/
def Ca : ℕ := 2 ^ (23 * Cc + 6)

/-- C_Θ (Definition 22.2). -/
def CTheta : ℕ := 182

/-- C_m, in m_c. -/
def Cm : ℕ := 3400

/-- C_M, in M. -/
def CM : ℕ := 27700000

end Const

/-! ## Powers of two (Convention 17.6) -/

/-- The least power of two that is at least `x`. -/
@[expose] def leastPow2 (x : ℚ) : ℚ := 2 ^ Int.clog 2 x

/-- `q^(1/n)`, for `q > 0`. -/
@[expose] noncomputable def ratRoot (n : ℕ) (q : ℚ) : ℝ := exp (log q / n)

/-- A number of binary places that gives the precision `ε > 0`. -/
@[expose] def placesFor (ε : ℚ) : ℕ := ε.den.size

/-- An approximation of `log r` with absolute error at most `ε`. -/
@[expose] noncomputable def logWithin [∀ r : ℚ, HasApp (log r)] (r ε : ℚ) : ℚ := app (log r) (placesFor ε)

variable [∀ y : ℚ, HasApp (exp y)]

/-- An approximation of `e^y` with relative error at most `ε`. -/
@[expose] noncomputable def expWithin (y ε : ℚ) : ℚ := app (exp y) (2 * ⌈|y|⌉₊ + placesFor ε)

/-- First remark after Definition D.2: the number `B~`, from an approximation `a` of `log B` with an error of at most
`1/4`. -/
@[expose] noncomputable def expWindow (a : ℚ) : ℚ := 11 / 10 * expWithin (a + 1 / 4) (1 / 11)

/-- A rule that chooses the exponent of `x ≃ B`; it may read the procedure that approximates `log B`. -/
class Pow2Rule where
  /-- the exponent -/
  exponent : ∀ (B : ℝ) [HasApp (log B)], ℤ

/-- Convention 17.6, first sentence: `x` is the least power of two that is at least `B~`. -/
@[expose, instance_reducible] noncomputable def Pow2Rule.printed : Pow2Rule :=
  ⟨fun B _ => Int.clog 2 (expWindow (app (log B) 2))⟩

variable [Pow2Rule] (B : ℝ) [HasApp (log B)]

/-- The exponent of `simeq B`. -/
@[expose] def simExp : ℤ := Pow2Rule.exponent B

/-- The power of two `x ≃ B`. -/
@[expose] def simeq : ℚ := 2 ^ simExp B

/-- `simeq B` as a natural number, for `B ≥ 1`. -/
@[expose] def simNat : ℕ := 2 ^ (simExp B).toNat

/-- Convention 17.6, second sentence: the rule chooses some power of two in `[B, 4B]`. -/
class Pow2Rule.Sound : Prop where
  near : ∀ (B : ℝ) [HasApp (log B)], 0 < B → Near (simeq B) B

end QL
