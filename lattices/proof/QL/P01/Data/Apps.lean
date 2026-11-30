/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Three.Apps
public import QL.P01.Data.Input.Degree
public import QL.Data.Algebra.Place
public import QL.P01.Numbers.Window
public import QL.P01.Shape.Dominance
import QL.P01.Constants

/-! # The approximations of real numbers that the algorithms of Part 3 use (Convention 17.6) -/

public section

namespace QL

open Boot Real

namespace Approx

section
variable (C x : ℝ) [HasApp C] [HasApp x] [HasApp x⁻¹] (N δ l : ℕ)

noncomputable instance : HasApp (mcBound C N δ x) := inferInstanceAs (HasApp (C * δ ^ 2 * log (2 * δ * N / x) / x))
noncomputable instance : HasApp (bigL N δ x) := inferInstanceAs (HasApp (log (2 * N) + δ ^ 2 + log (1 / x)))
noncomputable instance : HasApp (cErr C N δ l) := inferInstanceAs (HasApp (4 * theta0 N + C * δ ^ 2 * (1 + log l)))
noncomputable instance : HasApp (Delta N δ l) := inferInstanceAs (HasApp (2 ^ δ ^ 2 * N * logb 2 l))
noncomputable instance (ν : Shape δ) (u : ℕ → ℝ) [∀ g, HasApp (u g)] : HasApp (ν.eval u) := .ofEq (ν.eval_eq u).symm
noncomputable instance (ν : Shape δ) : HasApp ν.f := inferInstanceAs (HasApp (ν.eval fun g => tg δ g))

end

noncomputable instance (N δ : ℕ) (r : ℚ) : HasApp (slopeOf N δ r) :=
  inferInstanceAs (HasApp (-log r / (2 * N * δ : ℕ)))

variable {k δ : ℕ} (U : LatData (EN k) (Fin δ))

theorem slopeOf_expDeg : slopeOf (2 ^ k) δ (expDeg U.T U.lat.carrierModule) = U.lat.slopeOfLattice := by
  rw [slopeOf, ← U.over.exp_deg U.lat.finitelyGenerated, log_exp, neg_neg]
  change _ = U.lat.metric.degree U.lat.carrierModule / U.lat.rank
  rw [U.lat.rk_fin]
  push_cast
  rw [mul_div_mul_left _ _ (by positivity)]

noncomputable instance (N : ℕ) (P : List (ℕ × ℚ)) (g : ℕ) : HasApp (heightAt N P g) := by
  unfold heightAt
  infer_instance

noncomputable instance (N M : ℕ) (Θ : ℚ) (P : List (ℕ × ℚ)) (A : ℚ) (g m : ℕ) : HasApp (yOf N δ M Θ P A g m) := by
  unfold yOf
  infer_instance

end Approx

noncomputable instance : Part3.Apps where
  ratLog := inferInstance
  ratExp := inferInstance
  root := inferInstance
  place := placeEquiv
  basis _ _ := inferInstance
  roots _ _ := inferInstance
  rho _ _ _ _ := inferInstance
  scale := inferInstance
  a0 := inferInstance
  mc _ _ _ := inferInstance
  M _ _ _ := inferInstance
  theta _ _ _ := inferInstance
  start _ _ _ _ := inferInstance
  bound _ _ _ _ := inferInstance
  sum _ _ _ _ _ _ _ _ := inferInstance

namespace Approx

variable [Part3.Apps] [Pow2Rule] {k δ : ℕ} (U : LatData (EN k) (Fin δ))

/-- The number A₀ of Construction 17.15, part 1. -/
noncomputable abbrev startOf (b : ℕ) : ℚ := slackOf (2 ^ k) δ b (expDeg U.T U.lat.carrierModule)

/-- The numbers s of Construction 17.15, part 1, for `A` = A₀. -/
noncomputable abbrev boundOf (A : ℚ) : Shape δ → ℚ := scaleOf (2 ^ k) (expDeg U.T U.lat.carrierModule) A

end Approx

open scoped Part3.Apps

instance [Part3.Apps] : Pow2Rule.Sound := Pow2Rule.sound_printed

theorem near_nearSqrt [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] {q : ℚ} (h : 0 < q) : Near (nearSqrt q) √q := by
  have root : ratRoot 2 q = √q := by rw [ratRoot_eq 2 h, sqrt_eq_rpow, Nat.cast_ofNat]
  exact root ▸ simeq_spec (ratRoot_pos 2 q)

/-- The number `a₀` of Definition 17.7. -/
theorem RankTwo.near_a0 [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] {N : ℕ} (hN : 1 ≤ N) :
    Near (a0 N) (Const.Ca * Theta0 N N ^ 4) := by
  have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact simeq_spec (by have := Theta0_pos h h; positivity)

end QL
