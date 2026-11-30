/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Linear
import QL.Num.Logs.Basic

/-! # The distance of a law from its reweighting by a function close to one (P01, proof of Proposition 30.6, Step 3) -/

namespace PMF

variable {α : Type*} {μ ν : PMF α} {f g : α → ℝ}

/-- The distance of `μ` from the law with density `f/E f` is `½ E|f/E f - 1|`. -/
private theorem tv_eq_half_ex (h : ∀ x, ν.real x = μ.real x * (f x / μ.expectation f)) :
    μ.totalVariation ν = 1 / 2 * μ.expectation fun x => |f x / μ.expectation f - 1| := by
  rw [totalVariation, expectation]
  congr 2 with x
  rw [h, abs_sub_comm, ← mul_sub_one, abs_mul, abs_of_nonneg (μ.real_nonneg x)]

/-- `½ E|f/E f - 1| ≤ E|f - 1|/E f`. -/
private theorem half_ex_le (hf : μ.HasEx f) (h0 : 0 < μ.expectation f) :
    (1 / 2 * μ.expectation fun x => |f x / μ.expectation f - 1|) ≤ (μ.expectation fun x => |f x - 1|) /
      μ.expectation f := by
  have scaled : (μ.expectation fun x => |f x / μ.expectation f - 1|) =
      (μ.expectation fun x => |f x - μ.expectation f|) / μ.expectation f := by
    simp only [div_sub_one h0.ne', abs_div, abs_of_pos h0, ex_div_const]
  rw [scaled, ← mul_div_assoc]
  gcongr
  linarith [hf.ex_abs_sub_ex_le 1]

/-- `|f - 1| ≤ g - 1` for `g⁻¹ ≤ f ≤ g`. -/
private theorem abs_sub_one_le {a b : ℝ} (hb : 1 ≤ b) (lo : b⁻¹ ≤ a) (hi : a ≤ b) : |a - 1| ≤ b - 1 := by
  have tangent : 2 - b ≤ b⁻¹ := by logs [sq_nonneg (b - 1)]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The law with the density `f/E f` is near `μ` if `g⁻¹ ≤ f ≤ g` and `E g ≤ 1 + t`. -/
public theorem tv_le_of_density (h : ∀ x, ν.real x = μ.real x * (f x / μ.expectation f)) (hg : μ.HasEx g)
    (h1 : ∀ x, 1 ≤ g x) (lo : ∀ x, (g x)⁻¹ ≤ f x) (hi : ∀ x, f x ≤ g x) {t : ℝ} (ht : t < 1)
    (hE : μ.expectation g ≤ 1 + t) :
    μ.totalVariation ν ≤ t / (1 - t) := by
  have hf : μ.HasEx f := hg.of_le fun x _ =>
    (abs_of_nonneg ((inv_nonneg.2 (zero_le_one.trans (h1 x))).trans (lo x))).trans_le (hi x)
  have deviation : (μ.expectation fun x => |f x - 1|) ≤ t :=
    calc (μ.expectation fun x => |f x - 1|) ≤ μ.expectation fun x => g x - 1 :=
          ex_le_ex fun x _ => abs_sub_one_le (h1 x) (lo x) (hi x)
      _ = μ.expectation g - 1 := by rw [hg.ex_sub, ex_const]
      _ ≤ t := sub_le_iff_le_add'.2 hE
  have mean_near : |μ.expectation f - 1| ≤ t := (hf.abs_ex_sub_le 1).trans deviation
  have le_mean : 1 - t ≤ μ.expectation f := by linarith [(abs_le.1 mean_near).1]
  have pos : 0 < 1 - t := sub_pos.2 ht
  calc μ.totalVariation ν = 1 / 2 * μ.expectation fun x => |f x / μ.expectation f - 1| := tv_eq_half_ex h
    _ ≤ (μ.expectation fun x => |f x - 1|) / μ.expectation f := half_ex_le hf (pos.trans_le le_mean)
    _ ≤ t / (1 - t) := div_le_div₀ ((abs_nonneg _).trans mean_near) deviation pos le_mean

end PMF
