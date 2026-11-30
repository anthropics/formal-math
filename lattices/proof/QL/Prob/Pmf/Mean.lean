/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Series.Basic
public import QL.Prob.Pmf.Basic
public meta import Lean.Elab.SyntheticMVars

/-! # Means of functions with values in `[0, ∞]` -/

public section

namespace QL

open Lean Elab Term in
/-- The expectation of a function with values in `[0, ∞]`: `𝔼⁻ x ← μ, f x` is the sum `∑' x, μ x * f x`, with the laws
`PMF.tsum_mul_*`; the variable is not bound in `μ`. The functional `f ↦ 𝔼⁻ x ← μ, f x` is `PMF.lex μ`. -/
scoped elab:max "𝔼⁻ " x:ident " ← " μ:term ", " f:term : term => do
  let μ ← exprToSyntax (← elabTerm (← `(($μ : PMF _))) none)
  elabTerm (← `(tsum fun $x:ident => DFunLike.coe $μ ($x:ident :) * ($f : ENNReal))) none

end QL

namespace PMF

open scoped ENNReal

variable {α β : Type*} (μ : PMF α) {A : Set α} {f g : α → ℝ≥0∞} {x : ℝ≥0∞}

theorem tsum_bind_mul (k : α → PMF β) (g : β → ℝ≥0∞) :
    ∑' x, μ.bind k x * g x = ∑' a, μ a * ∑' x, k a x * g x := by
  simp only [bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

theorem tsum_pure_mul (a : α) (g : α → ℝ≥0∞) : ∑' x, pure a x * g x = g a := by
  rw [tsum_eq_single a fun b hb => by simp [hb]]; simp

theorem tsum_map_mul (φ : α → β) (g : β → ℝ≥0∞) : ∑' x, μ.map φ x * g x = ∑' a, μ a * g (φ a) := by
  simp only [map, Function.comp_def, tsum_bind_mul, tsum_pure_mul]

theorem tsum_mul_const (x : ℝ≥0∞) : ∑' a, μ a * x = x := by simp [ENNReal.tsum_mul_right]

theorem tsum_mul_add (f g : α → ℝ≥0∞) : ∑' a, μ a * (f a + g a) = ∑' a, μ a * f a + ∑' a, μ a * g a := by
  simp only [mul_add, ENNReal.tsum_add]

theorem tsum_mul_const_mul (c : ℝ≥0∞) (f : α → ℝ≥0∞) : ∑' a, μ a * (c * f a) = c * ∑' a, μ a * f a := by
  simp only [mul_left_comm _ c, ENNReal.tsum_mul_left]

theorem tsum_mul_mul_const (c : ℝ≥0∞) (f : α → ℝ≥0∞) : ∑' a, μ a * (f a * c) = (∑' a, μ a * f a) * c := by
  simp only [← mul_assoc, ENNReal.tsum_mul_right]

theorem tsum_mul_comm (ν : PMF β) (f : α → β → ℝ≥0∞) :
    ∑' a, μ a * ∑' b, ν b * f a b = ∑' b, ν b * ∑' a, μ a * f a b := by
  simp only [← ENNReal.tsum_mul_left, mul_left_comm (μ _)]
  exact ENNReal.tsum_comm

theorem tsum_mul_indicator (A : Set α) (x : ℝ≥0∞) :
    ∑' a, μ a * A.indicator (fun _ => x) a = .ofReal (μ.prob A) * x := by
  rw [ofReal_pr, toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun a => by by_cases h : a ∈ A <;> simp [h]

theorem tsum_mul_ite (p : α → Prop) [DecidablePred p] :
    ∑' a, μ a * (if p a then 1 else 0) = .ofReal (μ.prob {a | p a}) := by
  simpa [Set.indicator_apply] using μ.tsum_mul_indicator {a | p a} 1

variable {μ}

theorem tsum_mul_mono (h : ∀ a ∈ μ.support, f a ≤ g a) : ∑' a, μ a * f a ≤ ∑' a, μ a * g a :=
  ENNReal.tsum_le_tsum fun a => if ha : μ a = 0 then by simp [ha] else mul_le_mul_right (h a ha) _

theorem tsum_mul_le_add {c : ℝ≥0∞} (h : ∀ a ∈ μ.support, f a ≤ c + g a) :
    ∑' a, μ a * f a ≤ c + ∑' a, μ a * g a :=
  (tsum_mul_mono h).trans_eq (by rw [tsum_mul_add, tsum_mul_const])

theorem tsum_mul_congr (h : ∀ a ∈ μ.support, f a = g a) : ∑' a, μ a * f a = ∑' a, μ a * g a :=
  (tsum_mul_mono fun a ha => (h a ha).le).antisymm (tsum_mul_mono fun a ha => (h a ha).ge)

theorem tsum_mul_le (h : ∀ a ∈ μ.support, f a ≤ x) : ∑' a, μ a * f a ≤ x :=
  (tsum_mul_mono h).trans_eq (μ.tsum_mul_const x)

theorem le_tsum_mul (h : ∀ a ∈ μ.support, x ≤ f a) : x ≤ ∑' a, μ a * f a :=
  (μ.tsum_mul_const x).ge.trans (tsum_mul_mono h)

/-- Markov's inequality. -/
theorem pr_le_of_tsum_mul_le {c t : ℝ} (hc : 0 ≤ c) (ht : 0 < t) (h : ∑' a, μ a * f a ≤ .ofReal c)
    (hA : ∀ a ∈ A, .ofReal t ≤ f a) : μ.prob A ≤ c / t := by
  rw [le_div_iff₀ ht, ← ENNReal.ofReal_le_ofReal_iff hc, ENNReal.ofReal_mul (μ.pr_nonneg A), ← tsum_mul_indicator]
  exact (tsum_mul_mono fun a _ => Set.indicator_apply_le' (hA a) fun _ => zero_le).trans h

theorem tsum_mul_ofReal {h : α → ℝ} {x : ℝ} (h0 : ∀ a, 0 ≤ h a) (hs : HasSum (fun a => μ.real a * h a) x) :
    ∑' a, μ a * .ofReal (h a) = .ofReal x := by
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun a => mul_nonneg (μ.real_nonneg a) (h0 a)) hs.summable]
  exact tsum_congr fun a => by rw [ENNReal.ofReal_mul (μ.real_nonneg a), ofReal_real]

end PMF
