/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Continuous.Cdf
public import QLStatement.Base.Routines.Draw
public import QL.Data.Real.Fun
import QL.Data.Real.Closure
import QL.Num.Special.Choose
import QL.Prob.Measure.Interval

/-! # Normal distribution functions (P02 Fact A.1 (b)) -/

public section

namespace QL.Draw

open Real MeasureTheory Set Filter

variable {a x y : ℝ}

/-- The nearest point of `[-k, k]`. -/
@[expose] def clamp (x : ℚ) (k : ℕ) : ℚ := max (-k) (min x k)

theorem abs_clamp_le (x : ℚ) (k : ℕ) : |(clamp x k : ℝ)| ≤ k := by
  have := k.cast_nonneg (α := ℝ)
  unfold clamp
  push_cast
  grind

theorem abs_gaussPrimitive_clamp_sub (ha : 1 / 2 ≤ a) (x : ℚ) (k : ℕ) :
    |gaussPrimitive a (clamp x (k + 2)) - gaussPrimitive a x| ≤ 2⁻¹ ^ k := by
  have h₁ : exp (-((k : ℝ) + 2)) ≤ 2⁻¹ ^ k := by
    rw [← exp_log (two_pos : (0 : ℝ) < 2), ← exp_neg, ← exp_nat_mul, exp_le_exp]
    nlinarith [log_two_lt_d9, k.cast_nonneg (α := ℝ), exp_log (two_pos : (0 : ℝ) < 2)]
  have h₂ : (2 : ℝ) ≤ k + 2 := by simp
  unfold clamp
  push_cast
  rcases le_total (x : ℝ) (k + 2) with h | h
  · rcases le_total (x : ℝ) (-(k + 2)) with h' | h'
    · have := gaussPrimitive_sub_le ha h₂ (le_neg.1 h')
      rw [min_eq_left h, max_eq_left h', abs_of_nonneg (sub_nonneg.2 ((strictMono_gaussPrimitive a).monotone h')),
        gaussPrimitive_neg]
      linarith [gaussPrimitive_neg a x]
    · rw [min_eq_left h, max_eq_right h', sub_self, abs_zero]
      positivity
  · rw [min_eq_right h, max_eq_right (by linarith), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 ((strictMono_gaussPrimitive a).monotone h))]
    exact (gaussPrimitive_sub_le ha h₂ h).trans h₁

theorem gaussPrimitive_term_le (ha : |a| ≤ 4) {k j : ℕ} (hx : |x| ≤ k) (hj : 25 * k ^ 2 ≤ j) :
    |(-a * x ^ 2) ^ j / j.factorial * (x / (2 * j + 1))| ≤ 2⁻¹ ^ j := by
  have h₁ : (25 * k ^ 2 : ℝ) ≤ j := by exact_mod_cast hj
  have h₂ : (k : ℝ) ≤ k ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
  have h₃ : |x| ^ 2 ≤ k ^ 2 := by gcongr
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (abs_pow_div_factorial_le ?_)
  · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * j + 1), div_le_one (by positivity)]
    nlinarith
  · rw [abs_mul, abs_neg, abs_pow]
    nlinarith [mul_le_mul ha h₃ (by positivity) (by norm_num)]

/-- The series, for `|x| ≤ k`. -/
@[expose, implicit_reducible]
noncomputable def gintAbs (a : ℝ) [HasApp a] (ha : |a| ≤ 4) (x : ℚ) (k : ℕ) (hx : |(x : ℝ)| ≤ k) :
    HasApp (gaussPrimitive a x) :=
  .series (fun j => (-a * (x ^ 2 : ℚ)) ^ j / j.factorial * (x / (2 * j + 1) : ℚ)) (25 * k ^ 2)
    (by push_cast; exact hasSum_gaussPrimitive a x) fun j hj => by push_cast; exact gaussPrimitive_term_le ha hx hj

/-- Rational approximations of `gaussPrimitive a x`. -/
@[expose, implicit_reducible] noncomputable def gintApp (a : ℝ) [HasApp a] (ha : 1 / 2 ≤ a) (ha' : a ≤ 4) (x : ℚ) :
    HasApp (gaussPrimitive a x) :=
  @HasApp.lim _ (fun k => gaussPrimitive a (clamp x (k + 2)))
    (fun k => gintAbs a (abs_le.2 ⟨by linarith, ha'⟩) _ (k + 2) (abs_clamp_le x _)) (abs_gaussPrimitive_clamp_sub ha x)

section
variable {Γ : Ctx} [HasApp a] (h : ∀ Γ, PolyA Γ fun _ => app a) {x : Γ.ι → ℚ} (hx : Poly Γ x)
include h hx

private theorem polyA_gintAbs (h0 : 0 ≤ a) {ha} {k : Γ.ι → ℕ} (hk : PolyU Γ k) (hx' : ∀ i, |(x i : ℝ)| ≤ k i) :
    PolyA Γ fun i => @app _ (gintAbs a ha (x i) (k i) (hx' i)) := by
  have idx : PolyU Γ.prec fun p => p.2.1.n := .var
  delta gintAbs
  exact .series (by poly) (by poly) ((PExp.natCast hk.bd).of_le fun i =>
    ((abs_gaussPrimitive_le h0 _).trans (hx' i)).trans (le_abs_self _))

theorem polyA_gintApp {ha ha'} : PolyA Γ fun i => @app _ (gintApp a ha ha' (x i)) := by
  have idx : PolyU Γ.prec fun p => p.2.1.n + 2 := Poly.un_add .var (.const (UnaryNumber.mk 2))
  have hc : Poly Γ.prec fun p => clamp (x p.1) (p.2.1.n + 2) :=
    idx.toPoly.rat_natCast.rat_neg.rat_max (hx.weaken.rat_min idx.toPoly.rat_natCast)
  have := polyA_gintAbs h hc (by linarith) (ha := abs_le.2 ⟨by linarith, ha'⟩) idx fun _ => abs_clamp_le ..
  refine (PolyA.lim (a := fun i k => @app _ (gintAbs a (abs_le.2 ⟨by linarith, ha'⟩) _ (k + 2) (abs_clamp_le (x i) _)))
    this).congr fun i k => ?_
  delta gintApp HasApp.lim
  conv_rhs => delta app
  rfl

end

noncomputable instance hasApp_gaussPrimitive_pi (x : ℚ) : HasApp (gaussPrimitive π x) :=
  gintApp π (by linarith [pi_gt_three]) pi_le_four x

theorem polyA_gaussPrimitive_pi {Γ : Ctx} {x : Γ.ι → ℚ} (hx : Poly Γ x) :
    PolyA Γ fun i => app (gaussPrimitive π (x i)) :=
  polyA_gintApp (fun _ => .pi) hx

/-- P02 Fact A.1 (b): rational approximations of the distribution function. -/
noncomputable instance hasApp_cdf (x : ℚ) : HasApp (cdf x) := .ofEq (cdf_eq x).symm

theorem polyA_cdf {Γ : Ctx} {x : Γ.ι → ℚ} (hx : Poly Γ x) : PolyA Γ fun i => app (cdf (x i)) :=
  Poly.share hx.weaken fun hx => ((PolyA.invOfNat 2).add (polyA_gaussPrimitive_pi hx)).at Poly.var.weaken

/-- The distribution function at a real number that is approximated. -/
@[expose, implicit_reducible] noncomputable def cdfApp (x : ℝ) [HasApp x] : HasApp (cdf x) :=
  .lim (fun k => cdf (app x k)) fun _ => (abs_cdf_sub_le ..).trans (app_spec ..)

theorem polyA_cdfApp {Γ : Ctx} {x : Γ.ι → ℝ} [∀ i, HasApp (x i)] (hx : PolyA Γ fun i => app (x i)) :
    PolyA Γ fun i => @app _ (cdfApp (x i)) :=
  PolyA.lim (a := fun i k => app (cdf (app (x i) k))) (polyA_cdf hx)

/-- P02 Fact A.1 (b), the standard normal distribution function, at a rational argument or a real argument that is
approximated; `π`, `exp`, `cos`, `ln` and square roots are in `QL.Data.Real.Fun`. -/
theorem polyR_cdf_gaussianReal {Γ : Ctx} {x : Γ.ι → ℝ} (hx : PolyR Γ x) :
    PolyR Γ fun i => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (x i) := by
  obtain ⟨_, hx⟩ := hx
  have hs : PolyA Γ fun _ => app √(2 * π) := (PolyA.ofNat 2).mul_pi.sqrt
  have one : 1 ≤ √(2 * π) := one_le_sqrt.2 (by linarith [pi_gt_three])
  have scale := hs.inv (fun _ => by positivity) (PLog.of_one_le hs fun _ => one.trans (le_abs_self _))
  simp only [cdf_gaussianReal_eq_cdf]
  exact ⟨_, polyA_cdfApp (hx.mul scale)⟩

end QL.Draw
