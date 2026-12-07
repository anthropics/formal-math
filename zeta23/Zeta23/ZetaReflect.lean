/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ZetaReflect.lean — the two reflection seam obligations of ZetaSeam.

Paper [subsec:weil], verbatim: "The multiset {(γ_ρ, m_ρ)} is invariant under
γ ↦ γ̄ (i.e. ρ ↦ 1 − ρ̄; multiplicities agree because conj ξ(conj s) = ξ(s) =
ξ(1−s))".  These are CLASSICAL facts about ζ, not paper inputs.

Contents:
  • riemannZeta_conj : ζ(s̄) = ζ(s)̄ for s ≠ 1 (Schwarz reflection: Dirichlet
    series on Re s > 1 + the identity theorem on ℂ∖{1});
  • analyticOrderAt_conj_conj : vanishing order is invariant under z ↦ z̄
    conjugation of a function (general lemma);
  • analyticOrderAt_zeta_one_sub : order transport through the functional
    equation ζ(1−s) = 2(2π)^{−s}Γ(s)cos(πs/2)·ζ(s) (prefactor nonvanishing in
    the strip);
  • zeta_reflect_zero, zeta_mult_reflect : the ZetaSeam field shapes.
-/
import Zeta23.Statement
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open Complex
open scoped ComplexConjugate

namespace Zeta23

/-! ### 1. Schwarz reflection for ζ -/

private lemma zeta_conj_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    conj (riemannZeta (conj s)) = riemannZeta s := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by rwa [Complex.conj_re]), zeta_eq_tsum_one_div_nat_cpow hs]
  change star (∑' (n : ℕ), (1 : ℂ) / (n : ℂ) ^ (conj s)) = _
  rw [tsum_star]
  congr 1; funext n
  have hpow : (n : ℂ) ^ (conj s) = conj ((n : ℂ) ^ s) := by
    have h := Complex.cpow_conj (n : ℂ) s (by rw [Complex.natCast_arg]; exact Ne.symm Real.pi_ne_zero)
    rwa [Complex.conj_natCast] at h
  rw [star_div₀, star_one, hpow]; simp

private lemma conj_ne_one {z : ℂ} (hz : z ≠ 1) : conj z ≠ 1 := fun h =>
  hz (by simpa [Complex.conj_conj] using congrArg (starRingEnd ℂ) h)

/-- **Schwarz reflection for ζ**: ζ(s̄) = ζ(s)̄ away from the pole. -/
theorem riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    riemannZeta (conj s) = conj (riemannZeta s) := by
  have hU_conn : IsPreconnected ({(1 : ℂ)}ᶜ) :=
    (isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) 1).isConnected.isPreconnected
  have hζ : AnalyticOnNhd ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (differentiableAt_riemannZeta (by simpa using hz)).differentiableWithinAt)
      isOpen_compl_singleton
  have hζt : AnalyticOnNhd ℂ (fun z => conj (riemannZeta (conj z))) ({(1 : ℂ)}ᶜ) :=
    DifferentiableOn.analyticOnNhd (fun z hz => by
      have h3 := (differentiableAt_riemannZeta (conj_ne_one (by simpa using hz))).conj_conj
      rw [Complex.conj_conj] at h3
      exact h3.differentiableWithinAt) isOpen_compl_singleton
  have h2mem : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := Set.mem_compl_singleton_iff.mpr (by norm_num)
  have hagree : (fun z => conj (riemannZeta (conj z))) =ᶠ[nhds (2 : ℂ)] riemannZeta :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)) fun _ => zeta_conj_of_one_lt_re
  have h3 : conj (riemannZeta (conj s)) = riemannZeta s :=
    hζt.eqOn_of_preconnected_of_eventuallyEq hζ hU_conn h2mem hagree (by simpa using hs)
  simpa [Complex.conj_conj] using congrArg (starRingEnd ℂ) h3

/-! ### 2. Vanishing order under conjugation -/

private lemma tendsto_conj_nhds (w : ℂ) :
    Filter.Tendsto (fun z => conj z) (nhds (conj w)) (nhds w) := by
  simpa [Complex.conj_conj] using Complex.continuous_conj.tendsto (conj w)

private lemma analyticAt_conj_conj {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
  rw [analyticAt_iff_eventually_differentiableAt] at hf ⊢
  filter_upwards [(tendsto_conj_nhds w).eventually hf] with z hz
  have h2 := hz.conj_conj; rw [Complex.conj_conj] at h2; exact h2

/-- The vanishing order of z ↦ conj (f (conj z)) at conj w equals that of f at w. -/
theorem analyticOrderAt_conj_conj (f : ℂ → ℂ) (w : ℂ) :
    analyticOrderAt (fun z => conj (f (conj z))) (conj w) = analyticOrderAt f w := by
  by_cases hf : AnalyticAt ℂ f w
  · by_cases htop : analyticOrderAt f w = ⊤
    · rw [htop, analyticOrderAt_eq_top]
      exact ((tendsto_conj_nhds w).eventually (analyticOrderAt_eq_top.mp htop)).mono fun _ hz => by simp [hz]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hn]
      obtain ⟨g, hg, hgne, hfg⟩ := hf.analyticOrderAt_eq_natCast.mp hn.symm
      rw [(analyticAt_conj_conj hf).analyticOrderAt_eq_natCast]
      refine ⟨fun z => conj (g (conj z)), analyticAt_conj_conj hg, by simpa using hgne, ?_⟩
      filter_upwards [(tendsto_conj_nhds w).eventually hfg] with z hz
      have : conj (f (conj z)) = conj ((conj z - w) ^ n * g (conj z)) := by rw [hz]; rfl
      rw [this]; simp only [map_mul, map_pow, map_sub, Complex.conj_conj]; rfl
  · have hf' : ¬ AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := fun hcon => hf <| by
      have h2 := analyticAt_conj_conj hcon; rw [Complex.conj_conj] at h2
      exact h2.congr (Filter.Eventually.of_forall fun _ => by simp only [Complex.conj_conj])
    rw [analyticOrderAt_of_not_analyticAt hf, analyticOrderAt_of_not_analyticAt hf']

/-- Order of ζ is conjugation-symmetric away from the pole. -/
theorem analyticOrderAt_zeta_conj {w : ℂ} (hw : w ≠ 1) :
    analyticOrderAt riemannZeta (conj w) = analyticOrderAt riemannZeta w := by
  have hcong : (fun z => conj (riemannZeta (conj z))) =ᶠ[nhds (conj w)] riemannZeta :=
    Filter.eventually_of_mem
      (isOpen_compl_singleton.mem_nhds (by simpa using conj_ne_one hw : conj w ∈ ({(1 : ℂ)}ᶜ)))
      fun _ hz => by dsimp only; rw [riemannZeta_conj (by simpa using hz), Complex.conj_conj]
  rw [← analyticOrderAt_congr hcong, analyticOrderAt_conj_conj]

/-! ### 3. Order transport through the functional equation -/

/-- The prefactor of [riemannZeta_one_sub]: E(s) = 2(2π)^{−s} Γ(s) cos(πs/2). -/
private noncomputable def Efac (s : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2)

private lemma two_pi_ne_zero' : (2 * (Real.pi : ℂ)) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private lemma ne_neg_nat_of_re_pos {z : ℂ} (hz : 0 < z.re) (n : ℕ) : z ≠ -n := fun h => by
  rw [h] at hz; simp only [Complex.neg_re, Complex.natCast_re] at hz
  exact not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg n)) hz

private lemma ne_one_of_re_lt {z : ℂ} (hz : z.re < 1) : z ≠ 1 := fun h => by
  rw [h, Complex.one_re] at hz; exact lt_irrefl 1 hz

private lemma Efac_ne_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : Efac s ≠ 0 := by
  have hcos : Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0 := by
    intro hc
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
    have h2 : (Real.pi : ℂ) * s = (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by
      linear_combination (2 : ℂ) * hk
    have hs_eq : s = ((2 * k + 1 : ℤ) : ℂ) := by
      rw [mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) h2]; push_cast; ring
    rw [hs_eq, Complex.intCast_re] at h0 h1
    have h0' : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast h0
    have h1' : (2 * k + 1 : ℤ) < 1 := by exact_mod_cast h1
    omega
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_)
    (Complex.Gamma_ne_zero (ne_neg_nat_of_re_pos h0))) hcos
  rw [Complex.cpow_def_of_ne_zero two_pi_ne_zero']; exact Complex.exp_ne_zero _

private lemma analyticAt_Efac {s : ℂ} (h0 : 0 < s.re) : AnalyticAt ℂ Efac s := by
  have h1 : AnalyticAt ℂ (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) s :=
    analyticAt_iff_eventually_differentiableAt.mpr <| Filter.Eventually.of_forall fun _ =>
      differentiableAt_id.neg.const_cpow (Or.inl two_pi_ne_zero')
  have h2 : AnalyticAt ℂ Complex.Gamma s :=
    analyticAt_iff_eventually_differentiableAt.mpr <|
      Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds h0) fun _ hz =>
        Complex.differentiableAt_Gamma _ (ne_neg_nat_of_re_pos hz)
  exact ((analyticAt_const.mul h1).mul h2).mul
    (Complex.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id).div_const)

/-- Order transport through the functional equation: for w in the open strip,
ord_{1−w} ζ = ord_w ζ. -/
theorem analyticOrderAt_zeta_one_sub {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    analyticOrderAt riemannZeta (1 - w) = analyticOrderAt riemannZeta w := by
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hev : (riemannZeta ∘ (fun z : ℂ => 1 - z)) =ᶠ[nhds w] (Efac * riemannZeta) :=
    Filter.eventually_of_mem (hopen.mem_nhds ⟨h0, h1⟩) fun z hz => by
      show riemannZeta (1 - z) = Efac z * riemannZeta z
      rw [riemannZeta_one_sub (ne_neg_nat_of_re_pos hz.1) (ne_one_of_re_lt hz.2)]; unfold Efac; ring
  have hζw : AnalyticAt ℂ riemannZeta w :=
    analyticAt_iff_eventually_differentiableAt.mpr <|
      Filter.eventually_of_mem
        (isOpen_compl_singleton.mem_nhds (by simpa using ne_one_of_re_lt h1 : w ∈ ({(1 : ℂ)}ᶜ)))
        fun _ hz => differentiableAt_riemannZeta (by simpa using hz)
  have hEfac := analyticAt_Efac h0
  have hg : AnalyticAt ℂ (fun z : ℂ => 1 - z) w := analyticAt_const.sub analyticAt_id
  rw [← analyticOrderAt_comp_of_deriv_ne_zero hg (by rw [deriv_const_sub]; simp),
    analyticOrderAt_congr hev, analyticOrderAt_mul hEfac hζw,
    hEfac.analyticOrderAt_eq_zero.mpr (Efac_ne_zero h0 h1), zero_add]

/-! ### 4. The ZetaSeam reflection fields -/

private lemma one_sub_ne_one_of_re_pos {z : ℂ} (hz : 0 < z.re) : (1 : ℂ) - z ≠ 1 := fun h => by
  have h0 : z = 0 := by simpa using congrArg (fun w => (1 : ℂ) - w) h
  rw [h0] at hz; simp at hz

private lemma reflect_eq_conj_one_sub (ρ : ℂ) : reflect ρ = conj (1 - ρ) := by
  rw [reflect, map_sub, map_one]

/-- H-symm (set): ρ ↦ 1 − ρ̄ maps nontrivial zeros to nontrivial zeros. -/
theorem zeta_reflect_zero : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (reflect ρ) := by
  rintro ρ ⟨hzero, h0, h1⟩
  refine ⟨?_, by simp [reflect]; linarith, by simp [reflect]; linarith⟩
  rw [reflect_eq_conj_one_sub, riemannZeta_conj (one_sub_ne_one_of_re_pos h0),
    riemannZeta_one_sub (ne_neg_nat_of_re_pos h0) (ne_one_of_re_lt h1), hzero]; simp

/-- H-symm (multiplicity): m_{1−ρ̄} = m_ρ. -/
theorem zeta_mult_reflect : ∀ ρ, IsNontrivialZero ρ → zeroMult (reflect ρ) = zeroMult ρ := by
  rintro ρ ⟨_, h0, h1⟩
  unfold zeroMult
  rw [reflect_eq_conj_one_sub, analyticOrderAt_zeta_conj (one_sub_ne_one_of_re_pos h0),
    analyticOrderAt_zeta_one_sub h0 h1]

end Zeta23
