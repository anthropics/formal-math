/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/SeamL.lean — discharging the L(s,χ)-seam obligations of Zeta23.ThmE.LSeam from Mathlib.
Mirror of Zeta23/ZetaReflect.lean + Zeta23/Statement/Seam.lean for a primitive Dirichlet character
χ mod q, q > 1.

Paper [thm:E] proof (ii), verbatim: "the multiset of zeros of L(s,χ) is invariant under ρ ↦ 1−ρ̄
with multiplicities (functional equation χ ↔ χ̄ composed with conj L(conj s, χ) = L(s, χ̄)), all
zeros have 0<β<1, and N_χ(t+1) − N_χ(t) ≪_q log(t+3)".  These are CLASSICAL facts about L(s,χ),
not paper inputs.  χ̄ = χ⁻¹ for ℂ-valued characters (`MulChar.star_eq_inv`).

Contents:
  • `LFunction_conj`  :  L(s̄, χ) = conj L(s, χ⁻¹)  (Schwarz reflection; Dirichlet series on
    Re s > 1 + identity theorem on ℂ — L is ENTIRE for χ ≠ 1, so no pole bookkeeping);
  • `analyticOrderAt_LFunction_conj`  :  conjugation order transport (via the generic
    `Zeta23.analyticOrderAt_conj_conj` of ZetaReflect.lean);
  • `rootNumber_ne_zero`  :  W(χ) ≠ 0, derived from the functional equation + L(2,χ) ≠ 0
    (no Gauss-sum evaluation needed);
  • `analyticOrderAt_LFunction_one_sub`  :  order transport through
    `IsPrimitive.completedLFunction_one_sub` (Γ-factor and prefactor nonvanishing in the strip);
  • `L_reflect_zero`, `L_mult_reflect`, `LSeam.one_le_mult_holds`, `LSeam.finite_window_holds`,
    and the package `LSeam_of : 1 < q → χ.IsPrimitive → LSeam χ`.
-/
import Zeta23.ThmE.Statement
import Zeta23.ZetaReflect
import Zeta23.RvM.GammaSide
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open Complex Set Filter Topology DirichletCharacter
open scoped ComplexConjugate

noncomputable section

namespace Zeta23
namespace ThmE

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-! ### 0. Generalities -/

/-- A primitive character mod q > 1 is nontrivial. -/
lemma ne_one_of_primitive (hq : 1 < q) (hprim : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  rw [IsPrimitive, h, conductor_one] at hprim
  omega

omit [NeZero q] in
lemma inv_ne_one (hχ1 : χ ≠ 1) : χ⁻¹ ≠ 1 := by
  simpa [inv_eq_one] using hχ1

lemma LFunction_two_ne_zero (hχ1 : χ ≠ 1) : χ.LFunction 2 ≠ 0 :=
  LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by norm_num)

lemma LFunction_analyticOnNhd (hχ1 : χ ≠ 1) : AnalyticOnNhd ℂ χ.LFunction univ :=
  (differentiable_LFunction hχ1).differentiableOn.analyticOnNhd isOpen_univ

/-! ### 1. Schwarz reflection:  L(s̄, χ) = conj L(s, χ⁻¹) -/

private lemma LFunction_conj_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    conj ((χ⁻¹).LFunction s) = χ.LFunction (conj s) := by
  rw [LFunction_eq_LSeries _ hs, LFunction_eq_LSeries _ (by rwa [Complex.conj_re]), LSeries, LSeries, starRingEnd_apply, tsum_star]
  congr 1; funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · have hpow : (n : ℂ) ^ (conj s) = conj ((n : ℂ) ^ s) := by
      simpa [Complex.conj_natCast] using Complex.cpow_conj (n : ℂ) s (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm)
    have hcoef : star ((χ⁻¹) ((n : ℕ) : ZMod q)) = χ ((n : ℕ) : ZMod q) := by
      simpa [star_star] using (congrArg star (MulChar.star_apply' χ ((n : ℕ) : ZMod q))).symm
    simp only [LSeries.term, hn.ne', if_false, star_div₀, hcoef, hpow]; rw [starRingEnd_apply]

/-- **Schwarz reflection for Dirichlet L**: `L(s̄, χ) = conj L(s, χ⁻¹)` (everywhere; χ ≠ 1). -/
theorem LFunction_conj (hχ1 : χ ≠ 1) (s : ℂ) :
    χ.LFunction (conj s) = conj ((χ⁻¹).LFunction s) := by
  have hLt : AnalyticOnNhd ℂ (fun z => conj ((χ⁻¹).LFunction (conj z))) univ :=
    DifferentiableOn.analyticOnNhd (fun z _ => by
      have h3 := (differentiable_LFunction (inv_ne_one hχ1) (conj z)).conj_conj
      rw [Complex.conj_conj] at h3; exact h3.differentiableWithinAt) isOpen_univ
  have hagree : χ.LFunction =ᶠ[nhds (2 : ℂ)] (fun z => conj ((χ⁻¹).LFunction (conj z))) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    rw [LFunction_conj_of_one_lt_re (show (1:ℝ) < ((starRingEnd ℂ) z).re by simpa using hz), Complex.conj_conj]
  simpa using (LFunction_analyticOnNhd hχ1).eqOn_of_preconnected_of_eventuallyEq hLt isPreconnected_univ
    (mem_univ (2 : ℂ)) hagree (mem_univ (conj s))

/-! ### 2. Order transport under conjugation -/

theorem analyticOrderAt_LFunction_conj (hχ1 : χ ≠ 1) (w : ℂ) :
    analyticOrderAt χ.LFunction (conj w) = analyticOrderAt (χ⁻¹).LFunction w := by
  rw [analyticOrderAt_congr (g := fun z => conj ((χ⁻¹).LFunction (conj z)))
    (Eventually.of_forall fun z => by simpa [Complex.conj_conj] using LFunction_conj hχ1 (conj z))]
  exact Zeta23.analyticOrderAt_conj_conj _ _

/-! ### 3. The Γ-factor and the FE prefactor in the strip -/

omit [NeZero q] in
lemma gammaFactor_analyticAt {w : ℂ} (h0 : 0 < w.re) :
    AnalyticAt ℂ (gammaFactor χ) w ∧ gammaFactor χ w ≠ 0 := by
  have key : ∀ a : ℂ, 0 < (w + a).re → AnalyticAt ℂ (fun z => Gammaℝ (z + a)) w ∧
      Gammaℝ (w + a) ≠ 0 := fun a ha =>
    ⟨(RvM.Gammaℝ_analyticOnNhd _ ha).comp_of_eq (analyticAt_id.add analyticAt_const) rfl,
      Complex.Gammaℝ_ne_zero_of_re_pos ha⟩
  rcases χ.even_or_odd with he | ho
  · have h := key 0 (by simpa using h0)
    exact ⟨h.1.congr (Eventually.of_forall fun z => by simp [he.gammaFactor_def]),
      by simpa [he.gammaFactor_def] using h.2⟩
  · have h := key 1 (by simp; linarith)
    exact ⟨h.1.congr (Eventually.of_forall fun z => by simp [ho.gammaFactor_def]),
      by simpa [ho.gammaFactor_def] using h.2⟩

/-- `Λ = γ·L` on the right half plane (`q > 1`), as an eventual equality near strip points. -/
lemma completed_eq_gamma_mul_L (hq : 1 < q) {w : ℂ} (h0 : 0 < w.re) :
    completedLFunction χ =ᶠ[nhds w] gammaFactor χ * χ.LFunction := by
  filter_upwards [RvM.isOpen_rightHalfPlane.mem_nhds h0] with z hz
  have hγ : gammaFactor χ z ≠ 0 := (gammaFactor_analyticAt hz).2
  have hL := LFunction_eq_completed_div_gammaFactor χ z (Or.inr (by omega : q ≠ 1))
  show completedLFunction χ z = gammaFactor χ z * χ.LFunction z
  rw [hL]; field_simp

/-- **W(χ) ≠ 0** for primitive χ mod q > 1 — derived from the functional equation and
L(2,χ) ≠ 0 (no Gauss-sum input). -/
theorem rootNumber_ne_zero (hq : 1 < q) (hprim : χ.IsPrimitive) : rootNumber χ ≠ 0 := by
  intro hW
  have hχ1 := ne_one_of_primitive hq hprim
  have hFE := hprim.completedLFunction_one_sub (-1 : ℂ)
  rw [hW, mul_zero, zero_mul, show (1 : ℂ) - (-1) = 2 by ring] at hFE
  have hγL := (completed_eq_gamma_mul_L (χ := χ) hq (by simp : (0 : ℝ) < (2 : ℂ).re)).self_of_nhds
  rw [hFE, Pi.mul_apply] at hγL
  exact (mul_eq_zero.mp hγL.symm).elim
    (gammaFactor_analyticAt (χ := χ) (by simp)).2 (LFunction_two_ne_zero hχ1)

/-! ### 4. Order transport through the functional equation -/

/-- For `w` in the open strip: `ord_{1−w} L(·,χ) = ord_w L(·,χ⁻¹)`. -/
theorem analyticOrderAt_LFunction_one_sub (hq : 1 < q) (hprim : χ.IsPrimitive)
    {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    analyticOrderAt χ.LFunction (1 - w) = analyticOrderAt (χ⁻¹).LFunction w := by
  have hχ1 := ne_one_of_primitive hq hprim
  have hχ1' := inv_ne_one hχ1
  set e : ℂ → ℂ := fun z => (q : ℂ) ^ (z - 1/2) * rootNumber χ with he
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hean : AnalyticAt ℂ e w := analyticAt_iff_eventually_differentiableAt.mpr <|
    Eventually.of_forall fun _ => ((differentiableAt_id.sub_const _).const_cpow (Or.inl hqC)).mul_const _
  have hene : e w ≠ 0 := mul_ne_zero (by rw [Complex.cpow_def_of_ne_zero hqC]; exact Complex.exp_ne_zero _)
    (rootNumber_ne_zero hq hprim)
  have hLΛ : ∀ (ψ : DirichletCharacter ℂ q), ψ ≠ 1 → ∀ {z : ℂ}, 0 < z.re →
      analyticOrderAt (completedLFunction ψ) z = analyticOrderAt ψ.LFunction z := fun ψ hψ z hz => by
    rw [analyticOrderAt_congr (completed_eq_gamma_mul_L (χ := ψ) hq hz)]
    obtain ⟨hγan, hγne⟩ := gammaFactor_analyticAt (χ := ψ) hz
    simp only [analyticOrderAt_mul hγan ((differentiable_LFunction hψ).analyticAt z),
      hγan.analyticOrderAt_eq_zero.mpr hγne, zero_add]
  have hev : (completedLFunction χ ∘ fun z : ℂ => 1 - z) =ᶠ[nhds w] e * completedLFunction χ⁻¹ :=
    Eventually.of_forall fun z => hprim.completedLFunction_one_sub z
  calc analyticOrderAt χ.LFunction (1 - w)
      = analyticOrderAt (completedLFunction χ) (1 - w) := (hLΛ χ hχ1 (by simp; linarith)).symm
    _ = analyticOrderAt (completedLFunction χ ∘ fun z : ℂ => 1 - z) w :=
        (analyticOrderAt_comp_of_deriv_ne_zero (analyticAt_const.sub analyticAt_id)
          (by change deriv (fun x : ℂ => 1 - x) w ≠ 0; rw [deriv_const_sub]; simp)).symm
    _ = analyticOrderAt (e * completedLFunction χ⁻¹) w := analyticOrderAt_congr hev
    _ = analyticOrderAt (completedLFunction χ⁻¹) w := by
        simp only [analyticOrderAt_mul hean ((differentiable_completedLFunction hχ1').analyticAt w),
          hean.analyticOrderAt_eq_zero.mpr hene, zero_add]
    _ = analyticOrderAt (χ⁻¹).LFunction w := hLΛ χ⁻¹ hχ1' h0

/-! ### 5. The LSeam fields -/

/-- multiplicity invariance under `ρ ↦ 1 − ρ̄`. -/
theorem L_mult_reflect (hq : 1 < q) (hprim : χ.IsPrimitive) :
    ∀ ρ, IsNontrivialZeroL χ ρ → zeroMultL χ (reflect ρ) = zeroMultL χ ρ := by
  rintro ρ ⟨_, h0, h1⟩
  unfold zeroMultL
  rw [show reflect ρ = 1 - conj ρ from rfl,
    analyticOrderAt_LFunction_one_sub hq hprim (by rwa [Complex.conj_re]) (by rwa [Complex.conj_re]),
    analyticOrderAt_LFunction_conj (χ := χ⁻¹) (inv_ne_one (ne_one_of_primitive hq hprim)) ρ, inv_inv]

/-- zero-set invariance under `ρ ↦ 1 − ρ̄`. -/
theorem L_reflect_zero (hq : 1 < q) (hprim : χ.IsPrimitive) :
    ∀ ρ, IsNontrivialZeroL χ ρ → IsNontrivialZeroL χ (reflect ρ) := by
  rintro ρ ⟨hzero, h0, h1⟩
  have hχ1 := ne_one_of_primitive hq hprim
  refine ⟨?_, by simp [Zeta23.reflect]; linarith, by simp [Zeta23.reflect]; linarith⟩
  have hLconj : (χ⁻¹).LFunction (conj ρ) = 0 := by
    have := LFunction_conj (inv_ne_one hχ1) ρ; rw [inv_inv] at this; rw [this, hzero, map_zero]
  have hΛ : completedLFunction χ⁻¹ (conj ρ) = 0 := by
    rw [(completed_eq_gamma_mul_L (χ := χ⁻¹) hq (by simpa using h0)).self_of_nhds, Pi.mul_apply, hLconj, mul_zero]
  have hFE := hprim.completedLFunction_one_sub (conj ρ); rw [hΛ, mul_zero] at hFE
  have hre : 0 < (1 - conj ρ).re := by simp; linarith
  have hγL := (completed_eq_gamma_mul_L (χ := χ) hq hre).self_of_nhds; rw [hFE, Pi.mul_apply] at hγL
  exact (mul_eq_zero.mp hγL.symm).resolve_left (gammaFactor_analyticAt (χ := χ) hre).2

/-- H-fin for L(s,χ). -/
theorem LSeam_one_le_mult (hq : 1 < q) (hprim : χ.IsPrimitive) :
    ∀ ρ, IsNontrivialZeroL χ ρ → 1 ≤ zeroMultL χ ρ := fun ρ h => by
  have hχ1 := ne_one_of_primitive hq hprim
  have hne0 := (LFunction_analyticOnNhd hχ1 ρ (mem_univ ρ)).analyticOrderAt_ne_zero.mpr h.1
  have hnetop : analyticOrderAt χ.LFunction ρ ≠ ⊤ :=
    (LFunction_analyticOnNhd hχ1).analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ (2 : ℂ)) (mem_univ ρ) <| by
        rw [(LFunction_analyticOnNhd hχ1 2 (mem_univ _)).analyticOrderAt_eq_zero.mpr (LFunction_two_ne_zero hχ1)]
        exact ENat.zero_ne_top
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnetop
  unfold zeroMultL; rw [← hn] at hne0 ⊢; simp only [ENat.toNat_natCast, ne_eq, Nat.cast_eq_zero] at hne0 ⊢; omega

/-- local finiteness of the zeros of L(·,χ) in ordinate windows. -/
theorem LSeam_finite_window (hq : 1 < q) (hprim : χ.IsPrimitive) (T₁ T₂ : ℝ) :
    ({ρ | IsNontrivialZeroL χ ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite := by
  have hχ1 := ne_one_of_primitive hq hprim
  rcases (LFunction_analyticOnNhd hχ1).eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with hzero | hcod
  · exact absurd (hzero (mem_univ (2 : ℂ))) (LFunction_two_ne_zero hχ1)
  · rw [Filter.Eventually, codiscreteWithin_iff_locallyFiniteComplementWithin] at hcod
    have hloc : ∀ z : ℂ, ∃ t ∈ 𝓝 z, (t ∩ {ρ : ℂ | χ.LFunction ρ = 0}).Finite := fun z => by
      obtain ⟨t, ht, hfin⟩ := hcod z (mem_univ z)
      exact ⟨t, ht, hfin.subset fun s ⟨hst, hs0⟩ => ⟨hst, mem_univ s, by simpa using hs0⟩⟩
    choose t ht hfin using hloc
    obtain ⟨I, -, hcover⟩ := (isCompact_Icc.reProdIm isCompact_Icc : IsCompact ((Icc (0 : ℝ) 1) ×ℂ (Icc T₁ T₂))).elim_nhds_subcover t (fun z _ => ht z)
    refine (I.finite_toSet.biUnion fun z _ => hfin z).subset fun ρ ⟨hρ, hT₁, hT₂⟩ => ?_
    obtain ⟨z, hzI, hρz⟩ := mem_iUnion₂.mp (hcover ⟨⟨hρ.2.1.le, hρ.2.2.le⟩, ⟨hT₁.le, hT₂⟩⟩)
    exact mem_iUnion₂.mpr ⟨z, hzI, hρz, hρ.1⟩

/-- **The seam, discharged**: a primitive χ mod q > 1 satisfies all four LSeam obligations. -/
theorem LSeam_of (hq : 1 < q) (hprim : χ.IsPrimitive) : LSeam χ :=
  ⟨LSeam_one_le_mult hq hprim, L_reflect_zero hq hprim, L_mult_reflect hq hprim,
    LSeam_finite_window hq hprim⟩

end ThmE
end Zeta23
