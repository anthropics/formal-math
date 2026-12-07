/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/GammaSideChi.lean — the Γ/conductor side of the folded contour
for L(s,χ) is EXACTLY ∫ μ_χ:
  (1/π)·Im ∫_L logDeriv(arch) = ∫_{T₁}^{T₂} μ_χ(t) dt,   arch(s) := q^{s/2} · Γℝ(s + κ),
where κ ∈ {0,1} is the parity (gammaFactor χ s = Γℝ(s + κ) by Even/Odd.gammaFactor_def), because
logDeriv arch = (log q)/2 + logDeriv Γℝ(·+κ) is holomorphic on Re s > 0 and on the critical line
  Re[(log q)/2 − (log π)/2 + ψ(¼ + κ/2 + it/2)/2] = π·μ_χ(t)   (μ_χ = Zeta23.ThmE.muq κ q).
This is the analogue of Zeta23/RvM/GammaSide.lean for L(s,χ).
-/
import Zeta23.ThmE.Hypotheses
import Zeta23.RvM.GammaSide
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

open Complex MeasureTheory Set Zeta23.RvM
open scoped Interval

noncomputable section

namespace Zeta23
namespace ThmE

variable (q κ : ℕ) [NeZero q]

/-- the archimedean factor carrying the conductor: arch(s) := q^{s/2}·Γℝ(s+κ). -/
def archChi (s : ℂ) : ℂ := (q : ℂ) ^ (s / 2) * Complex.Gammaℝ (s + κ)

lemma q_cpow_ne_zero (s : ℂ) : (q : ℂ) ^ (s / 2) ≠ 0 := by
  simp [Complex.cpow_eq_zero_iff, NeZero.ne q]

lemma archChi_differentiableOn : DifferentiableOn ℂ (archChi q κ) rightHalfPlane := by
  unfold archChi; simpa only [Complex.ofReal_natCast] using
    RvM.arch_differentiableOn (Nat.cast_pos.mpr (NeZero.pos q)) (Nat.cast_nonneg κ)

lemma archChi_ne_zero {s : ℂ} (hs : 0 < s.re) : archChi q κ s ≠ 0 := by
  simpa only [archChi, Complex.ofReal_natCast] using
    RvM.arch_ne_zero (Nat.cast_pos.mpr (NeZero.pos q)) (Nat.cast_nonneg κ) hs

lemma logDeriv_archChi_differentiableOn :
    DifferentiableOn ℂ (logDeriv (archChi q κ)) rightHalfPlane := by
  unfold archChi; simpa only [Complex.ofReal_natCast] using
    RvM.logDeriv_arch_differentiableOn (Nat.cast_pos.mpr (NeZero.pos q)) (Nat.cast_nonneg κ)

/-- logDeriv arch(s) = (log q)/2 + (−(log π)/2 + ψ((s+κ)/2)/2) on Re s > 0. -/
theorem logDeriv_archChi {s : ℂ} (hs : 0 < s.re) :
    logDeriv (archChi q κ) s = (Real.log q : ℂ) / 2 +
      (-(Real.log Real.pi : ℂ) / 2 + (1/2 : ℂ) * Complex.digamma ((s + κ) / 2)) := by
  unfold archChi; simpa only [Complex.ofReal_natCast] using
    RvM.logDeriv_arch (Nat.cast_pos.mpr (NeZero.pos q)) (Nat.cast_nonneg κ) hs

/-- Re logDeriv arch(½+it) = π·μ_χ(t). -/
theorem re_logDeriv_archChi_half (t : ℝ) :
    (logDeriv (archChi q κ) (1/2 + t * I)).re = Real.pi * muq κ q t := by
  have h := RvM.re_logDeriv_arch_half (Nat.cast_pos.mpr (NeZero.pos q)) (Nat.cast_nonneg κ) t
  simp only [Complex.ofReal_natCast] at h
  change (logDeriv (fun s : ℂ => (q : ℂ) ^ (s / 2) * Complex.Gammaℝ (s + κ)) (1 / 2 + t * I)).re = _
  rw [h, muq]; field_simp [Real.pi_ne_zero]

/-- the Γ/conductor-side contour identity: for 0 < T₁, T₂,
(1/π)·Im(halfContour (logDeriv arch) T₁ T₂) = ∫_{T₁}^{T₂} μ_χ. -/
theorem gammaSideChi {T₁ T₂ : ℝ} (_h0 : 0 < T₁) (_h0' : 0 < T₂) :
    (1 / Real.pi) * (RvM.halfContour (logDeriv (archChi q κ)) T₁ T₂).im =
      ∫ t in T₁..T₂, muq κ q t := by
  rw [RvM.halfContour_im_eq_integral_re_half (logDeriv_archChi_differentiableOn q κ)]
  simp_rw [re_logDeriv_archChi_half]; rw [intervalIntegral.integral_const_mul]; field_simp

end ThmE
end Zeta23
