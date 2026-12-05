/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/PrimeSideChi.lean — §5-χ prime-side theorems for Dirichlet L-functions L(s,χ),
dispatched via the unified `PrimeSide` generic engines (`gamma_*`, `prop_trace_generic`,
`lem_ends_nu`, `Mform_add_*`).
-/
import Zeta23.PrimeSideA
import Zeta23.ThmE.Hypotheses

open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction

noncomputable section

namespace Zeta23
namespace ThmE

open Zeta23.PrimeSide

/-! ## Definitions: the χ-analogues of GentryA / trGtA / trGt2A / MtotalA -/

variable (κ q : ℕ) (c : ℕ → ℂ)

/-- `G_{kl}` for L(s,χ), abstract-taper form (mirror of `GentryA` with `ν_{X,χ}`). -/
def GentryChiA (p : Setting) (F : LocalFun) (k l : ℤ) : ℝ :=
  ∫ τ : ℝ, F.phiHat (τ - p.tau k) * F.phiHat (τ - p.tau l) * nuXc κ q c p.X τ

/-- `tr G̃` for L(s,χ) (abstract). -/
def trGtChiA (p : Setting) (F : LocalFun) : ℝ :=
  (p.L)⁻¹ * ∑ k : Fin p.d, GentryChiA κ q c p F k k

/-- `tr G̃²` for L(s,χ) (abstract). -/
def trGt2ChiA (p : Setting) (F : LocalFun) : ℝ :=
  (p.L)⁻¹ ^ 2 * ∑ k : Fin p.d, ∑ l : Fin p.d, GentryChiA κ q c p F k l ^ 2

/-- `𝓜` for L(s,χ): the bilinear form of [eq:Mdef] with `ν_{X,χ}` in both slots. -/
def MtotalChiA (p : Setting) (F : LocalFun) : ℝ :=
  Mform F.Phi p.T (nuXc κ q c p.X) (nuXc κ q c p.X)

/-- Re-export of the complex geometric-sum bound for downstream consumers. -/
abbrev abs_sin_mul_norm_geom_le := PrimeSide.abs_sin_mul_norm_geom_le

/-! ## Bridge `PXc c X = PcDir X (fun n => -(Λ n : ℂ) * c n)` -/

lemma PXc_eq_PcDir (c : ℕ → ℂ) (X : ℝ) :
    PXc c X = PcDir X (fun n => -((Λ n : ℝ) : ℂ) * c n) := by
  funext τ
  rw [PXc_eq_sum_cos_sin, PcDir, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
  rw [Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow]
  have hre : (-((Λ n : ℝ) : ℂ) * c n).re = -(Λ n : ℝ) * (c n).re := by simp
  have him : (-((Λ n : ℝ) : ℂ) * c n).im = -(Λ n : ℝ) * (c n).im := by simp
  rw [hre, him]; field_simp; ring

lemma PXc_continuous (_hX : 0 < X) : Continuous (PXc c X) := by
  rw [PXc_eq_PcDir]; exact PcDir_continuous X _

/-! ## Regime bounds for `μ_χ` and `P_{X,χ}` -/

variable {cϱ lam : ℝ}

lemma muq_abs_le (hΓq : GammaFactsChi κ q) (hq : 1 ≤ q) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ p : Setting, T₀ ≤ p.T →
      ∀ τ ∈ Set.Icc p.T (2 * p.T), |muq κ q τ| ≤ C * Zeta23.l p.T :=
  gamma_abs_le hΓq (by exact_mod_cast hq)

lemma muq_increment_bound {κ q : ℕ} (hΓq : GammaFactsChi κ q) (hq : 1 ≤ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 2 ≤ t → ∀ r : ℝ,
      |muq κ q (t + r) - muq κ q t| ≤ K * (|r| + r ^ 2) / t := by
  obtain ⟨K, hK0, hK⟩ := gamma_increment_bound hΓq (by exact_mod_cast hq)
  refine ⟨max K 10, le_max_of_le_right (by norm_num), fun t ht r => (hK t ht r).trans ?_⟩
  have ht0 : 0 < t := by linarith
  gcongr
  nlinarith [le_max_left K 10, le_max_right K 10, abs_nonneg r, sq_nonneg r]

lemma PXc_abs_le {q : ℕ} {c : ℕ → ℂ} (hcheb : ChebyshevMertens) (hc : CoeffOK q c) :
    ∃ x₀ : ℝ, ∀ X : ℝ, x₀ ≤ X → ∀ τ : ℝ, |PXc c X τ| ≤ Real.sqrt X := by
  obtain ⟨x₀, hx₀⟩ := hcheb.cheb1b
  refine ⟨x₀, fun X hX τ => ?_⟩
  rw [PXc_eq_PcDir]
  refine (PcDir_abs_le X _ τ).trans ?_
  have hsum : ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, ‖-((Λ n : ℝ) : ℂ) * c n‖ / Real.sqrt n ≤ 3 * Real.sqrt X := by
    refine (Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)).trans (hx₀ X hX)
    calc ‖-((Λ n : ℝ) : ℂ) * c n‖ = Λ n * ‖c n‖ := by
          simp [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ ≤ Λ n * 1 := mul_le_mul_of_nonneg_left (hc.norm_le n) ArithmeticFunction.vonMangoldt_nonneg
      _ = Λ n := mul_one _
  calc (1 / Real.pi) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, ‖-((Λ n : ℝ) : ℂ) * c n‖ / Real.sqrt n
      ≤ (1 / Real.pi) * (3 * Real.sqrt X) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (3 / Real.pi) * Real.sqrt X := by ring
    _ ≤ 1 * Real.sqrt X := mul_le_mul_of_nonneg_right ((div_le_one Real.pi_pos).2 Real.pi_gt_three.le)
        (Real.sqrt_nonneg _)
    _ = Real.sqrt X := one_mul _

/-! ## `[prop:trace]` for L(s,χ) -/

theorem prop_trace_chi {κ q : ℕ} {c : ℕ → ℂ}
    (hΓq : GammaFactsChi κ q) (hcheb : ChebyshevMertens)
    (hc : CoeffOK q c) (hlam : 0 < lam ∧ lam ≤ 1) (A : ℝ) (hq : 1 ≤ q) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F => ∀ N : ℝ,
      |N - p.T / (2 * π) * ell1q q p.T| ≤ A * Real.log p.T →
      |trGtChiA κ q c p F - F.a * p.L * N| ≤ C * (p.L * Real.sqrt p.X)) := by
  let A' : ℝ := |A| * (1 + Real.log (2 * π))
  obtain ⟨C₀, T₀, hC₀⟩ := prop_trace_generic cϱ lam hΓq (by exact_mod_cast hq) hlam 0 A'
  obtain ⟨x₀, hx₀⟩ := hcheb.cheb1b
  refine ⟨4 * max C₀ 0, max T₀ (2 * π * Real.exp (|x₀| / lam)), fun p F hplam hT hF N hN => ?_⟩
  let c' : ℕ → ℂ := fun n => -((Λ n : ℝ) : ℂ) * c n
  have hnu : ∀ τ, nuXc κ q c p.X τ = muq κ q τ + 0 * Zeta23.PiX p.X τ + PcDir p.X c' τ := fun τ => by
    simp [nuXc, PXc_eq_PcDir, c']
  have hS₁ : ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c' n‖ / Real.sqrt n ≤ 3 * Real.sqrt p.X := by
    have hX : x₀ ≤ p.X := Setting.le_X_of_T (hplam ▸ hlam.1) (by rw [hplam]; exact (le_max_right _ _).trans hT)
    refine (Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)).trans (hx₀ p.X hX)
    calc ‖c' n‖ = Λ n * ‖c n‖ := by simp [c', abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ ≤ Λ n * 1 := mul_le_mul_of_nonneg_left (hc.norm_le n) ArithmeticFunction.vonMangoldt_nonneg
      _ = Λ n := mul_one _
  have hN' : |N - p.T * ell1q q p.T / (2 * π)| ≤ A' * Zeta23.l p.T := by
    have hTpos : 0 < p.T := lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans hT)
    have hl1 : 1 ≤ p.l := hF.one_le_l
    have hlog_eq : p.l = Real.log p.T - Real.log (2 * π) :=
      Real.log_div hTpos.ne' (by positivity)
    have hlog2pi : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
    have hlog : Real.log p.T ≤ (1 + Real.log (2 * π)) * p.l := by nlinarith
    have hlogT_nn : 0 ≤ Real.log p.T := by linarith
    calc |N - p.T * ell1q q p.T / (2 * π)|
        = |N - p.T / (2 * π) * ell1q q p.T| := by ring_nf
      _ ≤ A * Real.log p.T := hN
      _ ≤ |A| * Real.log p.T := mul_le_mul_of_nonneg_right (le_abs_self A) hlogT_nn
      _ ≤ |A| * ((1 + Real.log (2 * π)) * p.l) := mul_le_mul_of_nonneg_left hlog (abs_nonneg A)
      _ = A' * Zeta23.l p.T := by simp [A', Setting.l]; ring
  have h := hC₀ p F c' hplam ((le_max_left _ _).trans hT) hF (by simp [c']) N hN'
  have heq : trGtChiA κ q c p F = (p.L)⁻¹ * (∑ k : Fin p.d, ∫ τ, F.phiHat (τ - p.tau k)
      * F.phiHat (τ - p.tau k) * (muq κ q τ + 0 * Zeta23.PiX p.X τ + PcDir p.X c' τ)) := by
    simp only [trGtChiA, GentryChiA, hnu]
  rw [heq]
  refine h.trans ?_
  have hL := hF.L_pos
  have h1 : p.L * Real.sqrt p.X + p.L * ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c' n‖ / Real.sqrt n
      ≤ 4 * (p.L * Real.sqrt p.X) := by nlinarith [mul_le_mul_of_nonneg_left hS₁ hL.le]
  calc C₀ * (p.L * Real.sqrt p.X + p.L * ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c' n‖ / Real.sqrt n)
      ≤ max C₀ 0 * (p.L * Real.sqrt p.X + p.L * ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c' n‖ / Real.sqrt n) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C₀ 0 * (4 * (p.L * Real.sqrt p.X)) := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
    _ = 4 * max C₀ 0 * (p.L * Real.sqrt p.X) := by ring

/-! ## `[eq:Msplit]` for L(s,χ) -/

theorem eq_Msplit_chi {κ q : ℕ} {c : ℕ → ℂ}
    (hΓq : GammaFactsChi κ q) (_hc : CoeffOK q c) (_hlam : 0 < lam ∧ lam ≤ 1) :
    EventuallyAtCore cϱ lam (fun p F =>
      MtotalChiA κ q c p F
        = Mform F.Phi p.T (muq κ q) (muq κ q)
          + Mform F.Phi p.T (PXc c p.X) (PXc c p.X)
          + 2 * Mform F.Phi p.T (muq κ q) (PXc c p.X)) := by
  refine ⟨0, fun p F _ _ hF => ?_⟩
  have hΦ := hF.Phi_contDiff.continuous
  have hμ := hΓq.smooth.continuous
  have hP := PXc_continuous c p.X_pos
  have hnu : nuXc κ q c p.X = muq κ q + PXc c p.X := rfl
  dsimp only [MtotalChiA]
  rw [hnu, Mform_add_left hΦ hμ hP (hμ.add hP),
    Mform_add_right hΦ hμ hP hμ, Mform_add_right hΦ hμ hP hP,
    Mform_comm hF.Phi_even (PXc c p.X) (muq κ q)]
  ring

/-! ## `[lem:ends]` for L(s,χ) -/

theorem lem_ends_chi {κ q : ℕ} {c : ℕ → ℂ}
    (hΓq : GammaFactsChi κ q) (hcheb : ChebyshevMertens) (hc : CoeffOK q c)
    (hlam : 0 < lam ∧ lam ≤ 1) (hq : 1 ≤ q) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F =>
      |trGt2ChiA κ q c p F - MtotalChiA κ q c p F|
        ≤ C * (p.L * Zeta23.l p.T * Real.log (Zeta23.l p.T) * (Zeta23.l p.T ^ 2 + p.X))) := by
  obtain ⟨Ce, Te, he⟩ := lem_ends_nu cϱ lam
  obtain ⟨C₀, Tμ, hC₀1, hμ⟩ := gamma_nuBound hΓq (by exact_mod_cast hq)
  obtain ⟨x₀, hx₀⟩ := PXc_abs_le hcheb hc
  refine ⟨2 * |Ce| * C₀ ^ 2, max (max Te Tμ) (2 * π * Real.exp (|x₀| / lam)),
    fun p F hplam hT hF => ?_⟩
  have hTe : Te ≤ p.T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hTμ : Tμ ≤ p.T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hX : x₀ ≤ p.X := Setting.le_X_of_T (hplam ▸ hlam.1) (by rw [hplam]; exact (le_max_right _ _).trans hT)
  set B := C₀ * p.l + Real.sqrt p.X
  have hν : NuBound p B (nuXc κ q c p.X) := fun τ => by
    calc |muq κ q τ + PXc c p.X τ| ≤ |muq κ q τ| + |PXc c p.X τ| := abs_add_le _ _
      _ ≤ (C₀ * p.l + max (Real.log (|τ| / (4 * p.T))) 0) + Real.sqrt p.X :=
          add_le_add (hμ p hTμ τ) (hx₀ p.X hX τ)
      _ = B + max (Real.log (|τ| / (4 * p.T))) 0 := by ring
  have hl1 : 1 ≤ p.l := hF.one_le_l
  have hBl : p.l ≤ B := by nlinarith [Real.sqrt_nonneg p.X]
  have hcont : Continuous (nuXc κ q c p.X) := hΓq.smooth.continuous.add (PXc_continuous c p.X_pos)
  have h := he p F B (nuXc κ q c p.X) hplam hTe hF hcont hν hBl
  have hB2 : B ^ 2 ≤ 2 * C₀ ^ 2 * (p.l ^ 2 + p.X) := by
    have hs : Real.sqrt p.X ^ 2 = p.X := Real.sq_sqrt p.X_pos.le
    nlinarith [sq_nonneg (C₀ * p.l - Real.sqrt p.X),
      mul_nonneg (show (0 : ℝ) ≤ C₀ ^ 2 - 1 by nlinarith) p.X_pos.le]
  have hnn : 0 ≤ p.L * p.l * Real.log p.l := by
    have := hF.L_pos; have := Real.log_nonneg hl1; positivity
  have heq : trGt2ChiA κ q c p F - MtotalChiA κ q c p F
      = (p.L)⁻¹ ^ 2 * ∑ k : Fin p.d, ∑ l : Fin p.d, GentryNu (nuXc κ q c p.X) p F k l ^ 2
        - MtotalNu (nuXc κ q c p.X) p F := rfl
  dsimp only; rw [heq]
  refine h.trans ?_
  calc Ce * (p.L * p.l * Real.log p.l * B ^ 2)
      ≤ |Ce| * (p.L * p.l * Real.log p.l * B ^ 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |Ce| * (p.L * p.l * Real.log p.l * (2 * C₀ ^ 2 * (p.l ^ 2 + p.X))) := by gcongr
    _ = 2 * |Ce| * C₀ ^ 2 * (p.L * Zeta23.l p.T * Real.log (Zeta23.l p.T)
          * (Zeta23.l p.T ^ 2 + p.X)) := by ring

end ThmE
end Zeta23
