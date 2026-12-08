/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Part of the Zeta23 formalization of
  "More than two thirds of the zeros of the Riemann zeta function lie on the critical line".
-/
import Zeta23.PrimeSideA.MuMu
import Zeta23.PrimeSideA.CrossMuP
import Zeta23.PrimeSideA.Ends

/-!
# Prime side, part A — paper §5 [sec:prime]:  [prop:trace], [lem:ends], [eq:Msplit], [prop:mumu], [prop:cross]

Seam with `PrimeSideB.lean` ([prop:PP], [thm:traces]): see the header of
`Zeta23/PrimeSideA/Defs.lean`.  Everything here is ζ-free: the zeros never
appear in §5 ("In this section the zeros play no role", §5); `N(T,2T)` enters [prop:trace]
only through [eq:muints] + [eq:RvM], which we take as hypotheses on an abstract real `N`.

## Shape of the results
All error terms are explicit inequalities, uniform in `T`:
  `∃ C, EventuallyAt cϱ lam (fun p F => |lhs p F − main p F| ≤ C * err p)`
where `EventuallyAt cϱ lam P` means: there is `T₀` such that `P p F` holds for every parameter set
`p` with `p.lam = lam`, `T₀ ≤ p.T` and every taper datum `F` satisfying `LocalHyps cϱ p F`.
So `C` and `T₀` may depend on `c_ϱ`, on the constants inside H-Γ/H-cheb, and on `λ` — the paper
has `C` depending on ϱ only and `T₀ = T₀(λ)` (§5.5); ours is the (weaker, sufficient at fixed λ)
reading.  This is a deviation from the paper.

## Hypotheses consumed (all proved elsewhere in the repository; none is a Lean axiom)
* `Zeta23.GammaFacts` (H-Γ [eq:mufacts]+[eq:muints]) and `Zeta23.ChebyshevMertens` (H-cheb
  [lem:cheb]) — Zeta23/Hypotheses.lean, verbatim (fields of `PaperInputs`).
* `LocalHyps cϱ p F` — taper/test-family facts [eq:psidef], [eq:abdef], [eq:gbounds], [eq:Phi2FT],
                      `∫φ̂² = 2πaL`, `Φ(0) = aL`, `∫Φ² = 2πbL`;
                      [lem:poisson] (★); [eq:PiPfacts] for Π_X;
                      parameter regime [eq:wrange], `0<λ≤1`.
-/

noncomputable section

open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction

namespace Zeta23
namespace PrimeSide

section Results

variable (cϱ lam : ℝ)
/-! ## [prop:trace]  (§5.2) — unified generic engine for `ν = u + cΠ·Π_X + P_c` -/

private lemma trace_u_grid_bound {cϱ : ℝ} {p : Setting} {F : LocalFun} {u : ℝ → ℝ} {q : ℝ} {e1 : ℝ → ℝ}
    (hΓ : GammaFactsFor u (fun τ => q * |τ| / (2 * π)) e1) (hq : 1 ≤ q)
    (hF : LocalHypsCore cϱ p F) (hT4 : 4 ≤ p.T)
    {K Cμ : ℝ} (hK0 : 0 ≤ K) (hCμ : 0 < Cμ)
    (hK : ∀ t : ℝ, 2 ≤ t → ∀ r : ℝ, |u (t + r) - u t| ≤ (K * |r| + 10 * r ^ 2) / t)
    (hu2T : |u (2 * p.T)| ≤ Cμ * p.l) (hu_nn : ∀ x, p.T - p.h ≤ x → 0 ≤ u x) :
    |(∑ k ∈ Finset.range p.d, ∫ r, F.phiHat r ^ 2 * u (p.tau k + r))
        - F.a * p.L ^ 2 * ∫ τ in p.T..(2 * p.T), u τ|
      ≤ p.L * (K * (∫ r, F.phiHat r ^ 2 * |r|) + 10 * (∫ r, F.phiHat r ^ 2 * r ^ 2))
        + 4 * π * Cμ * p.L * p.l := by
  have hT0 : 0 < p.T := by linarith
  have hL := hF.L_pos; have ha0 := hF.a_pos.le; have ha1 := hF.a_le_one
  have hh0 : 0 < p.h := by simp only [Setting.h]; positivity
  have hh1 : p.h ≤ 1 := by simp only [Setting.h]; rw [div_le_one hL]; linarith [Real.pi_lt_four, hF.eight_le_L]
  set I₁ := ∫ r, F.phiHat r ^ 2 * |r|; set I₂ := ∫ r, F.phiHat r ^ 2 * r ^ 2
  have hI₁0 : 0 ≤ I₁ := integral_nonneg fun _ => by positivity
  have hI₂0 : 0 ≤ I₂ := integral_nonneg fun _ => by positivity
  have h1 : |(∑ k ∈ Finset.range p.d, ∫ r, F.phiHat r ^ 2 * u (p.tau k + r))
      - 2 * π * F.a * p.L * ∑ k ∈ Finset.range p.d, u (p.tau k)| ≤ p.L * (K * I₁ + 10 * I₂) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hd : (p.d : ℝ) ≤ p.L * p.T :=
      (p.d_le (by positivity)).trans (div_le_self (by positivity) (by linarith [Real.pi_gt_three]))
    refine ((Finset.abs_sum_le_sum_abs _ _).trans <|
      Finset.sum_le_sum (g := fun _ => (K * I₁ + 10 * I₂) / p.T) fun k hk =>
        (gamma_part_bound hΓ hq hF.toCoreW hK (by linarith [(p.tau_mem hL hT0.le hk).1])).trans
          (div_le_div_of_nonneg_left (by positivity) hT0 (p.tau_mem hL hT0.le hk).1)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ hT0]
    exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq (by ring)
  have h2 : |2 * π * F.a * p.L * ∑ k ∈ Finset.range p.d, u (p.tau k)
      - F.a * p.L ^ 2 * ∫ τ in p.T..(2 * p.T), u τ| ≤ 4 * π * Cμ * p.L * p.l := by
    have hR := riemann_sum_monotone (μ := u) (T := p.T) hh0 (by linarith)
      (hΓ.monotoneOn.mono fun x hx => by simp only [Set.mem_Ici] at hx ⊢; linarith) hu_nn
    rw [← p.d_eq_floor hL] at hR
    rw [Finset.sum_congr rfl fun k _ => congrArg u (Setting.tau_natCast p k),
      show 2 * π * F.a * p.L * ∑ k ∈ Finset.range p.d, u (p.T + k * p.h)
          - F.a * p.L ^ 2 * ∫ τ in p.T..(2 * p.T), u τ
        = F.a * p.L ^ 2 * (p.h * ∑ k ∈ Finset.range p.d, u (p.T + k * p.h)
            - ∫ τ in p.T..(2 * p.T), u τ) by simp only [Setting.h]; field_simp,
      abs_mul, abs_of_nonneg (by positivity)]
    have hu2T' : u (2 * p.T) ≤ Cμ * p.l := (le_abs_self _).trans hu2T
    have hu2T0 : 0 ≤ u (2 * p.T) := hu_nn _ (by linarith)
    exact ((mul_le_mul_of_nonneg_left hR (by positivity)).trans
      (by gcongr : F.a * p.L ^ 2 * (2 * p.h * u (2 * p.T)) ≤ 1 * p.L ^ 2 * (2 * p.h * (Cμ * p.l)))).trans_eq
      (by simp only [Setting.h]; field_simp; ring)
  exact (abs_sub_le _ (2 * π * F.a * p.L * ∑ k ∈ Finset.range p.d, u (p.tau k)) _).trans (add_le_add h1 h2)

private lemma trace_Pi_grid_bound {cϱ : ℝ} {p : Setting} {F : LocalFun}
    (hF : LocalHypsCore cϱ p F) (hT4 : 4 ≤ p.T) :
    |∑ k ∈ Finset.range p.d, ∫ r, F.phiHat r ^ 2 * Zeta23.PiX p.X (p.tau k + r)|
      ≤ p.L * ((6 * Real.sqrt p.X) * (2 * π * p.L)
          + (12 * Real.sqrt p.X) * (∫ r, F.phiHat r ^ 2 * r ^ 2)) := by
  have hT0 : 0 < p.T := by linarith
  have hL := hF.L_pos; have ha0 := hF.a_pos.le; have ha1 := hF.a_le_one
  set I₂ := ∫ r, F.phiHat r ^ 2 * r ^ 2
  have hI₂0 : 0 ≤ I₂ := integral_nonneg fun _ => by positivity
  have hdT : (p.d : ℝ) / p.T ≤ p.L := (div_le_iff₀ hT0).mpr <|
    (p.d_le (by positivity)).trans (div_le_self (by positivity) (by linarith [Real.pi_gt_three]))
  refine ((Finset.abs_sum_le_sum_abs _ _).trans <|
    Finset.sum_le_sum (g := fun _ => (6 * Real.sqrt p.X / p.T) * (2 * π * p.L) + (12 * Real.sqrt p.X / p.T) * I₂) fun k hk => ?_).trans ?_
  · have ht := (p.tau_mem hL hT0.le hk).1
    exact (Pi_part_bound hF (by linarith)).trans (add_le_add
      (mul_le_mul (div_le_div_of_nonneg_left (by positivity) hT0 ht)
        (by nlinarith [mul_pos Real.pi_pos hL]) (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hT0 (by nlinarith)) hI₂0))
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show p.d * ((6 * Real.sqrt p.X / p.T) * (2 * π * p.L) + (12 * Real.sqrt p.X / p.T) * I₂)
        = (p.d / p.T) * ((6 * Real.sqrt p.X) * (2 * π * p.L) + (12 * Real.sqrt p.X) * I₂) by field_simp]
    gcongr

/-- **Generic `[prop:trace]`, `u`-integral form** for any density
`ν(τ) = u(τ) + cΠ · Π_X(τ) + PcDir X c τ` where `u` satisfies `GammaFactsFor` with conductor `q ≥ 1`
and `c 1 = 0`:
`|L⁻¹ Σ_{k<d} G_kk(ν) - aL ∫_T^{2T} u| ≤ C · (L√X + L · Σ_{n≤X} ‖c n‖ / √n)`. -/
theorem prop_trace_mu_generic {u : ℝ → ℝ} {q : ℝ} {e1 : ℝ → ℝ}
    (hΓ : GammaFactsFor u (fun τ => q * |τ| / (2 * π)) e1) (hq : 1 ≤ q)
    (hlam : 0 < lam ∧ lam ≤ 1) (cPi : ℝ) :
    ∃ C T₀ : ℝ, ∀ (p : Setting) (F : LocalFun) (c : ℕ → ℂ), p.lam = lam → T₀ ≤ p.T →
      LocalHypsCore cϱ p F → c 1 = 0 →
      |(p.L)⁻¹ * (∑ k : Fin p.d, ∫ τ, F.phiHat (τ - p.tau k) * F.phiHat (τ - p.tau k)
          * (u τ + cPi * Zeta23.PiX p.X τ + PcDir p.X c τ))
        - F.a * p.L * ∫ τ in p.T..(2 * p.T), u τ|
      ≤ C * (p.L * Real.sqrt p.X + p.L * ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / Real.sqrt n) := by
  obtain ⟨K, hK0, hK⟩ := gamma_increment_bound hΓ hq
  obtain ⟨Cμ, T₁, hCμ, hT₁⟩ := gamma_abs_le hΓ hq
  obtain ⟨τ₀, _, hτ₀⟩ := gamma_nonneg_eventually hΓ hq
  set C := max (8 * K + 2 * |cϱ| * K + 20 * cϱ ^ 2 + 80
      + 4 * π * Cμ / lam + |cPi| * (160 + 24 * cϱ ^ 2)) (1 / Real.log 2)
  refine ⟨C, max (max T₁ 4) (τ₀ + 1), fun p F c hplam hT hF hc1 => ?_⟩
  have hT₁' : T₁ ≤ p.T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hT4 : 4 ≤ p.T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hTτ : τ₀ + 1 ≤ p.T := (le_max_right _ _).trans hT
  have hT0 : 0 < p.T := by linarith
  have hL := hF.L_pos; have hL8 := hF.eight_le_L
  have hc0 : 0 ≤ cϱ := by linarith [hF.four_le_cϱ]
  have hX1 : 1 ≤ Real.sqrt p.X := by rw [Real.le_sqrt' one_pos, one_pow]; exact Real.one_le_exp hL.le
  have hh1 : p.h ≤ 1 := by simp only [Setting.h]; rw [div_le_one hL]; linarith [Real.pi_lt_four]
  set I₁ := ∫ r, F.phiHat r ^ 2 * |r|; set I₂ := ∫ r, F.phiHat r ^ 2 * r ^ 2
  set Gsum := ∑ k : Fin p.d, ∫ τ, F.phiHat (τ - p.tau k) * F.phiHat (τ - p.tau k)
    * (u τ + cPi * Zeta23.PiX p.X τ + PcDir p.X c τ)
  set Su := ∑ k ∈ Finset.range p.d, ∫ r, F.phiHat r ^ 2 * u (p.tau k + r)
  set SPi := ∑ k ∈ Finset.range p.d, ∫ r, F.phiHat r ^ 2 * Zeta23.PiX p.X (p.tau k + r)
  set SP := ∑ k ∈ Finset.range p.d, ∫ r, F.phiHat r ^ 2 * PcDir p.X c (p.tau k + r)
  have hI₁ : I₁ ≤ 8 + 2 * cϱ * p.L := hF.integral_phiHat_sq_mul_abs_le.trans <| by
    linarith [Real.log_le_self (by have := hF.one_le_w; positivity : 0 ≤ cϱ * p.L / (4 * p.w)),
      div_le_div_of_nonneg_left (by positivity : 0 ≤ cϱ * p.L) (by norm_num : (0 : ℝ) < 4) (by linarith [hF.one_le_w] : 4 ≤ 4 * p.w)]
  have hI₂ : I₂ ≤ 8 + 2 * cϱ ^ 2 := hF.integral_phiHat_sq_mul_sq_le.trans <| by
    linarith [show (cϱ / p.w) ^ 2 ≤ cϱ ^ 2 by rw [div_pow]; exact div_le_self (sq_nonneg _) (by nlinarith [hF.one_le_w])]
  have hdecomp : Gsum = Su + cPi * SPi + SP := by
    dsimp only [Gsum, Su, SPi, SP]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ∫ τ, F.phiHat (τ - p.tau k)
        * F.phiHat (τ - p.tau k) * (u τ + cPi * Zeta23.PiX p.X τ + PcDir p.X c τ)) p.d,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hi1 := gamma_part_integrable hΓ hq hF.toCoreW (t := p.tau k) (by linarith [(p.tau_mem hL hT0.le hk).1])
    have hi2 := (Pi_part_integrable hF (p.tau k)).const_mul cPi
    have hi12 : Integrable (fun r => F.phiHat r ^ 2 * u (p.tau k + r)
        + cPi * (F.phiHat r ^ 2 * Zeta23.PiX p.X (p.tau k + r))) := hi1.add hi2
    rw [← integral_add_right_eq_self _ (p.tau k),
      show (fun r => F.phiHat (r + p.tau k - p.tau k) * F.phiHat (r + p.tau k - p.tau k)
          * (u (r + p.tau k) + cPi * Zeta23.PiX p.X (r + p.tau k) + PcDir p.X c (r + p.tau k)))
        = fun r => (F.phiHat r ^ 2 * u (p.tau k + r) + cPi * (F.phiHat r ^ 2 * Zeta23.PiX p.X (p.tau k + r)))
          + F.phiHat r ^ 2 * PcDir p.X c (p.tau k + r) by
        funext r; rw [add_sub_cancel_right, add_comm r]; ring,
      integral_add hi12 (PcDir_part_integrable hF.toCoreW c (p.tau k)), integral_add hi1 hi2, integral_const_mul]
  set S := p.L * Real.sqrt p.X; set S₁ := ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / Real.sqrt n
  have hS1 : 1 ≤ S := by nlinarith
  have hLS : p.L ≤ S := by nlinarith
  have hS₁0 : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hmain : |Gsum - F.a * p.L ^ 2 * ∫ τ in p.T..(2 * p.T), u τ|
      ≤ p.L * (K * I₁ + 10 * I₂) + 4 * π * Cμ * p.L * p.l
        + |cPi| * (p.L * ((6 * Real.sqrt p.X) * (2 * π * p.L) + (12 * Real.sqrt p.X) * I₂))
        + p.L ^ 2 / Real.log 2 * S₁ := by
    rw [hdecomp, show Su + cPi * SPi + SP - F.a * p.L ^ 2 * ∫ τ in p.T..(2 * p.T), u τ
      = (Su - F.a * p.L ^ 2 * ∫ τ in p.T..(2 * p.T), u τ) + cPi * SPi + SP by ring]
    have h3' := (abs_mul cPi SPi).symm ▸ mul_le_mul_of_nonneg_left (trace_Pi_grid_bound hF hT4) (abs_nonneg cPi)
    exact (abs_add_three _ _ _).trans <| add_le_add (add_le_add
      (trace_u_grid_bound hΓ hq hF hT4 hK0 hCμ hK
        (hT₁ p hT₁' (2 * p.T) ⟨by linarith, le_rfl⟩) (fun x hx => hτ₀ x (by linarith)))
      h3') (sum_PcDir_part_bound hF.toCoreW hc1)
  have t1 : K * I₁ + 10 * I₂ ≤ (8 * K + 2 * |cϱ| * K + 20 * cϱ ^ 2 + 80) * S := by
    rw [abs_of_nonneg hc0]
    nlinarith [mul_le_mul_of_nonneg_left hI₁ hK0, hI₂, le_mul_of_one_le_right (by positivity : 0 ≤ 8 * K) hS1,
      mul_le_mul_of_nonneg_left hLS (by positivity : 0 ≤ 2 * cϱ * K),
      le_mul_of_one_le_right (by positivity : 0 ≤ 20 * cϱ ^ 2) hS1, hS1]
  have t2 : 4 * π * Cμ * p.l ≤ (4 * π * Cμ / lam) * S := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlam.1,
      show 4 * π * Cμ * p.l * lam = 4 * π * Cμ * p.L by rw [← hplam]; simp only [Setting.L]; ring]
    gcongr
  have t3 : (6 * Real.sqrt p.X) * (2 * π * p.L) + (12 * Real.sqrt p.X) * I₂ ≤ (160 + 24 * cϱ ^ 2) * S := by
    have f : (12 * Real.sqrt p.X) * I₂ ≤ 12 * (8 + 2 * cϱ ^ 2) * S :=
      (mul_le_mul_of_nonneg_left hI₂ (by positivity)).trans <| by
        rw [show 12 * Real.sqrt p.X * (8 + 2 * cϱ ^ 2) = 12 * (8 + 2 * cϱ ^ 2) * (1 * Real.sqrt p.X) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) (by positivity)
    nlinarith [f, Real.pi_lt_four, show 0 ≤ S by positivity]
  rw [show (p.L)⁻¹ * Gsum - F.a * p.L * ∫ τ in p.T..(2 * p.T), u τ
      = (p.L)⁻¹ * (Gsum - F.a * p.L ^ 2 * ∫ τ in p.T..(2 * p.T), u τ) by field_simp,
    abs_mul, abs_of_pos (inv_pos.2 hL)]
  refine ((mul_le_mul_of_nonneg_left hmain (inv_nonneg.2 hL.le)).trans_eq <| by
    have : p.L ≠ 0 := hL.ne'; have : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    show _ = (K * I₁ + 10 * I₂) + 4 * π * Cμ * p.l
      + |cPi| * ((6 * Real.sqrt p.X) * (2 * π * p.L) + (12 * Real.sqrt p.X) * I₂) + (1 / Real.log 2) * (p.L * S₁)
    field_simp).trans ?_
  linarith only [t1, t2, mul_le_mul_of_nonneg_left t3 (abs_nonneg cPi),
    mul_le_mul_of_nonneg_right (le_max_left _ _ : _ ≤ C) (by positivity : 0 ≤ S),
    mul_le_mul_of_nonneg_right (le_max_right _ _ : _ ≤ C) (by positivity : 0 ≤ p.L * S₁)]

/-- **Generic `[prop:trace]`, `N`-form** combining `prop_trace_mu_generic` with `hΓ.int_mu` and
`|N - T · e1 T / (2π)| ≤ A · l`. -/
theorem prop_trace_generic {u : ℝ → ℝ} {q : ℝ} {e1 : ℝ → ℝ}
    (hΓ : GammaFactsFor u (fun τ => q * |τ| / (2 * π)) e1) (hq : 1 ≤ q)
    (hlam : 0 < lam ∧ lam ≤ 1) (cPi A : ℝ) :
    ∃ C T₀ : ℝ, ∀ (p : Setting) (F : LocalFun) (c : ℕ → ℂ), p.lam = lam → T₀ ≤ p.T →
      LocalHypsCore cϱ p F → c 1 = 0 → ∀ N : ℝ, |N - p.T * e1 p.T / (2 * π)| ≤ A * p.l →
      |(p.L)⁻¹ * (∑ k : Fin p.d, ∫ τ, F.phiHat (τ - p.tau k) * F.phiHat (τ - p.tau k)
          * (u τ + cPi * Zeta23.PiX p.X τ + PcDir p.X c τ))
        - F.a * p.L * N|
      ≤ C * (p.L * Real.sqrt p.X + p.L * ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / Real.sqrt n) := by
  obtain ⟨C₀, T₀, hC₀⟩ := prop_trace_mu_generic cϱ lam hΓ hq hlam cPi
  obtain ⟨Cμ, T₂, hCμ⟩ := hΓ.int_mu
  refine ⟨max C₀ 0 + |Cμ| + 2 * |A| / lam, max T₀ (max T₂ 1), fun p F c hplam hT hF hc1 N hN => ?_⟩
  have hT2 : T₂ ≤ p.T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hT1 : (1 : ℝ) ≤ p.T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hL := hF.L_pos; have ha0 := hF.a_pos.le; have ha1 := hF.a_le_one
  have hX1 : 1 ≤ Real.sqrt p.X := by rw [Real.le_sqrt' one_pos, one_pow]; exact Real.one_le_exp hL.le
  have hlX : p.l ≤ 2 / lam * Real.sqrt p.X := by
    rw [show Real.sqrt p.X = Real.exp (lam * p.l / 2) by rw [show p.X = Real.exp (p.lam * p.l) from rfl, hplam, ← Real.exp_half],
      div_mul_eq_mul_div, le_div_iff₀ hlam.1]; nlinarith [Real.add_one_le_exp (lam * p.l / 2)]
  set Gsum := (p.L)⁻¹ * ∑ k : Fin p.d, ∫ τ, F.phiHat (τ - p.tau k) * F.phiHat (τ - p.tau k)
    * (u τ + cPi * Zeta23.PiX p.X τ + PcDir p.X c τ)
  set S₁ := ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / Real.sqrt n
  have hS₁0 : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have e2 : |F.a * p.L * ((∫ τ in p.T..(2 * p.T), u τ) - p.T * e1 p.T / (2 * π))| ≤ |Cμ| * (p.L * Real.sqrt p.X) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ F.a * p.L)]
    have h1 : |(∫ τ in p.T..(2 * p.T), u τ) - p.T * e1 p.T / (2 * π)| ≤ |Cμ| :=
      (hCμ p.T hT2).trans <| (div_le_div_of_nonneg_right (le_abs_self _) (by linarith)).trans
        ((div_le_div_of_nonneg_left (abs_nonneg _) one_pos hT1).trans_eq (div_one _))
    exact (by gcongr : F.a * p.L * |(∫ τ in p.T..(2 * p.T), u τ) - p.T * e1 p.T / (2 * π)| ≤ 1 * p.L * |Cμ|).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hX1 hL.le, abs_nonneg Cμ])
  have e3 : |F.a * p.L * (p.T * e1 p.T / (2 * π) - N)| ≤ (2 * |A| / lam) * (p.L * Real.sqrt p.X) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ F.a * p.L), abs_sub_comm]
    have hAl : A * p.l ≤ |A| * (2 / lam * Real.sqrt p.X) :=
      (mul_le_mul_of_nonneg_right (le_abs_self A) (zero_le_one.trans hF.one_le_l)).trans (mul_le_mul_of_nonneg_left hlX (abs_nonneg A))
    calc F.a * p.L * |N - p.T * e1 p.T / (2 * π)| ≤ 1 * p.L * (A * p.l) := by gcongr
      _ ≤ p.L * (|A| * (2 / lam * Real.sqrt p.X)) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hAl hL.le
      _ = 2 * |A| / lam * (p.L * Real.sqrt p.X) := by field_simp
  have h0' : |Gsum - F.a * p.L * ∫ τ in p.T..(2 * p.T), u τ| ≤ max C₀ 0 * (p.L * Real.sqrt p.X + p.L * S₁) :=
    (hC₀ p F c hplam ((le_max_left _ _).trans hT) hF hc1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have htri : |Gsum - F.a * p.L * N| ≤ |Gsum - F.a * p.L * ∫ τ in p.T..(2 * p.T), u τ|
      + |F.a * p.L * ((∫ τ in p.T..(2 * p.T), u τ) - p.T * e1 p.T / (2 * π))|
      + |F.a * p.L * (p.T * e1 p.T / (2 * π) - N)| := by
    rw [show Gsum - F.a * p.L * N = (Gsum - F.a * p.L * ∫ τ in p.T..(2 * p.T), u τ)
      + F.a * p.L * ((∫ τ in p.T..(2 * p.T), u τ) - p.T * e1 p.T / (2 * π))
      + F.a * p.L * (p.T * e1 p.T / (2 * π) - N) by ring]; exact abs_add_three _ _ _
  nlinarith [show 0 ≤ p.L * S₁ by positivity, abs_nonneg Cμ, div_nonneg (mul_nonneg zero_le_two (abs_nonneg A)) hlam.1.le]

/-- **[prop:trace]** (§5.2, verbatim): `tr G̃ = aL·N(T,2T) + O(L√X)`. -/
theorem prop_trace (hΓ : Zeta23.GammaFacts) (hcheb : Zeta23.ChebyshevMertens)
    (hlam : 0 < lam ∧ lam ≤ 1) (A : ℝ) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F => ∀ N : ℝ,
      |N - p.T * p.ell1 / (2 * π)| ≤ A * p.l →
      |trGtA p F - F.a * p.L * N| ≤ C * (p.L * Real.sqrt p.X)) := by
  obtain ⟨C₀, T₀, hC₀⟩ := prop_trace_generic cϱ lam (gammaFacts_toFor hΓ) le_rfl hlam 1 A
  obtain ⟨x₀, hx₀⟩ := hcheb.cheb1b
  refine ⟨4 * max C₀ 0, max T₀ (2 * π * Real.exp (|x₀| / lam)), fun p F hplam hT hF N hN => ?_⟩
  let c : ℕ → ℂ := fun n => -((Λ n : ℝ) : ℂ)
  have hPX : Zeta23.PX p.X = PcDir p.X c := by
    funext τ; simp [PX_eq, PcDir, c, primeRange, acoef, ycoef, div_eq_mul_inv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hS₁ : ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / Real.sqrt n ≤ 3 * Real.sqrt p.X := by
    have hX : x₀ ≤ p.X := Setting.le_X_of_T (hplam ▸ hlam.1) (by rw [hplam]; exact (le_max_right _ _).trans hT)
    simpa [c, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg] using hx₀ p.X hX
  have hL := hF.L_pos
  have h := hC₀ p F c hplam ((le_max_left _ _).trans hT) hF (by simp [c]) N hN
  rw [show trGtA p F = (p.L)⁻¹ * (∑ k : Fin p.d, ∫ τ, F.phiHat (τ - p.tau k) * F.phiHat (τ - p.tau k)
      * (Zeta23.mu τ + 1 * Zeta23.PiX p.X τ + PcDir p.X c τ)) by
    simp only [trGtA, GentryA, Zeta23.nuX, ← hPX, one_mul]]
  refine h.trans <| (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans <|
    (mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hS₁ hL.le] :
      _ ≤ 4 * (p.L * Real.sqrt p.X)) (le_max_right _ _)).trans_eq (by ring)

/-! ## [lem:ends]  (§5.3), with [eq:Kdef], [eq:trG2int], [eq:Kbounds] -/

-- **[lem:ends]** is proved in Zeta23/PrimeSideA/Ends.lean:
-- `Zeta23.PrimeSide.lem_ends` (§5.3) — imported by this module.
#check @lem_ends

/-! ## [eq:Msplit]  (§5.4) -/

/-- **[eq:Msplit]** (§5.4, verbatim):
`𝓜 = 𝓜[μ,μ] + 𝓜[P_X,P_X] + 2𝓜[μ,P_X] + 2𝓜[μ,Π_X] + 2𝓜[P_X,Π_X] + 𝓜[Π_X,Π_X]`,
valid because `𝓜[·,·]` is a symmetric bilinear form (`Φ²` even) and all six densities are
continuous on the compact square `I×I` (so every integral is a genuine Lebesgue integral). -/
theorem eq_Msplit (hΓ : Zeta23.GammaFacts) (p : Setting) (F : LocalFun) (hF : LocalHypsCore cϱ p F) :
    MtotalA p F =
      Mform F.Phi p.T Zeta23.mu Zeta23.mu + Mform F.Phi p.T (Zeta23.PX p.X) (Zeta23.PX p.X)
        + 2 * Mform F.Phi p.T Zeta23.mu (Zeta23.PX p.X) + 2 * Mform F.Phi p.T Zeta23.mu (Zeta23.PiX p.X)
        + 2 * Mform F.Phi p.T (Zeta23.PX p.X) (Zeta23.PiX p.X)
        + Mform F.Phi p.T (Zeta23.PiX p.X) (Zeta23.PiX p.X) :=
  Mform_trinomial hF.Phi_contDiff.continuous hF.Phi_even hΓ.smooth.continuous
    hF.PiX_cont (PX_continuous p.X)

/-! ## [prop:mumu]  (§5.4) -/

/-! **[prop:mumu]**, first form (§5.4, verbatim): `𝓜[μ,μ] = 2πbL ∫_T^{2T} μ² + O(l² log L)`.
(The second form `= (bLTℓ₁²/2π)(1+O(l⁻²)) + O(l² log L)` follows with [eq:muints] and is taken in
PrimeSideB.)  We write `log L` as in the paper; note `log L ≤ log l` since `λ ≤ 1`. -/
-- **[prop:mumu]** is proved in Zeta23/PrimeSideA/MuMu.lean:
-- `Zeta23.PrimeSide.prop_mumu` — imported by this module, so available here under the same name.
#check @prop_mumu

/-! ## [prop:cross]  (§5.4) -/

-- **[prop:cross] (i)** is proved in Zeta23/PrimeSideA/CrossMuP.lean:
-- `Zeta23.PrimeSide.prop_cross_muP` (§5.4: 𝓜[μ,P_X] ≪ l√X) — imported by this module.
#check @prop_cross_muP

private lemma abs_Mform_with_PiX {cϱ : ℝ} {p : Setting} {F : LocalFun} {u : ℝ → ℝ} {M : ℝ}
    (hF : LocalHypsCore cϱ p F) (hT0 : 0 < p.T) (hu : Continuous u)
    (hM : ∀ τ ∈ Set.Icc p.T (2 * p.T), |u τ| ≤ M) (hM0 : 0 ≤ M) :
    |Mform F.Phi p.T u (Zeta23.PiX p.X)| ≤ 6 * π * (M * p.L * Real.sqrt p.X) := by
  have hPhi := hF.integral_Phi_sq_le
  exact ((abs_Mform_le hT0.le hF.Phi_contDiff.continuous hu hF.PiX_cont hF.Phi_sq_integrable hM (hF.PiX_le_on_I hT0)).trans
    (by gcongr : _ ≤ M * (3 * Real.sqrt p.X / p.T) * (p.T * (2 * π * p.L)))).trans_eq (by field_simp; ring)

/-- **[prop:cross] (ii)** (§5.4): `𝓜[μ,Π_X] ≪ l L √X`.  Proof (§5.4): `0<μ≤l` and
`|Π_X| ≤ 3√X/T` on `I`, inserted into the sup-bound: `≤ l·(3√X/T)·T·2πbL ≤ 6π·lL√X`. -/
theorem prop_cross_muPi (hΓ : Zeta23.GammaFacts) (_hcheb : Zeta23.ChebyshevMertens)
    (_hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F =>
      |Mform F.Phi p.T Zeta23.mu (Zeta23.PiX p.X)| ≤ C * (p.l * p.L * Real.sqrt p.X)) := by
  obtain ⟨T₁, hT₁⟩ := mu_abs_le_l hΓ
  exact ⟨6 * π, max T₁ 1, fun p F _ hT hF =>
    abs_Mform_with_PiX hF (by linarith [le_max_right T₁ 1]) hΓ.smooth.continuous
      (hT₁ p ((le_max_left _ _).trans hT)) (zero_le_one.trans hF.one_le_l)⟩

/-- **[prop:cross] (iii)** (§5.4): `𝓜[P_X,Π_X] ≪ L X`.  Proof (§5.4): `|P_X| ≤ √X` (H-cheb) and
`|Π_X| ≤ 3√X/T` on `I`: `≤ √X·(3√X/T)·T·2πbL ≤ 6π·LX`. -/
theorem prop_cross_PPi (_hΓ : Zeta23.GammaFacts) (hcheb : Zeta23.ChebyshevMertens)
    (hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F =>
      |Mform F.Phi p.T (Zeta23.PX p.X) (Zeta23.PiX p.X)| ≤ C * (p.L * p.X)) := by
  obtain ⟨x₀, hx₀⟩ := PX_abs_le hcheb
  refine ⟨6 * π, max (2 * π * Real.exp (|x₀| / lam)) 1, fun p F hplam hT hF => ?_⟩
  have hX : x₀ ≤ p.X := Setting.le_X_of_T (hplam ▸ hlam.1) (by rw [hplam]; exact (le_max_left _ _).trans hT)
  exact (abs_Mform_with_PiX hF (by linarith [le_max_right (2 * π * Real.exp (|x₀| / lam)) 1])
    (PX_continuous p.X) (fun τ _ => hx₀ _ hX τ) (Real.sqrt_nonneg _)).trans_eq
    (by rw [show Real.sqrt p.X * p.L * Real.sqrt p.X = p.L * (Real.sqrt p.X) ^ 2 by ring, Real.sq_sqrt p.X_pos.le])

/-- **[prop:cross] (iv)** (§5.4): `𝓜[Π_X,Π_X] ≪ L X / T`.  Proof (§5.4): `|Π_X| ≤ 3√X/T` on
`I` twice: `≤ (3√X/T)²·T·2πbL ≤ 18π·LX/T`. -/
theorem prop_cross_PiPi (_hΓ : Zeta23.GammaFacts) (_hcheb : Zeta23.ChebyshevMertens)
    (_hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F =>
      |Mform F.Phi p.T (Zeta23.PiX p.X) (Zeta23.PiX p.X)| ≤ C * (p.L * p.X / p.T)) :=
  ⟨18 * π, 1, fun p F _ hT hF =>
    have hT0 : 0 < p.T := by linarith
    (abs_Mform_with_PiX hF hT0 hF.PiX_cont (hF.PiX_le_on_I hT0) (by positivity)).trans_eq <| by
      rw [show 6 * π * (3 * Real.sqrt p.X / p.T * p.L * Real.sqrt p.X)
        = 18 * π * (p.L * (Real.sqrt p.X) ^ 2 / p.T) by ring, Real.sq_sqrt p.X_pos.le]⟩

end Results

/-!
## Contents
Proved in this file:
* eq_Msplit — [eq:Msplit]
* prop_cross_muPi / _PPi / _PiPi — [prop:cross] (ii)(iii)(iv)
* prop_trace_mu, prop_trace — **[prop:trace]** (μ-form and the paper's aL·N(T,2T) + O(L√X) form)
Proved in child files, imported here:
* prop_mumu      — [prop:mumu]     — Zeta23/PrimeSideA/MuMu.lean
* prop_cross_muP — [prop:cross](i) — Zeta23/PrimeSideA/CrossMuP.lean
* lem_ends       — [lem:ends]      — Zeta23/PrimeSideA/Ends.lean
-/

end PrimeSide
end Zeta23
