/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23 — [lem:ends], bound for 𝓔₁ (§5.3).  Statement `calE1_bound` consumed by
Zeta23/PrimeSideA/Ends.lean.

ROUTE.  On I×I: |ν|,|ν'| ≤ B;  |K + K_∞| ≤ 2L² (abs_Kfun_le, abs_Kinf_le);
|K_∞ − K| ≤ (s ρ(τ) + ρ(τ')/s)/2 for every s > 0 (abs_Kinf_sub_Kfun_le), with the choice
s := g(τ')/g(τ), g(τ) := (1 + min(τ−T, 2T−τ))⁻² > 0.  Hence pointwise
  |K²−K_∞²||ν||ν'| ≤ L²B² ( ρ(τ)/g(τ)·g(τ') + g(τ)·ρ(τ')/g(τ') )
and integrating over I×I (product structure):  |𝓔₁| ≤ 2L²B² (∫_I ρ/g)(∫_I g),  ∫_I g ≤ 2.
Pointwise majorant (finite partial sums of the HasSum for ρ, ψ antitone, grid lemma):
  ρ(τ) ≤ W(τ−T) + W(2T−τ) + ψ(τ_d − τ)²,   W(Δ) := ψ(Δ)² + h⁻¹∫_{(Δ,∞)}ψ²,
and 1/g = (1+min(τ−T,2T−τ))² ≤ (1+(τ−T))², (1+(2T−τ))², (1+h+|τ_d−τ|)² respectively, so
  ∫_I ρ/g ≤ 2∫_0^T W(u)(1+u)² du + ∫_ℝ ψ(r)²(2+|r|)² dr ≪ L² + L·l   (split at 1; ψ ≤ L,
  ψ(r) ≤ (c/w)/r², ∫_{(Δ,∞)}ψ² ≤ min(8L, (c/w)²/(3Δ³)), log T ≤ 2l).
Budget: |𝓔₁| ≤ C(c_ϱ)·L²B²(L² + L l) ≤ C·L³B² l (L = λl ≤ l).
-/
import Zeta23.PrimeSideA.EndsCore
import Zeta23.Defs.LeafIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section

open MeasureTheory Real Set Finset
open scoped BigOperators

namespace Zeta23
namespace PrimeSide

variable {cϱ : ℝ} {p : Setting} {F : LocalFun} {ν : ℝ → ℝ} {B : ℝ}

/-! ### Definitions -/

/-- `W(Δ) := ψ(Δ)² + h⁻¹ ∫_{(Δ,∞)} ψ²`. -/
def Wfun (cϱ : ℝ) (p : Setting) (Δ : ℝ) : ℝ :=
  psiA cϱ p Δ ^ 2 + (p.h)⁻¹ * ∫ r in Set.Ioi Δ, psiA cϱ p r ^ 2

/-- distance to the boundary of `I = [T,2T]` (for τ ∈ I): `min(τ−T, 2T−τ)`. -/
def distB (p : Setting) (τ : ℝ) : ℝ := min (τ - p.T) (2 * p.T - τ)

/-- the weight `g(τ) := (1 + min(τ−T,2T−τ))⁻²` (only used for τ ∈ I, where it is in (0,1]). -/
def gwt (p : Setting) (τ : ℝ) : ℝ := ((1 + distB p τ) ^ 2)⁻¹

/-! ### Leaf integrals -/

/-- (Ig) `∫_I g ≤ 2`. -/
theorem setIntegral_gwt_le (hT : 0 < p.T) : ∫ τ in Icc p.T (2 * p.T), gwt p τ ≤ 2 :=
  Zeta23.LeafIntegrals.Ig_core p.T hT

theorem W1a (hF : LocalHypsCoreW cϱ p F) :
    ∫ u in (0 : ℝ)..1, psiA cϱ p u ^ 2 * (1 + u) ^ 2 ≤ 4 * p.L ^ 2 :=
  (intervalIntegral.integral_mono_on zero_le_one
    (hF.psi_sq_integrable.intervalIntegrable.mul_continuousOn (by fun_prop))
    (intervalIntegrable_const : IntervalIntegrable (fun _ => 4 * p.L ^ 2) volume 0 1) fun u hu =>
      (mul_le_mul (pow_le_pow_left₀ (psiA_nonneg_of hF u) (psiA_le_L u) 2)
        (by nlinarith [hu.1, hu.2] : (1 + u) ^ 2 ≤ 4) (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)).trans_eq
    (by simp)

theorem W1b (hF : LocalHypsCoreW cϱ p F) (hT : 1 ≤ p.T) :
    ∫ u in (1 : ℝ)..p.T, psiA cϱ p u ^ 2 * (1 + u) ^ 2 ≤ 4 * (cϱ / p.w) ^ 2 := by
  have hw : 0 < p.w := by linarith [hF.one_le_w]
  have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) p.T := Set.notMem_uIcc_of_lt zero_lt_one (by linarith)
  have hI : ∫ u in (1 : ℝ)..p.T, u ^ (-2 : ℝ) ≤ 1 := by
    rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩)]; norm_num
    rw [Real.rpow_neg_one]; linarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ p.T)]
  refine (intervalIntegral.integral_mono_on hT
    (hF.psi_sq_integrable.intervalIntegrable.mul_continuousOn (by fun_prop))
    ((intervalIntegral.intervalIntegrable_rpow (r := (-2 : ℝ)) (Or.inr h0)).const_mul (4 * (cϱ / p.w) ^ 2)) fun u hu => ?_).trans ?_
  · have hu0 : 0 < u := by linarith [hu.1]
    exact (mul_le_mul (pow_le_pow_left₀ (psiA_nonneg_of hF u) (psiA_le_div_sq hu0.ne') 2)
      (by nlinarith [hu.1] : (1 + u) ^ 2 ≤ (2 * u) ^ 2) (sq_nonneg _) (sq_nonneg _)).trans_eq
      (by rw [Real.rpow_neg hu0.le, Real.rpow_two]; field_simp; ring)
  · rw [intervalIntegral.integral_const_mul]; exact mul_le_of_le_one_right (by positivity) hI

/-- J(u) := ∫_{(u,∞)} ψ² is antitone in u (ψ² ≥ 0). -/
theorem antitone_setIntegral_psiA_sq_Ioi (hF : LocalHypsCoreW cϱ p F) :
    Antitone (fun u : ℝ => ∫ r in Set.Ioi u, psiA cϱ p r ^ 2) := fun _ _ huv =>
  setIntegral_mono_set hF.psi_sq_integrable.integrableOn
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Set.Ioi_subset_Ioi huv).eventuallyLE

/-- (W1c) ∫_0^1 J(u)(1+u)² du ≤ 32L, J(u) := ∫_{(u,∞)}ψ² ≤ 8L. -/
theorem W1c (hF : LocalHypsCoreW cϱ p F) :
    ∫ u in (0 : ℝ)..1, (∫ r in Set.Ioi u, psiA cϱ p r ^ 2) * (1 + u) ^ 2 ≤ 32 * p.L :=
  (intervalIntegral.integral_mono_on zero_le_one
    ((antitone_setIntegral_psiA_sq_Ioi hF).intervalIntegrable.mul_continuousOn (by fun_prop))
    (intervalIntegrable_const : IntervalIntegrable (fun _ => 32 * p.L) volume 0 1) fun u hu =>
      (mul_le_mul (setIntegral_psiA_sq_Ioi_le hF u) (by nlinarith [hu.1, hu.2] : (1 + u) ^ 2 ≤ 4)
        (sq_nonneg _) (by linarith [hF.L_pos])).trans_eq (by ring)).trans_eq (by simp)

/-- (W1d) ∫_1^T J(u)(1+u)² du ≤ (4/3)(c/w)² log T: J(u) ≤ (c/w)²/(3u³) and (1+u)² ≤ 4u² on [1,T]. -/
theorem W1d (hF : LocalHypsCoreW cϱ p F) (hT : 1 ≤ p.T) :
    ∫ u in (1 : ℝ)..p.T, (∫ r in Set.Ioi u, psiA cϱ p r ^ 2) * (1 + u) ^ 2
      ≤ 4 / 3 * (cϱ / p.w) ^ 2 * Real.log p.T := by
  have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) p.T := Set.notMem_uIcc_of_lt zero_lt_one (by linarith)
  refine (intervalIntegral.integral_mono_on hT
    ((antitone_setIntegral_psiA_sq_Ioi hF).intervalIntegrable.mul_continuousOn (by fun_prop))
    (ContinuousOn.intervalIntegrable
      (continuousOn_const.mul (continuousOn_inv₀.mono fun _ hx hx0 => h0 (hx0 ▸ hx))) :
        IntervalIntegrable (fun u : ℝ => 4 / 3 * (cϱ / p.w) ^ 2 * u⁻¹) volume 1 p.T) fun u hu => by
      have hu0 : 0 < u := by linarith [hu.1]
      exact (mul_le_mul (setIntegral_psiA_sq_Ioi_le_div hF hu0)
        (by nlinarith [hu.1] : (1 + u) ^ 2 ≤ 4 * u ^ 2) (sq_nonneg _) (by positivity)).trans_eq
        (by field_simp)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_inv h0, div_one]

/-- (W3) the stray term: `∫_ℝ ψ(r)²(2+|r|)² dr ≤ 18L² + 18(c/w)²`, with integrability. -/
theorem W3 (hF : LocalHypsCoreW cϱ p F) :
    Integrable (fun r => psiA cϱ p r ^ 2 * (2 + |r|) ^ 2) ∧
    ∫ r, psiA cϱ p r ^ 2 * (2 + |r|) ^ 2 ≤ 18 * p.L ^ 2 + 18 * (cϱ / p.w) ^ 2 :=
  Zeta23.LeafIntegrals.W3_core (psiA cϱ p) p.L cϱ p.w (by linarith [hF.one_le_w]) psiA_abs
    (psiA_nonneg_of hF) psiA_le_L (fun r hr => psiA_le_div_sq hr) hF.psi_sq_integrable

/-! ### Pointwise facts on I -/

theorem distB_nonneg {τ : ℝ} (hτ : τ ∈ Icc p.T (2 * p.T)) : 0 ≤ distB p τ :=
  le_min (by linarith [hτ.1]) (by linarith [hτ.2])

theorem gwt_pos {τ : ℝ} (hτ : τ ∈ Icc p.T (2 * p.T)) : 0 < gwt p τ := by
  unfold gwt; have := distB_nonneg hτ; positivity

/-- on I the log⁺ term of [eq:Bdef] vanishes: `|ν(τ)| ≤ B`. -/
theorem abs_nuX_le_B_onI (hν : NuBound p B ν) (hT : 0 < p.T) {τ : ℝ} (hτ : τ ∈ Icc p.T (2 * p.T)) :
    |ν τ| ≤ B := by
  have hmax : max (Real.log (|τ| / (4 * p.T))) 0 = 0 :=
    max_eq_right (Real.log_nonpos (by positivity) (by
      rw [div_le_one (by positivity), abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.2]))
  simpa [hmax] using hν τ

/-- the 𝓔₁ majorant kernel with its ν-weights (on `I×I`):
`L²·(ρ(τ)/g(τ)·g(τ') + g(τ)·ρ(τ')/g(τ'))·|ν(τ)||ν(τ')|`,  g = gwt. -/
def majK1 (p : Setting) (F : LocalFun) (ν : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  p.L ^ 2 * (rho p F q.1 / gwt p q.1 * gwt p q.2 + gwt p q.1 * (rho p F q.2 / gwt p q.2))
    * (|ν q.1| * |ν q.2|)

/-- pointwise: `|K²−K∞²|·|νν'| ≤ majK1` on `I×I` (weighted AM–GM; ν-free kernel). -/
theorem abs_E1integrand_le_majK1 (hF : LocalHypsCoreW cϱ p F) {q : ℝ × ℝ} (hq : q ∈ sqI p) :
    |trG2integrand p F ν q - KinfIntegrand p F ν q| ≤ majK1 p F ν q := by
  obtain ⟨h1, h2⟩ := hq
  have hg1 := gwt_pos (p := p) h1; have hg2 := gwt_pos (p := p) h2
  have hρ1 := rho_nonneg hF q.1; have hρ2 := rho_nonneg hF q.2
  have hout := abs_Kinf_sub_Kfun_le hF q.1 q.2 (div_pos hg2 hg1)
  rw [show (gwt p q.2 / gwt p q.1 * rho p F q.1 + rho p F q.2 / (gwt p q.2 / gwt p q.1)) / 2
      = (rho p F q.1 / gwt p q.1 * gwt p q.2 + gwt p q.1 * (rho p F q.2 / gwt p q.2)) / 2 by
    field_simp] at hout
  have hsum : |Kfun p F q.1 q.2 + Kinf p F q.1 q.2| ≤ 2 * p.L ^ 2 :=
    (abs_add_le _ _).trans (by linarith [abs_Kfun_le hF q.1 q.2, abs_Kinf_le hF q.1 q.2])
  rw [show trG2integrand p F ν q - KinfIntegrand p F ν q
      = -((Kinf p F q.1 q.2 - Kfun p F q.1 q.2) * (Kfun p F q.1 q.2 + Kinf p F q.1 q.2))
        * (ν q.1 * ν q.2) by unfold trG2integrand KinfIntegrand; ring,
    abs_mul, abs_neg, abs_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hout hsum (abs_nonneg _) (by positivity))
    (by positivity)).trans_eq (by unfold majK1; ring)

/-- `majK1 ≤ L²B²·(ρ/g·g' + g·ρ'/g')` on `I×I` when `|ν| ≤ B` there. -/
theorem majK1_le (hF : LocalHypsCoreW cϱ p F) (hν : NuBound p B ν) (hT : 0 < p.T)
    {q : ℝ × ℝ} (hq : q ∈ sqI p) :
    majK1 p F ν q ≤ p.L ^ 2 * B ^ 2 *
        (rho p F q.1 / gwt p q.1 * gwt p q.2 + gwt p q.1 * (rho p F q.2 / gwt p q.2)) := by
  have hn1 := abs_nuX_le_B_onI hν hT hq.1; have hn2 := abs_nuX_le_B_onI hν hT hq.2
  have := rho_nonneg hF q.1; have := rho_nonneg hF q.2
  have := gwt_pos (p := p) hq.1; have := gwt_pos (p := p) hq.2
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hn1 hn2 (abs_nonneg _) ((abs_nonneg _).trans hn1))
    (by positivity)).trans_eq (by ring)

/-! ### The majorant for ρ on I -/

/-- `τ_d = T + d h > 2T − h` (since `d = ⌊T/h⌋`). -/
theorem tau_d_gt (hL : 0 < p.L) (_hT : 0 < p.T) : 2 * p.T - p.h < p.tau p.d := by
  have hh : 0 < p.h := by unfold Setting.h; positivity
  have : p.T < ((p.d : ℝ) + 1) * p.h := (div_lt_iff₀ hh).mp ((Setting.d_eq_floor p hL).symm ▸ Nat.lt_floor_add_one _)
  rw [Setting.tau]; push_cast; nlinarith

/-- generic: a finite sum dominated termwise by a grid function is ≤ the grid sum over a range. -/
theorem sum_le_sum_range_of_injOn {α : Type*} (S : Finset α) (ι : α → ℕ) (hι : Set.InjOn ι S)
    (G : ℕ → ℝ) (hG : ∀ m, 0 ≤ G m) (f : α → ℝ) (hf : ∀ k ∈ S, f k ≤ G (ι k)) :
    ∑ k ∈ S, f k ≤ ∑ m ∈ Finset.range (S.sup ι + 1), G m :=
  (Finset.sum_le_sum hf).trans <| (Finset.sum_image hι).symm.trans_le <|
    Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hk))) (fun m _ _ => hG m)

/-- `h ≤ 1` (as `L ≥ 8 > 2π`). -/
theorem h_le_one (hF : LocalHypsCoreW cϱ p F) : p.h ≤ 1 := by
  unfold Setting.h; rw [div_le_one (by linarith [hF.eight_le_L])]; linarith [Real.pi_lt_four, hF.eight_le_L]

theorem h_pos (hF : LocalHypsCoreW cϱ p F) : 0 < p.h := by
  unfold Setting.h; have := hF.L_pos; positivity

/-- **Pointwise majorant**: for τ ∈ I,
`ρ(τ) ≤ W(τ−T) + W(2T−τ) + ψ(τ_d − τ)²`. -/
theorem rho_le_majorant (hF : LocalHypsCoreW cϱ p F) (hT : 0 < p.T) {τ : ℝ}
    (hτ : τ ∈ Icc p.T (2 * p.T)) :
    rho p F τ ≤ Wfun cϱ p (τ - p.T) + Wfun cϱ p (2 * p.T - τ) + psiA cϱ p (p.tau p.d - τ) ^ 2 := by
  have hL := hF.L_pos; have hh := h_pos hF; have htd := tau_d_gt hL hT
  have hΔL : 0 ≤ τ - p.T := by linarith [hτ.1]
  have hΔR : 0 ≤ 2 * p.T - τ := by linarith [hτ.2]
  have hanti' : AntitoneOn (psiA cϱ p) (Set.Ici 0) :=
    psiA_antitoneOn hL.le (by linarith [hF.four_le_cϱ]) (by linarith [hF.one_le_w])
  refine hasSum_le_of_sum_le (hasSum_rho hF τ) fun S => ?_
  set Sm := S.filter (fun k => k.1 < 0); set Sp := S.filter (fun k => ¬ k.1 < 0)
  have hleft : ∑ k ∈ Sm, psiA cϱ p (τ - p.tau k) ^ 2 ≤ Wfun cϱ p (τ - p.T) := by
    let ι : {k : ℤ // k ∉ Finset.Ico (0 : ℤ) p.d} → ℕ := fun k => (-k.1).toNat
    have hinj : Set.InjOn ι Sm := fun a ha b hb hab => Subtype.ext <| by
      simp only [Sm, Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      have := congrArg (fun n : ℕ => (n : ℤ)) hab; dsimp only [ι] at this
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at this; omega
    refine (sum_le_sum_range_of_injOn Sm ι hinj (fun m => psiA cϱ p ((τ - p.T) + m * p.h) ^ 2)
      (fun _ => sq_nonneg _) _ fun k hk => ?_).trans (sum_psiA_sq_grid_le hF hΔL hh _)
    have hk' := (Finset.mem_filter.mp hk).2
    have hcast : ((ι k : ℕ) : ℝ) = -(k.1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -k.1 by omega)
    rw [show τ - p.tau k = (τ - p.T) + ι k * p.h by rw [hcast, Setting.tau]; ring]
  have hright : ∑ k ∈ Sp, psiA cϱ p (τ - p.tau k) ^ 2 ≤ Wfun cϱ p (2 * p.T - τ) + psiA cϱ p (p.tau p.d - τ) ^ 2 := by
    have hSp_ge : ∀ k ∈ Sp, (p.d : ℤ) ≤ k.1 := fun k hk => by
      have hk1 := not_lt.mp (Finset.mem_filter.mp hk).2
      have hk2 := k.2; simp only [Finset.mem_Ico, not_and, not_lt] at hk2; exact hk2 hk1
    set Sd := Sp.filter (fun k => k.1 = (p.d : ℤ)); set Sq := Sp.filter (fun k => ¬ k.1 = (p.d : ℤ))
    have hstray : ∑ k ∈ Sd, psiA cϱ p (τ - p.tau k) ^ 2 ≤ psiA cϱ p (p.tau p.d - τ) ^ 2 := by
      have hcard : (Sd.card : ℝ) ≤ 1 := by
        exact_mod_cast Finset.card_le_one.mpr fun a ha b hb => by
          simp only [Sd, Finset.mem_filter] at ha hb; exact Subtype.ext (ha.2.trans hb.2.symm)
      rw [Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2, ← psiA_even, neg_sub],
        Finset.sum_const, nsmul_eq_mul]
      nlinarith [sq_nonneg (psiA cϱ p (p.tau p.d - τ))]
    have hfar : ∑ k ∈ Sq, psiA cϱ p (τ - p.tau k) ^ 2 ≤ Wfun cϱ p (2 * p.T - τ) := by
      let ι : {k : ℤ // k ∉ Finset.Ico (0 : ℤ) p.d} → ℕ := fun k => (k.1 - p.d - 1).toNat
      have hSq_ge : ∀ k ∈ Sq, (p.d : ℤ) + 1 ≤ k.1 := fun k hk => by
        simp only [Sq, Finset.mem_filter] at hk; have := hSp_ge k hk.1; omega
      have hinj : Set.InjOn ι Sq := fun a ha b hb hab => Subtype.ext <| by
        have ha' := hSq_ge a ha; have hb' := hSq_ge b hb
        have := congrArg (fun n : ℕ => (n : ℤ)) hab; dsimp only [ι] at this
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at this; omega
      refine (sum_le_sum_range_of_injOn Sq ι hinj (fun m => psiA cϱ p ((2 * p.T - τ) + m * p.h) ^ 2)
        (fun _ => sq_nonneg _) _ fun k hk => ?_).trans (sum_psiA_sq_grid_le hF hΔR hh _)
      have hk' := hSq_ge k hk
      have hcast : ((ι k : ℕ) : ℝ) = (k.1 : ℝ) - p.d - 1 := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ k.1 - p.d - 1 by omega)
      have hge : (2 * p.T - τ) + ι k * p.h ≤ p.tau k - τ := by
        rw [show p.tau k - τ = (p.tau p.d + p.h - τ) + ι k * p.h by rw [hcast, Setting.tau, Setting.tau]; push_cast; ring]; linarith
      have hnn : 0 ≤ (2 * p.T - τ) + ι k * p.h := by positivity
      rw [← psiA_abs (τ - p.tau k), abs_sub_comm, abs_of_nonneg (hnn.trans hge)]
      exact pow_le_pow_left₀ (psiA_nonneg_of hF _) (hanti' hnn (hnn.trans hge) hge) 2
    rw [← Finset.sum_filter_add_sum_filter_not Sp (fun k => k.1 = (p.d : ℤ)) _]; linarith
  have hle : ∑ k ∈ S, F.phiHat (τ - p.tau k) ^ 2 ≤ ∑ k ∈ S, psiA cϱ p (τ - p.tau k) ^ 2 :=
    Finset.sum_le_sum fun k _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hF.phiHat_le_psi _) 2
  rw [← Finset.sum_filter_add_sum_filter_not S (fun k => k.1 < 0) (fun k => psiA cϱ p (τ - p.tau k) ^ 2)] at hle
  linarith

/-! ### The weight integrals -/

private lemma integrableOn_Wfun_comp (hF : LocalHypsCoreW cϱ p F) {s : Set ℝ} (hs : volume s ≠ ⊤)
    {e : ℝ → ℝ} (he : Measurable e) (hpsi : IntegrableOn (fun u => psiA cϱ p (e u) ^ 2) s) :
    IntegrableOn (fun u => Wfun cϱ p (e u)) s :=
  hpsi.add <| (Integrable.mono' (g := fun _ => 8 * p.L) (integrableOn_const hs)
    ((antitone_setIntegral_psiA_sq_Ioi hF).measurable.comp he).aestronglyMeasurable
    (ae_of_all _ fun _ => by
      dsimp only [Function.comp_apply]
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _)]
      exact setIntegral_psiA_sq_Ioi_le hF _)).const_mul _

private lemma integral_Wfun_mul_sq_le (hF : LocalHypsCoreW cϱ p F) (hT : 1 ≤ p.T) :
    ∫ u in (0 : ℝ)..p.T, Wfun cϱ p u * (1 + u) ^ 2
      ≤ 4 * p.L ^ 2 + 4 * (cϱ / p.w) ^ 2
        + (p.h)⁻¹ * (32 * p.L + 4 / 3 * (cϱ / p.w) ^ 2 * Real.log p.T) := by
  have hΦii {a b : ℝ} (hab : a ≤ b) : IntervalIntegrable (fun u => Wfun cϱ p u * (1 + u) ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr <|
      (integrableOn_Wfun_comp hF (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) measurable_id
        hF.psi_sq_integrable.integrableOn).mul_continuousOn
        (by fun_prop : Continuous fun u : ℝ => (1 + u) ^ 2).continuousOn isCompact_Icc
  have hexpand {a b : ℝ} : ∫ u in a..b, Wfun cϱ p u * (1 + u) ^ 2
      = (∫ u in a..b, psiA cϱ p u ^ 2 * (1 + u) ^ 2)
        + (p.h)⁻¹ * ∫ u in a..b, (∫ r in Set.Ioi u, psiA cϱ p r ^ 2) * (1 + u) ^ 2 := by
    rw [show (fun u => Wfun cϱ p u * (1 + u) ^ 2) = fun u => psiA cϱ p u ^ 2 * (1 + u) ^ 2
        + (p.h)⁻¹ * ((∫ r in Set.Ioi u, psiA cϱ p r ^ 2) * (1 + u) ^ 2) by funext u; simp only [Wfun]; ring,
      intervalIntegral.integral_add (hF.psi_sq_integrable.intervalIntegrable.mul_continuousOn (by fun_prop))
        (((antitone_setIntegral_psiA_sq_Ioi hF).intervalIntegrable.mul_continuousOn (by fun_prop)).const_mul _),
      intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hΦii zero_le_one) (hΦii hT), hexpand, hexpand]
  have hhi : 0 ≤ (p.h)⁻¹ := inv_nonneg.mpr (h_pos hF).le
  nlinarith [W1a hF, W1b hF hT, mul_le_mul_of_nonneg_left (W1c hF) hhi, mul_le_mul_of_nonneg_left (W1d hF hT) hhi]

/-- `∫_I ρ/g ≤ 2[W1a+W1b+h⁻¹(W1c+W1d)] + W3`-type bound:  `∫_I ρ(τ)(1+min(τ−T,2T−τ))² dτ ≤ RHS`. -/
theorem setIntegral_rho_div_gwt_le (hF : LocalHypsCoreW cϱ p F) (_hν : NuBound p B ν) (hT : 1 ≤ p.T) :
    ∫ τ in Icc p.T (2 * p.T), rho p F τ / gwt p τ
      ≤ 2 * (4 * p.L ^ 2 + 4 * (cϱ / p.w) ^ 2
            + (p.h)⁻¹ * (32 * p.L + 4 / 3 * (cϱ / p.w) ^ 2 * Real.log p.T))
        + (18 * p.L ^ 2 + 18 * (cϱ / p.w) ^ 2) := by
  have hT0 : 0 < p.T := by linarith
  have hh := h_pos hF; have hh1 := h_le_one hF; have htd := tau_d_gt hF.L_pos hT0
  have hW_nonneg : ∀ u, 0 ≤ Wfun cϱ p u := fun _ =>
    add_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr hh.le)
      (setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _))
  set I : Set ℝ := Icc p.T (2 * p.T) with hIdef
  have hIvol : volume I ≠ ⊤ := by rw [hIdef, Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hpt : ∀ τ ∈ I, rho p F τ / gwt p τ
      ≤ Wfun cϱ p (τ - p.T) * (1 + (τ - p.T)) ^ 2
        + Wfun cϱ p (2 * p.T - τ) * (1 + (2 * p.T - τ)) ^ 2
        + psiA cϱ p (p.tau p.d - τ) ^ 2 * (2 + |p.tau p.d - τ|) ^ 2 := fun τ hτ => by
    have hm0 := distB_nonneg hτ; have hL : distB p τ ≤ τ - p.T := min_le_left _ _
    have hR : distB p τ ≤ 2 * p.T - τ := min_le_right _ _
    rw [show rho p F τ / gwt p τ = rho p F τ * (1 + distB p τ) ^ 2 by unfold gwt; rw [div_inv_eq_mul]]
    have h1 := mul_le_mul_of_nonneg_right (rho_le_majorant hF hT0 hτ) (sq_nonneg (1 + distB p τ))
    rw [add_mul, add_mul] at h1
    exact h1.trans <| add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (hW_nonneg _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (hW_nonneg _)))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith)
        (by linarith [le_abs_self (p.tau p.d - τ)]) 2) (sq_nonneg _))
  have hA : IntegrableOn (fun τ => Wfun cϱ p (τ - p.T) * (1 + (τ - p.T)) ^ 2) I :=
    (integrableOn_Wfun_comp hF hIvol (measurable_id.sub_const _) (hF.psi_sq_integrable.comp_sub_right p.T).integrableOn).mul_continuousOn
      (by fun_prop : Continuous fun τ : ℝ => (1 + (τ - p.T)) ^ 2).continuousOn isCompact_Icc
  have hB : IntegrableOn (fun τ => Wfun cϱ p (2 * p.T - τ) * (1 + (2 * p.T - τ)) ^ 2) I :=
    (integrableOn_Wfun_comp hF hIvol (measurable_const.sub measurable_id) (hF.psi_sq_integrable.comp_sub_left (2 * p.T)).integrableOn).mul_continuousOn
      (by fun_prop : Continuous fun τ : ℝ => (1 + (2 * p.T - τ)) ^ 2).continuousOn isCompact_Icc
  have hC : IntegrableOn (fun τ => psiA cϱ p (p.tau p.d - τ) ^ 2 * (2 + |p.tau p.d - τ|) ^ 2) I := ((W3 hF).1.comp_sub_left (p.tau p.d)).integrableOn
  have hAB' : IntegrableOn (fun τ => Wfun cϱ p (τ - p.T) * (1 + (τ - p.T)) ^ 2 + Wfun cϱ p (2 * p.T - τ) * (1 + (2 * p.T - τ)) ^ 2) I := hA.add hB
  have hmono := integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ => div_nonneg (rho_nonneg hF τ) (gwt_pos hτ).le)
    (hAB'.add hC) (ae_restrict_of_forall_mem measurableSet_Icc hpt)
  have hCval : ∫ τ in I, psiA cϱ p (p.tau p.d - τ) ^ 2 * (2 + |p.tau p.d - τ|) ^ 2 ≤ 18 * p.L ^ 2 + 18 * (cϱ / p.w) ^ 2 :=
    (setIntegral_le_integral ((W3 hF).1.comp_sub_left (p.tau p.d)) (ae_of_all _ fun _ => by positivity)).trans
      ((integral_sub_left_eq_self (fun r => psiA cϱ p r ^ 2 * (2 + |r|) ^ 2) volume (p.tau p.d)).trans_le (W3 hF).2)
  have hAval : ∫ τ in I, Wfun cϱ p (τ - p.T) * (1 + (τ - p.T)) ^ 2 = ∫ u in (0 : ℝ)..p.T, Wfun cϱ p u * (1 + u) ^ 2 := by
    rw [hIdef, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : p.T ≤ 2 * p.T),
      intervalIntegral.integral_comp_sub_right (fun u => Wfun cϱ p u * (1 + u) ^ 2) p.T, sub_self, show 2 * p.T - p.T = p.T by ring]
  have hBval : ∫ τ in I, Wfun cϱ p (2 * p.T - τ) * (1 + (2 * p.T - τ)) ^ 2 = ∫ u in (0 : ℝ)..p.T, Wfun cϱ p u * (1 + u) ^ 2 := by
    rw [hIdef, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : p.T ≤ 2 * p.T),
      intervalIntegral.integral_comp_sub_left (fun u => Wfun cϱ p u * (1 + u) ^ 2) (2 * p.T), sub_self, show 2 * p.T - p.T = p.T by ring]
  simp only [Pi.add_apply, ← hIdef] at hmono
  rw [integral_add hAB' hC, integral_add hA hB, hAval, hBval] at hmono
  linarith [hmono, integral_Wfun_mul_sq_le hF hT, hCval]

/-! ### Assembly -/

private lemma majK1_parts_integrableOn (hνc : Continuous ν) (hF : LocalHypsCoreW cϱ p F) :
    IntegrableOn (fun q : ℝ × ℝ => rho p F q.1 / gwt p q.1 * gwt p q.2) (sqI p) ∧
    IntegrableOn (fun q : ℝ × ℝ => gwt p q.1 * (rho p F q.2 / gwt p q.2)) (sqI p) ∧
    IntegrableOn (majK1 p F ν) (sqI p) := by
  have hρc : Continuous (rho p F) := by have := hF.phiHat_cont; unfold rho; fun_prop
  have hdistc : Continuous (distB p) := by unfold distB; fun_prop
  have hgc : ContinuousOn (gwt p) (Icc p.T (2 * p.T)) :=
    ContinuousOn.inv₀ (by fun_prop) fun _ hτ => by have := distB_nonneg (p := p) hτ; positivity
  have hρg : ContinuousOn (fun τ => rho p F τ / gwt p τ) (Icc p.T (2 * p.T)) :=
    hρc.continuousOn.div hgc fun _ hτ => (gwt_pos hτ).ne'
  have hM1c : ContinuousOn (fun q : ℝ × ℝ => rho p F q.1 / gwt p q.1 * gwt p q.2) (sqI p) :=
    (hρg.comp continuous_fst.continuousOn fun _ hq => hq.1).mul (hgc.comp continuous_snd.continuousOn fun _ hq => hq.2)
  have hM2c : ContinuousOn (fun q : ℝ × ℝ => gwt p q.1 * (rho p F q.2 / gwt p q.2)) (sqI p) :=
    (hgc.comp continuous_fst.continuousOn fun _ hq => hq.1).mul (hρg.comp continuous_snd.continuousOn fun _ hq => hq.2)
  have hc : ContinuousOn (majK1 p F ν) (sqI p) :=
    (continuousOn_const.mul (hM1c.add hM2c)).mul ((hνc.abs.comp continuous_fst).mul (hνc.abs.comp continuous_snd)).continuousOn
  exact ⟨hM1c.integrableOn_compact isCompact_sqI, hM2c.integrableOn_compact isCompact_sqI, hc.integrableOn_compact isCompact_sqI⟩

section Bounds
variable (cϱ lam : ℝ)

/-- **Majorant bound behind 𝓔₁**: ∬_{I×I} majK1(ν) ≤ C·L³B²·l for T ≥ T₀. -/
theorem calE1_maj_bound :
    ∃ C T₀ : ℝ, ∀ (p : Setting) (F : LocalFun) (B : ℝ) (ν : ℝ → ℝ), p.lam = lam → T₀ ≤ p.T →
      LocalHypsCoreW cϱ p F → p.L ≤ 2 * p.l → Continuous ν → NuBound p B ν →
      ∫ q in sqI p, majK1 p F ν q ≤ C * (p.L ^ 3 * B ^ 2 * p.l) := by
  refine ⟨4 * (180 + 40 * cϱ ^ 2), (2 * π) ^ 2, fun p F B ν _ hT hF hL2l hνc hν => ?_⟩
  have hπ := Real.pi_gt_three; have hL8 := hF.eight_le_L; have hL0 := hF.L_pos
  have hc4 := hF.four_le_cϱ; have hw1 := hF.one_le_w; have hl1 := hF.one_le_l
  have hT1 : (1 : ℝ) ≤ p.T := by nlinarith
  have hT0 : (0 : ℝ) < p.T := by linarith
  have hlogT : Real.log p.T ≤ 2 * p.l := by
    have e : Real.log p.T = p.l + Real.log (2 * π) := by
      show Real.log p.T = Real.log (p.T / (2 * π)) + Real.log (2 * π)
      rw [Real.log_div (by linarith) (by positivity)]; ring
    have h2 : Real.log (2 * π) ≤ p.l := Real.log_le_log (by positivity) ((le_div_iff₀ (by positivity)).mpr (by nlinarith))
    linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (abs_nuX_le_B_onI hν hT0 (τ := p.T) ⟨le_rfl, by linarith⟩)
  set R := ∫ τ in Icc p.T (2 * p.T), rho p F τ / gwt p τ; set G := ∫ τ in Icc p.T (2 * p.T), gwt p τ
  have hG0 : 0 ≤ G := setIntegral_nonneg measurableSet_Icc fun _ hτ => (gwt_pos hτ).le
  have hR0 : 0 ≤ R := setIntegral_nonneg measurableSet_Icc fun τ hτ => div_nonneg (rho_nonneg hF τ) (gwt_pos hτ).le
  obtain ⟨hM1i, hM2i, hfi⟩ := majK1_parts_integrableOn hνc hF
  have hmain : ∫ q in sqI p, majK1 p F ν q ≤ p.L ^ 2 * B ^ 2 * (R * G + G * R) :=
    (setIntegral_mono_on hfi ((hM1i.add hM2i).const_mul _) measurableSet_sqI
      fun _ hq => majK1_le hF hν hT0 hq).trans_eq <| by
        rw [integral_const_mul]; simp only [Pi.add_apply]; rw [integral_add hM1i hM2i]; congr 1; unfold sqI
        rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun τ => rho p F τ / gwt p τ) (gwt p),
          setIntegral_prod_mul (gwt p) (fun τ => rho p F τ / gwt p τ)]; rfl
  have hcw : (cϱ / p.w) ^ 2 ≤ cϱ ^ 2 := by rw [div_pow]; exact div_le_self (sq_nonneg _) (by nlinarith)
  have hhL : (p.h)⁻¹ ≤ p.L := by
    rw [show (p.h)⁻¹ = p.L / (2 * π) by unfold Setting.h; rw [inv_div], div_le_iff₀ (by positivity)]; nlinarith
  have hRle : R ≤ (180 + 40 * cϱ ^ 2) * (p.L * p.l) := by
    have hR : R ≤ _ := setIntegral_rho_div_gwt_le hF hν hT1; have hlog0 := Real.log_nonneg hT1
    have h1 : (p.h)⁻¹ * (32 * p.L + 4 / 3 * (cϱ / p.w) ^ 2 * Real.log p.T) ≤ p.L * (32 * p.L + 4 / 3 * cϱ ^ 2 * (2 * p.l)) :=
      mul_le_mul hhL (by gcongr) (by positivity) hL0.le
    nlinarith [show p.L ^ 2 ≤ 2 * (p.L * p.l) by nlinarith,
      le_mul_of_one_le_right (sq_nonneg cϱ) (by nlinarith : 1 ≤ p.L * p.l), show 0 ≤ cϱ ^ 2 * (p.L * p.l) by positivity]
  have hIg : G ≤ 2 := setIntegral_gwt_le (p := p) hT0
  exact (hmain.trans (by gcongr : _ ≤ p.L ^ 2 * B ^ 2 * (((180 + 40 * cϱ ^ 2) * (p.L * p.l)) * 2
    + 2 * ((180 + 40 * cϱ ^ 2) * (p.L * p.l))))).trans_eq (by ring)

end Bounds

section BoundsCor
variable {cϱ : ℝ} {p : Setting} {F : LocalFun} {ν : ℝ → ℝ} {B : ℝ}

/-- `|𝓔₁(ν)| ≤ ∬_{I×I} majK1(ν)`. -/
theorem abs_calE1_le_maj (hνc : Continuous ν) (hF : LocalHypsCoreW cϱ p F) (_hT : 0 < p.T) :
    |calE1 p F ν| ≤ ∫ q in sqI p, majK1 p F ν q := by
  have hfi : IntegrableOn (fun q => trG2integrand p F ν q - KinfIntegrand p F ν q) (sqI p) :=
    ((trG2integrand_continuous hνc hF).sub (KinfIntegrand_continuous hνc hF)).continuousOn.integrableOn_compact
      isCompact_sqI
  unfold calE1
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans <|
    setIntegral_mono_on hfi.norm (majK1_parts_integrableOn hνc hF).2.2 measurableSet_sqI fun q hq => by
      rw [Real.norm_eq_abs]; exact abs_E1integrand_le_majK1 hF hq

variable (cϱ lam : ℝ)

/-- **Bound for 𝓔₁** (cf. §5.3): `|𝓔₁| ≤ C · L³ B² l` for `T ≥ T₀` (corollary). -/
theorem calE1_bound :
    ∃ C T₀ : ℝ, ∀ (p : Setting) (F : LocalFun) (B : ℝ) (ν : ℝ → ℝ), p.lam = lam → T₀ ≤ p.T →
      LocalHypsCoreW cϱ p F → p.L ≤ 2 * p.l → Continuous ν → NuBound p B ν →
      |calE1 p F ν| ≤ C * (p.L ^ 3 * B ^ 2 * p.l) := by
  obtain ⟨C, T₀, h⟩ := calE1_maj_bound cϱ lam
  exact ⟨C, max T₀ 1, fun p F B ν hplam hT hF hL2l hνc hν =>
    (abs_calE1_le_maj hνc hF (by linarith [(le_max_right T₀ 1).trans hT])).trans
      (h p F B ν hplam ((le_max_left _ _).trans hT) hF hL2l hνc hν)⟩

end BoundsCor

end PrimeSide
end Zeta23
