/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/XiPrime/FamilyHyps.lean — the explicit formula's window-regularity class FamilyHyps (ExplicitFormula.lean §7)
for GENERAL taper families (discharges the last binder of the _flat_std and _quartic ξ′ headlines).

  theorem familyHyps_flat {P : Params} (hP : P.Valid) (hlam : P.lam < 1) : FamilyHyps (fun _ => P)
  (familyHyps_atV for φ_v = √(v(u/L))·φ is in Zeta23/XiPrime/FamilyHypsV.lean, importing §1 below.)

FamilyHyps asks, from some T₀ on: φ_T is C³, tsupport φ_T ⊆ [−L/2, L/2], even, |φ_T| ≤ 1, and ‖φ_T^{(j)}‖_{L¹} ≤ C
for j = 1,2,3 with C independent of T.  For the ramp taper φ(u) = ϱ((L/2−|u|)/w) with a C³ profile ϱ (ϱ ≡ 0 on
(−∞,0], ≡ 1 on [1,∞)) the derivatives φ^{(j)}, 1 ≤ j ≤ 3, live on the two ramps of width w and are bounded by
B·w^{−j}, B := a bound for |ϱ′|,|ϱ″|,|ϱ‴| (continuous, supported in [0,1]), so ‖φ^{(j)}‖₁ ≤ 2B·w^{1−j} ≤ 2B: this is
the Zeta23/Taper/GevreyRamps.lean argument (product form φ = f₊·f₋, mixed Leibniz terms vanish) run at
regularity C³ instead of C^∞ — §1–§2 below.  For φ_v = √(v(u/L))·φ (§3) the factor g(u) = h(u/L), h := √v, is C³ on
a neighbourhood |u| < L(½+η) of the support (v > 0 on [−½,½] ⇒ on [−½−2η, ½+2η]) with |g^{(i)}| ≤ H·L^{−i}, so
Leibniz gives ‖φ_v^{(j)}‖₁ ≤ H·(L·L^{−j} + 2^j·2B) ≤ H(1 + 16B) uniformly in T (L ≥ 1).
-/
import Zeta23.XiPrime.ExplicitFormula
import Zeta23.XiPrime.Assembly
import Zeta23.XiPrime.QuarticWindow.Params
import Zeta23.Taper.GevreyRamps

noncomputable section

open Filter Set MeasureTheory Topology

namespace Zeta23
namespace XiPrime
namespace FamilyHypsC3

/-! ## §1. C³ ramp calculus for a TaperProfile (thin wrapper over `Taper.GevreyRamps`) -/

section Ramps
variable {ϱ : ℝ → ℝ} {L w : ℝ}

/-- for 1 ≤ i ≤ 3 the i-th derivative of a C³ profile vanishes off (0,1). -/
lemma iteratedDeriv_eq_zero (hϱ : TaperProfile ϱ) {i : ℕ} (hi : 1 ≤ i) (hi3 : i ≤ 3)
    {x : ℝ} (hx : x ∉ Set.Ioo (0:ℝ) 1) : iteratedDeriv i ϱ x = 0 :=
  Taper.iteratedDeriv_eq_zero_of_taper hϱ hi
    (hϱ.contDiff.continuous_iteratedDeriv i (by exact_mod_cast hi3)) hx

/-- a uniform bound for |ϱ^{(i)}|, 1 ≤ i ≤ 3. -/
lemma exists_deriv_bound (hϱ : TaperProfile ϱ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ x : ℝ, |iteratedDeriv i ϱ x| ≤ B := by
  have hb : ∀ i : ℕ, i ≤ 3 → ∃ C : ℝ, ∀ x ∈ Set.Icc (0:ℝ) 1, ‖iteratedDeriv i ϱ x‖ ≤ C := fun i hi =>
    isCompact_Icc.exists_bound_of_continuousOn
      ((hϱ.contDiff.continuous_iteratedDeriv i (by exact_mod_cast hi)).continuousOn)
  obtain ⟨C1, hC1⟩ := hb 1 (by norm_num)
  obtain ⟨C2, hC2⟩ := hb 2 (by norm_num)
  obtain ⟨C3, hC3⟩ := hb 3 le_rfl
  refine ⟨max (max (max C1 C2) C3) 0, le_max_right _ _, fun i hi hi3 x => ?_⟩
  by_cases hx : x ∈ Set.Ioo (0:ℝ) 1
  · have hx' : x ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hx
    interval_cases i
    · exact (hC1 x hx').trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
    · exact (hC2 x hx').trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
    · exact (hC3 x hx').trans (le_trans (le_max_right _ _) (le_max_left _ _))
  · rw [iteratedDeriv_eq_zero hϱ hi hi3 hx, abs_zero]; exact le_max_right _ _

/-- **‖φ^{(k)}‖_{L¹} ≤ 2B·w^{1−k}** for 1 ≤ k ≤ 3 (2w ≤ L). -/
theorem integral_abs_iteratedDeriv_phi_le (hϱ : TaperProfile ϱ) {B : ℝ} (_hB0 : 0 ≤ B)
    (hB : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ x : ℝ, |iteratedDeriv i ϱ x| ≤ B) (hw : 0 < w)
    (hwL : 2 * w ≤ L) {k : ℕ} (hk : 1 ≤ k) (hk3 : k ≤ 3) :
    ∫ u, |iteratedDeriv k (Taper.phi ϱ L w) u| ≤ 2 * ((w⁻¹) ^ k * B) * w :=
  Taper.integral_abs_iteratedDeriv_phi_le_of_bound hϱ hw hwL hk
    (hϱ.contDiff.of_le (by exact_mod_cast hk3)) (hB k hk hk3)

end Ramps

/-! ## §2. FamilyHyps for the flat family of ANY valid parameter set -/

/-- derivatives of every order of a compactly supported function are compactly supported. -/
lemma hasCompactSupport_iteratedDeriv' {f : ℝ → ℝ} (hf : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv

end FamilyHypsC3

open FamilyHypsC3 in
/-- **FamilyHyps for the flat family** T ↦ P, for every valid P with λ < 1 (any C³ taper profile, any w ≥ 1). -/
theorem familyHyps_flat {P : Params} (hP : P.Valid) (hlam : P.lam < 1) : FamilyHyps (fun _ => P) := by
  obtain ⟨B, hB0, hB⟩ := exists_deriv_bound hP.taper
  have hw1 : 1 ≤ P.w := hP.one_le_w
  have hw : 0 < P.w := by linarith
  refine ⟨⟨P.lam, hP.lam_pos, hlam, fun _ => rfl⟩, ?_⟩
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
    ((Assembly.tendsto_L_atTop P hP.lam_pos).eventually_ge_atTop (8 * P.w))
  refine ⟨2 * B, T₀, fun T hT => ?_⟩
  have h8 : 8 * P.w ≤ P.L T := hT₀ T hT
  have hwL : 2 * P.w ≤ P.L T := by linarith
  have hcd : ContDiff ℝ 3 (P.phi T) := Params.phi_contDiff hP h8
  refine ⟨hcd, closure_minimal (Params.phi_support_subset hP) isClosed_Icc,
    fun u => Params.phi_even' u,
    fun u => abs_le.mpr ⟨by linarith [Params.phi_nonneg hP (T := T) u], Params.phi_le_one hP u⟩,
    fun j hj1 hj3 => ⟨?_, ?_⟩⟩
  · exact ((hcd.continuous_iteratedDeriv j (by exact_mod_cast hj3)).integrable_of_hasCompactSupport
      (hasCompactSupport_iteratedDeriv' (Params.phi_hasCompactSupport hP) j))
  · have hb := integral_abs_iteratedDeriv_phi_le (L := P.L T) (w := P.w) hP.taper hB0 hB hw hwL hj1 hj3
    refine hb.trans ?_
    -- 2·(w⁻¹)^j·B·w ≤ 2B  (w ≥ 1, j ≥ 1)
    have hwj : (P.w⁻¹) ^ j * P.w ≤ 1 := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [pow_succ, mul_assoc, inv_mul_cancel₀ hw.ne', mul_one]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hw1)
    nlinarith

end XiPrime
end Zeta23
