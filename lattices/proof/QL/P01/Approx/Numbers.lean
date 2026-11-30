/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Approx.Kit
public import QL.P01.Constants

/-! # The numbers of Convention 17.6 -/

public section

namespace QL.Approx

open Shape Boot Real Alg

theorem near_thetaOf [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] {N δ D : ℕ} (hN : 1 ≤ N) (hδ : 2 ≤ δ) (hD : 4 ≤ D) :
    Near (thetaOf N δ D) (Delta N δ D ^ Const.CTheta) :=
  simNat_spec (one_le_pow₀ (by linarith [le_Delta hN hδ hD]))

section
variable {N δ : ℕ} {η : ℚ} (h : ParOk (N, δ, η))
include h

theorem ParOk.one_le : 1 ≤ N := h.1

theorem ParOk.two_le : 2 ≤ δ := h.2.1

theorem ParOk.cast_pos : (0 : ℝ) < η := have ⟨_, _, pos, _⟩ := h; mod_cast pos

theorem ParOk.cast_le_one : (η : ℝ) ≤ 1 := have ⟨_, _, _, le⟩ := h; mod_cast le

variable [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

theorem near_mcOf : Near (mcOf N δ η) (mcBound Const.Cm N δ η) := by
  have hN : (1 : ℝ) ≤ N := mod_cast h.one_le
  have hδ : (2 : ℝ) ≤ δ := mod_cast h.two_le
  have hC : (1 : ℝ) ≤ Const.Cm := mod_cast Const.Cm_pos
  have one_le_log : 1 ≤ log (2 * δ * N / η) := by
    refine one_le_log (le_trans ?_ (le_div_self (by positivity) h.cast_pos h.cast_le_one))
    calc (3 : ℝ) ≤ 2 * 2 * 1 := by norm_num
      _ ≤ 2 * δ * N := by gcongr
  refine simNat_spec ?_
  calc (1 : ℝ) ≤ 1 * 2 ^ 2 * 1 := by norm_num
    _ ≤ Const.Cm * δ ^ 2 * log (2 * δ * N / η) := by gcongr
    _ ≤ mcBound Const.Cm N δ η := le_div_self (by positivity) h.cast_pos h.cast_le_one

theorem near_MOf : Near (MOf N δ η) (exp (Const.CM * bigL N δ η)) := by
  have hN : (1 : ℝ) ≤ N := mod_cast h.one_le
  have log_N : 0 ≤ log (2 * N : ℝ) := log_nonneg (by linarith)
  have log_η : 0 ≤ log (1 / η : ℝ) := log_nonneg (one_le_one_div h.cast_pos h.cast_le_one)
  refine simNat_spec (one_le_exp ?_)
  unfold bigL
  positivity

theorem four_le_DOf : 4 ≤ DOf N δ η := by
  have M_pos : 0 < MOf N δ η := mod_cast (near_MOf h).pos
  have τ_pos : 0 < tau δ := tau_pos h.two_le
  calc 4 ≤ 16 * 1 * 1 := by norm_num
    _ ≤ 16 * tau δ * MOf N δ η := by gcongr <;> omega

/-- The numbers of Section 16.2 that Approx uses. -/
@[expose] noncomputable def setting : Setting Const.boot N δ η :=
  Const.setting h.one_le h.two_le h.cast_pos h.cast_le_one (near_mcOf h) (near_MOf h)
    (Θ := (thetaOf N δ (DOf N δ η) : ℚ)) (Rat.cast_natCast (α := ℝ) _ ▸ near_thetaOf h.one_le h.two_le (four_le_DOf h))

end

variable [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] {k δ : ℕ} (U : LatData (EN k) (Fin δ))

theorem near_startOf (b : ℕ) : Near (startOf U b) (max 1 (log b - 2 * U.lat.slopeOfLattice)) :=
  slopeOf_expDeg U ▸ simeq_spec (one_pos.trans_le (le_max_left _ _))

theorem near_boundOf (A : ℚ) (ν : Shape δ) : Near (boundOf U A ν)
    (dimV ν * exp (2 * ν.eval (U.lat.polygonOf (chainOf U.lat.saturatedCut [⊥, ⊤])) + A * ν.f)) := by
  have polygon : ν.eval (U.lat.polygonOf (chainOf U.lat.saturatedCut [⊥, ⊤])) =
      ν.eval (· * slopeOf (2 ^ k) δ (expDeg U.T U.lat.carrierModule)) := by
    simp only [eval_eq, slopeOf_expDeg]
    exact Finset.sum_congr rfl fun g hg => by rw [polygonOf_start U (Finset.mem_Icc.1 hg).2]
  exact polygon ▸ simeq_spec (mul_pos (Nat.cast_pos.2 (dimV_pos ν)) (exp_pos _))

section
omit [Pow2Rule.Sound]

omit [Part3.Apps] [Pow2Rule] in
/-- Lemma C.4 (c) for `W = U` and the given pseudo-basis. -/
theorem normDet_given : normDet U.T U.ideal (fun i => Pi.single i 1) = expDeg U.T U.lat.carrierModule := by
  have given := U.over.exp_deg_eq U.isPseudoBasis
  rw [finrank_EN, Nat.cast_pow, Nat.cast_ofNat, U.over.exp_deg U.lat.finitelyGenerated] at given
  exact_mod_cast given.symm

theorem plain_slackText {S : Interface} (b : ℕ) :
    (slackText (S := S) U b).Plain (expDeg U.T U.lat.carrierModule, startOf U b) :=
  (Plain.step.congr (normDet_given U)).bind (.step_bind .pure)

omit [Part3.Apps] [Pow2Rule] in
variable {U} in
theorem heightAt_chain {W : List (Span k δ)} (h₀ : ⊥ ∈ chainOf U.lat.saturatedCut W)
    (h₁ : ⊤ ∈ chainOf U.lat.saturatedCut W) {g : ℕ} (hg : g < δ) :
    heightAt (2 ^ k) (U.corners W) g = U.lat.polygonOf (chainOf U.lat.saturatedCut W) g :=
  U.heightAt_corners (HermitianLattice.saturatedCut_mem_satSet.1 (U.lat.saturatedCut_bot.symm ▸ h₀))
    (HermitianLattice.saturatedCut_mem_satSet.1 (U.lat.saturatedCut_top.symm ▸ h₁)) hg

end

theorem near_sumOf (M : ℕ) (Θ : ℚ) (W : List (Span k δ)) (A : ℚ) (g m : ℕ) (h₀ : ⊥ ∈ chainOf U.lat.saturatedCut W)
    (h₁ : ⊤ ∈ chainOf U.lat.saturatedCut W) (hg : g < δ) : Near (sumOf (2 ^ k) δ M Θ (U.corners W) A g m)
      (exp (2 * m * U.lat.polygonOf (chainOf U.lat.saturatedCut W) g + (1 - 1 / (2 * tau δ)) * A * tg δ g * m +
        A * M / 2 +
        cErr Const.Cc (2 ^ k) δ M - 22 * log Θ - 2)) :=
  heightAt_chain h₀ h₁ hg ▸ simeq_spec (exp_pos _)

end QL.Approx
