/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Part of the Zeta23 formalization.

Zeta23/XiPrime/PrimeSide/PPUpper.lean — the Frobenius UPPER bound for the P-part Gram
matrix of an arbitrary Dirichlet polynomial (consumed by Lemma 6.1, where it is applied to the
re-expansion coefficients e_r of [XF′] §6).

  Σ_{k,l<d} Q_{kl}(e)²  ≤  K·L²·( T·L·Σ‖e‖²/N + L·Σ‖e‖² + L·S₁(e)² + L·l·log l·(l + S₁(e))² ),
  Q_{kl}(e) := ∫ φ̂(τ−τ_k) φ̂(τ−τ_l) P_e(X;τ) dτ = GentryNu (Pc p.X e) p F k l,
for T ≥ T₀ under LocalHypsCore, e 1 = 0.  Route: [lem:ends] for the density ν = P_e alone
(lem_ends_nu with B = l + S₁/π) turns Σ Q² into L²·𝓜[P_e,P_e] + O(L³ l log l B²), and [prop:PP]
for P_e (PPInput) with g ≤ L bounds 𝓜[P_e,P_e].
-/
import Zeta23.XiPrime.PrimeSide.Concrete

noncomputable section

open Real Filter MeasureTheory Set
open scoped BigOperators

namespace Zeta23
namespace XiPrime

open PrimeSide

/-- NuBound for `P_e` (regime `l ≥ 0`). -/
lemma nuBound_Pc' {p : Setting} (hl : 0 ≤ p.l) (e : ℕ → ℂ) :
    NuBound p (p.l + (1 / π) * S1 e p.X) (Pc p.X e) := fun τ => by
  linarith [Pc_abs_le p.X e τ, le_max_right (Real.log (|τ| / (4 * p.T))) 0]

/-- `Σ ‖e‖²/N · g(log N) ≤ L · Σ ‖e‖²/N` since `0 ≤ g ≤ A_φ ≤ L`. -/
lemma sumW2g_le {cϱ : ℝ} {p : Setting} {F : LocalFun} (hF : LocalHypsCore cϱ p F) (e : ℕ → ℂ) :
    sumW2g e p.X F.g ≤ p.L * sumSqDivW e p.X := by
  rw [sumW2g, sumSqDivW, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have hg : F.g (Real.log n) ≤ p.L :=
    (hF.g_le_Aphi _).trans ((hF.Aphi_le _).trans
      (max_le (by linarith [abs_nonneg (Real.log (n:ℝ))]) hF.L_pos.le))
  exact (mul_le_mul_of_nonneg_left hg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))).trans_eq
    (mul_comm _ _)

/-- **Frobenius upper bound for the P-part Gram matrix of an arbitrary Dirichlet polynomial.** -/
theorem frobSq_Ppart_le (hPP : PPInput) {C : ℝ} (hMV : Zeta23.MVHilbert C) (hC : 0 < C)
    (cϱ lam : ℝ) (_hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ K T₀ : ℝ, ∀ (p : Setting) (F : LocalFun) (e : ℕ → ℂ), p.lam = lam → T₀ ≤ p.T →
      LocalHypsCore cϱ p F → e 1 = 0 →
      ∑ k : Fin p.d, ∑ l : Fin p.d, GentryNu (Pc p.X e) p F k l ^ 2
        ≤ K * p.L ^ 2 * (p.T * p.L * sumSqDivW e p.X + p.L * sumSqW e p.X
            + p.L * S1 e p.X ^ 2 + p.L * p.l * Real.log p.l * (p.l + S1 e p.X) ^ 2) := by
  obtain ⟨Kpp, hK⟩ := hPP C cϱ hMV hC
  obtain ⟨Ce, T₁, hCe⟩ := lem_ends_nu cϱ lam
  refine ⟨max (1 / π + max Kpp 0) (max Ce 0) + 1, max T₁ 1, fun p F e hplam hT hF he1 => ?_⟩
  have hT1 : 1 ≤ p.T := (le_max_right _ _).trans hT
  have hL := hF.L_pos; have hl1 := hF.one_le_l; have hl0 : 0 ≤ p.l := by linarith
  have hT0 : 0 ≤ p.T := by linarith
  have hS := S1_nonneg e p.X; have h1 := sumSqDivW_nonneg e p.X; have h2 := sumSqW_nonneg e p.X
  have hlog : 0 ≤ Real.log p.l := Real.log_nonneg hl1
  have hπ := Real.pi_pos; have hπ3 := Real.pi_gt_three
  set B := p.l + (1 / π) * S1 e p.X
  have hends := (abs_le.1 (hCe p F B (Pc p.X e) hplam ((le_max_left _ _).trans hT) hF
    (Pc_continuous p.X e) (nuBound_Pc' hl0 e) (le_add_of_nonneg_right (by positivity)))).2
  have hpp := (abs_le.1 (hK p F e hF hT1 he1)).2
  have hB2 : B ^ 2 ≤ (p.l + S1 e p.X) ^ 2 := pow_le_pow_left₀ (by dsimp [B]; positivity)
    (by dsimp [B]; have : (1 / π) * S1 e p.X ≤ S1 e p.X := by rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hπ]; nlinarith
        linarith) 2
  set A := p.T * p.L * sumSqDivW e p.X + p.L * sumSqW e p.X + p.L * S1 e p.X ^ 2
  set E := p.L * p.l * Real.log p.l * (p.l + S1 e p.X) ^ 2
  have hCe' : Ce * (p.L * p.l * Real.log p.l * B ^ 2) ≤ max Ce 0 * E :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans (by dsimp [E]; gcongr)
  have hK' : Kpp * p.L * (sumSqDivW e p.X + sumSqW e p.X + S1 e p.X ^ 2) ≤ max Kpp 0 * A := by
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by dsimp [A]; nlinarith [mul_nonneg hL.le h1]) (le_max_right _ _))
  have hmain : p.T / π * sumW2g e p.X F.g ≤ (1 / π) * A :=
    (mul_le_mul_of_nonneg_left (sumW2g_le hF e) (by positivity)).trans <| by
      rw [show p.T / π * (p.L * sumSqDivW e p.X) = (1 / π) * (p.T * p.L * sumSqDivW e p.X) by ring]
      exact mul_le_mul_of_nonneg_left
        (by dsimp [A]; nlinarith [mul_nonneg hL.le h2, mul_nonneg hL.le (sq_nonneg (S1 e p.X))]) (by positivity)
  have key : (p.L)⁻¹ ^ 2 * ∑ k : Fin p.d, ∑ l : Fin p.d, GentryNu (Pc p.X e) p F k l ^ 2
      ≤ (1 / π + max Kpp 0) * A + max Ce 0 * E := by
    change _ - Mform F.Phi p.T (Pc p.X e) (Pc p.X e) ≤ _ at hends
    linarith [hends, hpp, hmain, hK', hCe']
  have hsum : (1 / π + max Kpp 0) * A + max Ce 0 * E
      ≤ (max (1 / π + max Kpp 0) (max Ce 0) + 1) * (A + E) := by
    nlinarith [le_max_left (1 / π + max Kpp 0) (max Ce 0), le_max_right (1 / π + max Kpp 0) (max Ce 0),
      show 0 ≤ A by dsimp [A]; positivity, show 0 ≤ E by dsimp [E]; positivity]
  have hfin : ∑ k : Fin p.d, ∑ l : Fin p.d, GentryNu (Pc p.X e) p F k l ^ 2
      = p.L ^ 2 * ((p.L)⁻¹ ^ 2 * ∑ k : Fin p.d, ∑ l : Fin p.d, GentryNu (Pc p.X e) p F k l ^ 2) := by
    field_simp
  rw [hfin]
  exact (mul_le_mul_of_nonneg_left (key.trans hsum) (sq_nonneg _)).trans_eq (by dsimp only [A, E]; ring)

end XiPrime
end Zeta23
