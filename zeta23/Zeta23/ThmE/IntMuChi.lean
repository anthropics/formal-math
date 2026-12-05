/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/IntMuChi.lean — the [eq:muints]-type integrals for μ_χ: the
int_mu / int_mu_sq fields of GammaFactsChi κ q.

Generic continuous-g lemmas live in `Zeta23.MuInts` (`GammaFacts/IntMu.lean`);
this file re-exports thin wrappers and builds the μ_χ / q-uniform forms.
-/
import Zeta23.ThmE.Hypotheses
import Zeta23.GammaFacts.IntMu

noncomputable section

namespace Zeta23
namespace ThmE
namespace IntMuChi

open MeasureTheory intervalIntegral

section Generic

variable {g : ℝ → ℝ}

theorem int_g_explicit (hcont : Continuous g) {C : ℝ}
    (hC : ∀ τ : ℝ, 1 ≤ |τ| →
      |g τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2)
    {T : ℝ} (hT : 1 ≤ T) :
    |(∫ τ in T..(2 * T), g τ) - T * ell1 T / (2 * Real.pi)| ≤ C / T :=
  MuInts.int_g_explicit hcont hC hT

theorem int_g_sq_explicit (hcont : Continuous g) {C : ℝ}
    (hC : ∀ τ : ℝ, 1 ≤ |τ| →
      |g τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2)
    {T : ℝ} (hT : max (2 * Real.pi * Real.exp 4) (32 * Real.pi ^ 2 * (C * (1 + C) + 1)) ≤ T) :
    |(∫ τ in T..(2 * T), g τ ^ 2) - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
      ≤ (8 * (1 + 2 * Real.log 2 ^ 2) + 1) * (T * ell1 T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2 :=
  MuInts.int_g_sq_explicit hcont hC hT

theorem int_g_of_stirling (hcont : Continuous g)
    (hst : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
      |g τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(∫ τ in T..(2 * T), g τ) - T * ell1 T / (2 * Real.pi)| ≤ C / T :=
  MuInts.int_g_of_stirling hcont hst

theorem int_g_sq_of_stirling (hcont : Continuous g)
    (hst : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
      |g τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(∫ τ in T..(2 * T), g τ ^ 2) - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
        ≤ C * (T * ell1 T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2 :=
  MuInts.int_g_sq_of_stirling hcont hst

end Generic

/-! ## μ_χ -/

variable {κ q : ℕ}

lemma ell1q_eq (hq : 1 ≤ q) {T : ℝ} (hT : 0 < T) : ell1q q T = ell1 T + Real.log q := by
  unfold ell1q ell1 l
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [show (q : ℝ) * T / (2 * Real.pi) = q * (T / (2 * Real.pi)) by ring,
    Real.log_mul hq0.ne' (by positivity)]
  ring


/-! ## q-uniform versions for μ_χ (constants depend only on the Stirling constant) -/

/-- **q-uniform GammaFactsChiBounded.int_mu**: given the Stirling constant C (q-free), the error
constant is C and the threshold is 1, for every κ, q ≥ 1. -/
theorem int_muq_uniform (C : ℝ) : ∀ (κ q : ℕ), 1 ≤ q → Continuous (muq κ q) →
    (∀ τ : ℝ, 1 ≤ |τ| →
      |muq κ q τ - (1 / (2 * Real.pi)) * Real.log (q * |τ| / (2 * Real.pi))| ≤ C / τ ^ 2) →
    ∀ T : ℝ, 1 ≤ T →
      |(∫ τ in T..(2 * T), muq κ q τ) - T * ell1q q T / (2 * Real.pi)| ≤ C / T := by
  intro κ q hq hcont hst T hT
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hT0 : 0 < T := by linarith
  set c₀ : ℝ := Real.log q / (2 * Real.pi) with hc₀
  set g : ℝ → ℝ := fun τ => muq κ q τ - c₀ with hg
  have hgcont : Continuous g := hcont.sub continuous_const
  have hgst : ∀ τ : ℝ, 1 ≤ |τ| →
      |g τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2 := by
    intro τ hτ
    have hτ0 : 0 < |τ| := by linarith
    have e : g τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))
        = muq κ q τ - (1 / (2 * Real.pi)) * Real.log (q * |τ| / (2 * Real.pi)) := by
      rw [hg, hc₀]
      simp only
      rw [show (q : ℝ) * |τ| / (2 * Real.pi) = q * (|τ| / (2 * Real.pi)) by ring,
        Real.log_mul hq0.ne' (by positivity)]
      ring
    rw [e]
    exact hst τ hτ
  have hmain := int_g_explicit hgcont hgst hT
  have hgi : IntervalIntegrable g volume T (2 * T) := hgcont.intervalIntegrable _ _
  have hci : IntervalIntegrable (fun _ : ℝ => c₀) volume T (2 * T) := _root_.intervalIntegrable_const
  have hsplit : (∫ τ in T..(2 * T), muq κ q τ) = (∫ τ in T..(2 * T), g τ) + c₀ * T := by
    have e1 : (∫ τ in T..(2 * T), muq κ q τ) = ∫ τ in T..(2 * T), (g τ + c₀) := by
      apply intervalIntegral.integral_congr
      intro τ _
      rw [hg]
      ring
    rw [e1, intervalIntegral.integral_add hgi hci, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hsplit, ell1q_eq hq hT0]
  have e2 : (∫ τ in T..(2 * T), g τ) + c₀ * T - T * (ell1 T + Real.log q) / (2 * Real.pi)
      = (∫ τ in T..(2 * T), g τ) - T * ell1 T / (2 * Real.pi) := by
    rw [hc₀]; ring
  rw [e2]
  exact hmain

set_option maxHeartbeats 800000 in
/-- **q-uniform GammaFactsChiBounded.int_mu_sq**: constants depend only on the Stirling constant C:
threshold T₀(C) := max (2π e⁴) (32π²(C(1+C)+1)) (≥ 2π e² and ≥ 1 automatically), error constant
K(C) := 8(1+2log²2)+1 + 4π·|C|. The log q of μ_χ never multiplies: 2c₀·|E₂| ≤ 2c₀C/T is absorbed by
ell1q ≥ 2π·c₀ (i.e. ell1q ≥ log q). -/
theorem int_muq_sq_uniform (C : ℝ) : ∀ (κ q : ℕ), 1 ≤ q → Continuous (muq κ q) →
    (∀ τ : ℝ, 1 ≤ |τ| →
      |muq κ q τ - (1 / (2 * Real.pi)) * Real.log (q * |τ| / (2 * Real.pi))| ≤ C / τ ^ 2) →
    ∀ T : ℝ, max (2 * Real.pi * Real.exp 4) (32 * Real.pi ^ 2 * (C * (1 + C) + 1)) ≤ T →
      |(∫ τ in T..(2 * T), muq κ q τ ^ 2) - T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)|
        ≤ (8 * (1 + 2 * Real.log 2 ^ 2) + 1 + 4 * Real.pi * |C|)
          * (T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2 := by
  intro κ q hq hcont hst T hT
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  set c₀ : ℝ := Real.log q / (2 * Real.pi) with hc₀
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀]; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hq)) (by positivity)
  set g : ℝ → ℝ := fun τ => muq κ q τ - c₀ with hg
  have hgcont : Continuous g := hcont.sub continuous_const
  have hgst : ∀ τ : ℝ, 1 ≤ |τ| →
      |g τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2 := by
    intro τ hτ
    have hτ0 : 0 < |τ| := by linarith
    have e : g τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))
        = muq κ q τ - (1 / (2 * Real.pi)) * Real.log (q * |τ| / (2 * Real.pi)) := by
      rw [hg, hc₀]
      simp only
      rw [show (q : ℝ) * |τ| / (2 * Real.pi) = q * (|τ| / (2 * Real.pi)) by ring,
        Real.log_mul hq0.ne' (by positivity)]
      ring
    rw [e]
    exact hst τ hτ
  have hC0 : 0 ≤ C := by
    have h := hst 1 (by norm_num)
    have := abs_nonneg (muq κ q 1 - 1 / (2 * Real.pi) * Real.log (q * |1| / (2 * Real.pi)))
    nlinarith
  -- thresholds
  have hTe4 : 2 * Real.pi * Real.exp 4 ≤ T := le_trans (le_max_left _ _) hT
  have hexp1 : (1 : ℝ) ≤ Real.exp 4 := by have := Real.add_one_le_exp (4 : ℝ); linarith
  have hT0 : (0 : ℝ) < T := by nlinarith [Real.exp_pos (4 : ℝ), Real.pi_gt_three]
  have hT1 : (1 : ℝ) ≤ T := by nlinarith [Real.pi_gt_three]
  have hl2 : (2 : ℝ) ≤ l T := by
    have h1 : Real.exp 4 ≤ T / (2 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 := Real.log_le_log (Real.exp_pos 4) h1
    rw [Real.log_exp] at h2
    unfold l
    linarith
  have hm : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hell1 : (1 : ℝ) ≤ ell1 T := by unfold ell1; nlinarith
  have hellq : ell1q q T = ell1 T + Real.log q := ell1q_eq hq hT0
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hell_le : ell1 T ≤ ell1q q T := by rw [hellq]; linarith
  have hellq1 : (1 : ℝ) ≤ ell1q q T := le_trans hell1 hell_le
  have hellq_c₀ : 2 * Real.pi * c₀ ≤ ell1q q T := by
    rw [hellq, hc₀]; field_simp; linarith
  -- sizes
  set X : ℝ := T * ell1 T ^ 2 / (4 * Real.pi ^ 2) with hX
  set Xq : ℝ := T * ell1q q T ^ 2 / (4 * Real.pi ^ 2) with hXq
  have hX0 : 0 ≤ X := by positivity
  have hXle : X ≤ Xq := by
    rw [hX, hXq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hT0.le
    nlinarith
  have hlpos : 0 < l T := by linarith
  have hl2' : 0 < l T ^ 2 := by positivity
  have hlT : l T ≤ T := by
    unfold l
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < T / (2 * Real.pi))
    have h2 : T / (2 * Real.pi) ≤ T := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
    linarith
  -- the c₀-free key: 2c₀ · (C/T) ≤ 4π·C · Xq / l²
  have hkey : 2 * c₀ * (C / T) ≤ (4 * Real.pi * C) * Xq / l T ^ 2 := by
    rw [hXq]
    rw [show 2 * c₀ * (C / T) = (2 * c₀ * C) / T by ring, div_le_div_iff₀ hT0 hl2']
    -- 2c₀C·l² ≤ 4πC·(T ell1q²/(4π²))·T
    have e : (4 * Real.pi * C) * (T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)) * T
        = (C / Real.pi) * (T ^ 2 * ell1q q T ^ 2) := by field_simp
    rw [e]
    -- ell1q² ≥ (2π c₀)·1
    have h1 : 2 * Real.pi * c₀ ≤ ell1q q T ^ 2 := by nlinarith [hellq_c₀, hellq1]
    have h2 : l T ^ 2 ≤ T ^ 2 := by nlinarith
    -- 2 c₀ C l² ≤ (C/π)·T²·(2π c₀) = 2 c₀ C T²  ≤ (C/π) T² ell1q²
    have h3 : 2 * c₀ * C * l T ^ 2 ≤ 2 * c₀ * C * T ^ 2 := by
      apply mul_le_mul_of_nonneg_left h2; positivity
    have h4 : 2 * c₀ * C * T ^ 2 = (C / Real.pi) * (T ^ 2 * (2 * Real.pi * c₀)) := by field_simp
    have h5 : (C / Real.pi) * (T ^ 2 * (2 * Real.pi * c₀)) ≤ (C / Real.pi) * (T ^ 2 * ell1q q T ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  -- generic estimates with explicit constants
  have E₁ := int_g_sq_explicit hgcont hgst hT
  have E₂ := int_g_explicit hgcont hgst hT1
  -- decomposition
  have hgi : IntervalIntegrable g volume T (2 * T) := hgcont.intervalIntegrable _ _
  have hg2i : IntervalIntegrable (fun τ => g τ ^ 2) volume T (2 * T) :=
    (hgcont.pow 2).intervalIntegrable _ _
  have hli : IntervalIntegrable (fun τ => (2 * c₀) * g τ) volume T (2 * T) := hgi.const_mul _
  have hci : IntervalIntegrable (fun _ : ℝ => c₀ ^ 2) volume T (2 * T) :=
    _root_.intervalIntegrable_const
  have hsplit : (∫ τ in T..(2 * T), muq κ q τ ^ 2)
      = (∫ τ in T..(2 * T), g τ ^ 2) + 2 * c₀ * (∫ τ in T..(2 * T), g τ) + c₀ ^ 2 * T := by
    have e1 : (∫ τ in T..(2 * T), muq κ q τ ^ 2)
        = ∫ τ in T..(2 * T), (g τ ^ 2 + ((2 * c₀) * g τ + c₀ ^ 2)) := by
      apply intervalIntegral.integral_congr
      intro τ _
      rw [hg]
      ring
    rw [e1, intervalIntegral.integral_add hg2i (hli.add hci), intervalIntegral.integral_add hli hci,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have htarget : Xq = X + 2 * c₀ * (T * ell1 T / (2 * Real.pi)) + c₀ ^ 2 * T := by
    rw [hXq, hX, hellq, hc₀]; field_simp; ring
  rw [hsplit]
  have ediff : (∫ τ in T..(2 * T), g τ ^ 2) + 2 * c₀ * (∫ τ in T..(2 * T), g τ) + c₀ ^ 2 * T - Xq
      = ((∫ τ in T..(2 * T), g τ ^ 2) - X)
        + 2 * c₀ * ((∫ τ in T..(2 * T), g τ) - T * ell1 T / (2 * Real.pi)) := by
    rw [htarget]; ring
  rw [ediff]
  set K₁ : ℝ := 8 * (1 + 2 * Real.log 2 ^ 2) + 1 with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have b1 : |(∫ τ in T..(2 * T), g τ ^ 2) - X| ≤ K₁ * Xq / l T ^ 2 := by
    calc |(∫ τ in T..(2 * T), g τ ^ 2) - X| ≤ K₁ * X / l T ^ 2 := E₁
      _ ≤ K₁ * Xq / l T ^ 2 := by
          apply div_le_div_of_nonneg_right _ hl2'.le
          exact mul_le_mul_of_nonneg_left hXle hK₁0
  have b2 : |2 * c₀ * ((∫ τ in T..(2 * T), g τ) - T * ell1 T / (2 * Real.pi))|
      ≤ (4 * Real.pi * C) * Xq / l T ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * c₀)]
    calc 2 * c₀ * |(∫ τ in T..(2 * T), g τ) - T * ell1 T / (2 * Real.pi)|
        ≤ 2 * c₀ * (C / T) := mul_le_mul_of_nonneg_left E₂ (by positivity)
      _ ≤ (4 * Real.pi * C) * Xq / l T ^ 2 := hkey
  have hCabs : 4 * Real.pi * C ≤ 4 * Real.pi * |C| := by
    apply mul_le_mul_of_nonneg_left (le_abs_self C); positivity
  have hXq0 : 0 ≤ Xq / l T ^ 2 := by positivity
  calc |((∫ τ in T..(2 * T), g τ ^ 2) - X)
        + 2 * c₀ * ((∫ τ in T..(2 * T), g τ) - T * ell1 T / (2 * Real.pi))|
      ≤ |(∫ τ in T..(2 * T), g τ ^ 2) - X|
        + |2 * c₀ * ((∫ τ in T..(2 * T), g τ) - T * ell1 T / (2 * Real.pi))| := abs_add_le _ _
    _ ≤ K₁ * Xq / l T ^ 2 + (4 * Real.pi * C) * Xq / l T ^ 2 := add_le_add b1 b2
    _ = (K₁ + 4 * Real.pi * C) * (Xq / l T ^ 2) := by ring
    _ ≤ (K₁ + 4 * Real.pi * |C|) * (Xq / l T ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hXq0; linarith
    _ = (K₁ + 4 * Real.pi * |C|) * Xq / l T ^ 2 := by ring


/-! ## μ_χ at fixed q (∃-forms, from the q-uniform versions) -/

/-- **GammaFactsChi.int_mu** from continuity + the Stirling field of μ_χ. -/
theorem int_muq_of_stirling (hq : 1 ≤ q) (hcont : Continuous (muq κ q))
    (hst : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
      |muq κ q τ - (1 / (2 * Real.pi)) * Real.log (q * |τ| / (2 * Real.pi))| ≤ C / τ ^ 2) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(∫ τ in T..(2 * T), muq κ q τ) - T * ell1q q T / (2 * Real.pi)| ≤ C / T := by
  obtain ⟨C, hC⟩ := hst
  exact ⟨C, 1, fun T hT => int_muq_uniform C κ q hq hcont hC T hT⟩

/-- **GammaFactsChi.int_mu_sq** from continuity + the Stirling field of μ_χ. -/
theorem int_muq_sq_of_stirling (hq : 1 ≤ q) (hcont : Continuous (muq κ q))
    (hst : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
      |muq κ q τ - (1 / (2 * Real.pi)) * Real.log (q * |τ| / (2 * Real.pi))| ≤ C / τ ^ 2) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(∫ τ in T..(2 * T), muq κ q τ ^ 2) - T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)|
        ≤ C * (T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2 := by
  obtain ⟨C, hC⟩ := hst
  exact ⟨_, _, fun T hT => int_muq_sq_uniform C κ q hq hcont hC T hT⟩

end IntMuChi
end ThmE
end Zeta23
