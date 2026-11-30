/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Int.Theta
public import QL.Gauss.Sum.Basic
public import QL.Prob.Sampling.InTurn
public import QL.Prob.Distance.NearConst
public import QL.Prob.Sampling.Reject
import QL.Num.Special.Exp
import QL.Gauss.Int.Law

/-! # The law of the sampler of Klein and of Gentry, Peikert and Vaikuntanathan

The integers `z_k, …, z_1` are drawn in turn, `z_i` from `D_(ℤ, s_i, c_i)`, where `c_i` depends on the `z_j` with `j >
i`. -/

public section

namespace QL.Klein

open Draw Real

variable {k : ℕ} {s : Fin k → ℝ} {c : (Fin k → ℤ) → Fin k → ℝ} {Q : (Fin k → ℤ) → ℝ} {ε : ℝ}

/-- The ratio bound for the method of Klein (proof of A.11, Step 1): if `p z = ρ(z) / ∏ᵢ M z i` with
`M z i = (1 ± ε) sᵢ`, then the ratios `p z / q z` for two values of `z` differ by a factor of at most
`γ = ((1 + ε)/(1 - ε))^k`; as both sums are `1`, the ratios lie between `γ⁻¹` and `γ`. -/
theorem _root_.QL.klein_ratio {α : Type*} [Nonempty α] {Q : α → ℝ} (hQ : GaussSummable Q) {p : PMF α}
    {M : α → Fin k → ℝ} (h1 : ε < 1) (flat : ∀ i, NearConst ε (M · i))
    (h : ∀ z, p.real z * ∏ i, M z i = Real.exp (-π * Q z)) :
    Proportional (nearRatio ε ^ k) (gaussianLaw Q) p := by
  have masses := (Proportional.prod (fun i => (flat i).proportional) .univ).mul_left p
  rw [Finset.card_fin] at masses
  refine (proportional_gaussianLaw hQ).one_trans (masses.congr (fun z => ?_) (by simp))
  rw [← h, ENNReal.ofReal_mul (p.real_nonneg z), ENNReal.ofReal_prod_of_nonneg fun i _ => ((flat i).pos h1 z).le,
    PMF.ofReal_real]

/-- The law of the integers. -/
@[expose] noncomputable def law (s : Fin k → ℝ) (c : (Fin k → ℤ) → Fin k → ℝ) : PMF (Fin k → ℤ) :=
  inTurn (fun i z => integerGaussianAt (s i) (c z i)) (List.finRange k).reverse

/-- The probability (5.1) of [BLPRS13]. -/
@[expose] noncomputable def keep (s : Fin k → ℝ) (c : (Fin k → ℤ) → Fin k → ℝ) (z : Fin k → ℤ) : ℝ :=
  ∏ i, intMass (s i) (c z i) / intMass (s i) 0

/-- The exponent `Q` is the sum of the exponents of the draws. -/
@[sign] structure Splits (s : Fin k → ℝ) (c : (Fin k → ℤ) → Fin k → ℝ) (Q : (Fin k → ℤ) → ℝ) : Prop where
  pos : ∀ i, 0 < s i
  tri : ∀ i z z', (∀ j, i < j → z j = z' j) → c z i = c z' i
  eq : ∀ z, Q z = ∑ i, (z i - c z i) ^ 2 / s i ^ 2

theorem keep_mem (hs : ∀ i, 0 < s i) (z) : keep s c z ∈ Set.Icc 0 1 := by
  have nonneg i : 0 ≤ intMass (s i) (c z i) / intMass (s i) 0 :=
    (div_pos (intMass_pos (hs i) _) (intMass_pos (hs i) _)).le
  have le_one i : intMass (s i) (c z i) / intMass (s i) 0 ≤ 1 :=
    (div_le_one (intMass_pos (hs i) _)).2 (intMass_le_zero (hs i) _)
  exact ⟨Finset.prod_nonneg fun i _ => nonneg i, Finset.prod_le_one₀ (fun i _ => nonneg i) fun i _ => le_one i⟩

namespace Splits

variable (h : Splits s c Q)
include h

/-- `z` is produced with probability `ρ(z) / ∏ ρ_(s_i)(ℤ - c_i)`. -/
theorem real_law (z) : (law s c).real z * ∏ i, intMass (s i) (c z i) = exp (-π * Q z) := by
  have later i j z x (le : j ≤ i) : integerGaussianAt (s i) (c (Function.update z j x) i) =
      integerGaussianAt (s i) (c z i) := by
    rw [h.tri i _ z fun l lt => Function.update_of_ne (le.trans_lt lt).ne' ..]
  rw [law, real_inTurn_all later, h.eq, ← Finset.prod_mul_distrib, Finset.mul_sum, exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integerGaussianAt_eq (h.pos i), gaussianLaw_real (gaussSummable_int (h.pos i) _), ← intMass,
      div_mul_cancel₀ _ (intMass_pos (h.pos i) _).ne']

theorem summable : GaussSummable Q := by
  have bound := (law s c).summable_real.mul_right (∏ i, intMass (s i) 0)
  refine .of_nonneg_of_le (fun _ => (exp_pos _).le) (fun z => ?_) bound
  rw [← h.real_law]
  gcongr with i
  exact intMass_le_zero (h.pos i) _

/-- `z` is produced and kept with a probability that is proportional to `ρ(z)`. -/
theorem real_mul_keep (z) :
    (law s c).real z * keep s c z = gaussianSum Q / (∏ i, intMass (s i) 0) * (gaussianLaw Q).real z := by
  rw [keep, Finset.prod_div_distrib, ← mul_div_assoc, h.real_law, gaussianLaw_real h.summable, div_mul_div_comm,
    mul_comm (∏ _, _), mul_div_mul_left _ _ (gaussianSum_pos h.summable).ne']

/-- If the masses `ρ_(s_i)(ℤ - x)` are `(1 ± ε) s_i`, the error is at most `2 k ε`. -/
theorem tv_law_le (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2)
    (hm : ∀ i x, (1 - ε) * s i ≤ intMass (s i) x ∧ intMass (s i) x ≤ (1 + ε) * s i) :
    (law s c).totalVariation (gaussianLaw Q) ≤ k * (2 * ε) := by
  have close := (klein_ratio h.summable (by linarith) (fun i => ⟨s i, h.pos i, fun _ => hm ..⟩) h.real_law).tv_le
  rw [PMF.tv_comm, NNReal.coe_pow] at close
  linarith [one_sub_le_nearRatio_pow h0 h1 k]

end Splits

/-! ## Widths `s_i = √q_i` with `q_i ≥ ln (2k + 4) / π` -/

section
variable {q : Fin k → ℝ} (hq : ∀ i, log (2 * k + 4) / π ≤ q i)
include hq

theorem theta_pos (i) (x : ℝ) : 0 < intTheta (q i) x := by linarith [(intTheta_mem_one i.pos (hq i) x).1]

theorem keep_eq (z) : keep (fun i => √(q i)) c z = ∏ i, intTheta (q i) (c z i) / intTheta (q i) 0 := by
  refine Finset.prod_congr rfl fun i _ => ?_
  have pos : 0 < q i := by linarith [le_of_log_le i.pos (hq i)]
  rw [intMass_eq_intTheta pos, intMass_eq_intTheta pos, mul_div_mul_left _ _ (sqrt_pos.2 pos).ne']

/-- A vector is kept with probability at least `(k / (k + 2))^k ≥ e⁻²`. -/
theorem le_keep (z) : exp (-2) ≤ keep (fun i => √(q i)) c z := by
  have factor i : (k / (k + 2) : ℝ) ≤ intTheta (q i) (c z i) / intTheta (q i) 0 := by
    rw [show (k / (k + 2) : ℝ) = (1 - 1 / (k + 1)) / (1 + 1 / (k + 1)) by field_simp; ring]
    exact div_le_div₀ (theta_pos hq ..).le (intTheta_mem i.pos (hq i) _).1 (theta_pos hq ..)
      (intTheta_mem i.pos (hq i) 0).2.2
  calc exp (-2) ≤ ∏ _ : Fin k, (k / (k + 2) : ℝ) := by simpa [div_pow] using exp_neg_two_le_div_pow k
    _ ≤ ∏ i, intTheta (q i) (c z i) / intTheta (q i) 0 :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => factor i
    _ = _ := (keep_eq hq z).symm

/-- An iteration of the rejection sampling puts out `z` with probability `a D(z)`, where `a ≥ e⁻²`. -/
theorem Splits.exists_accept (h : Splits (fun i => √(q i)) c Q) : ∃ a ∈ Set.Icc (exp (-2)) 1,
    ∀ z, (law (fun i => √(q i)) c).real z * keep (fun i => √(q i)) c z = a * (gaussianLaw Q).real z := by
  have abs_le z : |keep (fun i => √(q i)) c z| ≤ 1 := (abs_of_nonneg (keep_mem h.pos z).1).trans_le (keep_mem h.pos z).2
  exact ⟨_, accept_mem h.real_mul_keep (le_keep hq) abs_le, h.real_mul_keep⟩

end

end QL.Klein
