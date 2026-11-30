/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import QL.Prob.Measure.Pi
import QL.Prob.Measure.Subgaussian
public import QL.Tactic.Small

/-! # Successive runs whose laws depend on what precedes: supermartingales, the Azuma-Hoeffding inequality

A history of `J` runs lists, the latest first, the law `μ j` of each output given what precedes, and the output `ω j`.
-/

public section

namespace QL

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

variable {Ω ι : Type} [MeasurableSpace Ω] {L : Set (Measure Ω)} {J : ℕ} {c c' : ℝ≥0∞}
  {A B : (Fin J → Measure Ω) → (Fin J → Ω) → Prop}

/-- A supermartingale shows that `A` has probability at most `c` after `J` runs with laws in `L`. -/
@[expose] def Rare (L : Set (Measure Ω)) (J : ℕ) (A : (Fin J → Measure Ω) → (Fin J → Ω) → Prop) (c : ℝ≥0∞) : Prop :=
  ∃ F : ∀ k, (Fin k → Measure Ω) → (Fin k → Ω) → ℝ≥0∞, (∀ k μ, Measurable (F k μ)) ∧
  (∀ k μ ω, ∀ ν ∈ L, ∫⁻ a, F (k + 1) (Fin.cons ν μ) (Fin.cons a ω) ∂ν ≤ F k μ ω) ∧ (∀ μ ω, F 0 μ ω ≤ c) ∧
  ∀ μ ω, A μ ω → 1 ≤ F J μ ω

namespace Rare

theorem mono (h : Rare L J A c) (le : ∀ μ ω, B μ ω → A μ ω) (hc : c ≤ c') : Rare L J B c' :=
  have ⟨F, m, s, z, l⟩ := h; ⟨F, m, s, fun μ ω => (z μ ω).trans hc, fun μ ω b => l μ ω (le μ ω b)⟩

theorem never (h : ∀ μ ω, ¬A μ ω) : Rare L J A c :=
  ⟨0, fun _ _ => measurable_zero, fun _ _ _ _ _ => by simp, fun _ _ => zero_le, fun μ ω a => (h μ ω a).elim⟩

theorem exists_fintype [Fintype ι] {A : ι → (Fin J → Measure Ω) → (Fin J → Ω) → Prop} {c : ι → ℝ≥0∞}
    (h : ∀ i, Rare L J (A i) (c i)) : Rare L J (fun μ ω => ∃ i, A i μ ω) (∑ i, c i) := by
  choose F m s z l using h
  refine ⟨fun k μ ω => ∑ i, F i k μ ω, fun _ _ => Finset.measurable_fun_sum _ fun _ _ => m .., fun k μ ω ν hν => ?_,
    fun _ _ => Finset.sum_le_sum fun _ _ => z .., fun μ ω ⟨i, a⟩ => (l i μ ω a).trans
      (Finset.single_le_sum (f := (F · J μ ω)) (fun _ _ => zero_le) (Finset.mem_univ i))⟩
  exact (lintegral_finsetSum _ fun i _ => (m ..).comp (measurable_finCons ω)).trans_le
    (Finset.sum_le_sum fun i _ => s i k μ ω ν hν)

theorem or (h : Rare L J A c) (h' : Rare L J B c') : Rare L J (fun μ ω => A μ ω ∨ B μ ω) (c + c') := by
  simpa [or_comm] using exists_fintype (A := fun b => cond b A B) (c := fun b => cond b c c') (Bool.rec h' h)

/-- The exponential supermartingale. -/
theorem of_exp {g : Measure Ω → Ω → ℝ} (hg : ∀ ν, Measurable (g ν)) (h : ∀ ν ∈ L, ∫⁻ a, .ofReal (exp (g ν a)) ∂ν ≤ 1)
    (x : ℝ) : Rare L J (fun μ ω => x ≤ ∑ j, g (μ j) (ω j)) (.ofReal (exp (-x))) := by
  refine ⟨fun k μ ω => .ofReal (exp (∑ j, g (μ j) (ω j) - x)), fun _ _ => by fun_prop, fun k μ ω ν hν => ?_, by simp,
    fun μ ω a => ENNReal.one_le_ofReal.2 (one_le_exp (sub_nonneg.2 a))⟩
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_sub_assoc, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  rw [lintegral_mul_const _ (by fun_prop)]
  exact mul_le_of_le_one_left' (h ν hν)

/-- The Azuma-Hoeffding inequality, upper tail. -/
theorem azuma_upper {Y : Ω → ℝ} {K t : ℝ} (hY : Measurable Y) (hK : 0 < K) (ht : 0 < t)
    (h : ∀ ν ∈ L, IsProbabilityMeasure ν ∧ ∀ᵐ a ∂ν, |Y a| ≤ K) :
    Rare L J (fun μ ω => J * t ≤ ∑ j, (Y (ω j) - ∫ a, Y a ∂μ j)) (.ofReal (exp (-(J * t ^ 2 / (2 * K ^ 2))))) := by
  let c := t / K ^ 2
  refine (of_exp (g := fun ν a => c * (Y a - ∫ a, Y a ∂ν) - c ^ 2 * K ^ 2 / 2) (fun _ => by fun_prop)
    (fun ν hν => ?_) (J * t ^ 2 / (2 * K ^ 2))).mono (fun μ ω le => ?_) le_rfl
  · obtain ⟨_, h⟩ := h ν hν
    obtain ⟨int, small⟩ := integral_exp_centered_le_one hY.aemeasurable (h.mono fun _ h => abs_le.1 h) c
    rw [show c ^ 2 * (K - -K) ^ 2 / 8 = c ^ 2 * K ^ 2 / 2 by ring] at int small
    rwa [← ofReal_integral_eq_lintegral_ofReal int (.of_forall fun _ => exp_nonneg _), ENNReal.ofReal_le_one]
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc _ = c * (J * t) - J * (c ^ 2 * K ^ 2 / 2) := by simp only [c]; field_simp; ring
      _ ≤ _ := by gcongr

/-- The Azuma-Hoeffding inequality. -/
theorem azuma {Y : Ω → ℝ} {K t : ℝ} (hY : Measurable Y) (hK : 0 < K) (ht : 0 < t)
    (h : ∀ ν ∈ L, IsProbabilityMeasure ν ∧ ∀ᵐ a ∂ν, |Y a| ≤ K) :
    Rare L J (fun μ ω => J * t < |∑ j, (Y (ω j) - ∫ a, Y a ∂μ j)|)
      (.ofReal (2 * exp (-(J * t ^ 2 / (2 * K ^ 2))))) := by
  have lower := azuma_upper (J := J) (Y := fun a => -Y a) hY.neg hK ht fun ν hν => by simpa using h ν hν
  refine ((azuma_upper hY hK ht h).or lower).mono (fun μ ω lt => (lt_abs.1 lt).imp le_of_lt fun h => ?_)
    (by rw [two_mul (exp _), ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le])
  simpa only [← Finset.sum_neg_distrib, integral_neg, neg_sub, neg_sub_neg] using h.le

end Rare

end QL
