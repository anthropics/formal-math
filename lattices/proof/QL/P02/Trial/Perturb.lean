/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Logs.Basic
public import QLStatement.P02.Lemmas.Notions
import QL.P02.Background.Basic
import QL.Analysis.Matrix.OpNorm
public import QLStatement.Base.Math.Coupling
import QL.Prob.Coupling.LiftsLaw

/-! # Paper 2, Section 6.1: measurability of the outputs of trials; Lemma A.3 -/

public section

namespace QL.P02

open Real MeasureTheory Matrix

variable {n : ℕ}

instance : DiscreteMeasurableSpace (Ret n) := ⟨fun _ => trivial⟩
instance : Countable (Ret n) := inferInstanceAs (Countable (Option (QVec n)))

instance (μ : PMF (QOut n)) : IsProbabilityMeasure (realLaw μ) := by unfold realLaw; infer_instance

theorem measurableSet_outside (X : Set (Vec (Fin n))) : MeasurableSet (Outside X) :=
  measurable_snd (MeasurableSet.of_discrete (s := {r : Ret n | ∃ u, r = some u ∧ toSpace u ∉ X}))

theorem measurable_outEntry (i j : Fin n) : Measurable fun o : TrialOut n => o.1 i j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)

/-- Proof of Lemma A.3: as `‖R‖_F + ‖R'‖_F ≤ 3 n K`, the expectations differ by at most `ε + 3 n K ε`; they are compared
along their difference `D`. -/
private theorem frob_meanMat_sub_le {μ μ' : Measure (TrialOut n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {K e : ℝ} (hK : 0 < n * K) (mom : ∀ᵐ o ∂μ, ∀ i j, |o.1 i j| ≤ K) (mom' : ∀ᵐ o ∂μ', ∀ i j, |o.1 i j| ≤ 2 * K)
    (close : Measure.Coupled (Close e) μ μ' e) : frob (meanMat μ (·.1) - meanMat μ' (·.1)) ≤ e + 3 * n * K * e := by
  set D := meanMat μ (·.1) - meanMat μ' (·.1)
  have he : 0 ≤ e := close.nonneg
  obtain zero | pos := (norm_nonneg (matVec D)).eq_or_lt
  · rw [frob, ← zero]
    nlinarith
  have K0 : 0 < K := pos_of_mul_pos_right hK n.cast_nonneg
  have meas : Measurable fun o : TrialOut n => (Dᵀ * o.1).trace := by
    simp only [trace, diag, mul_apply]; fun_prop
  have pair (A : Matrix (Fin n) (Fin n) ℝ) : |(Dᵀ * A).trace| ≤ frob D * frob A := by
    simpa using abs_trace_mul_le Dᵀ A
  have bound {ν : Measure (TrialOut n)} {c : ℝ} (hc : 0 ≤ c) (h : ∀ᵐ o ∂ν, ∀ i j, |o.1 i j| ≤ c) :
      ∀ᵐ o ∂ν, |(Dᵀ * o.1).trace| ≤ frob D * (n * c) :=
    h.mono fun o ho => (pair _).trans (by gcongr; simpa using frob_le_card_mul hc ho)
  have mean {ν : Measure (TrialOut n)} [IsProbabilityMeasure ν] {c : ℝ} (h : ∀ᵐ o ∂ν, ∀ i j, |o.1 i j| ≤ c) :
      ∫ o, (Dᵀ * o.1).trace ∂ν = (Dᵀ * meanMat ν (·.1)).trace :=
    (map_meanMat (integrable_ofMat fun i j => .of_bound (measurable_outEntry i j).aestronglyMeasurable c
      (h.mono fun _ h => h i j)) (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ Dᵀ)).2.symm
  have int : Integrable (fun o : TrialOut n => (Dᵀ * o.1).trace) μ :=
    .of_bound meas.aestronglyMeasurable _ (bound K0.le mom)
  have int' : Integrable (fun o : TrialOut n => (Dᵀ * o.1).trace) μ' :=
    .of_bound meas.aestronglyMeasurable _ (bound (by positivity) mom')
  have near (o o' : TrialOut n) (h : Close e o o') : (Dᵀ * o.1).trace ≤ (Dᵀ * o'.1).trace + frob D * e := by
    rw [← sub_le_iff_le_add', ← trace_sub, ← Matrix.mul_sub]
    exact (le_abs_self _).trans ((pair _).trans (mul_le_mul_of_nonneg_left h.1 pos.le))
  have upper : ∀ᵐ o ∂μ, (Dᵀ * o.1).trace ≤ -(frob D * (n * (2 * K))) + frob D * (3 * n * K) :=
    (bound K0.le mom).mono fun o ho => by linarith [(abs_le.1 ho).2]
  have lower : ∀ᵐ o ∂μ', -(frob D * (n * (2 * K))) ≤ (Dᵀ * o.1).trace + frob D * e :=
    (bound (by positivity) mom').mono fun o ho => by linarith [(abs_le.1 ho).1, mul_nonneg pos.le he]
  have coupled := (Lifts.of_coupled close).integral_le he int (meas.add_const (frob D * e))
    (int'.add (integrable_const _)) (mul_pos pos (by linarith)) upper lower near
  rw [integral_add int' (integrable_const _), mean mom, mean mom', integral_const, probReal_univ, one_smul] at coupled
  refine le_of_mul_le_mul_left ?_ pos
  calc frob D * frob D = (Dᵀ * meanMat μ (·.1)).trace - (Dᵀ * meanMat μ' (·.1)).trace := by
        rw [← sq, frob_sq_eq_trace, ← trace_sub, ← Matrix.mul_sub]
    _ ≤ frob D * (e + 3 * n * K * e) := by linarith

/-- PAPER. P02 Lemma A.3. -/
theorem IsStrong.perturb {ε κ K e : ℝ} {b P s : ℚ} {B : List (QVec n)} {μ μ' : Measure (TrialOut n)}
    (hp : TrialParams n ε b P κ K) (h : IsStrong ε b P κ K B s μ)
    (cols : ∀ᵐ o ∂μ', ∀ j, WithLp.toLp 2 (o.1.col j) ∈ spanL B)
    (vec : ∀ᵐ o ∂μ', ∀ u, o.2 = some u → toSpace u ∈ latL B ∧ ‖toSpace u‖ ≤ b * s)
    (mom : ∀ᵐ o ∂μ', ∀ i j, |o.1 i j| ≤ 2 * K) (close : Measure.Coupled (Close e) μ μ' e)
    (he' : e ≤ κ / (10 ^ 4 * n ^ 3 * K)) :
    IsTrial ε b P κ (2 * K) B s μ' ∧ (Spread ε P (1.1 * κ) B s μ → Spread ε P κ B s μ') := by
  have := h.prob
  have := close.isProbabilityMeasure_right
  have he : 0 ≤ e := close.nonneg
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
  have hK : 1 ≤ K := hp.one_le_K
  have hκ : 0 < κ := hp.kappa_pos
  have error : e + 3 * n * K * e ≤ κ / (2000 * n ^ 2) := by
    grw [he']
    logs
  set D := meanMat μ (·.1) - meanMat μ' (·.1) with hD
  have near : frob D ≤ κ / (2000 * n ^ 2) := (frob_meanMat_sub_le (by positivity) h.mom mom close).trans error
  have outside (X) : μ.real (Outside X) ≤ μ'.real (Outside X) + e :=
    (Lifts.of_coupled close).real_le he (measurableSet_outside X) (measurableSet_outside X)
      fun o o' h ho => by simpa [Outside, ← h.2] using ho
  have trace_le : D.trace ≤ κ / 2000 :=
    calc D.trace ≤ √n * (κ / (2000 * n ^ 2)) := by grw [le_abs_self D.trace, abs_trace_le_frob, near, Fintype.card_fin]
      _ ≤ κ / 2000 := by logs
  have small : e ≤ κ / 2000 := ((le_add_of_nonneg_right (by positivity)).trans error).trans (by logs)
  have slack : κ / 2000 + 10 * e ≤ 0.1 * κ := by linarith
  rw [hD, trace_sub] at trace_le
  clear small
  refine ⟨⟨inferInstance, cols, vec, fun w hw => ?_, fun S hS => ?_, mom⟩, fun hs v hv h0 le X hX hd => ?_⟩
  · calc ‖lin (meanMat μ' (·.1))ᵀ w‖ = ‖lin (meanMat μ (·.1))ᵀ w - lin Dᵀ w‖ := by simp [hD]
      _ ≤ κ * ‖w‖ / (200 * n ^ 2) + κ / (2000 * n ^ 2) * ‖w‖ := by
          grw [norm_sub_le, h.blind w hw, norm_lin_le, l2_opNorm_le_frob, frob_transpose, near]
      _ = (1 / 200 + 1 / 2000) * (κ * ‖w‖ / n ^ 2) := by ring
      _ ≤ (1 / 200 + (1 / 100 - 1 / 200)) * (κ * ‖w‖ / n ^ 2) := by gcongr; norm_num
      _ = _ := by ring
  · linarith [h.dich S hS, outside S]
  · linarith [hs v hv h0 le X hX hd, outside X]

end QL.P02
