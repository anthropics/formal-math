/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Lemmas.Steps
public import QL.Close.Short.FP
import QL.Text.Alg.Records.Queries
import QL.Text.Party.Unfold
import QL.P03.Estimate.Estimators
import QL.P03.Estimate.Sizes
import QL.P03.Extrapolate.Dense
import QL.P03.Extrapolate.Extra
import QL.P03.Limits.Lower
import QL.P03.Quotient.Dilate
import QL.P03.Quotient.Run
import Mathlib.Analysis.Complex.ExponentialBounds
import QL.P03.Quotient.Params
import QL.Algo.Lattice.Rat.Basic
import QL.Lattice.Euclid.Flag.Basic

/-! # Paper 3: Proposition 8.8, Lemma 11.1, and witnesses for the hypotheses of Sections 8 and 10 -/

public section

namespace QL.P03

open P02 Euclid Alg Machine Real
open scoped InnerProductSpace

/-- PAPER. P03 Proposition 8.8 for real data, from its parts in `QL/P03/Quotient/Run`, which hold for data in any field
of real numbers and which Section 11 applies; it does not matter how real numbers are recorded. -/
theorem preprocessing [Enc ℝ] {n} {B : Matrix (Fin n) (Fin n) ℝ} {τ2 δ H2 : ℝ} (hd : Data B τ2) (hp : Params n δ H2) :
    Preprocesses B τ2 δ H2 hp.one_le := by
  have total (q) : ∃ x, anyAns B τ2 δ q x := by
    obtain (ψ | q) | q := q
    exacts [exists_lllAns hd ψ, exists_chooseAns hd hp.toRange q, ⟨fun _ => 0, trivial⟩]
  refine ⟨⟨total, exists_unfolds total (ne_top_of_le_ne_top (by finiteness) (reduce_events hd hp))⟩,
    fun _ h => h.length_le hd hp, fun l o run => ?_, fun ψ h l o run => ?_, fun _ h => (h.profile hd).2,
    fun _ h => h.gs_lt hd hp, fun a ha hadv => ⟨exists_out_reduce hd hp _ a, reduce_good hd hp ha hadv⟩⟩
  · refine mod_cast (run.countP_le (p := cntStep4) ?_).trans (reduce_cntStep4 hd hp)
    rintro ((_ | ⟨_, _, _ | _⟩) | _) <;> simp [cntStep4]
  · refine mod_cast (run.countP_le (p := cntEst) ?_).trans (gather_cntEst hd hp (h.profile hd).1)
    rintro (_ | _) <;> simp [cntEst]

/-- No assumption. Lemma 11.1 on the machine. -/
theorem exists_boundedSizes : ∃ᵈ (s : Source) (C : ℕ), BoundedSizes s.plain C := by
  have value : Poly (.given fun x : ℕ × ℕ × ℕ => x) fun x => hPsi x.1 x.2.1 x.2.2 := by poly [hPsi]
  obtain ⟨s, C, computes⟩ := value.exists_fp
  exact ⟨s, C, computes C le_rfl, fun _ _ _ _ _ _ hd hp _ _ _ => DyadicRun.bounded hd hp⟩

/-! ## The hypotheses can be satisfied -/

/-- The pair `(Id, W)` of rank two. -/
private abbrev plane (W : List (Fin 2 → ℚ)) : Rep ℚ 2 := ⟨2, two_pos, le_rfl, 1, W⟩

/-- The basis `diag(1, 6/5)`. -/
private abbrev narrow : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 6 / 5]

private theorem data_narrow : Data narrow 1 := ⟨by simp, one_pos⟩

private theorem params_one : Params 2 (1 : ℚ) 1 := by
  have height : log (8 * (2 : ℕ) / re (1 : ℚ)) = 4 * log 2 := by
    rw [← Nat.cast_ofNat (n := 4), ← log_pow]
    norm_num
  refine ⟨⟨two_pos, one_pos, le_rfl⟩, ?_, ?_⟩ <;> rw [height, map_one]
  · linarith [pi_gt_three, log_two_lt_d9]
  · linarith [pi_lt_d2, log_two_gt_d9]

private theorem change_plane (W) : (plane W).change 1 = plane W := by
  have one : extend 2 (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by decide
  simp [Rep.change, one]

private theorem inv_narrow : narrow⁻¹ = !![1, 0; 0, 5 / 6] := Matrix.inv_eq_left_inv (by simp [Matrix.one_fin_two])

private theorem gram_start : (plane []).gram narrow 1 = !![1, 0; 0, 25 / 36] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Rep.gram, Rep.D, Rep.dAll, inv_narrow, Matrix.mul_apply, Matrix.vecMul, dotProduct]

private theorem gram_widened : (plane [![0, 4 / 7]]).gram narrow 1 = !![1, 0; 0, 25 / 36 + 16 / 49] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Rep.gram, Rep.D, Rep.dAll, Rep.Wm, inv_narrow, Matrix.mul_apply, Matrix.vecMul, dotProduct]

private theorem gsSq_diag {F : Type} [Field F] (x : F) : gsSq !![1, 0; 0, x] 1 = x :=
  (gsSq_succ _ 0).trans (by simp [schur])

private theorem lllAns_plane {W} {x : ℚ} (gram : (plane W).gram narrow 1 = !![1, 0; 0, x]) (le : 2 / 3 ≤ x) :
    lllAns narrow 1 (plane W) 1 := by
  have real : (plane W).G narrow 1 = !![1, 0; 0, (x : ℝ)] := by
    rw [Rep.G, gram]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have coef : gsMu (!![1, 0; 0, x] : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := (gsMu_succ_zero _ 0).trans (by simp)
  have le : (2 / 3 : ℝ) ≤ x := by simpa using (Rat.cast_le (K := ℝ)).2 le
  refine fun valid => ⟨by simp, ?_⟩
  rw [change_plane]
  have pd := Rep.posDef_G data_narrow valid
  refine ⟨(RatLat.isRed_iff_gram (Sp.linearIndependent_c pd)).2 ?_, le_rfl⟩
  rw [Sp.gram_c pd]
  simp only [real, IsSizeReduced, Fin.forall_fin_two, coef, gsSq_diag]
  norm_num [gsMu_eq_zero]
  linarith

private theorem shape_start : (shape narrow 1 1 (plane [])).Out (anyAns narrow 1 1) (.inr (plane [])) := by
  refine shape_out.2 ⟨(1 : Matrix (Fin 2) (Fin 2) ℤ), lllAns_plane gram_start (by norm_num), ?_⟩
  rw [change_plane, gram_start, ite_eq_right (by simp [Rep.first])]
  exact ⟨plane [], .refl, .inl ⟨gram_start ▸ (gsSq_diag _).trans_lt (by norm_num), rfl⟩⟩

/-- Witness (non-vacuity): step 4 of Algorithm 8.7 is reached from the start, for the basis `diag(1, 6/5)` with
`τ = δ = H = 1`. -/
theorem exists_atStep4 : ∃ (B : Matrix (Fin 2) (Fin 2) ℚ) (ψ : Rep ℚ 2), Data B 1 ∧ Params 2 (1 : ℚ) 1 ∧
    (shape B 1 1 (.start ℚ two_pos)).Out (anyAns B 1 1) (.inr ψ) :=
  ⟨_, _, data_narrow, params_one, shape_start⟩

/-- Witness (non-vacuity): in the same run a rank-one update can follow, and then a removal. -/
theorem exists_atRemoval : ∃ (B : Matrix (Fin 2) (Fin 2) ℚ) (ψ : Rep ℚ 2), Data B 1 ∧ Params 2 (1 : ℚ) 1 ∧
    AtRemoval B 1 1 1 two_pos (anyAns B 1 1) ψ ∧ ψ.W ≠ [] := by
  have norm : ‖(plane []).zeta narrow 1 ![0, 4 / 7]‖ ^ 2 = 576 / 1225 := by
    have inv : (!![1, 0; 0, 25 / 36] : Matrix (Fin 2) (Fin 2) ℚ)⁻¹ = !![1, 0; 0, 36 / 25] :=
      Matrix.inv_eq_left_inv (by simp [Matrix.one_fin_two])
    have value : quad !![1, 0; 0, 36 / 25] ![0, 4 / 7] = (576 / 1225 : ℚ) := by
      norm_num [quad_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [Rep.normSq_zeta data_narrow (by simp [Rep.Valid]), gram_start, inv, value]
    simp
  have chosen : anyAns narrow 1 1 (chooseAt narrow 1 (plane []) []) (some ![0, 4 / 7]) := by
    refine ⟨norm ▸ by norm_num, norm ▸ by norm_num, ?_⟩
    have pos : 0 < ‖(plane []).zeta narrow 1 ![0, 4 / 7]‖ :=
      (norm_nonneg _).lt_of_ne' fun zero => by norm_num [zero] at norm
    exact (EuclideanSpace.norm_eq _).trans_lt (by simpa [theta] using pos)
  have update : (reduceRound narrow 1 1 1 (plane [])).Out (anyAns narrow 1 1) (.inl (plane [![0, 4 / 7]])) :=
    reduceRound_out.2 (.inr ⟨_, shape_start, [], .refl, gatherStep_out.2 (.inr ⟨_, fun _ => 0, chosen, trivial, by
      norm_num [theta, quad_apply, Rep.widen, dotProduct]⟩)⟩)
  refine ⟨_, plane [![0, 4 / 7]], data_narrow, params_one, ⟨⟨plane [![0, 4 / 7]], (1 : Matrix (Fin 2) (Fin 2) ℤ),
    .single update, lllAns_plane gram_widened (by norm_num), ?_, ?_⟩, ?_, by simp⟩, by simp⟩
  · rw [change_plane, gram_widened]
    simp [Rep.first]
  · rw [change_plane]
  · exact gram_widened ▸ le_of_le_of_eq (by norm_num) (gsSq_diag _).symm

/-- For `f(z) = (1 + cos 2πz) / 2` the vector `g_f(ζ)` is not zero, by Theorem 7.3. -/
private theorem grd_cosAcc_ne {ζ : ℝ} (hζ : ζ ≠ 0) (hf : IsAcceptanceFunction (cosAcc (1 : ℝ))) :
    grd (cosAcc 1) ζ ≠ 0 := by
  intro zero
  have pos : 0 < 1 + ζ ^ 2 := by positivity
  have wide : gaussianMeasure ℝ √(1 + ζ ^ 2) = normal (1 + InnerProductSpace.rankOne ℝ ζ ζ) := by
    refine eq_normal (one_add_rankOne_nonneg ζ) fun y => ?_
    rw [charFun_gaussianMeasure, sq_sqrt pos.le]
    congr 2
    simp
    ring
  have same := inner_grd hf ζ
  rw [zero, inner_zero_left, ← wide, eq_comm, sub_eq_zero] at same
  have advantage : 1 / 2 * exp (-π * √(1 + ζ ^ 2) ^ 2) = 1 / 2 * exp (-π * 1 ^ 2) := by
    rw [← (adv_int (sqrt_pos.2 pos)).1, ← (adv_int one_pos).1, adv, adv, same]
  simp [sq_sqrt pos.le, pi_ne_zero, hζ] at advantage

/-- Witness (non-vacuity): the setting of Section 10 holds of the lattice `ℤ` with `ζ = 0.7` and the exact gradient. -/
theorem exists_gradients : ∃ (M : Submodule ℤ ℝ) (f : ℝ → ℝ) (θ : ℝ) (ζ g : Fin 1 → ℝ) (J : ℕ),
    Gradients M f θ ζ g J := by
  have spans : IsFullRankLattice (Submodule.span ℤ {(1 : ℝ)}) := by
    simpa [spannedLattice] using spans_lat (Module.Basis.singleton Unit ℝ)
  have accept : IsAcceptOn (dual (Submodule.span ℤ {(1 : ℝ)})) (cosAcc 1) :=
    isAcceptOn_cosAcc (spans.isLattice.dual_dual.ge (Submodule.mem_span_singleton_self _))
  set g := grd (cosAcc (1 : ℝ)) 0.7
  have g_pos : 0 < ‖g‖ := norm_pos_iff.2 (grd_cosAcc_ne (by norm_num) accept.toIsAcceptanceFunction)
  have range : Range 1 (min 1 ‖g‖) := ⟨one_pos, lt_min one_pos g_pos, min_le_left ..⟩
  have small : theta 1 (min 1 ‖g‖) ≤ ‖g‖ := by
    rw [theta]
    linarith [min_le_right 1 ‖g‖]
  refine ⟨_, _, _, fun _ => 0.7, fun _ => g, _, by simp, spans, accept, range.theta_pos,
    ⟨fun _ => by norm_num, fun _ => by norm_num, fun x => ?_, ?_⟩,
    (range.fineJ_of_le (Nat.le_ceil _)).mono (le_trans (by norm_num) range.eight_le_mbar)⟩
  · have rows : ‖rowMap (fun _ : Fin 1 => g) x‖ = ‖g‖ * ‖x‖ := by
      simp [EuclideanSpace.norm_eq, sqrt_sq_eq_abs, mul_comm]
    rw [rows]
    gcongr
    linarith
  · simpa [frobRows, g] using (div_pos range.theta_pos (by norm_num)).le

end QL.P03
