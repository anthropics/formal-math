/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Lwe.Torus
import QL.Analysis.Negligible.Basic
import QL.Host.Device.Formats
public import QLStatement.Base.Model.Crypto
import QL.Prob.Distance.Rules
import QL.Data.Number.Rat
import QL.Prob.Distance.Mixture

/-! # LWE samples that are given by binary digits -/

public section

namespace QL.Common

open MeasureTheory

variable {k m q p : ℕ} {α β : ℝ}

/-- `g` is applied to the second components. -/
@[expose] def mapSnd {R T T' : Type} (g : T → T') (x : Samples R T m k) : Samples R T' m k := (x.1, g ∘ x.2)

variable (s : Fin k → ZMod q)

/-! ## The width of the noise -/

theorem tv_lweTorusAt_le [NeZero q] (hα : 0 < α) (le : α ≤ β) :
    (lweTorusAt m q p α s).totalVariation (lweTorusAt m q p β s) ≤ m * (β / α - 1) := by
  rw [lweTorusAt_eq_bind, lweTorusAt_eq_bind]
  refine PMF.tv_bind_le_of_forall fun A _ => (PMF.tv_map_le ..).trans ((PMF.tv_pi_le ..).trans
    ((Finset.sum_le_card_nsmul _ _ (β / α - 1) fun i _ => ?_).trans_eq (by simp)))
  exact (tv_floorLaw_le (by positivity) (by gcongr) _).trans_eq (by rw [mul_div_mul_left _ _ (by positivity)])

/-! ## Rounding -/

theorem roundDigits_eq (b : ZMod (2 ^ p)) : roundDigits q b = roundTo q (ZMod.toAddCircle b) := by
  rw [roundTo, ZMod.toAddCircle_apply, cell_coe, roundDigits, Lwe.roundMod, ← Nat.floor_div_eq_div (K := ℝ),
    ← Int.cast_natCast, Int.natCast_floor_eq_floor (by positivity)]
  congr 2
  push_cast
  field

private theorem volume_round_le [NeZero q] :
    volume {b | roundDigits q (trunc p b) ≠ roundTo q b} ≤ .ofReal (2 * q / 2 ^ p) := by
  refine (measure_mono fun b ne => ?_).trans ((volume_cellEdge_le (1 / 2) (1 / 2 ^ p)).trans_eq (by rw [mul_one_div]))
  exact by_contra fun far => ne ((roundDigits_eq _).trans (cell_eq_of_notMem_cellEdge far (norm_sub_trunc_le p b)))

private theorem measurable_round : Measurable fun b => roundDigits q (trunc p b) :=
  (Measurable.of_discrete (f := roundDigits q)).comp (measurable_trunc p)

theorem tv_lweTorusAt_round_le [NeZero q] (hα : 0 < α) :
    ((lweTorusAt m q p α s).map (mapSnd (roundDigits q))).totalVariation
    (lweSamplesAt (errors q m (floorLaw (α * q) (1 / 2))) s) ≤ m * (1 + 1 / α) * (2 * q / 2 ^ p) := by
  rw [← PMF.tv_toMeasure, ← PMF.toMeasure_map _ _ .of_discrete, ← pi_torusSample_map_truncAll,
    ← pi_torusSample_map_roundTo, Measure.map_map .of_discrete (by fun_prop), mul_assoc]
  refine (tv_pi_map_readAll_le measurable_round (measurable_cell ..) _ m).trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ((torusSample_snd_le s hα ?_).trans ?_)) m.cast_nonneg)
  · exact (measurableSet_eq_fun measurable_round (measurable_cell ..)).compl
  · rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right volume_round_le _

theorem tv_lweTorus_round_le [NeZero q] (hα : 0 < α) :
    ((lweTorus k m q p α).map (mapSnd (roundDigits q))).totalVariation (lweRounded k m q α) ≤
    m * (1 + 1 / α) * (2 * q / 2 ^ p) := by
  rw [lweTorus, PMF.map_bind]
  exact PMF.tv_bind_le_of_forall fun s _ => tv_lweTorusAt_round_le s hα

theorem tv_uniformLaw_round_le [NeZero q] :
    ((uniformLaw (Samples (ZMod q) (ZMod (2 ^ p)) m k)).map (mapSnd (roundDigits q))).totalVariation (uniformLaw _) ≤
      m * (2 * q / 2 ^ p) := by
  rw [← PMF.tv_toMeasure, ← PMF.toMeasure_map _ _ .of_discrete, ← pi_unifPair_map_truncAll,
    ← pi_unifPair_map_cell m q (1 / 2), Measure.map_map .of_discrete (by fun_prop)]
  exact (tv_pi_map_readAll_le measurable_round (measurable_cell ..) _ m).trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ((unifPair_snd _).trans_le volume_round_le)) m.cast_nonneg)

end QL.Common
