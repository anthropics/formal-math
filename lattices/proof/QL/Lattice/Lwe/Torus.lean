/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Lwe.Basic
public import QL.Gauss.Int.Circle
import QL.Prob.Distance.Mixture
public import QL.Gauss.Int.Floor
import QL.Prob.Test.Solvers
import QL.Prob.Distance.Rules
public import QLStatement.Base.Model.Unreadable

/-! # LWE samples with real second components as measures, and their binary digits

A test that reads `p` digits is a Markov kernel on real samples, and its acceptance probability is an integral. -/

public section

namespace QL.Common

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Real

variable {k m q p N : ℕ} {α : ℝ}

/-! ## Samples as measures -/

instance {R : Type} [MeasurableSpace R] [MeasurableSingletonClass R] :
    MeasurableSingletonClass (Matrix (Fin m) (Fin k) R) :=
  Pi.instMeasurableSingletonClass

@[fun_prop] theorem measurable_readAll {T : Type} [MeasurableSpace T] {g : UnitAddCircle → T} (hg : Measurable g) :
    Measurable (readAll g : (Fin m → Pair k q) → _) :=
  (Measurable.of_eval_matrix _ fun i j => by simp only [of_apply]; fun_prop).prodMk (by fun_prop)

variable [NeZero q] (s s' : Fin k → ZMod q)

@[fun_prop] theorem measurable_shiftPair : Measurable (shiftPair s) :=
  measurable_fst.prodMk (measurable_snd.add
    ((Measurable.of_discrete (f := fun a => ZMod.toAddCircle (a ⬝ᵥ s))).comp measurable_fst))

instance (κ : Measure UnitAddCircle) [IsProbabilityMeasure κ] : IsProbabilityMeasure (noisySample κ s) := by
  unfold noisySample
  infer_instance

instance : IsProbabilityMeasure (unifPair k q) := by
  unfold unifPair
  infer_instance

theorem noisySample_eq_mix (κ : Measure UnitAddCircle) [SFinite κ] :
    noisySample κ s = (uniformLaw (Fin k → ZMod q)).mix fun a => κ.map fun e => (a, ZMod.toAddCircle (a ⬝ᵥ s) + e) := by
  rw [noisySample, PMF.toMeasure_prod_eq_mix, PMF.map_mix _ _ (by fun_prop)]
  simp only [Measure.map_map (measurable_shiftPair s) measurable_prodMk_left, Function.comp_def, shiftPair, add_comm]

theorem torusSample_eq_mix (α : ℝ) :
    torusSample α s = (uniformLaw (Fin k → ZMod q)).mix fun a =>
      (realGaussian α).map fun e : ℝ => (a, ZMod.toAddCircle (a ⬝ᵥ s) + (e : UnitAddCircle)) := by
  rw [torusSample, noisySample_eq_mix, Lwe.torusNoise]
  exact congrArg _ (funext fun a => Measure.map_map (by fun_prop) (by fun_prop))

theorem measurePreserving_torusSample (α : ℝ) :
    MeasurePreserving
      (fun z : (Fin k → ZMod q) × ℝ => (z.1, ZMod.toAddCircle (z.1 ⬝ᵥ s) + (z.2 : UnitAddCircle)))
      ((uniformLaw _).toMeasure.prod (realGaussian α)) (torusSample α s) := by
  have noise : MeasurePreserving (↑) (realGaussian α) (Lwe.torusNoise α) := ⟨AddCircle.measurable_mk', rfl⟩
  simp only [add_comm (ZMod.toAddCircle _)]
  exact ((measurable_shiftPair s).measurePreserving _).comp ((MeasurePreserving.id _).prod noise)

theorem unifPair_eq_mix : unifPair k q = (uniformLaw (Fin k → ZMod q)).mix fun a => volume.map (a, ·) :=
  PMF.toMeasure_prod_eq_mix ..

theorem torusSample_zero (α : ℝ) :
    torusSample α (0 : Fin k → ZMod q) = (uniformLaw _).toMeasure.prod (Lwe.torusNoise α) := by
  rw [torusSample, noisySample, show shiftPair 0 = id by funext; simp [shiftPair], Measure.map_id]

theorem unifPair_map_shiftPair : (unifPair k q).map (shiftPair s') = unifPair k q := by
  rw [unifPair_eq_mix, PMF.map_mix _ _ (by fun_prop)]
  congr 1
  funext a
  conv_rhs => rw [← map_add_right_eq_self volume (ZMod.toAddCircle (a ⬝ᵥ s'))]
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- More noise. -/
theorem torusSample_prod_map_add (α β : ℝ) :
    ((torusSample α s).prod (Lwe.torusNoise β)).map (fun z => (z.1.1, z.1.2 + z.2)) =
      torusSample √(α ^ 2 + β ^ 2) s := by
  simp only [noisySample]
  rw [← torusNoise_prod_map_add, ← Measure.map_id (μ := Lwe.torusNoise β),
    Measure.map_prod_map _ _ (by fun_prop) measurable_id, ← Measure.map_id (μ := (uniformLaw _).toMeasure),
    Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, Measure.map_id, ← Measure.prodAssoc_prod,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp [shiftPair, add_right_comm, MeasurableEquiv.prodAssoc]

theorem unifPair_prod_map_add (κ : Measure UnitAddCircle) [IsProbabilityMeasure κ] :
    ((unifPair k q).prod κ).map (fun z => (z.1.1, z.1.2 + z.2)) = unifPair k q := by
  have uniform : (volume.prod κ).map (fun x : UnitAddCircle × UnitAddCircle => x.1 + x.2) = volume := by
    rw [← Measure.prod_swap, Measure.map_map (by fun_prop) (by fun_prop)]
    ext B hB
    rw [Measure.map_apply (by fun_prop) hB, Measure.prod_apply (hB.preimage (by fun_prop))]
    simp [← Set.preimage_comp, Function.comp_def]
  conv_rhs => rw [unifPair, ← uniform, ← Measure.map_id (μ := (uniformLaw _).toMeasure),
    Measure.map_prod_map _ _ measurable_id (by fun_prop), ← Measure.prodAssoc_prod,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem tv_noisySample_le (κ κ' : Measure UnitAddCircle) [IsProbabilityMeasure κ] [IsProbabilityMeasure κ'] :
    (noisySample κ s).totalVariation (noisySample κ' s) ≤ κ.totalVariation κ' :=
  (Measure.tv_map_le _ _ (by fun_prop)).trans ((Measure.tv_prod_le ..).trans (by rw [Measure.tv_self, zero_add]))

theorem tv_noisySample_unifPair_le (κ : Measure UnitAddCircle) [IsProbabilityMeasure κ] :
    (noisySample κ s).totalVariation (unifPair k q) ≤ κ.totalVariation volume :=
  unifPair_map_shiftPair s ▸ tv_noisySample_le s κ volume

/-- The second component has a density of at most `1 + 1/α`. -/
theorem torusSample_snd_le (hα : 0 < α) {B : Set UnitAddCircle} (hB : MeasurableSet B) :
    torusSample α s (Prod.snd ⁻¹' B) ≤ .ofReal (1 + 1 / α) * volume B := by
  rw [torusSample, noisySample, Measure.map_apply (by fun_prop) (measurable_snd hB),
    Measure.prod_apply (measurable_shiftPair s (measurable_snd hB))]
  refine (lintegral_mono fun a => (torusNoise_le hα _).trans_eq ?_).trans_eq
    ((lintegral_const _).trans (by rw [measure_univ, mul_one]))
  exact congrArg _ (measure_preimage_add_right _ (ZMod.toAddCircle (a ⬝ᵥ s)) B)

theorem unifPair_snd (B : Set UnitAddCircle) : unifPair k q (Prod.snd ⁻¹' B) = volume B := by
  rw [unifPair, ← Set.univ_prod, Measure.prod_prod, measure_univ, one_mul]

/-! ## From measures to the discrete laws -/

/-- From one sample to `m` samples. -/
theorem pi_map_readAll {T : Type} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {g : UnitAddCircle → T}
    (hg : Measurable g) {μ : Measure (Pair k q)} [IsProbabilityMeasure μ] {κ : PMF ((Fin k → ZMod q) × T)}
    (h : μ.map (Prod.map id g) = κ.toMeasure) (m : ℕ) :
    (Measure.pi fun _ : Fin m => μ).map (readAll g) = ((iid κ m).map ofRows).toMeasure := by
  rw [← PMF.toMeasure_map _ _ .of_discrete, PMF.toMeasure_pi, ← h,
    ← Measure.pi_map_pi fun _ => (measurable_id.prodMap hg).aemeasurable, Measure.map_map .of_discrete (by fun_prop)]
  rfl

/-- Two ways to read the second components that rarely differ. -/
theorem tv_pi_map_readAll_le {T : Type} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
    {g g' : UnitAddCircle → T} (hg : Measurable g) (hg' : Measurable g') (μ : Measure (Pair k q))
    [IsProbabilityMeasure μ] (m : ℕ) :
    ((Measure.pi fun _ : Fin m => μ).map (readAll g)).totalVariation
      ((Measure.pi fun _ : Fin m => μ).map (readAll g')) ≤
      m * μ.real (Prod.snd ⁻¹' {b | g b ≠ g' b}) := by
  rw [pi_map_readAll hg (Measure.toPMF_toMeasure _).symm, pi_map_readAll hg' (Measure.toPMF_toMeasure _).symm,
    PMF.tv_toMeasure]
  refine (PMF.tv_map_le ..).trans ((PMF.tv_pi_le ..).trans ?_)
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← PMF.tv_toMeasure, Measure.toPMF_toMeasure,
    Measure.toPMF_toMeasure]
  refine mul_le_mul_of_nonneg_left ((Measure.tv_map_map_le _ (by fun_prop) (by fun_prop)).trans ?_) m.cast_nonneg
  exact measureReal_mono fun z hz same => hz (Prod.ext rfl same)

theorem torusSample_map_cell (N : ℕ) (c α : ℝ) :
    (torusSample α s).map (Prod.map id (cell N c)) =
      ((uniformLaw (Fin k → ZMod q)).bind fun a =>
      (floorLaw (N * α) (N * ((a ⬝ᵥ s).val / q) + c)).map fun z : ℤ => (a, (z : ZMod N))).toMeasure := by
  rw [torusSample_eq_mix, PMF.map_mix _ _ (by fun_prop), ← PMF.mix_toMeasure]
  congr 1
  funext a
  rw [← PMF.toMeasure_map _ _ .of_discrete, toMeasure_floorLaw_mul,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map .of_discrete (by fun_prop)]
  congr 1
  funext e
  simp only [Function.comp, Prod.map, id, ZMod.toAddCircle_apply, ← AddCircle.coe_add, cell_coe, mul_add,
    add_right_comm]

theorem pi_torusSample_map_truncAll (m p : ℕ) (α : ℝ) :
    (Measure.pi fun _ : Fin m => torusSample α s).map (truncAll p) = (lweTorusAt m q p α s).toMeasure := by
  rw [truncAll, trunc, pi_map_readAll (by fun_prop) (torusSample_map_cell s _ 0 α)]
  simp only [add_zero, Nat.cast_pow, Nat.cast_ofNat]
  exact congrArg (fun κ => ((iid κ m).map ofRows).toMeasure) (congrArg _ (funext fun a => (PMF.map_comp ..).symm))

theorem pi_unifPair_map_cell (m N : ℕ) [NeZero N] (c : ℝ) :
    (Measure.pi fun _ : Fin m => unifPair k q).map (readAll (cell N c)) = (uniformLaw _).toMeasure := by
  rw [uniformLaw_eq_map_ofRows]
  refine pi_map_readAll (by fun_prop) ?_ m
  rw [unifPair, ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, volume_map_cell,
    PMF.toMeasure_prod_eq_mix, show uniformLaw (_ × _) = _ from PMF.uniform_prod, ← PMF.mix_toMeasure]
  simp only [PMF.toMeasure_map _ _ measurable_prodMk_left]

theorem pi_unifPair_map_truncAll (m p : ℕ) :
    (Measure.pi fun _ : Fin m => unifPair k q).map (truncAll p) = (uniformLaw _).toMeasure := by
  rw [truncAll, trunc, pi_unifPair_map_cell]

/-- Rounding to multiples of `1/q` gives samples with rounded Gaussian errors. -/
theorem pi_torusSample_map_roundTo (m : ℕ) (α : ℝ) :
    (Measure.pi fun _ : Fin m => torusSample α s).map (readAll (roundTo q)) =
    (lweSamplesAt (errors q m (floorLaw (α * q) (1 / 2))) s).toMeasure := by
  rw [lweSamplesAt_errors, pi_map_readAll (by fun_prop) (torusSample_map_cell s q (1 / 2) α)]
  congr 4
  funext a
  rw [mul_div_cancel₀ _ (NeZero.ne _), add_comm, ← Int.cast_natCast (ZMod.val _), floorLaw_add_int, mul_comm]
  simp [PMF.map_comp, Function.comp_def, add_comm]

variable (𝒪 : RandomFunction (Samples (ZMod q) (ZMod (2 ^ p)) m k) fun _ => Bool)

theorem RandomFunction.accepts_lweTorusAt (α : ℝ) :
    𝒪.accepts (lweTorusAt m q p α s) =
      ∫ y, (𝒪 (truncAll p y)).real (some true) ∂Measure.pi fun _ : Fin m => torusSample α s :=
  𝒪.accepts_eq_integral (by fun_prop) (pi_torusSample_map_truncAll ..)

theorem RandomFunction.accepts_uniformLaw :
    𝒪.accepts (uniformLaw _) = ∫ y, (𝒪 (truncAll p y)).real (some true) ∂Measure.pi fun _ : Fin m => unifPair k q :=
  𝒪.accepts_eq_integral (by fun_prop) (pi_unifPair_map_truncAll ..)

end QL.Common
