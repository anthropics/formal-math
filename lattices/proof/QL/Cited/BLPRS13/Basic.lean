/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.BLPRS13
public import QL.Lattice.Lwe.Torus
public import QL.Cited.BLPRS13.RandomMap
import QL.Cited.Reg09.Classical.Conv
import QL.Lattice.Gauss.Law.Image
import QL.Lattice.Gauss.Op.Rounding
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import QL.Prob.Measure.Kernel
import QL.Lattice.Smoothing.Bounds
public import QL.Prob.Distance.NearConst
import QL.Prob.Hash.SubsetSums
import QL.LinAlg.Euclid.Norm

/-! # BLPRS13, Section 2: advantages; Claim 2.1, Lemmas 2.2, 2.5 to 2.7, 2.9, 2.10

A transformation reduction is a random map `K`; it turns a test `T` into the test `after K T`. Lemma 2.6 is that for
`q⁻¹ℤ`; Lemmas 2.9 and 2.10 are those for `ℤ^n`, that is, for `q⁻¹ℤ^n` scaled by `q`. -/

public section

namespace QL.BLPRS

open MeasureTheory Matrix Common Real

export Common (Pair)
export IsRandom (after)

section
variable {α Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]

/-- BLPRS13 Claim 2.1. -/
theorem tv_le_of_mul_le {μ ν : PMF α} {ε : ℝ} (h : ∀ a, (1 - ε) * ν.real a ≤ μ.real a) : μ.totalVariation ν ≤ ε :=
  PMF.tv_le_of_real_le h

/-! ## Advantages -/

variable {T : Y → ℝ} {μ ν μ' ν' : Measure Y}

theorem adv_nonneg (T : Y → ℝ) (μ ν : Measure Y) : 0 ≤ adv T μ ν := abs_nonneg _

theorem adv_comm (T : Y → ℝ) (μ ν : Measure Y) : adv T μ ν = adv T ν μ := abs_sub_comm ..

theorem adv_triangle (T : Y → ℝ) (μ κ ν : Measure Y) : adv T μ ν ≤ adv T μ κ + adv T κ ν := abs_sub_le ..

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']

theorem adv_after {K : Y → Measure Z} {T : Z → ℝ} (hT : IsAcceptanceFunction T) (h : IsRandom K) :
    adv (after K T) μ ν = adv T (μ.bind K) (ν.bind K) := by
  rw [adv, adv, hT.integral_after h, hT.integral_after h]

theorem adv_le_adv_add (hT : IsAcceptanceFunction T) : adv T μ ν ≤
    adv T μ' ν' + (μ'.totalVariation μ + ν'.totalVariation ν) :=
  calc adv T μ ν ≤ adv T μ μ' + (adv T μ' ν' + adv T ν' ν) := by
        linarith [adv_triangle T μ μ' ν, adv_triangle T μ' ν' ν]
    _ ≤ μ'.totalVariation μ + (adv T μ' ν' + ν'.totalVariation ν) := by
        rw [adv_comm T μ]
        gcongr <;> exact hT.abs_integral_sub_le_tv ..
    _ = _ := by ring

end

/-! ## The laws of learning with errors -/

variable {n m q : ℕ} [NeZero q]

theorem lweLaw_eq_mix (D : PMF (Fin n → ℤ)) (α) :
    lweLaw m q D α = D.mix fun s => .pi fun _ => torusSample (α s) (q := q) fun j => s j := rfl

instance (D : PMF (Fin n → ℤ)) (α) : IsProbabilityMeasure (lweLaw m q D α) := by
  rw [lweLaw_eq_mix]
  infer_instance

instance : IsProbabilityMeasure (unifLaw n m q) := by
  unfold unifLaw
  infer_instance

theorem lweLaw_anySecret (α : ℝ) : lweLaw m q (anySecret n q) (fun _ => α) =
    (uniformLaw (Fin n → ZMod q)).mix fun s => .pi fun _ => torusSample α s := by
  simp [lweLaw_eq_mix, anySecret, PMF.mix_map]

/-- Only the noise rates at secrets that occur matter. -/
theorem Wins.le_adv {T : (Fin m → Pair n q) → ℝ} {D : PMF (Fin n → ℤ)} {α ζ : ℝ} (h : Wins T D α ζ)
    {β : (Fin n → ℤ) → ℝ} (pos : ∀ s, 0 < β s) (le : ∀ s ∈ D.support, β s ≤ α) :
    ζ ≤ adv T (lweLaw m q D β) (unifLaw n m q) := by
  obtain ⟨s₀, hs₀⟩ := D.support_nonempty
  have hα : 0 < α := (pos s₀).trans_le (le s₀ hs₀)
  have same : lweLaw m q D (fun s => min (β s) α) = lweLaw m q D β :=
    PMF.mix_congr fun s hs => by simp only [min_eq_left (le s hs)]
  exact same ▸ h _ fun s => ⟨lt_min (pos s) hα, min_le_right ..⟩

theorem binSecret_eq (n : ℕ) : binSecret n = (uniformLaw (Fin n → Bool)).map binVec := rfl

theorem binVec_dot_self_le (z : Fin n → Bool) : binVec z ⬝ᵥ binVec z ≤ n :=
  calc binVec z ⬝ᵥ binVec z ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum fun j _ => by cases h : z j <;> simp [binVec, h]
    _ = n := by simp

theorem toAddCircle_dotProduct (u s : Fin n → ℤ) :
    ZMod.toAddCircle ((fun j => (u j : ZMod q)) ⬝ᵥ fun j => (s j : ZMod q)) =
      ((((u ⬝ᵥ s : ℤ) : ℝ) / q : ℝ) : UnitAddCircle) := by
  rw [← ZMod.toAddCircle_intCast]
  simp [dotProduct]

variable {n k q : ℕ} {ι : Type} [Fintype ι] {ε r s α δ : ℝ}

/-- BLPRS13 Lemma 2.2 with `δ` for `ε`; the columns of `q H` are the `C j`. -/
theorem hash_binary [NeZero q] (hδ : 0 < δ) (hn : k * logb 2 q + 2 * logb 2 (1 / δ) ≤ n) :
    ((uniformLaw (Fin n → Fin k → ZMod q)).bind fun C =>
      (binSecret n).map fun z => (C, ∑ j, (z j : ZMod q) • C j)).totalVariation
      (uniformLaw ((Fin n → Fin k → ZMod q) × (Fin k → ZMod q))) ≤ δ := by
  have subsetSum (C : Fin n → Fin k → ZMod q) : ((binSecret n).map fun z => (C, ∑ j, (z j : ZMod q) • C j)) =
      ((uniformLaw (Fin n → Bool)).map fun s => ∑ j, (s j).toNat • C j).map (C, ·) := by
    simp only [binSecret, PMF.map_comp, Function.comp_def, Int.cast_natCast, Nat.cast_smul_eq_nsmul]
  have entropy : (q : ℝ) ^ k * (1 / δ) ^ 2 ≤ 2 ^ n := by
    rw [← logb_le_logb one_lt_two (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
      logb_pow, logb_pow, logb_pow, logb_self_eq_one one_lt_two, mul_one]
    exact hn
  have ratio : (q : ℝ) ^ k / 2 ^ n ≤ δ ^ 2 := by
    field_simp at entropy ⊢
    exact entropy
  simp only [subsetSum, PMF.uniform_prod, PMF.tv_bind_prod]
  calc _ ≤ 1 / 2 * √((Fintype.card (Fin k → ZMod q) : ℝ) / 2 ^ Fintype.card (Fin n)) := PMF.ex_tv_subsetSum_le
    _ ≤ 1 / 2 * δ := by
      gcongr
      exact sqrt_le_iff.2 ⟨hδ.le, by simpa using ratio⟩
    _ ≤ δ := by linarith

/-! ## Discrete Gaussians on `ℤ^n` and smoothing -/

/-- `D_(ℤ^n,r,c)`: the law of `c + f` for `f ∼ D_(ℤ^n-c,r)`. -/
@[expose] noncomputable def zGauss (r : ℝ) (c : ι → ℝ) : PMF (ι → ℤ) := .pi fun i => integerGaussianAt r (c i)

theorem isRandom_zGauss (r : ℝ) : IsRandom fun c : ι → ℝ => (zGauss r c).toMeasure := by
  simp only [zGauss, PMF.toMeasure_pi]
  exact .pi fun _ => ⟨measurable_integerGaussianAt r, fun _ => inferInstance⟩

theorem zGauss_add (hr : 0 < r) (c : ι → ℝ) (v : ι → ℤ) :
    zGauss r (c + fun i => (v i : ℝ)) = (zGauss r c).map (· + v) := by
  simp only [zGauss, Pi.add_apply, integerGaussianAt_add_int hr]
  exact (PMF.map_pi _ fun i z => z + v i).symm

/-- The bound of Lemma 2.5 for `η_ε(ℤ^n)`. -/
@[expose] noncomputable def etaBound (n : ℕ) (ε : ℝ) : ℝ := √(log (2 * n * (1 + 1 / ε)) / π)

@[sign] theorem etaBound_pos (hε : 0 < ε) (hn : 1 ≤ n) : 0 < etaBound n ε :=
  (intMass_inv_pow_le hε hn le_rfl).1

/-- The bound for `η_(ε/n)(ℤ)` is at most that for `η_ε(ℤ^n)`. -/
theorem etaBound_one_div_le (hε : 0 < ε) (hn : 1 ≤ n) : etaBound 1 (ε / n) ≤ etaBound n ε := by
  have arg_le : 2 * (1 : ℕ) * (1 + 1 / (ε / n)) ≤ 2 * n * (1 + 1 / ε) :=
    calc 2 * (1 : ℕ) * (1 + 1 / (ε / n)) = 2 * (1 + n / ε) := by simp
      _ ≤ 2 * (n + n / ε) := by gcongr; exact_mod_cast hn
      _ = 2 * n * (1 + 1 / ε) := by ring
  unfold etaBound
  gcongr

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {Λ : Submodule ℤ F}

/-- BLPRS13 Lemma 2.5. -/
theorem eta_le_etaBound {b : Fin n → F} (hb : IsBasis b Λ) (hε : 0 < ε) :
    Euclid.smoothingParameter ε Λ ≤ Euclid.maxGramSchmidtNorm b * etaBound n ε :=
  Euclid.eta_le_maxGramSchmidtNorm hb.isLat hb.latticeRank_eq hb.mem hb.indep hε

/-- All cosets have nearly the same mass; BLPRS13 Lemma 2.7, the comparison with the mass of the lattice, is
`gaussianMass_div_rhoCoset_le` with `rhoCoset_le_rhoSet`. -/
theorem nearConst_of_eta (h : Euclid.IsDiscreteLattice Λ) (full : linearSpan Λ = ⊤) (hε : 0 < ε) (pos : 0 < r)
    (hr : Euclid.smoothingParameter ε Λ ≤ r) : NearConst ε (rhoCoset r Λ) :=
  nearConst_rhoCoset h full pos ((Euclid.flatness_le_iff h pos hε).2 hr)

end

/-- Lemma 2.5 for `ℤ^n`. -/
private theorem flat_le (hε : 0 < ε) (hn : 1 ≤ n) (hr : etaBound n ε ≤ r) :
    Euclid.flatness (Euclid.integerLattice (Fin n)) r ≤ ε :=
  have : NeZero n := ⟨by omega⟩
  Euclid.flatness_integerLattice_le hε (by simpa [etaBound] using hr)

/-! ## Lemma 2.6: Gaussians modulo `q⁻¹ℤ` -/

/-- Lemma 2.6 for `ℤ`. -/
private theorem tv_torusNoise_le (hε : 0 < ε) (hs : etaBound 1 ε ≤ s) :
    (Lwe.torusNoise s).totalVariation volume ≤ ε / 2 :=
  have ⟨pos, mass⟩ := intMass_inv_pow_le hε Nat.one_pos hs
  Common.tv_torusNoise_le pos (by linarith [pow_one (intMass s⁻¹ 0)])

section
variable [NeZero q]

variable (q) in
/-- A uniform solution `b` of `q b = y`. -/
private noncomputable def randomRoot (y : UnitAddCircle) : Measure UnitAddCircle :=
  (uniformLaw (ZMod q)).toMeasure.map fun a => ZMod.toAddCircle a + (y.rep / q : ℝ)

private theorem isRandom_randomRoot : IsRandom (randomRoot q) := by
  have residue : Measurable fun p : UnitAddCircle × ZMod q => ZMod.toAddCircle p.2 := by fun_prop
  have root : Measurable fun p : UnitAddCircle × ZMod q => p.1.rep / q := by fun_prop
  exact (IsRandom.const _).map₂ (residue.add (AddCircle.measurable_mk'.comp root))

private theorem randomRoot_smul (b : UnitAddCircle) :
    randomRoot q ((q : ℤ) • b) = (uniformLaw (ZMod q)).toMeasure.map fun a => ZMod.toAddCircle a + b := by
  obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective b
  have hq : (q : ℝ) ≠ 0 := NeZero.ne _
  have split : (e : UnitAddCircle) = ZMod.toAddCircle (⌊q * e⌋ : ZMod q) + (Int.fract (q * e) / q : ℝ) := by
    rw [ZMod.toAddCircle_intCast, ← AddCircle.coe_add, ← add_div, Int.floor_add_fract, mul_div_cancel_left₀ _ hq]
  rw [randomRoot, ← AddCircle.coe_zsmul, rep_coe, PMF.toMeasure_map _ _ .of_discrete,
    PMF.toMeasure_map _ _ .of_discrete]
  conv_lhs => rw [← PMF.map_add_right_uniform (⌊q * e⌋ : ZMod q), PMF.map_comp]
  conv_rhs => rw [split]
  simp [Function.comp_def, add_assoc]

/-- The sum of `b` and a uniform element of `𝕋_q` is a uniform solution `b'` of `q b' = q b`. -/
private theorem mix_map_add (ψ : Measure UnitAddCircle) [IsProbabilityMeasure ψ] :
    ((uniformLaw (ZMod q)).mix fun a => ψ.map (ZMod.toAddCircle a + ·)) =
      (ψ.map ((q : ℤ) • ·)).bind (randomRoot q) := by
  have add : Measurable fun p : ZMod q × UnitAddCircle => ZMod.toAddCircle p.1 + p.2 := by fun_prop
  rw [Measure.bind_map _ (by fun_prop) isRandom_randomRoot.measurable, ← PMF.toMeasure_bind _ .of_discrete]
  simp only [randomRoot_smul]
  exact (Measure.bind_map_comm _ ψ add).symm

private theorem volume_bind_randomRoot : (volume : Measure UnitAddCircle).bind (randomRoot q) = volume := by
  have multiple := Measure.measurePreserving_zsmul (volume : Measure UnitAddCircle) (NeZero.ne (q : ℤ))
  rw [← multiple.map_eq, ← mix_map_add, multiple.map_eq]
  simp [map_add_left_eq_self]

/-- If `q b` is uniform in `𝕋`, so is the sum of `b` and a uniform element of `𝕋_q`. -/
theorem mix_map_add_eq_volume {ψ : Measure UnitAddCircle} [IsProbabilityMeasure ψ]
    (h : ψ.map ((q : ℤ) • ·) = volume) :
    ((uniformLaw (ZMod q)).mix fun a => ψ.map (ZMod.toAddCircle a + ·)) = volume := by
  rw [mix_map_add, h, volume_bind_randomRoot]

/-- BLPRS13 Lemma 2.6 for `q⁻¹ℤ`: a uniform element of `𝕋_q` plus a Gaussian is nearly uniform in `𝕋`. -/
theorem tv_uniformLaw_add_realGaussian (hε : 0 < ε) (hα : etaBound 1 ε / q ≤ α) :
    ((uniformLaw (ZMod q)).mix fun a =>
      (realGaussian α).map fun e : ℝ => ZMod.toAddCircle a + (e : UnitAddCircle)).totalVariation
      volume ≤
      ε / 2 := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos _)
  have noise : (Lwe.torusNoise α).map ((q : ℤ) • ·) = Lwe.torusNoise (q * α) := by
    rw [Lwe.torusNoise, Lwe.torusNoise, ← realGaussian_map_const_mul,
      Measure.map_map (by fun_prop) AddCircle.measurable_mk',
      Measure.map_map AddCircle.measurable_mk' (by fun_prop)]
    simp only [Function.comp_def, ← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast]
  calc _ = ((uniformLaw (ZMod q)).mix fun a => (Lwe.torusNoise α).map (ZMod.toAddCircle a + ·)).totalVariation
        volume := by
        simp only [Lwe.torusNoise, Measure.map_map (measurable_const_add _) AddCircle.measurable_mk', Function.comp_def]
    _ = ((Lwe.torusNoise (q * α)).bind (randomRoot q)).totalVariation (volume.bind (randomRoot q)) := by
        rw [mix_map_add, noise, volume_bind_randomRoot]
    _ ≤ (Lwe.torusNoise (q * α)).totalVariation volume := isRandom_randomRoot.tv_bind_le ..
    _ ≤ ε / 2 := tv_torusNoise_le hε ((div_le_iff₀' hq).1 hα)

end

/-! ## Sums of discrete and continuous Gaussians -/

/-- BLPRS13 Lemma 2.9 for `ℤ^n - c`: it is [Reg09, Corollary 3.10]. -/
theorem tv_inner_add_realGaussian (hε : 0 < ε) (hε' : ε < 1 / 2) (hn : 1 ≤ n) (hr : 0 < r) (hα : 0 < α)
    (z c : Fin n → ℝ) (h : etaBound n ε ≤ (√(1 / r ^ 2 + z ⬝ᵥ z / α ^ 2))⁻¹) :
    ((zGauss r c).mix fun y => (realGaussian α).map (z ⬝ᵥ (fun i => y i - c i) + ·)).totalVariation
      (realGaussian √(r ^ 2 * z ⬝ᵥ z + α ^ 2)) ≤
      4 * ε := by
  have norm_sq : ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))‖ ^ 2 = z ⬝ᵥ z := EuclideanSpace.norm_sq_eq_dot _
  have close := Reg09.tv_inner_le (Euclid.isLat_integerLattice (ι := Fin n)) Euclid.linearSpan_integerLattice hr hα
    hε' (WithLp.toLp 2 z) (-WithLp.toLp 2 c)
    (by simpa [div_pow, norm_sq] using flat_le hε hn h)
  rw [cosetLaw_eq, neg_neg, ← map_intCoords_pi_integerGaussianAt hr, PMF.mix_map, PMF.mix_map, mul_pow,
    norm_sq] at close
  simp only [EuclideanSpace.inner_eq_dot, ← sub_eq_add_neg] at close
  exact close.trans (by linarith)

/-- The hypothesis of Lemma 2.9 holds if `r ≥ √2 η_ε` and `r ‖z‖ ≤ α`, as in Lemmas 3.5 and 4.9. -/
theorem tv_inner_add_realGaussian_of_le (hε : 0 < ε) (hε' : ε < 1 / 2) (hn : 1 ≤ n) (hr : √2 * etaBound n ε ≤ r)
    (hα : 0 ≤ α) (z c : Fin n → ℝ) (hz : r ^ 2 * z ⬝ᵥ z ≤ α ^ 2) :
    ((zGauss r c).mix fun y => (realGaussian α).map (z ⬝ᵥ (fun i => y i - c i) + ·)).totalVariation
      (realGaussian √(r ^ 2 * z ⬝ᵥ z + α ^ 2)) ≤
      4 * ε := by
  have pos : 0 < r := hr.trans_lt' (by positivity)
  have dot_nonneg : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun j _ => mul_self_nonneg (z j)
  obtain rfl | hα := hα.eq_or_lt
  · have zero : z = 0 := dotProduct_self_eq_zero.1 (dot_nonneg.antisymm' (by nlinarith [pow_pos pos 2]))
    simpa [zero] using hε.le
  have sum_le : 1 / r ^ 2 + z ⬝ᵥ z / α ^ 2 ≤ 2 / r ^ 2 :=
    calc 1 / r ^ 2 + z ⬝ᵥ z / α ^ 2 = 1 / r ^ 2 + r ^ 2 * z ⬝ᵥ z / α ^ 2 / r ^ 2 := by field
      _ ≤ 1 / r ^ 2 + α ^ 2 / α ^ 2 / r ^ 2 := by gcongr
      _ = 2 / r ^ 2 := by field
  have smooth : etaBound n ε ≤ (√(1 / r ^ 2 + z ⬝ᵥ z / α ^ 2))⁻¹ :=
    calc etaBound n ε ≤ r / √2 := (le_div_iff₀' (by positivity)).2 hr
      _ = (√(2 / r ^ 2))⁻¹ := by rw [sqrt_div zero_le_two, sqrt_sq pos.le, inv_div]
      _ ≤ _ := by gcongr
  exact tv_inner_add_realGaussian hε hε' hn pos hα z c smooth

/-- BLPRS13 Lemma 2.10 for `ℤ^n`. -/
theorem tv_realGaussian_bind_zGauss (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hn : 1 ≤ n) (hs : etaBound n ε ≤ s) (r : ℝ) :
    ((Measure.pi fun _ : Fin n => realGaussian r).bind fun x => (zGauss s x).toMeasure).totalVariation
      (zGauss √(r ^ 2 + s ^ 2) 0).toMeasure ≤ 8 * ε := by
  have pos : 0 < s := (etaBound_pos hε hn).trans_le hs
  have close := tv_avg_pi_integerGaussianAt_le pos (by linarith)
    (nearConst_rhoCoset Euclid.isLat_integerLattice Euclid.linearSpan_integerLattice pos (flat_le hε hn hs)) r
  rw [gaussianMeasure_eq_pi,
    PMF.avg_map_measure _ (by fun_prop) (.pi fun i => (meas_integerGaussianAt s).comp (by fun_prop)),
    ← PMF.tv_toMeasure, PMF.toMeasure_avg _ (.pi fun i => (meas_integerGaussianAt s).comp (by fun_prop))] at close
  exact close.trans (by linarith)

end QL.BLPRS
