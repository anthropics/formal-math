/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Lemmas.Three.Tests
public import QL.P02.Lwe.Over
import QL.Lattice.Geometry.Points
import QL.P02.Solutions
import QL.Prob.Test.Solvers
public import QL.Poly.Basic
import QL.Num.Logs.Basic
import QL.Prob.Measure.Bounded
import QL.Gauss.Continuous.Tail
import QL.Lattice.Euclid.Flag.Basic
public import QL.LinAlg.Euclid.Norm
import QL.Analysis.Measure.BallVolume
import QL.Prob.Pmf.Indep

/-! # Paper 2, Lemma 23.3: a distinguisher from a solver for GapSVP -/

public section

namespace QL.P02

open Real Common MeasureTheory
open Euclid (successiveMinimum)

variable {n m q p : ℕ}

/-! ## Points of the torus near the origin -/

/-- The distance from a point of `ℝ^m / ℤ^m` to the origin. -/
private noncomputable def tnorm (b : Fin m → UnitAddCircle) : ℝ := ‖WithLp.toLp 2 b‖

/-- The bound `(2π e / m)^(m/2)` for the volume of the unit ball. -/
private noncomputable def ballBound (m : ℕ) : ℝ := (2 * π * exp 1 / m) ^ (m / 2 : ℝ)

private theorem tnorm_add_le (a b : Fin m → UnitAddCircle) : tnorm (a + b) ≤ tnorm a + tnorm b :=
  norm_add_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)

private theorem tnorm_coe_le (x : Fin m → ℝ) : tnorm (fun i => (x i : UnitAddCircle)) ≤ ‖WithLp.toLp 2 x‖ := by
  rw [tnorm, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  gcongr
  exact QuotientAddGroup.norm_mk_le_norm

private theorem tnorm_coe {x : Fin m → ℝ} (h : ∀ i, |x i| ≤ 1 / 2) :
    tnorm (fun i => (x i : UnitAddCircle)) = ‖WithLp.toLp 2 x‖ := by
  have coord (i) : ‖(x i : UnitAddCircle)‖ = |x i| :=
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using h i)
  simp only [tnorm, PiLp.norm_eq_of_L2, coord, norm_eq_abs]

private theorem measurableSet_tnorm_lt (r : ℝ) : MeasurableSet {b : Fin m → UnitAddCircle | tnorm b < r} :=
  measurableSet_lt (continuous_norm.comp (PiLp.continuous_toLp 2 _)).measurable measurable_const

private theorem volume_ball_le (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r) ≤ ballBound m * r ^ m := by
  rw [volume_real_ball _ hr, finrank_euclideanSpace_fin, mul_comm]
  exact mul_le_mul_of_nonneg_right (ballVol_le hm) (by positivity)

/-- A uniform point of the torus is within distance `r` of the origin with probability at most the volume of a ball. -/
private theorem volume_tnorm_lt (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) :
    (Measure.pi fun _ : Fin m => (volume : Measure UnitAddCircle)).real {b | tnorm b < r} ≤ ballBound m * r ^ m := by
  have cube := measurePreserving_pi _ _ fun _ : Fin m => UnitAddCircle.measurePreserving_mk (-(1 / 2))
  have euclid := PiLp.volume_preserving_toLp (Fin m)
  rw [← cube.measureReal_preimage (measurableSet_tnorm_lt r).nullMeasurableSet, ← Measure.restrict_pi_pi,
    measureReal_restrict_apply (cube.measurable (measurableSet_tnorm_lt r)), ← volume_pi]
  refine le_trans ?_ ((euclid.measureReal_preimage measurableSet_ball.nullMeasurableSet).trans_le
    (volume_ball_le hm hr))
  refine measureReal_mono (fun x ⟨near, mem⟩ => mem_ball_zero_iff.2 ((tnorm_coe fun i => ?_).symm.trans_lt near)) ?_
  · exact abs_le.2 ⟨(mem i trivial).1.le, by linarith [(mem i trivial).2]⟩
  · rw [euclid.measure_preimage measurableSet_ball.nullMeasurableSet]
    exact measure_ball_lt_top.ne

/-- The number of integer points of norm less than `r` is less than the bound for the volume of the ball of radius
`r + √m / 2`. -/
theorem card_lt_ball (hm : 1 ≤ m) {r : ℝ} (hr : 0 ≤ r) {S : Finset (Fin m → ℤ)}
    (h : ∀ x ∈ S, ‖WithLp.toLp 2 fun i => (x i : ℝ)‖ < r) :
    S.card < (2 * π * exp 1 / m) ^ (m / 2 : ℝ) * (r + √m / 2) ^ m := by
  have one_lt : 1 < √(π * m) := by logs
  have volume_lt : ballVol m < (2 * π * exp 1 / m) ^ (m / 2 : ℝ) :=
    calc ballVol m < ballVol m * √(π * m) := lt_mul_of_one_lt_right (ballVol_pos m) one_lt
      _ ≤ √(2 * π * exp 1 / m) ^ m := ballVol_mul_sqrt_le hm
      _ = _ := (rpow_half (by positivity) m).symm
  calc (S.card : ℝ) ≤ (r + √m / 2) ^ m * ballVol m := card_le_ballVol hr fun x hx => (h x hx).le
    _ < (r + √m / 2) ^ m * (2 * π * exp 1 / m) ^ (m / 2 : ℝ) := by gcongr
    _ = _ := mul_comm ..

/-- `(2π e / m)^(m/2) (q + √m / 2)^m ≤ e^(1/2) (4.14 q / √m)^m` -/
private theorem ballBound_mul_le (hm : 1 ≤ m) (big : (m : ℝ) ^ (3 / 2 : ℝ) ≤ q) :
    ballBound m * (q + √m / 2) ^ m ≤ exp (1 / 2) * (4.14 * q / √m) ^ m := by
  have q_pos : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) big
  have radius : (q + √m / 2) ^ m ≤ exp (1 / 2) * (q : ℝ) ^ m :=
    calc (q + √m / 2) ^ m = (1 + √m / (2 * q)) ^ m * (q : ℝ) ^ m := by rw [← mul_pow]; congr 1; field_simp
      _ ≤ exp (m * (√m / (2 * q))) * q ^ m := by
        gcongr
        exact one_add_pow_le_exp (neg_one_lt_zero.le.trans (by positivity)) m
      _ ≤ exp (1 / 2) * q ^ m := by gcongr; logs
  have volume : ballBound m ≤ (4.14 / √m) ^ m :=
    calc ballBound m = (√(2 * π * exp 1) / √m) ^ m := by logs [ballBound]
      _ ≤ (4.14 / √m) ^ m := by gcongr; interval
  calc ballBound m * (q + √m / 2) ^ m ≤ (4.14 / √m) ^ m * (exp (1 / 2) * q ^ m) := by gcongr
    _ = _ := by ring

section
variable [NeZero q]

/-- The probability that the class of a uniform element of `ℤ_q^m` contains an integer point of norm less than `q`. -/
private theorem uniformLaw_tnorm_lt (hm : 1 ≤ m) (big : (m : ℝ) ^ (3 / 2 : ℝ) ≤ q) :
    (Measure.pi fun _ : Fin m => (uniformLaw (ZMod q)).toMeasure).real
      {u | tnorm (fun i => ZMod.toAddCircle (u i)) < 1} ≤ exp (1 / 2) * (4.14 / √m) ^ m := by
  have q0 : (0 : ℝ) < q := mod_cast NeZero.pos q
  let S := Finset.univ.filter fun u : Fin m → ZMod q => tnorm (fun i => ZMod.toAddCircle (u i)) < 1
  have count : (S.image fun u i => (u i).valMinAbs).card < ballBound m * (q + √m / 2) ^ m := by
    refine card_lt_ball hm q0.le fun x hx => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    have near := (Finset.mem_filter.1 hu).2
    simpa [tnorm, PiLp.norm_eq_of_L2, ZMod.norm_toAddCircle, div_pow, ← Finset.sum_div, div_lt_one q0] using near
  rw [Finset.card_image_of_injective _ fun u v e => funext fun i => ZMod.injective_valMinAbs (congrFun e i)] at count
  rw [← PMF.toMeasure_pi, PMF.real_toMeasure _ .of_discrete, PMF.pi_uniform, PMF.pr_uniform,
    div_le_iff₀ (by positivity)]
  calc (S.card : ℝ) ≤ exp (1 / 2) * (4.14 * q / √m) ^ m := count.le.trans (ballBound_mul_le hm big)
    _ = exp (1 / 2) * (4.14 / √m) ^ m * q ^ m := by ring
    _ = _ := by simp

/-- For a prime `q` and `s ≠ 0`, the number `⟨a, s⟩` is uniform. -/
private theorem measurePreserving_dot (hq : q.Prime) {s : Fin n → ZMod q} (hs : s ≠ 0) :
    MeasurePreserving (fun z : Pair n q => z.1 ⬝ᵥ s) (unifPair n q) (uniformLaw (ZMod q)).toMeasure := by
  have := Fact.mk hq
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hs
  refine MeasurePreserving.comp (g := (· ⬝ᵥ s)) ⟨.of_discrete, ?_⟩ measurePreserving_fst
  rw [PMF.toMeasure_map _ _ .of_discrete]
  exact congrArg _ (PMF.map_uniform_of_surjective (.mk' (· ⬝ᵥ s) (add_dotProduct · · s)) fun u =>
    ⟨Pi.single j (u / s j), by simp [div_mul_cancel₀ _ hj]⟩)

/-- For `j ≠ 0`, the point `⟨a, s⟩/q + j b` is uniform. -/
private theorem measurePreserving_zsmul (s : Fin n → ZMod q) {j : ℤ} (hj : j ≠ 0) :
    MeasurePreserving (fun z : Pair n q => j • z.2 + ZMod.toAddCircle (z.1 ⬝ᵥ s)) (unifPair n q) volume := by
  have shift : MeasurePreserving (shiftPair s) (unifPair n q) (unifPair n q) :=
    ⟨measurable_shiftPair s, unifPair_map_shiftPair s⟩
  exact measurePreserving_snd.comp
    (shift.comp ((MeasurePreserving.id _).prod (Measure.measurePreserving_zsmul volume hj)))

end

/-! ## The lattice `Λ'` -/

/-- The vector `x + j b` for `x = z + q⁻¹ Aᵀ w`. -/
@[expose] noncomputable def gapHead (y : Samples (ZMod q) (ZMod (2 ^ p)) m n) (z : Fin m → ℤ) (w : Fin n → ℤ) (j : ℤ)
    (i : Fin m) : ℝ := z i + (∑ c, (y.1 i c).val * w c : ℤ) / q + j * ((y.2 i).val / 2 ^ p)

/-- The vector `(x + j b, 0.7 j / γ)`. -/
@[expose] noncomputable def gapVec (γ : ℚ) (y : Samples (ZMod q) (ZMod (2 ^ p)) m n) (z : Fin m → ℤ) (w : Fin n → ℤ)
    (j : ℤ) : Vec (Fin (m + 1)) := WithLp.toLp 2 (Fin.snoc (gapHead y z w j) (j * (0.7 / γ)))

section
variable {γ : ℚ} {y : Samples (ZMod q) (ZMod (2 ^ p)) m n}

private theorem gapVec_eq (z w j) : gapVec γ y z w j = ∑ i, z i • toSpace (Fin.snoc (Pi.single i 1) 0) +
    ∑ c, w c • toSpace (Fin.snoc (fun i => (y.1 i c).val / q) 0) +
      j • toSpace (Fin.snoc (fun i => (y.2 i).val / 2 ^ p) (0.7 / γ)) := by
  ext i
  induction i using Fin.lastCases with
  | last => simp [gapVec]
  | cast i =>
    simp [gapVec, gapHead, Pi.single_apply, Finset.sum_div, apply_ite, mul_div_assoc, mul_comm, -ZMod.natCast_val]

/-- The lattice `Λ'`, by its generators. -/
noncomputable abbrev gapLat (γ : ℚ) (y : Samples (ZMod q) (ZMod (2 ^ p)) m n) : Submodule ℤ (Vec (Fin (m + 1))) :=
  latL (gapGens γ y)

/-- `Λ'` consists of the vectors `(x + j b, 0.7 j / γ)`. -/
theorem mem_gapLat {g} : g ∈ gapLat γ y ↔ ∃ z w j, g = gapVec γ y z w j := by
  have family {r} (f : Fin r → QVec (m + 1)) : latL (.ofFn f) = spannedLattice (toSpace ∘ f) := by
    rw [latL, fam_ofFn, Euclid.spannedLattice_cast]
  rw [gapLat, gapGens, latL_append, latL_append, ← List.replicate_one, ← List.ofFn_const, family, family, family]
  simp only [spannedLattice, Submodule.mem_sup, Submodule.mem_span_range_iff_exists_fun, gapVec_eq,
    Fin.sum_univ_one, Function.comp]
  exact ⟨fun ⟨_, ⟨_, ⟨z, rfl⟩, _, ⟨w, rfl⟩, rfl⟩, _, ⟨j, rfl⟩, e⟩ => ⟨z, w, j 0, e.symm⟩,
    fun ⟨z, w, j, e⟩ => ⟨_, ⟨_, ⟨z, rfl⟩, _, ⟨w, rfl⟩, rfl⟩, _, ⟨fun _ => j, rfl⟩, e.symm⟩⟩

private theorem norm_gapVec_sq (z w j) :
    ‖gapVec γ y z w j‖ ^ 2 = ‖WithLp.toLp 2 (gapHead y z w j)‖ ^ 2 + (j * (0.7 / γ)) ^ 2 := by
  simp only [gapVec, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private theorem gapVec_neg (z w j) : gapVec γ y (-z) (-w) (-j) = -gapVec γ y z w j := by
  simp only [gapVec_eq, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  abel

variable (hγ : 0 < γ)
include hγ

private theorem gapVec_ne_zero (z w) {j : ℤ} (hj : j ≠ 0) : gapVec γ y z w j ≠ 0 := fun e => by
  have last := congrArg (· (.last m)) e
  simp [gapVec, hγ.ne', hj] at last
  norm_num at last

private theorem spanL_gapGens : spanL (gapGens γ y) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have expand : v = ∑ i : Fin m, (v i.castSucc - v (.last m) / (0.7 / γ) * ((y.2 i).val / 2 ^ p)) •
      toSpace (Fin.snoc (Pi.single i 1) 0) +
      (v (.last m) / (0.7 / γ)) • toSpace (Fin.snoc (fun i => (y.2 i).val / 2 ^ p) (0.7 / γ)) := by
    ext i
    induction i using Fin.lastCases with
    | last => simp; field_simp
    | cast i => simp [Pi.single_apply, apply_ite, -ZMod.natCast_val]
  rw [expand]
  refine add_mem (sum_mem fun i _ => ?_) ?_ <;> exact Submodule.smul_mem _ _ (fam_mem_spanL (by simp [gapGens]))

/-- `gapBasis` is a basis of `Λ'`. -/
theorem gapBases_gapBasis : GapBases (n := n) (m := m) (q := q) (p := p) γ (gapBasis γ) := fun y => by
  obtain ⟨indep, lat⟩ := interBasis_spec (gapGens γ y) (gapGens γ y)
  rw [inf_eq_left.2 fun x hx => (sp_latL _).le (Submodule.subset_span hx)] at lat
  have len : (interBasis (gapGens γ y) (gapGens γ y)).length = m + 1 := by
    rw [← indep.finrank_spanL, ← sp_latL, lat, sp_latL, spanL_gapGens hγ]
    simp
  have columns : cols (gapBasis γ y) = interBasis (gapGens γ y) (gapGens γ y) := Rand.cols_ofCols len
  exact ⟨indep_cols.1 (columns ▸ indep), by rw [lat_eq_latL, columns, lat]⟩

private theorem le_lam_gap_iff {r : ℝ} : r ≤ successiveMinimum (gapLat γ y) 1 ↔
    ∀ z w j, gapVec γ y z w j ≠ 0 → r ≤ ‖gapVec γ y z w j‖ := by
  obtain ⟨basis, lat⟩ := gapBases_gapBasis hγ y
  have lattice : Euclid.IsDiscreteLattice (latL (gapGens γ y)) :=
    (lat_eq_latL _).symm.trans lat ▸ (indep_cols.2 basis).isLat
  have ne_bot : gapLat γ y ≠ ⊥ := (Submodule.ne_bot_iff _).2
    ⟨_, mem_gapLat.2 ⟨0, 0, 1, rfl⟩, gapVec_ne_zero hγ 0 0 one_ne_zero⟩
  rw [Euclid.le_lam_one_iff lattice ne_bot]
  simp only [mem_gapLat]
  exact ⟨fun h z w j => h _ ⟨z, w, j, rfl⟩, fun h _ ⟨z, w, j, e⟩ => e ▸ h z w j⟩

end

theorem poly_gapBasis {Γ : Ctx} {n m q p : Γ.ι → ℕ} {γ : Γ.ι → ℚ}
    {y : ∀ i, Samples (ZMod (q i)) (ZMod (2 ^ p i)) (m i) (n i)} (hn : PolyU Γ n) (hm : PolyU Γ m) (hq : Poly Γ q)
    (hp : PolyU Γ p) (hγ : Poly Γ γ) (hy : Poly Γ y) :
    Poly Γ fun i => gapBasis (γ i) (y i) :=
  have gens : Poly Γ fun i => gapGens (γ i) (y i) := by poly [gapGens]
  have basis : Poly Γ fun i => interBasis (gapGens (γ i) (y i)) (gapGens (γ i) (y i)) :=
    gens.let_ (f := fun _ L => interBasis L L) (poly_interBasis hm.un_succ.weaken .var .var)
  basis.let_
    (f := fun i (L : List (QVec (m i + 1))) => (.of fun j l => L.getD l 0 j : RatMatrix (m i + 1) (m i + 1))) (by poly)

/-- The distinguisher, for a method `b` to compute a basis and a solver `G`. -/
@[expose] def gapTest (γ : ℚ) (b : Query n m q p → RatMatrix (m + 1) (m + 1))
    (G : RandomFunction (RatMatrix (m + 1) (m + 1) × ℚ) fun _ => Bool) : Test n m q p := fun y => G (b y, 0.98 / γ)

variable [NeZero q] {γ : ℚ} {α : ℝ}

private theorem coe_gapHead (y : Fin m → Pair n q) (z w j i) : (gapHead (truncAll p y) z w j i : UnitAddCircle) =
    ZMod.toAddCircle ((y i).1 ⬝ᵥ fun c => w c) + j • ZMod.toAddCircle (trunc p (y i).2) := by
  have dot : ((y i).1 ⬝ᵥ fun c => (w c : ZMod q)) = (∑ c, ((truncAll p y).1 i c).val * w c : ℤ) := by
    simp [dotProduct]
    rfl
  rw [dot, ZMod.toAddCircle_intCast, ZMod.toAddCircle_apply, ← AddCircle.coe_zsmul, gapHead, AddCircle.coe_add,
    AddCircle.coe_add, (AddCircle.coe_eq_zero_iff 1).2 ⟨z i, by simp⟩, zero_add, zsmul_eq_mul]
  push_cast
  rfl

/-! ## LWE samples -/

/-- `b = x + v - u` for some `x ∈ Λ`, where `u` is removed by the truncation. -/
private theorem exists_gapHead_eq (a : Fin m → Fin n → ZMod q) (s : Fin n → ZMod q) (v : Fin m → ℝ) :
    ∃ (z : Fin m → ℤ) (w : Fin n → ℤ) (u : Fin m → ℝ), (∀ i, |u i| ≤ 1 / 2 ^ p) ∧
      gapHead (truncAll p fun i => (a i, (((a i ⬝ᵥ s).val / q + v i : ℝ) : UnitAddCircle))) z w 1 = v - u := by
  set y : Fin m → Pair n q := fun i => (a i, (((a i ⬝ᵥ s).val / q + v i : ℝ) : UnitAddCircle))
  have removed (i) : ∃ u : ℝ, |u| ≤ 1 / 2 ^ p ∧ u = (y i).2 - ZMod.toAddCircle (trunc p (y i).2) := by
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective ((y i).2 - ZMod.toAddCircle (trunc p (y i).2))
    exact ⟨x - round x, UnitAddCircle.norm_eq.ge.trans (hx ▸ norm_sub_trunc_le p _), by simp [hx]⟩
  choose u hu digits using removed
  let w (c : Fin n) : ℤ := -(s c).val
  have integral (i) : ∃ z : ℤ, z • (1 : ℝ) = v i - u i - gapHead (truncAll p y) 0 w 1 i := by
    refine (AddCircle.coe_eq_zero_iff 1).1 ?_
    have sample : (y i).2 = ZMod.toAddCircle (a i ⬝ᵥ s) + v i := by rw [ZMod.toAddCircle_apply, ← AddCircle.coe_add]
    simp [coe_gapHead, digits, sample, w, ← Pi.neg_def, show (y i).1 = a i from rfl]
    abel
  choose z hz using integral
  exact ⟨z, w, u, hu, funext fun i => by simpa [gapHead, eq_sub_iff_add_eq, add_assoc] using hz i⟩

section
variable (hm : 50 ≤ m) (hγ : 1 ≤ γ) (hα : 0 < α) (hα' : α ≤ 1 / (1.5 * γ * √m)) (hp : 200 * m / α ≤ 2 ^ p)
include hm hγ hα hα' hp

/-- If the vector of the errors is short, then `Λ'` contains a short vector. -/
private theorem lam_gap_le (a : Fin m → Fin n → ZMod q) (s : Fin n → ZMod q) {v : Fin m → ℝ}
    (hv : ‖WithLp.toLp 2 v‖ < α * √m) :
    successiveMinimum (gapLat γ (truncAll p fun i => (a i, (((a i ⬝ᵥ s).val / q + v i : ℝ) : UnitAddCircle)))) 1 ≤
      (0.98 / γ : ℚ) := by
  obtain ⟨z, w, u, hu, head⟩ := exists_gapHead_eq (p := p) a s v
  have error : α * √m ≤ 0.667 / γ := by logs
  have digits : 1 / 2 ^ p ≤ 0.01 * α := by logs
  have removed : ‖WithLp.toLp 2 u‖ ≤ 0.01 * α * √m :=
    (PiLp.norm_le_sqrt_card_mul (by positivity) fun i => (hu i).trans digits).trans_eq
      (by rw [Fintype.card_fin, mul_comm])
  have short : ‖WithLp.toLp 2 (v - u)‖ ≤ 0.674 / γ :=
    calc ‖WithLp.toLp 2 (v - u)‖ ≤ ‖WithLp.toLp 2 v‖ + ‖WithLp.toLp 2 u‖ :=
          norm_sub_le (WithLp.toLp 2 v) (WithLp.toLp 2 u)
      _ ≤ α * √m + 0.01 * α * √m := add_le_add hv.le removed
      _ ≤ 1.01 * (0.667 / γ) := by linarith only [error]
      _ ≤ 0.674 / γ := by logs
  have last_ne := gapVec_ne_zero (y := truncAll p fun i => (a i, (((a i ⬝ᵥ s).val / q + v i : ℝ) : UnitAddCircle)))
    (one_pos.trans_le hγ) z w one_ne_zero
  calc _ ≤ ‖gapVec γ _ z w 1‖ := (le_lam_gap_iff (one_pos.trans_le hγ)).1 le_rfl z w 1 last_ne
    _ ≤ √(0.674 ^ 2 + 0.7 ^ 2) / γ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [norm_gapVec_sq, head, div_pow, sq_sqrt (by positivity), add_div, ← div_pow, ← div_pow, Int.cast_one,
          one_mul]
        gcongr
    _ ≤ 0.98 / γ := by gcongr; interval
    _ = _ := by push_cast; rfl

/-- LWE samples are accepted with probability at least `2/3 - 0.01`: except with probability `𝔅(1)^m`, the circuit
accepts with probability at least `2/3`. -/
private theorem le_aT (T : Test n m q p)
    (yes : ∀ y, successiveMinimum (gapLat γ (truncAll p y)) 1 ≤ (0.98 / γ : ℚ) → 2 / 3 ≤ T.acc (truncAll p y)) :
    2 / 3 - 0.01 ≤ aT T α := by
  rw [aT, lweTorus, T.accepts_bind]
  refine PMF.le_ex fun s _ => ?_
  have sample := measurePreserving_torusSample s α
  simp only [ZMod.toAddCircle_apply, ← AddCircle.coe_add] at sample
  have samples := measurePreserving_pi _ _ fun _ : Fin m => sample
  have errors := measurePreserving_pi _ _ fun _ : Fin m =>
    measurePreserving_snd (μ := (uniformLaw (Fin n → ZMod q)).toMeasure) (ν := realGaussian α)
  have meas : MeasurableSet {e : Fin m → ℝ | α * √m ≤ ‖WithLp.toLp 2 e‖} :=
    measurableSet_le measurable_const (by fun_prop)
  have tail : (Measure.pi fun _ => realGaussian α).real {e : Fin m → ℝ | α * √m ≤ ‖WithLp.toLp 2 e‖} ≤
      tailFn 1 ^ m := by
    have := gaussianMeasure_tail (F := EuclideanSpace ℝ (Fin m)) (t := 1) hα finrank_euclideanSpace_fin.le
      (inv_sqrt_two_pi_lt.le.trans (by norm_num))
    rwa [gaussianMeasure_eq_pi, map_measureReal_apply (by fun_prop) (measurableSet_le measurable_const measurable_norm),
      one_mul, mul_comm] at this
  have tail_le : tailFn 1 ^ m ≤ 0.01 :=
    (pow_le_pow_left₀ (tailFn_nonneg zero_le_one) tailFn_one_lt.le m).trans (by logs)
  have accept := T.isAccept_truncAll.comp samples.measurable
  have reject := Measure.integral_le_real_add (μ := .pi fun _ => (uniformLaw _).toMeasure.prod (realGaussian α))
    (errors.measurable meas) (b := 1 - 2 / 3) (by norm_num)
    (.of_forall accept.one_sub.mem) (.of_forall fun z hz =>
      sub_le_sub_left (yes _ (lam_gap_le hm hγ hα hα' hp (fun i => (z i).1) s (not_le.1 hz))) 1)
  rw [accept.integral_one_sub, errors.measureReal_preimage meas.nullMeasurableSet] at reject
  rw [RandomFunction.accepts_lweTorusAt]
  refine le_trans ?_ (samples.hasLaw.integral_comp T.isAccept_truncAll.measurable.aestronglyMeasurable).le
  simp only [Function.comp_def]
  linarith

end

/-! ## Uniform samples -/

/-- The event that `Λ` has a vector of norm less than one in the class of `s`. -/
private def ShortAt (s : Fin n → ZMod q) : Set (Fin m → Pair n q) :=
  {y | tnorm (fun i => ZMod.toAddCircle ((y i).1 ⬝ᵥ s)) < 1}

/-- The event that `j b'` lies within distance `1.01` of the class of `-s` in `Λ/ℤ^m`. -/
private def NearAt (s : Fin n → ZMod q) (j : ℤ) : Set (Fin m → Pair n q) :=
  {y | tnorm (fun i => j • (y i).2 + ZMod.toAddCircle ((y i).1 ⬝ᵥ s)) < 1.01}

/-- `λ₁(Λ) = 1`, unless one of the events `ShortAt s` occurs. -/
private theorem one_le_norm_gapHead {y : Fin m → Pair n q} (far : ∀ s ≠ 0, y ∉ ShortAt s) {z w}
    (ne : gapHead (truncAll p y) z w 0 ≠ 0) : 1 ≤ ‖WithLp.toLp 2 (gapHead (truncAll p y) z w 0)‖ := by
  by_contra! lt
  have short : y ∈ ShortAt fun c => (w c : ZMod q) := by
    simpa only [coe_gapHead, zero_smul, add_zero] using! (tnorm_coe_le _).trans_lt lt
  have zero : (fun c => (w c : ZMod q)) = 0 := by_contra fun ne => far _ ne short
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  have integral := coe_gapHead (p := p) y z w 0 i
  rw [zero, dotProduct_zero, map_zero, zero_smul, add_zero, AddCircle.coe_eq_zero_iff] at integral
  obtain ⟨k, hk⟩ := integral
  have coord : |gapHead (truncAll p y) z w 0 i| ≤ _ :=
    PiLp.norm_apply_le (WithLp.toLp 2 (gapHead (truncAll p y) z w 0)) i
  rw [← hk, zsmul_eq_mul, mul_one] at coord hi
  linarith [_root_.one_le_abs_intCast (K := ℝ) (z := k) (by simpa using hi)]

/-- A vector `x + j b` of norm less than one gives the event `NearAt`, as `‖j b - j b'‖ ≤ 0.01`. -/
private theorem mem_nearAt {y : Fin m → Pair n q} {z w} {j : ℤ} {g : ℝ} (hj : |(j : ℝ)| ≤ g)
    (hp : g * (√m * (1 / 2 ^ p)) ≤ 0.01) (lt : ‖WithLp.toLp 2 (gapHead (truncAll p y) z w j)‖ < 1) :
    y ∈ NearAt (fun c => (w c : ZMod q)) j := by
  have truncated := (tnorm_coe_le _).trans_lt lt
  have error : tnorm (fun i => j • ((y i).2 - ZMod.toAddCircle (trunc p (y i).2))) ≤ √m * (g * (1 / 2 ^ p)) :=
    have g0 := (abs_nonneg _).trans hj
    (PiLp.norm_le_sqrt_card_mul (by positivity) fun i => (norm_zsmul_le ..).trans
      (mul_le_mul (by rwa [Int.norm_eq_abs]) (norm_sub_trunc_le p _) (norm_nonneg _) g0)).trans_eq (by simp)
  simp only [coe_gapHead] at truncated
  refine lt_of_eq_of_lt (congrArg _ (funext fun i => ?_))
    ((tnorm_add_le ..).trans_lt ((add_lt_add_of_lt_of_le truncated error).trans_le (by linarith)))
  simp only [Pi.add_apply, smul_sub]
  abel

/-- A vector of norm less than one needs one of these events. -/
private theorem le_lam_gap (hγ : 1 ≤ γ) (hp : 1.43 * γ * (√m * (1 / 2 ^ p)) ≤ 0.01) {y : Fin m → Pair n q}
    (far : ∀ s ≠ 0, y ∉ ShortAt s) (far' : ∀ s, ∀ j ∈ Finset.Ioo 0 ⌈1.43 * (γ : ℝ)⌉, y ∉ NearAt s j) :
    1 ≤ successiveMinimum (gapLat γ (truncAll p y)) 1 := by
  have γ1 : (1 : ℝ) ≤ γ := mod_cast hγ
  refine (le_lam_gap_iff (by linarith)).2 fun z w j ne => not_lt.1 fun lt => ?_
  wlog hj : 0 ≤ j generalizing z w j
  · exact this (-z) (-w) (-j) (gapVec_neg z w j ▸ neg_ne_zero.2 ne) (by rwa [gapVec_neg, norm_neg]) (by omega)
  have sq_lt := (norm_gapVec_sq z w j).symm.trans_lt (pow_lt_one₀ (norm_nonneg _) lt two_ne_zero)
  have head : ‖WithLp.toLp 2 (gapHead (truncAll p y) z w j)‖ < 1 :=
    (sq_lt_one_iff₀ (norm_nonneg _)).1 ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt sq_lt)
  rcases hj.eq_or_lt with rfl | pos
  · refine head.not_ge (one_le_norm_gapHead far fun zero => ne ?_)
    simpa [zero] using norm_gapVec_sq (γ := γ) (y := truncAll p y) z w 0
  have j_pos : (0 : ℝ) < j := mod_cast pos
  have last : (j * (0.7 / γ : ℝ)) ^ 2 < 1 := (le_add_of_nonneg_left (sq_nonneg _)).trans_lt sq_lt
  have long (large : 1.43 * γ ≤ (j : ℝ)) : 1 ≤ (j * (0.7 / γ : ℝ)) ^ 2 := by logs
  have j_lt : (j : ℝ) < 1.43 * γ := not_le.1 fun large => last.not_ge (long large)
  exact far' _ j (Finset.mem_Ioo.2 ⟨pos, Int.lt_ceil.2 j_lt⟩) (mem_nearAt ((abs_of_pos j_pos).trans_le j_lt.le) hp head)

private theorem measurable_dot (s : Fin n → ZMod q) (i) :
    Measurable fun y : Fin m → Pair n q => ZMod.toAddCircle ((y i).1 ⬝ᵥ s) :=
  (Measurable.of_discrete (f := fun a => ZMod.toAddCircle (a ⬝ᵥ s))).comp (by fun_prop)

private theorem measurableSet_shortAt (s : Fin n → ZMod q) : MeasurableSet (ShortAt (m := m) s) :=
  Measurable.of_eval (measurable_dot s) (measurableSet_tnorm_lt 1)

private theorem measurableSet_nearAt (s : Fin n → ZMod q) (j) : MeasurableSet (NearAt (m := m) s j) :=
  Measurable.of_eval (fun i => .add (by fun_prop) (measurable_dot s i)) (measurableSet_tnorm_lt 1.01)

/-- These probabilities add up to at most `0.06`. -/
private theorem sum_errors_le (hm : 50 ≤ m) : (2 + 1.43 * 1.1 ^ m) * 0.835 ^ m ≤ (0.06 : ℝ) := by logs

section
variable (hm : 50 ≤ m) (small : (q : ℝ) ^ (n / m : ℝ) ≤ 0.2 * √m)
include hm small

/-- `q^n (2π e / m)^(m/2) 1.01^m ≤ 0.835^m` -/
private theorem pow_mul_ballBound_le : (q : ℝ) ^ n * ballBound m * 1.01 ^ m ≤ 0.835 ^ m :=
  calc _ = ((q : ℝ) ^ (n / m : ℝ) * (√(2 * π * exp 1) / √m) * 1.01) ^ m := by logs [ballBound]
    _ ≤ (0.2 * √m * (4.133 / √m) * 1.01) ^ m := by gcongr; interval
    _ = (0.2 * 4.133 * 1.01) ^ m := by logs
    _ ≤ _ := by gcongr; norm_num

/-- By the union bound `λ₁(Λ) = 1`, except with probability `2 · 0.83^m`. -/
private theorem real_shortAt_le (hq : q.Prime) (big : (m : ℝ) ^ (3 / 2 : ℝ) ≤ q) :
    (Measure.pi fun _ : Fin m => unifPair n q).real (⋃ s ∈ Finset.univ.erase 0, ShortAt s) ≤ 2 * 0.83 ^ m := by
  have one (s) (hs : s ∈ Finset.univ.erase 0) :
      (Measure.pi fun _ : Fin m => unifPair n q).real (ShortAt s) ≤ exp (1 / 2) * (4.14 / √m) ^ m :=
    ((measurePreserving_pi _ _ fun _ : Fin m => measurePreserving_dot hq (Finset.mem_erase.1 hs).1).measureReal_preimage
      MeasurableSet.of_discrete.nullMeasurableSet).trans_le (uniformLaw_tnorm_lt (by omega) big)
  have card : ((Finset.univ.erase (0 : Fin n → ZMod q)).card : ℝ) ≤ q ^ n :=
    mod_cast Finset.card_erase_le.trans_eq (by simp)
  refine ((measureReal_biUnion_finset_le ..).trans (Finset.sum_le_card_nsmul _ _ _ one)).trans ?_
  calc _ ≤ q ^ n * (exp (1 / 2) * (4.14 / √m) ^ m) := by rw [nsmul_eq_mul]; gcongr
    _ = exp (1 / 2) * (4.14 * q ^ (n / m : ℝ) / √m) ^ m := by logs
    _ ≤ 2 * (4.14 * (0.2 * √m) / √m) ^ m := by gcongr; interval
    _ = 2 * (4.14 * 0.2) ^ m := by logs
    _ ≤ 2 * 0.83 ^ m := by gcongr; norm_num

/-- `j b'` lies within distance `1.01` of `Λ` with probability at most `0.835^m`. -/
private theorem real_nearAt_le {j : ℤ} (hj : j ≠ 0) :
    (Measure.pi fun _ : Fin m => unifPair n q).real (⋃ s ∈ Finset.univ, NearAt s j) ≤ 0.835 ^ m := by
  have one (s) : (Measure.pi fun _ : Fin m => unifPair n q).real (NearAt s j) ≤ ballBound m * 1.01 ^ m :=
    ((measurePreserving_pi _ _ fun _ : Fin m => measurePreserving_zsmul s hj).measureReal_preimage
      (measurableSet_tnorm_lt _).nullMeasurableSet).trans_le (volume_tnorm_lt (by omega) (by norm_num))
  refine ((measureReal_biUnion_finset_le ..).trans (Finset.sum_le_card_nsmul _ _ _ fun s _ => one s)).trans ?_
  calc _ = q ^ n * ballBound m * 1.01 ^ m := by simp [mul_assoc]
    _ ≤ 0.835 ^ m := pow_mul_ballBound_le hm small

/-- Uniform samples are accepted with probability at most `1/3 + 0.06`: `λ₁(Λ') ≥ 1` except with probability `0.06`. -/
private theorem aTop_le (T : Test n m q p) (hq : q.Prime) (big : (m : ℝ) ^ (3 / 2 : ℝ) ≤ q) (hγ : 1 ≤ γ)
    (hγ' : γ ≤ 1.1 ^ m) (hp : 1.43 * γ * (√m * (1 / 2 ^ p)) ≤ 0.01)
    (no : ∀ y, 1 ≤ successiveMinimum (gapLat γ (truncAll p y)) 1 → T.acc (truncAll p y) ≤ 1 / 3) :
    aTop T ≤ 1 / 3 + 0.06 := by
  let J := Finset.Ioo 0 ⌈1.43 * (γ : ℝ)⌉
  let A : Set (Fin m → Pair n q) := (⋃ s ∈ Finset.univ.erase 0, ShortAt s) ∪ ⋃ j ∈ J, ⋃ s ∈ Finset.univ, NearAt s j
  have meas : MeasurableSet A := (Finset.measurableSet_biUnion _ fun s _ => measurableSet_shortAt s).union
    (J.measurableSet_biUnion fun j _ => Finset.measurableSet_biUnion _ fun s _ => measurableSet_nearAt s j)
  have card : (J.card : ℝ) ≤ 1.43 * 1.1 ^ m := by
    have pos : 0 < ⌈1.43 * (γ : ℝ)⌉ := Int.ceil_pos.2 (by positivity)
    rw [Int.card_Ioo, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    num
  have near := (measureReal_biUnion_finset_le ..).trans (Finset.sum_le_card_nsmul J _ _ fun j hj =>
    real_nearAt_le hm small (Finset.mem_Ioo.1 hj).1.ne')
  have total : (Measure.pi fun _ : Fin m => unifPair n q).real A ≤ 0.06 :=
    calc _ ≤ 2 * 0.83 ^ m + J.card • 0.835 ^ m :=
          (measureReal_union_le ..).trans (add_le_add (real_shortAt_le hm small hq big) near)
      _ ≤ 2 * 0.835 ^ m + 1.43 * 1.1 ^ m * 0.835 ^ m := by
        rw [nsmul_eq_mul]
        gcongr
        norm_num
      _ ≤ _ := (add_mul ..).ge.trans (sum_errors_le hm)
  rw [aTop, T.accepts_uniformLaw]
  refine (Measure.integral_le_real_add meas (by norm_num) (.of_forall fun _ => ⟨T.acc_nonneg _, T.acc_le_one _⟩)
    (.of_forall fun y hy => no y (le_lam_gap hγ hp (fun s hs h => hy ?_) fun s j hj h => hy ?_))).trans (by linarith)
  · exact .inl (Set.mem_biUnion (Finset.mem_erase.2 ⟨hs, Finset.mem_univ s⟩) h)
  · exact .inr (Set.mem_biUnion hj (Set.mem_biUnion (Finset.mem_univ s) h))

end

/-- P02 Lemma 23.3; as a circuit: `exists_gap_unit`. -/
theorem isDist_gapTest (h : GapNumbers n m q γ α) (hp : 200 * m / α ≤ 2 ^ p)
    {b : Query n m q p → RatMatrix (m + 1) (m + 1)} (hb : GapBases γ b)
    {G : RandomFunction (RatMatrix (m + 1) (m + 1) × ℚ) fun _ => Bool} (hG : SolvesGap γ b G) :
    IsDist (gapTest γ b G) α (1 / 4) := by
  obtain ⟨hq, -, hm, small, big, ⟨hγ, hγ'⟩, hα, hα'⟩ := h
  have m50 : 50 ≤ m := le_of_max_le_right hm
  have pos : (0 : ℚ) < 0.98 / γ := by positivity
  have lattice y : Common.latticeOf (b y) = gapLat γ y := (hb y).2
  have digits : 1.43 * γ * (√m * (1 / 2 ^ p)) ≤ (0.01 : ℝ) := by logs
  have onInstance := le_aT m50 hγ hα hα' hp (gapTest γ b G) fun y short => by
    have yes := And.intro (hb (truncAll p y)).1 (And.intro pos (lattice _ ▸ short))
    refine (hG _ (.inl yes)).trans ((PMF.pr_mono _ ?_).trans_eq (PMF.pr_singleton _ (some true)))
    rintro _ ⟨c, rfl, hc⟩
    exact congrArg some (hc.1 yes)
  have onUniform := aTop_le m50 small (gapTest γ b G) hq big hγ hγ' digits fun y long => by
    have gap : (γ : ℝ) * (0.98 / γ : ℚ) < 1 := by logs
    have no := And.intro (hb (truncAll p y)).1 (And.intro pos (gap.trans_le (lattice _ ▸ long)))
    have reject := (hG _ (.inr no)).trans (PMF.pr_mono (B := {some true}ᶜ) _ (by rintro _ ⟨c, rfl, hc⟩; simp [hc.2 no]))
    rw [PMF.pr_compl, PMF.pr_singleton] at reject
    exact le_trans (le_sub_comm.1 reject) (by norm_num)
  exact le_trans (by linarith) (le_abs_self _)

end QL.P02
