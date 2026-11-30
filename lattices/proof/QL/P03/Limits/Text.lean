/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P03.Extrapolate.Dense
public import QL.P03.Limits.Lower
import QL.P03.Limits.Price
public import QL.P03.PartOne.ShortDual
public import QL.P03.PartOne.Checks
import QL.Quantum.Built.Universal.Unitary
import QL.Close.Short.FP
import QL.Lattice.Geometry.Transference
import QL.P03.PartOne.Bridge
import QL.Num.Logs.Basic
import QL.Analysis.Measure.Integrable
import QL.Lattice.Gauss.Tail.Basic
import QL.Lattice.Torus.Haar
public import QL.Lattice.Euclid.Flag.Basic
import QL.Lattice.Euclid.Flag.DualBasis
import QL.Prob.Pmf.Bits
import QL.Prob.Measure.Interval

/-! # Paper 3, Section 5: claims in the running text -/

public section

namespace QL.P03

open P02 Euclid Real MeasureTheory Matrix
open scoped InnerProductSpace

variable {n k p : ℕ} {τ : ℝ}

/-! ## Lattices, their duals and the quotients of the torus -/

section
variable {L L' : Submodule ℤ (Vec (Fin n))} {d : Fin k → Vec (Fin n)}

private theorem tailFn_one_pow_le (hn : n ≠ 0) : tailFn 1 ^ n / (1 - tailFn 1 ^ n) ≤ (2 ^ n)⁻¹ := by
  have small := tailFn_one_lt
  have nonneg := tailFn_nonneg zero_le_one
  have pow_le : tailFn 1 ^ n ≤ tailFn 1 := pow_le_of_le_one nonneg (by linarith) hn
  have pow_le' : (2 * tailFn 1) ^ n ≤ 2 * tailFn 1 := pow_le_of_le_one (by positivity) (by linarith) hn
  rw [div_le_iff₀ (by linarith), inv_mul_eq_div, le_div_iff₀ (by positivity), ← mul_pow, mul_comm]
  linarith

/-- PAPER. P03 Section 5 [MR07, Lemmas 3.2 and 4.1]. -/
theorem tv_le_of_long (hL : IsFullRankLattice L) (hτ : 0 < τ) (h : ∀ d ∈ dual L, d ≠ 0 → √n / τ < ‖d‖) :
    ((gaussianMeasure (Vec (Fin n)) τ).map (pr L)).totalVariation (haar L) ≤ (2 ^ n)⁻¹ := by
  obtain ⟨_, _⟩ := hL.isZLattice
  obtain rfl | hn := n.eq_zero_or_pos
  · simpa using Measure.tv_le_one _ _
  have rank : latticeRank (dual L) = n := hL.dual.rk_eq.trans finrank_euclideanSpace_fin
  have lt_one : (√(2 * π))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (lt_sqrt_of_sq_lt (by linarith [pi_gt_three]))
  have mass := gaussianMass_diff_le_of_le_norm hL.dual.isLattice (inv_pos.2 hτ) hn rank.le lt_one
    fun y hy h0 => by simpa [div_eq_mul_inv] using (h y hy h0).le
  exact (tv_le_of_gaussianMass_le hL hτ (mass.trans (tailFn_one_pow_le hn.ne'))).trans (half_le_self (by positivity))

/-- PAPER. P03 Section 5.1: `(⟪d_i, λ⟫)_i` is the coefficient vector of the projection of `λ` in the dual basis, and the
projection maps `L` onto `(L')*`. -/
theorem projection_dual (hL : IsFullRankLattice L) (hs : IsSaturated L' (dual L)) (hd : IsBasis d L') :
    (∀ l, (linearSpan L').starProjection l = ∑ i, ⟪d i, l⟫_ℝ • dualFamily d i) ∧
      linearImage (linearSpan L').starProjection.toLinearMap L = dual L' := by
  refine ⟨fun l => ?_, by simpa only [hL.isLattice.dual_dual] using img_starProjection_dual hL.isLattice.isLat_dual hs⟩
  have mem : (linearSpan L').starProjection l ∈ Submodule.span ℝ (Set.range d) :=
    hd.linearSpan_eq ▸ (linearSpan L').starProjection_apply_mem l
  rw [eq_sum_inner_smul_dualFamily hd.indep mem]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 (Submodule.subset_span (hd.mem i)), real_inner_comm]

/-- Minkowski's first theorem for a sublattice. -/
private theorem exists_short (hd : IsBasis d L') (hk : 1 ≤ k) : ∃ x ∈ L', x ≠ 0 ∧ ‖x‖ ≤ √n * normalizedDet L' := by
  have rank_pos : 1 ≤ latticeRank L' := hd.latticeRank_eq ▸ hk
  have rank_le : latticeRank L' ≤ n := hd.latticeRank_eq ▸ by simpa using hd.indep.fintype_card_le_finrank
  obtain ⟨x, mem, ne, shortest⟩ := exists_shortest hd.isLat (hd.isLat.rk_eq_zero_iff.not.1 (by omega))
  refine ⟨x, mem, ne, ?_⟩
  calc ‖x‖ = successiveMinimum L' 1 := shortest
    _ ≤ √(latticeRank L') * normalizedDet L' := (minkowski_transference hd.isLat rank_pos).1
    _ ≤ √n * normalizedDet L' := by gcongr

/-- PAPER. P03 Section 5.1: the bound `det(L')^(1/k) ≤ κ/τ` is trivial if `τ ≤ κ det(L)^(1/n)`, because then `L^*`
itself satisfies it. -/
theorem nd_dual_le (hL : IsFullRankLattice L) (hτ : 0 < τ) {κ : ℝ} (h : τ ≤ κ * normalizedDet L) :
    normalizedDet (dual L) ≤ κ / τ := by
  rwa [hL.isLattice.nd_dual, div_le_div_iff₀ hL.isLattice.nd_pos hτ, one_mul]

section
variable {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  {L : Submodule ℤ V} {L' : Submodule ℤ V'}

/-- PAPER. P03 Section 5.1: `cosAcc d z` depends on `⟪d, z⟫` only, modulo `1`. -/
theorem cosAcc_factors : ∃ g : UnitAddCircle → ℝ, ∀ d z : V, cosAcc d z = g ⟪d, z⟫_ℝ := by
  have periodic : Function.Periodic (fun x => 1 / 2 * (1 + cos (2 * π * x))) 1 := fun x => by simp [mul_add]
  exact ⟨periodic.lift, fun _ _ => rfl⟩

end

theorem rowMap_mem (hd : ∀ i, d i ∈ dual L) {y} (hy : y ∈ L) : (rowMap d : _ →ₗ[ℝ] _) y ∈ integerLattice (Fin k) :=
  fun i => (mem_dual.1 (hd i)).2 y hy

/-- PAPER. P03 Section 5.1: `z ↦ (⟪d_i, z⟫)_i` induces a surjective homomorphism `ℝ^n / L → ℝ^k / ℤ^k`. -/
theorem surjective_torusMap (hs : L' ≤ dual L) (hd : IsBasis d L') :
    Function.Surjective (torusMap (L := L) _ fun _ => rowMap_mem fun i => hs (hd.mem i)) := by
  intro y
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  have onto : rowMap d (∑ j, y j • dualFamily d j) = y := by
    ext i
    simp [real_inner_comm (dualFamily ..), inner_dualFamily hd.indep]
  exact ⟨(∑ j, y j • dualFamily d j :), congrArg QuotientAddGroup.mk onto⟩

end

/-- PAPER. P03 Section 5.1: by Minkowski's first theorem `L'` contains a vector as in Theorem A, of norm at most
`√n κ / τ`, where `κ = O(log(2n/δ))`. -/
theorem Position.exists_shortDual {B : RatMatrix n n} {τ δ κ : ℝ} {acc : Grid p n → PMF Bool}
    {D : RatMatrix n k} {Γ : RatMatrix k k} (h : Position B τ δ κ acc D Γ) :
    ∃ x : Fin k → ℤ, ShortDual B (√n * (κ / τ)) (D *ᵥ fun j => x j) := by
  have le : Common.latticeOf D ≤ dual (latM (matR B)) := fun x hx => (h.primitive.le hx).1
  obtain ⟨x, mem, ne, norm_le⟩ := exists_short (L' := Common.latticeOf D) ⟨h.basis.linearIndependent, rfl⟩ h.one_le
  obtain ⟨z, hz⟩ := (mem_latM_iff_mulVec (A := matR D)).1 mem
  obtain rfl : x = toSpace (D *ᵥ fun j => z j) := by
    rw [vecR_mulVec, ← x.toLp_ofLp, hz]
    ext
    simp [mulVec, dotProduct]
  refine ⟨z, le mem, fun zero => ne (zero ▸ map_zero toSpace), norm_le.trans ?_⟩
  grw [h.nd]

/-! ## Section 5.3: constant advantage with small Fourier weight -/

/-- Bessel's inequality on the torus. -/
theorem sum_coef_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {L : Submodule ℤ V} (hL : IsFullRankLattice L) {f : V → ℝ} (hf :
      IsAcceptanceFunction f)
    (s : Finset (Euclid.dual L)) : ∑ d ∈ s, ‖coef L f d‖ ^ 2 ≤ ∫ z, f z ^ 2 ∂unif L := by
  have := hL.isProbabilityMeasure_unif
  have := hf.measurable
  have chr_mem (d : V) : MemLp (chr d) 2 (unif L) := .of_bound (by fun_prop) 1 (.of_forall fun _ => (norm_chr ..).le)
  have f_mem : MemLp (fun z => (f z : ℂ)) 2 (unif L) :=
    .of_bound (by fun_prop) 1 (.of_forall fun z => by simpa using hf.abs_le z)
  have inner_eq {g h : V → ℂ} (hg : MemLp g 2 (unif L)) (hh : MemLp h 2 (unif L)) :
      ⟪hg.toLp g, hh.toLp h⟫_ℂ = ∫ z, h z * starRingEnd ℂ (g z) ∂unif L := by
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, hh.coeFn_toLp] with z eg eh
    simp [eg, eh]
  have orthonormal : Orthonormal ℂ fun d : Euclid.dual L => (chr_mem (-d)).toLp _ := by
    classical
    refine orthonormal_iff_ite.2 fun d d' => ?_
    simp only [inner_eq, conj_chr, neg_neg, ← chr_add_left]
    split_ifs with e
    · simp [e]
    · exact hL.integral_chr (-d' + d).2 fun h => e (Subtype.ext (neg_add_eq_zero.1 h).symm)
  have bessel := orthonormal.sum_inner_products_le (s := s) (f_mem.toLp _)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_eq] at bessel
  simp only [inner_eq, conj_chr, neg_neg, Complex.conj_ofReal] at bessel
  simp only [← Complex.ofReal_mul (f _) (f _), integral_complex_ofReal, ← sq (f _)] at bessel
  exact bessel

private theorem measurableSet_nearInt : MeasurableSet nearInt :=
  have round : Measurable fun t : ℝ => (round t : ℝ) := (measurable_of_countable Int.cast).comp measurable_round
  measurableSet_le (continuous_abs.measurable.comp (measurable_id.sub round)) measurable_const

private theorem measurableSet_box : MeasurableSet {z : Vec (Fin n) | ∀ i, z i ∈ nearInt} := by
  simp only [Set.ofPred_forall]
  exact .iInter fun i => measurableSet_nearInt.preimage (by fun_prop)

private theorem volume_nearInt : (volume.restrict (Set.Ico (0 : ℝ) 1)).real nearInt = 4⁻¹ := by
  have split : nearInt ∩ Set.Ico 0 1 = Set.Icc 0 (1 / 8) ∪ Set.Ico (7 / 8) 1 := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro t ⟨near, nonneg, lt_one⟩
      obtain ⟨lower, upper⟩ := abs_le.1 (show |t - round t| ≤ 1 / 8 from near)
      obtain down | up := le_or_gt (round t) 0
      · have : (round t : ℝ) ≤ 0 := mod_cast down
        exact .inl ⟨nonneg, by linarith⟩
      · have : (1 : ℝ) ≤ round t := mod_cast up
        exact .inr ⟨by linarith, lt_one⟩
    · rintro t (⟨lower, upper⟩ | ⟨lower, upper⟩)
      · exact ⟨(round_le t 0).trans (abs_le.2 ⟨by simp; linarith, by simpa using upper⟩), lower, by linarith⟩
      · exact ⟨(round_le t 1).trans (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩), by linarith, upper⟩
  have apart : Disjoint (Set.Icc (0 : ℝ) (1 / 8)) (Set.Ico (7 / 8) 1) :=
    Set.disjoint_left.2 fun t h h' => by linarith [h.2, h'.1]
  rw [measureReal_restrict_apply measurableSet_nearInt, split,
    measureReal_union apart measurableSet_Ico measure_Icc_lt_top.ne measure_Ico_lt_top.ne]
  norm_num

private theorem intLat_eq : integerLattice (Fin n) = spannedLattice (EuclideanSpace.basisFun (Fin n) ℝ).toBasis :=
  integerLattice_eq_span

private theorem isAcceptOn_boxAcc : IsAcceptOn (integerLattice (Fin n)) boxAcc := by
  refine isAcceptOn_indicator measurableSet_box fun y hy x => ?_
  choose z hz using hy
  simp only [nearInt, Set.mem_ofPred_eq, PiLp.add_apply, hz, round_add_intCast, Int.cast_add, add_sub_add_right_eq_sub]

private theorem mean_boxAcc : mean (integerLattice (Fin n)) boxAcc = (4 ^ n)⁻¹ := by
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have acc := isAcceptOn_boxAcc (n := n)
  have coords : (fun x => boxAcc (b.equivFun.symm x)) = (Set.univ.pi fun _ => nearInt).indicator 1 := by
    ext x
    rw [boxAcc, ← Set.indicator_comp_right]
    congr 1
    ext
    simp [b]
    rfl
  rw [mean, intLat_eq, integral_unif_eq_cube b acc.measurable (intLat_eq ▸ acc.per), coords,
    integral_indicator_one (.univ_pi fun _ => measurableSet_nearInt), cube_eq_pi, measureReal_def, Measure.pi_pi,
    ENNReal.toReal_prod, Finset.prod_const, Finset.card_fin, ← inv_pow]
  exact congrArg (· ^ n) volume_nearInt

/-- One coordinate exceeds `1/8` with probability at most `exp (-π / (64 τ²)) ≤ 1/(4n)`. -/
private theorem coord_tail_le (hn : 1 ≤ n) (hτ : 0 < τ) (h : τ ^ 2 ≤ π / (64 * log (4 * n))) (i : Fin n) :
    (gaussianMeasure (Vec (Fin n)) τ).real {z | 1 / 8 < |z i|} ≤ 1 / (4 * n) := by
  have log_pos : 0 < log (4 * n) := by logs
  have law : (gaussianMeasure (Vec (Fin n)) τ).map (⟪EuclideanSpace.single i (1 : ℝ), ·⟫_ℝ) =
      Common.realGaussian τ := by
    rw [gaussianMeasure_map_inner, PiLp.norm_single, norm_one, mul_one]
  have tail := realGaussian_abs_tail_sharp hτ (t := 1 / 8 / τ) (by positivity)
  rw [← law, map_measureReal_apply (by fun_prop) (measurableSet_le measurable_const (by fun_prop)),
    div_mul_cancel₀ _ hτ.ne'] at tail
  have exponent : log (4 * n) ≤ π / (64 * τ ^ 2) := by logs
  calc _ ≤ _ := measureReal_mono fun z hz => by
        simpa [EuclideanSpace.inner_single_left] using le_of_lt (Set.mem_ofPred.1 hz)
    _ ≤ _ := tail
    _ = exp (-(π / (64 * τ ^ 2))) := by congr 1; field
    _ ≤ exp (-log (4 * n)) := by gcongr
    _ = 1 / (4 * n) := by rw [exp_neg, exp_log (by positivity), one_div]

private theorem le_integral_boxAcc (hn : 1 ≤ n) (hτ : 0 < τ) (h : τ ^ 2 ≤ π / (64 * log (4 * n))) :
    3 / 4 ≤ ∫ z, boxAcc z ∂gaussianMeasure (Vec (Fin n)) τ := by
  have outside : {z : Vec (Fin n) | ∀ i, z i ∈ nearInt}ᶜ ⊆ ⋃ i, {z | 1 / 8 < |z i|} := fun z hz => by
    by_contra small
    simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_lt] at small
    exact hz fun i => (round_le (z i) 0).trans (by simpa using small i)
  have union : (gaussianMeasure (Vec (Fin n)) τ).real {z | ∀ i, z i ∈ nearInt}ᶜ ≤ 1 / 4 :=
    calc _ ≤ (gaussianMeasure (Vec (Fin n)) τ).real (⋃ i, {z | 1 / 8 < |z i|}) := measureReal_mono outside
      _ ≤ ∑ i, (gaussianMeasure (Vec (Fin n)) τ).real {z | 1 / 8 < |z i|} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin n, 1 / (4 * (n : ℝ)) := Finset.sum_le_sum fun i _ => coord_tail_le hn hτ h i
      _ = 1 / 4 := by
        have : (n : ℝ) ≠ 0 := by positivity
        simp [field]
  rw [probReal_compl_eq_one_sub measurableSet_box] at union
  rw [boxAcc, integral_indicator_one measurableSet_box]
  linarith

/-- PAPER. P03 Section 5.3: constant advantage with exponentially small Fourier weight. -/
theorem boxAcc_spec (hn : 1 ≤ n) (hτ : 0 < τ) (h : τ ^ 2 ≤ π / (64 * log (4 * n))) :
    IsAcceptOn (integerLattice (Fin n)) boxAcc ∧ 3 / 4 - (4 ^ n)⁻¹ ≤ adv (integerLattice (Fin n)) boxAcc τ ∧
      ∫ z, boxAcc z ^ 2 ∂unif (integerLattice (Fin n)) = (4 ^ n)⁻¹ ∧
      ∀ s : Finset (dual (integerLattice (Fin n))), ∑ d ∈ s, ‖coef (integerLattice (Fin n)) boxAcc d‖ ^ 2 ≤
        (4 ^ n)⁻¹ := by
  have spans : IsFullRankLattice (integerLattice (Fin n)) := intLat_eq ▸ spans_lat _
  have square (z : Vec (Fin n)) : boxAcc z ^ 2 = boxAcc z := by
    by_cases hz : z ∈ {z : Vec (Fin n) | ∀ i, z i ∈ nearInt} <;> simp [boxAcc, hz]
  have mass : ∫ z, boxAcc z ^ 2 ∂unif (integerLattice (Fin n)) = (4 ^ n)⁻¹ := by
    simpa only [square, mean] using mean_boxAcc
  refine ⟨isAcceptOn_boxAcc, le_trans ?_ (le_abs_self _), mass,
    fun s => (sum_coef_le spans isAcceptOn_boxAcc.toIsAcceptanceFunction s).trans_eq mass⟩
  linarith [le_integral_boxAcc hn hτ h, mean_boxAcc (n := n)]

/-! ## The converse on the grid -/

section
variable {B : Matrix (Fin n) (Fin n) ℚ} {d : Fin n → ℚ} {q : ℕ}

/-- `⟪d, B y⟫` for the grid point `y`. -/
@[expose] def gridPairing (B : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ) (y : Grid p n) : ℚ :=
  d ⬝ᵥ B *ᵥ fun i => (y i).val / 2 ^ p

/-- The distinguisher of the converse: it accepts `y` with probability `(1 + cos 2π⟪d, B y⟫) / 2`, up to `2^(1-q)`. -/
@[expose] noncomputable def dualDist (B : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ) (q : ℕ) (y : Grid p n) :
    Alg coinSig Bool :=
  Draw.bern (app ((1 + cos (2 * π * gridPairing B d y)) / 2) q) q

/-- The law of its answer. -/
@[expose] noncomputable def dualDistLaw (B : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ) (q : ℕ) (y : Grid p n) :
    PMF Bool :=
  Draw.bernApx (app ((1 + cos (2 * π * gridPairing B d y)) / 2) q) q

/-- After Theorem A, the converse: with fair coins the distinguisher has the law `dualDistLaw`. -/
theorem dist_dualDist (y : Grid p n) : (dualDist B d q y).Dist .fair (dualDistLaw B d q y) := Draw.dist_bern _ _

/-- After Theorem A, the converse: the distinguisher runs in polynomial time. -/
theorem brisk_dualDist {Γ : Ctx} {n p q : Γ.ι → ℕ} {B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {d : ∀ i, Fin (n i) → ℚ}
    {y : ∀ i, Grid (p i) (n i)} (hB : Poly Γ B) (hd : Poly Γ d) (hp : PolyU Γ p) (hq : PolyU Γ q) (hy : Poly Γ y) :
    Brisk Γ (fun _ => ⊤) fun i => dualDist (B i) (d i) (q i) (y i) := by
  have hn : PolyU Γ n := hB.enum_of_matrix.un
  have pairing : Poly Γ fun i => gridPairing (B i) (d i) (y i) := by poly [gridPairing]
  exact Draw.swift_bern (by poly) hq

/-- The distinguisher accepts with the probability `(1 + cos 2π⟪d, B y⟫) / 2` of Section 13.1, up to `2^(1-q)`. -/
private theorem abs_dualDistLaw_sub_le (y : Grid p n) :
    |(dualDistLaw B d q y).real true - (1 + cos (2 * π * gridPairing B d y)) / 2| ≤ 2 * 2⁻¹ ^ q := by
  have mem : (1 + cos (2 * π * gridPairing B d y)) / 2 ∈ Set.Icc 0 1 := by
    constructor <;> linarith [neg_one_le_cos (2 * π * gridPairing B d y), cos_le_one (2 * π * gridPairing B d y)]
  have tv := Draw.tv_bernApx mem (app_spec _ q) q
  rw [PMF.tv_bool, (PMF.real_bernoulliReal mem).1] at tv
  rw [dualDistLaw]
  linarith

private theorem cos_gridPairing {x : Fin n → ℤ} (hx : ∀ j, (Bᵀ *ᵥ d) j = x j) (y : Grid p n) :
    (1 + cos (2 * π * gridPairing B d y)) / 2 = Limits.bias x (1 / 2) y := by
  rw [gridPairing, dotProduct_mulVec, ← mulVec_transpose]
  simp only [Limits.bias, dotProduct, hx]
  push_cast
  ring

/-- After Theorem A, the converse: a nonzero dual vector yields a distinguisher whose advantage is that of `cosAcc`
(`adv_cosAcc`; see also `norm_le_of_adv`), up to a rounding error. -/
theorem advantage_dualDistLaw (hB : IsUnit B.det) (hd : toSpace d ∈ dual (latM (matR B))) (h0 : d ≠ 0) :
    |advantage B p τ (dualDistLaw B d q) - 1 / 2 * exp (-π * τ ^ 2 * ‖toSpace d‖ ^ 2)| ≤
      π * (∑ i, |(Bᵀ *ᵥ d) i| : ℚ) * 2⁻¹ ^ p + 4 * 2⁻¹ ^ q := by
  choose x hx using (mem_dual_lat hB).1 hd
  have coords : (matR B)ᵀ *ᵥ (toSpace d).ofLp = fun i => (x i : ℝ) := by
    ext i
    rw [← Rat.cast_intCast, ← hx]
    simp [mulVec, dotProduct]
  have ne : toSpace d ≠ 0 := fun e => h0 (by simpa [PiLp.ext_iff, funext_iff] using e)
  have unit : IsUnit (matR B).det := isUnit_det_re hB
  have rounded := abs_gridAdv_bias (p := p) (τ := τ) unit coords ne one_half_pos.le
  have drawn := abs_gridAdv_sub_gridAdv_le (B := matR B) (τ := τ) fun y : Grid p n =>
    cos_gridPairing hx y ▸ abs_dualDistLaw_sub_le (q := q) y
  have nonneg : 0 ≤ π * (2 ^ p)⁻¹ * ∑ i, |(x i : ℝ)| := by positivity
  rw [advantage_eq]
  simp only [hx]
  push_cast
  rw [inv_pow, mul_right_comm π]
  refine (abs_sub_le ..).trans ((add_le_add drawn rounded).trans ?_)
  linarith

end

/-- The distinguisher of the converse as a unit that calls nothing. -/
private theorem exists_dualUnit [HMode] [Phase] [HSlot.Listed] (allow : HMode.allow) {Γ : Ctx} {n p : Γ.ι → ℕ}
    {B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {d : ∀ i, Fin (n i) → ℚ} (hΓ : (QCtx.of Γ).Ok) (hB : Poly Γ B)
    (hd : Poly Γ d) (hp : PolyU Γ p) :
    ∃ T : ∀ i, HUnit (n i * p i) 1, Poly Γ T ∧ (PBd Γ fun i => (T i).cost) ∧ ∀ i, ∃ wf : (T i).WF 0 0,
      ∀ β y, boxLaw (p i) ((T i).box wf β) y = dualDistLaw (B i) (d i) (p i) y := by
  have hn : PolyU Γ n := hB.enum_of_matrix.un
  have timed := brisk_dualDist (Γ := Γ.all fun i => Fin (n i * p i) → Bool) hB.weaken hd.weaken hp.weaken hp.weaken
    (P02.poly_coset hn.weaken hp.weaken .var)
  have fast := (HFast.coins (a := fun _ => 0) (o := fun _ => 0) timed).map
    (f := fun _ b (_ : Fin 1) => b) (by poly)
  obtain ⟨T, hT, cost, unit⟩ := fast.exists_bits hΓ (hn.un_mul hp) (.un_const 1) allow
  refine ⟨T, hT, cost, fun i => (unit i).imp fun wf law β y => ?_⟩
  have drawn := ((dist_dualDist (B := B i) (d := d i) (q := p i) y).coined (fair_hole β)).map fun b (_ : Fin 1) => b
  have built := law β (vecBits _ y)
  rw [vecOfBits_vecBits le_rfl] at built
  rw [boxLaw, built.unique drawn, PMF.map_comp]
  exact PMF.map_id _

variable {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G]

/-- A unit written out as a circuit. -/
private theorem tests_circuit [Spelling G] {E : HEnv} [Spelling.Sound G E] [HMode] [Phase] [Hosts G]
    {T : HUnit (n * p) 1} {C : Common.QuantumCircuit G} (hC : C.WellFormed) (wf : T.WF C.inputQubits C.outputQubits) :
    IsTest (T.circuit C) (n * p) ∧
      Tests (T.circuit C) (fun y => .ofFn (vecBits p y)) (boxLaw p (T.box wf (C.box hC C.blank E))) := by
  have test : IsTest (T.circuit C) (n * p) := ⟨wf.circuit hC, rfl, rfl⟩
  obtain ⟨_, emb⟩ := HUnit.emb_circuit wf hC
  have same (y) : hbit ((T.circuit C).box test.wf (T.circuit C).blank) (.ofFn (vecBits p y)) =
      boxLaw p (T.box wf (C.box hC C.blank E)) y := by
    have env x :=
      (Common.QuantumCircuit.law_box test.wf x).trans
        (Common.QuantumCircuit.law_box test.wf x E).symm
    rw [boxLaw, ← emb.law]
    exact (hbit_ofFn (a := n * p) _ _).trans (congrArg _ (env _))
  exact ⟨test, funext same ▸ test.tests _⟩

variable (G) in
/-- No assumption. P03: the converse of Theorem A. -/
theorem exists_converse [Enc G] [Gates.Kitted G] : ∃ᵈ (s : Machine.Source) (C : ℕ), Converse G s.plain C := by
  obtain ⟨_, _⟩ := Gates.Kitted.exists_letters (G := G)
  let _ := HMode.all.gates G
  let _ := Phase.none
  have given := Poly.given (x := fun z : Σ n, RatMatrix n n × RatVector n × ℕ =>
    (z.2.1, z.2.2.1, unary z.2.2.2))
  obtain ⟨T, hT, cost, unit⟩ :=
    exists_dualUnit trivial (p := fun z : Σ n, RatMatrix n n × RatVector n × ℕ => z.2.2.2)
    (.of Poly.given.un_leafCount .sz) given.fst given.snd.fst
    (.of_unary given.snd.snd)
  obtain ⟨s, C, time⟩ := (hT.hunit_circuit (G := G) cost (C := fun _ => ⟨0, 0, 0, []⟩)
    ((Poly.const (⟨0, 0, 0, []⟩ : Common.QuantumCircuit)).of_enc fun _ => rfl)).exists_fp
  refine ⟨s, C, fun n B d p => (T ⟨n, B, d, p⟩).circuit ⟨0, 0, 0, []⟩, time C le_rfl, fun n B d p hB hd h0 => ?_⟩
  obtain ⟨wf, law⟩ := unit ⟨n, B, d, p⟩
  obtain ⟨test, tests⟩ := tests_circuit (G := G) (C := ⟨0, 0, 0, []⟩) ⟨nofun, .nil⟩ wf
  refine ⟨test, _, funext (law _) ▸ tests, abs_dualDistLaw_sub_le, fun τ _ => ?_⟩
  have near := advantage_dualDistLaw (p := p) (q := p) (τ := τ) (isBasis_iff.1 hB) hd h0
  rw [add_mul, div_eq_inv_mul]
  rwa [one_div] at near

/-! ## Elliptical noise -/

section
variable {S B : Matrix (Fin n) (Fin n) ℝ}

private theorem measurable_lin : Measurable (lin S) := (lin S).continuous_of_finiteDimensional.measurable

/-- The map `S⁻¹` on the noise and on the lattice, for real matrices. -/
private theorem elliptical (hS : IsUnit S.det) :
    (normal (op (S * Sᵀ))).map (lin S⁻¹) = gaussianMeasure (Vec (Fin n)) 1 ∧
      linearImage (lin S⁻¹) (latM B) = latM (S⁻¹ * B) := by
  constructor
  · rw [op_mul, ← adjoint_op, normal_comp_adjoint, Measure.map_map measurable_lin (by fun_prop)]
    simp [Function.comp_def, lin_inv_lin _ hS]
  · rw [latM, latM, spannedLattice, spannedLattice, linearImage, Submodule.map_span, ← Set.range_comp]
    rfl

end

private theorem matR_inv_mul (S B : Matrix (Fin n) (Fin n) ℚ) : matR (S⁻¹ * B) = (matR S)⁻¹ * matR B :=
  (Matrix.map_mul (f := Rat.castHom ℝ)).trans (congrArg (· * _) (Matrix.inv_map_ringHom _ S).symm)

/-- No assumption. P03 Section 5.1: elliptical noise. -/
theorem elliptical_spec : Elliptical := by
  intro n S B hS act μ
  have unit : IsUnit (matR S).det := isUnit_det_re (isBasis_iff.1 hS)
  have acts : act S⁻¹ = WithLp.ofLp ∘ lin (matR S)⁻¹ := by
    rw [(Matrix.inv_map_ringHom _)]
    rfl
  have noise : μ = normal (op (matR S * (matR S)ᵀ)) := by
    rw [normal_op (by simpa using posSemidef_self_mul_conjTranspose (matR S))]
    exact congrArg (fun M => ProbabilityTheory.multivariateGaussian 0 (_ • M)) (Matrix.map_mul (f := Rat.castHom ℝ))
  obtain ⟨law, image⟩ := elliptical (B := matR B) unit
  have width : μ.map (act S⁻¹) = Measure.pi fun _ => Common.realGaussian 1 := by
    rw [acts, ← Measure.map_map (by fun_prop) measurable_lin, noise, law, gaussianMeasure_eq_pi,
      Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  refine ⟨width, ?_, fun p => ?_⟩
  · rw [acts, Set.image_comp]
    exact congrArg (fun L : Submodule ℤ (Vec (Fin n)) => WithLp.ofLp '' (L : Set (Vec (Fin n))))
      (image.trans (congrArg latM (matR_inv_mul S B).symm))
  · have grid : Measurable fun z : Fin n → ℝ => roundP p ((S⁻¹ * B)⁻¹.map (↑) *ᵥ z) :=
      measurable_roundP.comp (by fun_prop)
    rw [noiseOnGrid, Measure.toPMF_toMeasure, ← width]
    refine .trans (congrArg (μ.map ·) (funext fun z => ?_)) (Measure.map_map grid (by fun_prop)).symm
    have cancel : matR (S⁻¹ * B)⁻¹ * matR S⁻¹ = matR B⁻¹ := by
      refine (Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (congrArg matR ?_)
      rw [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (isBasis_iff.1 hS),
        mul_nonsing_inv_cancel_right _ _ (isBasis_iff.1 hS)]
    exact congrArg (roundP p) ((congrArg (· *ᵥ z.ofLp) cancel).symm.trans (mulVec_mulVec ..).symm)

end QL.P03
