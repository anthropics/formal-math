/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Lemmas.Three.Segments
public import QL.Analysis.Matrix.Measurable
public import QL.Lattice.Gauss.Tail.Width
public import QLStatement.P02.Smoothing
public import QLStatement.P02.Lemmas.Three.Response
import QL.P02.Lwe.GaussPoint
import QL.Gauss.Family.Tilted
import QL.Lattice.Gauss.Law.Image
import QL.Lattice.Gauss.Op.Conv
import QL.Prob.Uniform.Measure
import QL.P02.Background.Basic
import QL.Num.Logs.Basic
import QL.Prob.Measure.Density
import QL.Gauss.Family.Haar
import QL.Prob.Measure.PiCompare
import QL.Analysis.Measure.Count
import QL.LinAlg.Euclid.Norm
public import QL.P02.Lwe.Over

/-! # Paper 2, Section 20.4: parameter triples and the matrix `Γ(𝔠)` -/

public section

namespace QL.P02

open Euclid Module InnerProductSpace Real Submodule MeasureTheory Matrix Topology
open scoped ENNReal Matrix.Norms.L2Operator

/-! ## Section 20.4: parameter triples; the points of an experiment as Gaussian samples from a closed subgroup
The space `ℝ^n ⊕ ℝ` is `ℝ^(n+1)`, whose last basis vector is `ê`; maps are written as matrices, as in Convention 21.1.
-/

section
variable {n : ℕ}

/-! ### The maps `J` and `K` -/

@[simp] theorem matJ_castSucc {K : Type} [CommRing K] (u : Fin n → K) (i j) :
    matJ u (Fin.castSucc i) j = if j = i then 1 else 0 := by
  simp [matJ, Pi.single_apply]

@[simp] theorem matJ_last {K : Type} [CommRing K] (u : Fin n → K) (j) : matJ u (.last n) j = -u j := by simp [matJ]

theorem matJ_mulVec (u w : Fin n → ℝ) : matJ u *ᵥ w = Fin.snoc (α := fun _ => ℝ) w (-(u ⬝ᵥ w)) := by
  ext i
  induction i using Fin.lastCases <;> simp [mulVec, dotProduct]

theorem matK_transpose_mulVec (g : Fin (n + 1) → ℝ) : (matK n)ᵀ *ᵥ g = fun i => g i.castSucc := by
  ext i
  simp [matK, mulVec, dotProduct, Fin.sum_univ_castSucc]

theorem mul_matK_apply {a : Type} (A : Matrix a (Fin (n + 1)) ℝ) (i) (j : Fin n) :
    (A * (matK n : Matrix _ _ ℝ)) i j = A i j.castSucc := by
  simp [mul_apply, matK, Fin.sum_univ_castSucc]

/-- PAPER. P02 Section 20.4: `Jᵀ (w, t) = w - t ū`, for the columns of a matrix. -/
theorem matJ_transpose_mul_apply {a : Type} (u : Fin n → ℝ) (A : Matrix (Fin (n + 1)) a ℝ) (i j) :
    ((matJ u)ᵀ * A) i j = A i.castSucc j - A (.last n) j * u i := by
  simp [mul_apply, Fin.sum_univ_castSucc, sub_eq_add_neg, mul_comm]

theorem cOf_sq (u : Vec (Fin n)) : cOf u ^ 2 = 1 + ‖u‖ ^ 2 := sq_sqrt (by positivity)

@[sign] theorem one_le_cOf (u : Vec (Fin n)) : 1 ≤ cOf u := one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))

theorem cOf_pos (u : Vec (Fin n)) : 0 < cOf u := one_pos.trans_le (one_le_cOf u)

theorem cOf_le {u : Vec (Fin n)} (h : ‖u‖ ≤ 1) : cOf u ≤ √2 := sqrt_le_sqrt (by nlinarith [norm_nonneg u])

theorem norm_snoc_sq (w : Vec (Fin n)) (t : ℝ) :
    ‖(WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) w t) : Vec (Fin (n + 1)))‖ ^ 2 = ‖w‖ ^ 2 + t ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]

theorem lin_matJ (u w : Vec (Fin n)) :
    lin (matJ u.ofLp) w = WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) w (-⟪u, w⟫_ℝ)) := by
  rw [lin_apply, matJ_mulVec, EuclideanSpace.inner_eq_dot]

/-- PAPER. P02 Section 20.4: `‖w‖ ≤ ‖J w‖ ≤ c_ū ‖w‖`. -/
theorem norm_matJ_mem (u w : Vec (Fin n)) : ‖w‖ ≤ ‖lin (matJ u) w‖ ∧ ‖lin (matJ u) w‖ ≤ cOf u * ‖w‖ := by
  have norm_sq : ‖lin (matJ u.ofLp) w‖ ^ 2 = ‖w‖ ^ 2 + ⟪u, w⟫_ℝ ^ 2 := by rw [lin_matJ, norm_snoc_sq, neg_sq]
  have cauchy : ⟪u, w⟫_ℝ ^ 2 ≤ (‖u‖ * ‖w‖) ^ 2 :=
    sq_le_sq.2 ((abs_real_inner_le_norm u w).trans (le_abs_self _))
  constructor <;> logs [cOf_sq u, cOf_pos u]

theorem ker_matJ (u : Vec (Fin n)) : LinearMap.ker (lin (matJ u.ofLp)) = ⊥ :=
  LinearMap.ker_eq_bot'.2 fun w h => norm_le_zero_iff.1 ((norm_matJ_mem u w).1.trans_eq (by simp [h]))

theorem frob_matJ_transpose_mul_le {a : Type} [Fintype a] (u : Vec (Fin n)) (A : Matrix (Fin (n + 1)) a ℝ) :
    frob ((matJ u.ofLp)ᵀ * A) ≤ cOf u * frob A := by
  have norm_le : ‖matJ u.ofLp‖ ≤ cOf u := (l2_opNorm_le_iff (cOf_pos u).le).2 fun w => (norm_matJ_mem u w).2
  grw [frob_mul_le, l2_opNorm_transpose, norm_le]

theorem frob_mul_matK_le {a : Type} [Fintype a] (A : Matrix a (Fin (n + 1)) ℝ) :
    frob (A * (matK n : Matrix _ _ ℝ)) ≤ frob A := by
  simpa [cOf, matK, ← transpose_mul] using frob_matJ_transpose_mul_le 0 Aᵀ

/-! ### Triples and experiments -/

/-- PAPER. P02 Section 20.4: offsets and noise rates on the two families of triples. -/
theorem Conf.families (c : Conf n) (μ : ℝ) : (⟨exp μ * c.σ, c.u, exp μ * c.χ⟩ : Conf n).offset = c.offset ∧
    (⟨exp μ * c.σ, c.u, exp μ * c.χ⟩ : Conf n).rate = exp μ * c.rate ∧ (⟨exp μ * c.σ, c.u, c.χ⟩ : Conf n).rate =
      c.rate :=
  ⟨by simp only [offset, mul_div_mul_left _ _ (exp_ne_zero μ)], mul_assoc .., rfl⟩

theorem Conf.rate_pos {c : Conf n} (hχ : 0 < c.χ) : 0 < c.rate := mul_pos hχ (cOf_pos _)

variable {X : Submodule ℤ (Vec (Fin n))} {k m q : ℕ} (O : Over X k q)

instance (σ χ : ℝ) : IsProbabilityMeasure (ptLaw O σ χ) := by unfold ptLaw; infer_instance

instance (c : Conf n) : IsProbabilityMeasure (expLaw O m c) := by unfold expLaw; infer_instance

/-! ### The points as Gaussian samples from the group `σ⁻¹ Y × ℝ` -/

instance : DiscreteTopology O.Y := O.isLat
instance : Countable O.Y := countable_of_Lindelof_of_discrete
instance : BorelSpace O.Y := Subtype.borelSpace (O.Y : Set (Vec (Fin n)))

/-- The Haar measure of `Y × ℝ`. -/
@[expose] noncomputable def Over.haar : Measure (O.Y × ℝ) := Measure.count.prod volume

instance : O.haar.IsAddHaarMeasure := by
  have := MeasureTheory.isAddHaarMeasure_count (A := O.Y)
  unfold Over.haar
  infer_instance

instance : SigmaFinite O.haar := by unfold Over.haar; infer_instance

/-- The map `(z, e) ↦ (z/σ, e/χ)`. -/
@[expose] noncomputable def Conf.pointL (c : Conf n) : (Vec (Fin n) × ℝ) →ₗ[ℝ] Vec (Fin (n + 1)) where
  toFun x := WithLp.toLp 2 (c.point x.1 x.2)
  map_add' x y := by ext i; induction i using Fin.lastCases <;> simp [Conf.point, add_div]
  map_smul' a x := by ext i; induction i using Fin.lastCases <;> simp [Conf.point, mul_div_assoc]

variable {c : Conf n}

@[simp] theorem Conf.pointL_castSucc (x) (i : Fin n) : c.pointL x i.castSucc = x.1 i / c.σ := by simp [pointL, point]
@[simp] theorem Conf.pointL_last (x) : c.pointL x (.last n) = x.2 / c.χ := by simp [pointL, point]

theorem Conf.pointL_injective (hσ : 0 < c.σ) (hχ : 0 < c.χ) : Function.Injective c.pointL := fun x y e => by
  refine Prod.ext (PiLp.ext fun i => ?_) ?_
  · simpa [hσ.ne'] using congrArg (· i.castSucc) e
  · simpa [hχ.ne'] using congrArg (· (.last n)) e

theorem Conf.normSq_pointL (x) : ‖c.pointL x‖ ^ 2 = ‖x.1‖ ^ 2 / c.σ ^ 2 + ‖x.2‖ ^ 2 / c.χ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, pointL_castSucc, pointL_last, div_pow,
    ← Finset.sum_div, norm_eq_abs, sq_abs]

variable (c) in
/-- The same on `Y × ℝ`. -/
@[expose] noncomputable def Over.pt : O.Y × ℝ →+ Vec (Fin (n + 1)) :=
  c.pointL.toAddMonoidHom.comp (O.Y.subtype.toAddMonoidHom.prodMap (.id ℝ))

theorem Over.pt_apply (x : O.Y × ℝ) : O.pt c x = c.pointL (x.1, x.2) := rfl
theorem Over.pt_apply' (x : O.Y × ℝ) (i) : O.pt c x i = c.point x.1 x.2 i := rfl

theorem Over.isClosedEmbedding_incl : IsClosedEmbedding (Prod.map (↑) id : O.Y × ℝ → Vec (Fin n) × ℝ) := by
  have : DiscreteTopology O.Y.toAddSubgroup := O.isLat
  exact (AddSubgroup.isClosed_of_discreteTopology (U := O.Y.toAddSubgroup)).isClosedEmbedding_subtypeVal.prodMap .id

theorem Over.isClosedEmbedding_pt (hσ : 0 < c.σ) (hχ : 0 < c.χ) : IsClosedEmbedding (O.pt c) :=
  (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 (c.pointL_injective hσ hχ))).comp
    O.isClosedEmbedding_incl

@[fun_prop] theorem Over.continuous_pt : Continuous (O.pt c) :=
  c.pointL.continuous_of_finiteDimensional.comp O.isClosedEmbedding_incl.continuous

theorem Over.continuous_pt_apply (i) : Continuous fun x => O.pt c x i :=
  (EuclideanSpace.proj i).continuous.comp O.continuous_pt

theorem ptLaw_eq (hσ : 0 < c.σ) (hχ : 0 < c.χ) : ptLaw O c.σ c.χ = O.haar.tilted fun x => -π * ‖O.pt c x‖ ^ 2 := by
  rw [ptLaw, latticeGaussian, toMeasure_gaussianLaw (gaussSummable_lattice O.isLat hσ 0), gaussianMeasure_eq_tilted hχ,
    prod_tilted _ _ .of_discrete (by fun_prop), Over.haar]
  simp only [Over.pt_apply, Conf.normSq_pointL, mul_add, sub_zero]

variable (hσ : 0 < c.σ) (hχ : 0 < c.χ)

section
include hσ hχ

theorem isGaussPoint_pt : IsGaussPoint (O.pt c).range ((ptLaw O c.σ c.χ).map (O.pt c)) :=
  ptLaw_eq O hσ hχ ▸ isGaussPoint_map _ (O.isClosedEmbedding_pt hσ hχ)

omit hσ hχ in
/-- PAPER. P02 Section 20: `(z/σ, e/χ)` is a Gaussian sample from the closed subgroup `σ⁻¹ Y × ℝ`. -/
theorem isGaussPoint_point {n k q : ℕ} {X : Submodule ℤ (Vec (Fin n))} (O : Over X k q) {c : Conf n} (hσ : 0 < c.σ)
    (hχ : 0 < c.χ) : ∃ G : AddSubgroup (Vec (Fin (n + 1))),
      (∀ g, g ∈ G ↔ ∃ z ∈ O.Y, ∃ e, g = WithLp.toLp 2 (c.point z e)) ∧ IsClosed (G : Set (Vec (Fin (n + 1)))) ∧
        IsGaussPoint G ((ptLaw O c.σ c.χ).map fun x => WithLp.toLp 2 (c.point x.1 x.2)) :=
  ⟨(O.pt c).range, fun _ => ⟨fun ⟨x, e⟩ => ⟨_, x.1.2, x.2, e.symm⟩, fun ⟨z, hz, e, eq⟩ => ⟨(⟨z, hz⟩, e), eq.symm⟩⟩,
    (O.isClosedEmbedding_pt hσ hχ).isClosed_range, isGaussPoint_pt O hσ hχ⟩

theorem moments_pt : Integrable (fun x => ‖O.pt c x‖ ^ 4) (ptLaw O c.σ c.χ) ∧
    ∫ x, ‖O.pt c x‖ ^ 4 ∂ptLaw O c.σ c.χ ≤ 0.235 * (n + 1) ^ 2 := by
  have meas := (O.continuous_pt (c := c)).measurable.aemeasurable (μ := ptLaw O c.σ c.χ)
  obtain ⟨int, -, -, -, le, -⟩ := (isGaussPoint_pt O hσ hχ).moments (O.isClosedEmbedding_pt hσ hχ).isClosed_range 0
  rw [integral_map meas (by fun_prop)] at le
  refine ⟨(integrable_map_measure (by fun_prop) meas).1 int, le.trans ?_⟩
  gcongr
  exact_mod_cast (finrank_le _).trans_eq finrank_euclideanSpace_fin

theorem memLp_pt_mul (i j) : MemLp (fun x => O.pt c x i * O.pt c x j) 2 (ptLaw O c.σ c.χ) := by
  have cont : Continuous fun x => O.pt c x i * O.pt c x j := (O.continuous_pt_apply i).mul (O.continuous_pt_apply j)
  refine (memLp_two_iff_integrable_sq cont.aestronglyMeasurable).2
    ((moments_pt O hσ hχ).1.mono' (cont.fun_pow 2).aestronglyMeasurable (.of_forall fun x => ?_))
  rw [norm_pow, norm_mul, show 4 = 2 * 2 from rfl, pow_mul, sq ‖O.pt c x‖]
  gcongr <;> exact PiLp.norm_apply_le ..

theorem Over.isClosedEmbedding_pi : IsClosedEmbedding fun (y : Fin m → O.Y × ℝ) i => O.pt c (y i) :=
  .piMap fun _ => O.isClosedEmbedding_pt hσ hχ

end

/-! ### The coordinates `(z, b)` with `b = ⟨u, z⟩ + e` -/

/-- `(z, e) ↦ (z, ⟨u, z⟩ + e)` -/
@[expose] noncomputable def Over.shear (u : Vec (Fin n)) (x : O.Y × ℝ) : O.Y × ℝ :=
  (x.1, ⟪u, (x.1 : Vec (Fin n))⟫_ℝ + x.2)

theorem Over.measurePreserving_shear (u : Vec (Fin n)) : MeasurePreserving (O.shear u) O.haar O.haar :=
  (MeasurePreserving.id Measure.count).skew_product (μc := volume) (μd := volume)
    (g := fun (z : O.Y) e => ⟪u, (z : Vec (Fin n))⟫_ℝ + e) (by fun_prop)
    (.of_forall fun _ => map_add_left_eq_self ..)

/-- The triple with unit widths. -/
abbrev Conf.unit (n : ℕ) : Conf n := ⟨1, 0, 1⟩

/-- `J Kᵀ` -/
@[expose] noncomputable def projJ (u : Vec (Fin n)) : EMat n := matJ u.ofLp * (matK n)ᵀ

/-- `1 - K Kᵀ`, the projection onto the line of `ê`. -/
@[expose] noncomputable def projE (n : ℕ) : EMat n := 1 - matK n * (matK n)ᵀ

theorem projJ_mulVec (u : Vec (Fin n)) (g : Fin (n + 1) → ℝ) :
    projJ u *ᵥ g = Fin.snoc (α := fun _ => ℝ) (fun i => g i.castSucc) (-(u ⬝ᵥ fun i => g i.castSucc)) := by
  rw [projJ, ← mulVec_mulVec, matK_transpose_mulVec, matJ_mulVec]

theorem projE_mulVec (g : Fin (n + 1) → ℝ) : projE n *ᵥ g = Fin.snoc (α := fun _ => ℝ) 0 (g (.last n)) := by
  rw [projE, sub_mulVec, ← mulVec_mulVec, matK_transpose_mulVec, matK, matJ_mulVec]
  ext i
  induction i using Fin.lastCases <;> simp

variable (c) in
/-- The map `M (z, b) = (z/σ, b/χ - ⟨ū, z⟩/σ)`. -/
@[expose] noncomputable def Conf.mat : EMat n := c.σ⁻¹ • projJ c.u + c.χ⁻¹ • projE n

theorem Conf.mat_mulVec (g : Fin (n + 1) → ℝ) : c.mat *ᵥ g =
    Fin.snoc (α := fun _ => ℝ) (fun i => g i.castSucc / c.σ)
    (g (.last n) / c.χ - (c.u ⬝ᵥ fun i => g i.castSucc) / c.σ) := by
  rw [mat, add_mulVec, smul_mulVec, smul_mulVec, projJ_mulVec, projE_mulVec]
  ext i
  induction i using Fin.lastCases <;> simp [div_eq_inv_mul]
  ring

theorem projJ_mul (u : Vec (Fin n)) : projJ u * projJ u = projJ u ∧ projJ u * projE n = 0 := by
  constructor <;> refine ext_iff_mulVec.2 fun g => ?_ <;> simp [← mulVec_mulVec, projJ_mulVec, projE_mulVec]
  ext i
  induction i using Fin.lastCases <;> simp

include hχ in
theorem lin_mat_shear (x : O.Y × ℝ) : lin c.mat (O.pt (.unit n) (O.shear c.offset x)) = O.pt c x := by
  ext i
  rw [lin_apply, Conf.mat_mulVec]
  induction i using Fin.lastCases <;> simp [Over.pt_apply, Over.shear, Conf.offset, real_inner_smul_left]
  simp only [EuclideanSpace.inner_eq_dot, dotProduct]
  field

theorem measurable_exponent : Measurable fun y => -π * ‖lin c.mat (O.pt (.unit n) y)‖ ^ 2 :=
  have := (lin c.mat).continuous_of_finiteDimensional
  Continuous.measurable (by fun_prop)

/-- The block diagonal map. -/
@[expose] noncomputable def block (m : ℕ) :
    EMat n →ₗ[ℝ] Tens (Vec (Fin (n + 1))) (Fin m) →L[ℝ] Tens (Vec (Fin (n + 1))) (Fin m) where
  toFun A := LinearMap.toContinuousLinearMap
    { toFun y := WithLp.toLp 2 fun i => lin A (y i)
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem block_apply (A : EMat n) (y i) : block m A y i = lin A (y i) := rfl

theorem block_mat : block m c.mat = c.σ⁻¹ • block m (projJ c.u) + c.χ⁻¹ • block m (projE n) := by
  rw [Conf.mat, map_add, map_smul, map_smul]

variable (m) in
/-- The embedding of `(Y × ℝ)^m`. -/
@[expose] noncomputable def Over.pts : (Fin m → O.Y × ℝ) →+ Tens (Vec (Fin (n + 1))) (Fin m) where
  toFun y := WithLp.toLp 2 fun i => O.pt (.unit n) (y i)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem Over.isClosedEmbedding_pts : IsClosedEmbedding (O.pts m) :=
  (PiLp.homeomorph 2 _).symm.isClosedEmbedding.comp (O.isClosedEmbedding_pi (c := .unit n) one_pos one_pos)

include hσ hχ

theorem bijective_block : Function.Bijective (block m c.mat) := by
  have inj : Function.Injective (block m c.mat) := (injective_iff_map_eq_zero _).2 fun y zero => by
    ext i j
    have coord : c.mat *ᵥ (y i).ofLp = 0 := congrArg (fun v => (v i).ofLp) zero
    rw [Conf.mat_mulVec] at coord
    have init (j : Fin n) : y i j.castSucc = 0 := by simpa [hσ.ne'] using congrFun coord j.castSucc
    induction j using Fin.lastCases
    · simpa [init, hχ.ne', dotProduct] using congrFun coord (.last n)
    · exact init _
  exact ⟨inj, LinearMap.surjective_of_injective (f := (block m c.mat).toLinearMap) inj⟩

theorem map_shear_ptLaw : (ptLaw O c.σ c.χ).map (O.shear c.offset) =
    O.haar.tilted fun y => -π * ‖lin c.mat (O.pt (.unit n) y)‖ ^ 2 := by
  have shear := O.measurePreserving_shear c.offset
  conv_rhs => rw [← shear.map_eq]
  simp only [← map_tilted_comp _ shear.measurable (measurable_exponent O), ptLaw_eq O hσ hχ, lin_mat_shear O hχ]

/-- In the coordinates `(zᵢ, bᵢ)` the points have the density `ρ(M y)` with respect to a fixed Haar measure. -/
theorem map_shear_pi : (Measure.pi fun _ : Fin m => ptLaw O c.σ c.χ).map (fun x i => O.shear c.offset (x i)) =
    (Measure.pi fun _ => O.haar).tilted fun y => -π * ‖block m c.mat (O.pts m y)‖ ^ 2 := by
  rw [Measure.pi_map_pi fun _ => (O.measurePreserving_shear c.offset).measurable.aemeasurable, map_shear_ptLaw O hσ hχ,
    pi_tilted _ (measurable_exponent O)]
  simp [PiLp.norm_sq_eq_of_L2 (fun _ : Fin m => Vec (Fin (n + 1))), Finset.mul_sum, Over.pts]

end

/-! ## The matrix `Γ(𝔠)` in terms of the points; the computations for Proposition 20.9 (a) and (c) -/

attribute [sign] Conf.Valid IsSeg

variable {n k m q p : ℕ} {X : Submodule ℤ (Vec (Fin n))} (O : Over X k q) {c : Conf n}

/-! ### The score matrix -/

theorem Over.measurable_pair : Measurable fun x : Vec (Fin n) × O.Y × ℝ => O.pair x.1 x.2.1 x.2.2 :=
  ((measurable_of_countable O.lab).comp measurable_snd.fst).prodMk (AddCircle.measurable_mk'.comp (by fun_prop))

theorem score_apply (x : (Fin m → O.Y × ℝ) × (Fin m → O.Y × ℝ)) (i j) : score O c x i j =
    2 * π * (∑ l, O.pt c (x.1 l) i * O.pt c (x.1 l) j - ∑ l, O.pt c (x.2 l) i * O.pt c (x.2 l) j) := by
  simp [score, scoreOf, Matrix.sum_apply, vecMulVec_apply, Over.pt_apply']

theorem measurable_score : Measurable (score O c : (Fin m → O.Y × ℝ) × (Fin m → O.Y × ℝ) → EMat n) := by
  refine .of_eval fun i => .of_eval fun j => ?_
  have entry := ((O.continuous_pt_apply (c := c) i).mul (O.continuous_pt_apply (c := c) j)).measurable
  simp only [score_apply]
  refine .const_mul (.fun_sub ?_ ?_) _ <;> exact Finset.measurable_fun_sum _ fun l _ => entry.comp (by fun_prop)

theorem trace_score (x : (Fin m → O.Y × ℝ) × (Fin m → O.Y × ℝ)) :
    (score O c x).trace = 2 * π * (∑ l, ‖O.pt c (x.1 l)‖ ^ 2 - ∑ l, ‖O.pt c (x.2 l)‖ ^ 2) := by
  simp only [trace, diag, score_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, ← pow_two,
    EuclideanSpace.real_norm_sq_eq]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i l => O.pt c (x.2 l) i ^ 2)]

variable (c) in
/-- The matrix `∑ gᵢ gᵢᵀ` of one half of the points. -/
private noncomputable def second (x : Fin m → O.Y × ℝ) : EMat n := ∑ l, vecMulVec (O.pt c (x l)) (O.pt c (x l))

private theorem second_apply (x : Fin m → O.Y × ℝ) (i j) :
    second O c x i j = ∑ l, O.pt c (x l) i * O.pt c (x l) j := by simp [second, Matrix.sum_apply, vecMulVec_apply]

private theorem score_eq (x : (Fin m → O.Y × ℝ) × (Fin m → O.Y × ℝ)) :
    score O c x = (2 * π) • (second O c x.1 - second O c x.2) := by
  ext i j
  simp [score_apply, second_apply]

private theorem integrable_second (hσ : 0 < c.σ) (hχ : 0 < c.χ) (L : EMat n →ₗ[ℝ] ℝ) :
    Integrable (fun x : Fin m → O.Y × ℝ => L (second O c x)) (Measure.pi fun _ => ptLaw O c.σ c.χ) := by
  refine (map_meanMat (integrable_ofMat fun i j => ?_) L).1
  simp only [second_apply]
  exact integrable_finsetSum _ fun l _ => (measurePreserving_eval (fun _ => ptLaw O c.σ c.χ) l)
    |>.integrable_comp_of_integrable ((memLp_pt_mul O hσ hχ i j).integrable one_le_two)

theorem integral_tilt (hσ : 0 < c.σ) (hχ : 0 < c.χ) {f : (Fin m → O.Y × ℝ) → ℝ} (hf : Measurable f) :
    ∫ y, f y ∂(Measure.pi fun _ => O.haar).tilted (fun y => -π * ‖block m c.mat (O.pts m y)‖ ^ 2) =
      ∫ x, f (fun i => O.shear c.offset (x i)) ∂Measure.pi fun _ => ptLaw O c.σ c.χ := by
  have := (O.measurePreserving_shear c.offset).measurable
  rw [← map_shear_pi O hσ hχ, integral_map (Measurable.aemeasurable (by fun_prop)) hf.aestronglyMeasurable]

/-! ### Acceptance -/

section
variable [NeZero q] (T : Test k m q p)

theorem accept_mem (u x) : accept O T u x ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  have := (isAccept_accR T).nonneg fun i => O.pair u (x i).1 (x i).2
  have := (isAccept_accR T).le_one fun i => O.pair u (x i).1 (x i).2
  constructor <;> unfold accept <;> linarith

theorem accept_mem' (u x) : accept O T u x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨one_half_pos.le.trans (accept_mem O T u x).1, (accept_mem O T u x).2⟩

@[fun_prop] theorem measurable_accept {α : Type} [MeasurableSpace α] {u : α → Vec (Fin n)} {x : α → Fin m → O.Y × ℝ}
    (hu : Measurable u) (hx : Measurable x) : Measurable fun a => accept O T (u a) (x a) := by
  have pairs : Measurable fun a i => O.pair (u a) (x a i).1 (x a i).2 := .of_eval fun i =>
    O.measurable_pair.comp (f := fun a => (u a, x a i)) (by fun_prop)
  exact (((isAccept_accR T).measurable.comp pairs).const_add 1).div_const 2

theorem accept_shear (u x) : accept O T 0 (fun i => O.shear u (x i)) = accept O T u x := by
  simp [accept, Over.pair, Over.shear]

theorem integrable_accept_mul {α : Type} [MeasurableSpace α] {μ : Measure α} {g : α → Fin m → O.Y × ℝ}
    (hg : Measurable g) {f : α → ℝ} (hf : Integrable f μ) (u) : Integrable (fun x => accept O T u (g x) * f x) μ := by
  refine hf.bdd_mul (c := 1) (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun x => ?_)
  exact (norm_of_nonneg (accept_mem' ..).1).trans_le (accept_mem' ..).2

section
variable (c : Conf n)

theorem accProb_eq : accProb O T c = ∫ x, accept O T c.offset x ∂Measure.pi fun _ => ptLaw O c.σ c.χ := by
  rw [accProb, expLaw, integral_fun_fst (accept O T c.offset)]
  simp

private theorem integrable_accept : Integrable (fun x => accept O T c.offset x.1) (expLaw O m c) := by
  simpa using integrable_accept_mul O T measurable_fst (integrable_const (μ := expLaw O m c) 1) c.offset

/-- PAPER. P02 Section 20.4: `F(𝔠) ≥ 1/2`. -/
theorem accProb_mem {q : ℕ} (O : Over X k q) [NeZero q] (T : Test k m q p) (c : Conf n) :
    accProb O T c ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  have lower := integral_mono (integrable_const (1 / 2 : ℝ)) (integrable_accept O T c) fun x => (accept_mem ..).1
  have upper := integral_mono (integrable_accept O T c) (integrable_const (1 : ℝ)) fun x => (accept_mem ..).2
  exact ⟨by simpa [accProb] using lower, by simpa [accProb] using upper⟩

@[sign] theorem accProb_pos : 0 < accProb O T c := one_half_pos.trans_le (accProb_mem O T c).1

theorem ofReal_accProb : ENNReal.ofReal (accProb O T c) = ∫⁻ x, .ofReal (accept O T c.offset x.1) ∂expLaw O m c :=
  ofReal_integral_eq_lintegral_ofReal (integrable_accept O T c) (.of_forall fun _ => (accept_mem' ..).1)

end

theorem accLaw_apply {B} (hB : MeasurableSet B) : accLaw O T c B = (ENNReal.ofReal (accProb O T c))⁻¹ *
    ∫⁻ x in score O c ⁻¹' B, .ofReal (accept O T c.offset x.1) ∂expLaw O m c := by
  rw [accLaw, Measure.map_apply (measurable_score O) hB, withDensity_smul_measure, Measure.smul_apply,
    withDensity_apply _ (measurable_score O hB), smul_eq_mul]

theorem ofReal_accProb_mul {B} (hB : MeasurableSet B) : .ofReal (accProb O T c) * accLaw O T c B =
    ∫⁻ x in score O c ⁻¹' B, .ofReal (accept O T c.offset x.1) ∂expLaw O m c := by
  rw [accLaw_apply O T hB, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.2 (accProb_pos O T c)) ENNReal.ofReal_ne_top, one_mul]

instance : IsProbabilityMeasure (accLaw O T c) where
  measure_univ := by
    rw [accLaw_apply O T .univ, Set.preimage_univ, Measure.restrict_univ, ← ofReal_accProb]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.2 (accProb_pos O T c)) ENNReal.ofReal_ne_top

theorem integral_accLaw {f : EMat n → ℝ} (hf : Measurable f) : ∫ A, f A ∂accLaw O T c =
    (accProb O T c)⁻¹ * ∫ x, accept O T c.offset x.1 * f (score O c x) ∂expLaw O m c := by
  rw [accLaw, integral_map (measurable_score O).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_ofReal (by fun_prop) fun _ => (accept_mem' ..).1, integral_smul_measure]
  simp [ENNReal.toReal_ofReal (accProb_pos O T c).le]

theorem integrable_accLaw {f : EMat n → ℝ} (hf : Measurable f)
    (int : Integrable (fun x => f (score O c x)) (expLaw O m c)) : Integrable f (accLaw O T c) := by
  rw [accLaw, integrable_map_measure hf.aestronglyMeasurable (measurable_score O).aemeasurable,
    integrable_withDensity_ofReal_iff (by fun_prop) fun _ => (accept_mem' ..).1]
  exact (integrable_accept_mul O T measurable_fst int c.offset).smul_measure
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_ne_zero_iff.2 (accProb_pos O T c)))

/-! ### The matrix `Γ(𝔠)` -/

section
variable (hσ : 0 < c.σ) (hχ : 0 < c.χ)
include hσ hχ

/-- The points `gᵢ'` are independent of acceptance, so that they contribute the unconditional second moments. -/
private theorem map_gam (L : EMat n →ₗ[ℝ] ℝ) : L (gam O T c) = 2 * π * ((accProb O T c)⁻¹ *
    ∫ x, accept O T c.offset x * L (second O c x) ∂(Measure.pi fun _ => ptLaw O c.σ c.χ) -
      ∫ x : Fin m → O.Y × ℝ, L (second O c x) ∂Measure.pi fun _ => ptLaw O c.σ c.χ) := by
  have entry (i j) : Integrable (fun A : EMat n => A i j) (accLaw O T c) := by
    have half := integrable_second (m := m) O hσ hχ (entryLinearMap ℝ ℝ i j)
    refine integrable_accLaw O T (by fun_prop) ?_
    simpa [score_eq, expLaw] using ((half.comp_fst _).sub (half.comp_snd _)).const_mul (2 * π)
  have plain := integrable_second (m := m) O hσ hχ L
  have weighted := integrable_accept_mul O T measurable_id' plain c.offset
  have independent : ∫ x, accept O T c.offset x.1 * L (second O c x.2) ∂expLaw O m c =
      accProb O T c * ∫ x : Fin m → O.Y × ℝ, L (second O c x) ∂Measure.pi fun _ => ptLaw O c.σ c.χ := by
    rw [expLaw, integral_prod_mul (accept O T c.offset) fun x : Fin m → O.Y × ℝ => L (second O c x), accProb_eq]
  rw [expLaw] at independent
  rw [show gam O T c = meanMat (accLaw O T c) id from rfl, (map_meanMat (R := id) (integrable_ofMat entry) L).2]
  simp only [id]
  rw [integral_accLaw O T L.continuous_of_finiteDimensional.measurable, expLaw]
  simp only [score_eq, map_smul, map_sub, smul_eq_mul, mul_left_comm _ (2 * π), mul_sub (accept ..)]
  rw [integral_const_mul,
    integral_sub (weighted.comp_fst _) (integrable_accept_mul O T measurable_fst (plain.comp_snd _) _),
    integral_fun_fst fun x => accept O T c.offset x * L (second O c x), independent]
  simp only [probReal_univ, one_smul]
  field_simp

/-- The entries of `Γ(𝔠)` (text after Definition 20.8). -/
theorem gam_apply (i j) : gam O T c i j = 2 * π * ((accProb O T c)⁻¹ *
    ∫ x, accept O T c.offset x * ∑ l, O.pt c (x l) i * O.pt c (x l) j ∂(Measure.pi fun _ => ptLaw O c.σ c.χ) -
      ∫ x : Fin m → O.Y × ℝ, ∑ l, O.pt c (x l) i * O.pt c (x l) j ∂Measure.pi fun _ => ptLaw O c.σ c.χ) := by
  simpa only [entryLinearMap_apply, second_apply] using map_gam O T hσ hχ (entryLinearMap ℝ ℝ i j)

theorem trace_mul_gam (A : EMat n) : (A * gam O T c).trace = 2 * π * ((accProb O T c)⁻¹ *
    ∫ x, accept O T c.offset x * ∑ l, ⟪O.pt c (x l), lin A (O.pt c (x l))⟫_ℝ ∂(Measure.pi fun _ => ptLaw O c.σ c.χ) -
      ∫ x : Fin m → O.Y × ℝ, ∑ l, ⟪O.pt c (x l), lin A (O.pt c (x l))⟫_ℝ ∂Measure.pi fun _ => ptLaw O c.σ c.χ) := by
  have quadratic (x : Fin m → O.Y × ℝ) : (A * second O c x).trace = ∑ l, ⟪O.pt c (x l), lin A (O.pt c (x l))⟫_ℝ := by
    simp only [second, Matrix.mul_sum, trace_sum, mul_vecMulVec, trace_vecMulVec, EuclideanSpace.inner_eq_dot,
      lin_apply]
    exact Finset.sum_congr rfl fun l _ => dotProduct_comm ..
  simpa [quadratic] using map_gam O T hσ hχ (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ A)

end

/-! ### Derivatives and continuity -/

private theorem hasDerivAt_inv_smul {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (P : W) {a : ℝ → ℝ} {θ t : ℝ}
    (ha : HasDerivAt a (θ * a t) t) (pos : 0 < a t) : HasDerivAt (fun t => (a t)⁻¹ • P) ((-θ * (a t)⁻¹) • P) t := by
  refine .smul_const ?_ P
  convert ha.inv pos.ne' using 1
  field_simp

/-- Proposition 20.9 (a) for both families: the error width `a` satisfies `a' = θ a`. -/
theorem hasDerivAt_log_accProb (hσ : 0 < c.σ) {a : ℝ → ℝ} {θ : ℝ} (ha : ∀ t, HasDerivAt a (θ * a t) t)
    (pos : ∀ t, 0 < a t) (t : ℝ) : HasDerivAt (fun t => log (accProb O T ⟨exp t * c.σ, c.u, a t⟩))
      ((projJ c.u + θ • (1 - projJ c.u)) * gam O T ⟨exp t * c.σ, c.u, a t⟩).trace t := by
  set A := projJ c.u + θ • (1 - projJ c.u)
  let C (t : ℝ) : Conf n := ⟨exp t * c.σ, c.u, a t⟩
  have σ_pos (t) : 0 < exp t * c.σ := mul_pos (exp_pos t) hσ
  have tangent (t) : block m (-(A * (C t).mat)) =
      (-1 * (exp t * c.σ)⁻¹) • block m (projJ c.u) + (-θ * (a t)⁻¹) • block m (projE n) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp only [A, C, Conf.mat, mul_add, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, (projJ_mul _).1,
      (projJ_mul _).2, one_mul]
    congr 1
    module
  have deriv (t) : HasDerivAt (fun t => block m (C t).mat) (block m (-(A * (C t).mat))) t := by
    have width : HasDerivAt (exp · * c.σ) (1 * (exp t * c.σ)) t := by simpa using (hasDerivAt_exp t).mul_const c.σ
    rw [tangent, funext fun t => block_mat (c := C t)]
    exact (hasDerivAt_inv_smul (block m (projJ c.u)) width (σ_pos t)).add
      (hasDerivAt_inv_smul (block m (projE n)) (ha t) (pos t))
  have cont : Continuous fun t => block m (-(A * (C t).mat)) := by
    have : Continuous a := continuous_iff_continuousAt.2 fun t => (ha t).continuousAt
    have := fun t => (σ_pos t).ne'
    have := fun t => (pos t).ne'
    rw [funext tangent]
    fun_prop (disch := assumption)
  have meas : Measurable (accept O T 0) := measurable_accept O T measurable_const measurable_id
  have key := ((hasDerivAt_tilted_haar (O.isClosedEmbedding_pts (m := m)) (Measure.pi fun _ => O.haar) meas
    (accept_mem' O T 0) 0 isOpen_univ (fun t _ => deriv t) cont.continuousOn
      fun t _ => bijective_block (σ_pos t) (pos t)).1 t trivial).2.2
  simp only [sub_zero] at key
  have := (O.isClosedEmbedding_pts (m := m)).continuous
  have measτ : Measurable fun y => 2 * π * ⟪block m (C t).mat (O.pts m y), block m (-(A * (C t).mat)) (O.pts m y)⟫_ℝ :=
    Continuous.measurable (by fun_prop)
  have quadratic (x : Fin m → O.Y × ℝ) : ⟪block m (C t).mat (O.pts m fun i => O.shear (C t).offset (x i)),
      block m (-(A * (C t).mat)) (O.pts m fun i => O.shear (C t).offset (x i))⟫_ℝ =
        -∑ l, ⟪O.pt (C t) (x l), lin A (O.pt (C t) (x l))⟫_ℝ := by
    rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← lin_mat_shear O (pos t) (x l), ← inner_neg_right]
    congr 1
    ext
    simp [Over.pts]
  rw [integral_tilt O (c := C t) (σ_pos t) (pos t) measτ,
    integral_tilt O (c := C t) (σ_pos t) (pos t) (meas.fun_mul measτ)] at key
  simp only [integral_tilt O (c := C _) (σ_pos _) (pos _) meas, accept_shear, quadratic, ← accProb_eq O T (C _),
    mul_left_comm _ (2 * π), mul_neg, integral_neg, integral_const_mul] at key
  have := (accProb_pos O T (C t)).ne'
  convert key.log this using 1
  rw [trace_mul_gam O T (c := C t) (σ_pos t) (pos t)]
  field

variable {s a : ℝ → ℝ} (hs : Continuous s) (ha : Continuous a) (s_pos : ∀ t, 0 < s t) (a_pos : ∀ t, 0 < a t)
  (u : Vec (Fin n))
include hs ha s_pos a_pos

omit [NeZero q] in
private theorem continuous_integral_pt {Φ : (Fin m → O.Y × ℝ) → ℝ} (hΦ : Measurable Φ) (h01 : ∀ y, Φ y ∈ Set.Icc 0 1)
    {f : Tens (Vec (Fin (n + 1))) (Fin m) → ℝ} (hf : Continuous f) (mild : Mild f) :
    Continuous fun t => ∫ x, Φ (fun i => O.shear (Conf.offset ⟨s t, u, a t⟩) (x i)) *
      f (WithLp.toLp 2 fun i => O.pt ⟨s t, u, a t⟩ (x i)) ∂Measure.pi fun _ : Fin m => ptLaw O (s t) (a t) := by
  let C (t : ℝ) : Conf n := ⟨s t, u, a t⟩
  have cont : Continuous fun t => block m (C t).mat := by
    have := fun t => (s_pos t).ne'
    have := fun t => (a_pos t).ne'
    simp only [block_mat, C]
    fun_prop (disch := assumption)
  have := (O.isClosedEmbedding_pts (m := m)).continuous
  refine (continuous_integral_tilted (Measure.pi fun _ => O.haar) O.isClosedEmbedding_pts cont
    (fun t => (bijective_block (s_pos t) (a_pos t)).1) hΦ h01 hf mild).congr fun t => ?_
  rw [integral_tilt O (c := C t) (s_pos t) (a_pos t) (hΦ.fun_mul (Continuous.measurable (by fun_prop)))]
  congr with x
  exact congrArg (fun y => _ * f y) (PiLp.ext fun i => lin_mat_shear O (c := C t) (a_pos t) (x i))

/-- Continuity of `Γ` in the widths. -/
theorem continuous_gam : Continuous fun t => gam O T ⟨s t, u, a t⟩ := by
  refine continuous_matrix fun i j => ?_
  let f (y : Tens (Vec (Fin (n + 1))) (Fin m)) : ℝ := ∑ l, y l i * y l j
  have coord (l j) : Mild fun y : Tens (Vec (Fin (n + 1))) (Fin m) => y l j :=
    Mild.id.of_le fun y => (PiLp.norm_apply_le (y l) j).trans (PiLp.norm_apply_le y l)
  have mild : Mild f := .sum fun l _ => (coord l i).mul (coord l j)
  have meas : Measurable (accept O T 0) := measurable_accept O T measurable_const measurable_id
  have prob := continuous_integral_pt O hs ha s_pos a_pos u meas (accept_mem' O T 0) (f := fun _ => 1)
    continuous_const (.const 1)
  have weighted := continuous_integral_pt O hs ha s_pos a_pos u meas (accept_mem' O T 0) (f := f) (by fun_prop) mild
  have plain := continuous_integral_pt O hs ha s_pos a_pos u (Φ := fun _ => 1) measurable_const (by simp) (f := f)
    (by fun_prop) mild
  simp only [accept_shear, mul_one, one_mul] at prob weighted plain
  have inv := (prob.congr fun t => (accProb_eq O T ⟨s t, u, a t⟩).symm).inv₀ fun t => (accProb_pos ..).ne'
  exact (continuous_const.mul ((inv.mul weighted).sub plain)).congr fun t =>
    (gam_apply O T (c := ⟨s t, u, a t⟩) (s_pos t) (a_pos t) i j).symm

end

/-! ### At large widths the pairs are close to LWE samples -/

/-- The map `σ⁻¹ J`. -/
noncomputable abbrev Conf.scaledJ (c : Conf n) : Vec (Fin n) →ₗ[ℝ] Vec (Fin (n + 1)) := c.σ⁻¹ • lin (matJ c.u.ofLp)

theorem Conf.ker_scaledJ (hσ : 0 < c.σ) : LinearMap.ker c.scaledJ = ⊥ := by
  rw [LinearMap.ker_smul _ _ (inv_pos.2 hσ).ne', ker_matJ]

/-- The point with the coordinates `(z, b)` is the sum of a point of `J V` and a multiple of `(ū, 1)` of norm
`|b|/ς`. -/
private theorem gaussianWeight_mat (hσ : 0 < c.σ) (hχ : 0 < c.χ) (y : O.Y × ℝ) :
    exp (-π * ‖lin c.mat (O.pt (.unit n) y)‖ ^ 2) =
    gaussianWeight c.rate y.2 * gaussianWeight 1 (c.scaledJ (y.1 - (c.σ * (y.2 / c.χ / cOf c.u ^ 2)) • c.u)) := by
  have point : lin c.mat (O.pt (.unit n) y) = WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
      (c.σ⁻¹ • (y.1 : Vec (Fin n))) (y.2 / c.χ - ⟪c.u, c.σ⁻¹ • (y.1 : Vec (Fin n))⟫_ℝ)) := by
    ext i
    rw [lin_apply, Conf.mat_mulVec, real_inner_smul_right, EuclideanSpace.inner_eq_dot]
    induction i using Fin.lastCases <;> simp [Over.pt_apply, div_eq_inv_mul]
  rw [point, LinearMap.smul_apply, ← map_smul, smul_sub, smul_smul, inv_mul_cancel_left₀ hσ.ne', lin_matJ,
    gaussianWeight, gaussianWeight, ← exp_add, norm_snoc_sq, norm_snoc_sq, norm_sub_sq_real, inner_sub_right,
    real_inner_smul_right _ c.u, real_inner_smul_right _ c.u, real_inner_self_eq_norm_sq, real_inner_comm c.u,
    norm_smul _ c.u, mul_pow, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs, Conf.rate, mul_pow, cOf_sq]
  congr 1
  generalize ⟪c.u, c.σ⁻¹ • (y.1 : Vec (Fin n))⟫_ℝ = a
  field

variable (h : IsDiscreteLattice X) (hc : c.Valid X) {e : ℝ}
  (he : gaussianMass 1⁻¹ ((dual (linearImage c.scaledJ X) : Set (Vec (Fin (n + 1)))) \ {0}) ≤ e)
include h hc he

/-- The mass of the points with a given label and a given second entry. -/
private theorem proportional_fiber_mass {ι : Type} {t : ι → Vec (Fin n)} (ht : ∀ i, t i ∈ linearSpan X) :
    Proportional (nearRatio e) (fun i => ∑' v : X, .ofReal (gaussianWeight 1 (c.scaledJ (v + t i)))) fun _ => 1 := by
  have ker := c.ker_scaledJ hc.σ_pos
  have lat := h.isLat_linearImage (f := c.scaledJ) (ker ▸ disjoint_bot_right)
  have flat : NearConst e fun i => rhoCoset 1 (linearImage c.scaledJ X) (c.scaledJ (t i)) :=
    ⟨_, inv_pos.2 lat.covol_pos, fun i => by
      simpa [mul_comm] using rhoCoset_mem lat one_pos (linearSpan_linearImage c.scaledJ X ▸ ⟨t i, ht i, rfl⟩) he⟩
  refine (flat.proportional_tsum lat one_pos).congr (fun i => ?_) fun _ => rfl
  simp only [map_add]
  exact (X.equivMapOfInjective (c.scaledJ.restrictScalars ℤ) (c.scaledJ.ker_eq_bot.1 ker)).toEquiv.tsum_eq
    fun y => ENNReal.ofReal (gaussianWeight 1 (y + c.scaledJ (t i) : Vec (Fin (n + 1))))

variable [NeZero q]

/-- The density of a pair is that of an LWE sample with secret `0`, up to the factor `(1 - e) / (1 + e)`. -/
private theorem proportional_pair : Proportional (nearRatio e)
    ((ptLaw O c.σ c.χ).map fun x => O.pair c.offset x.1 x.2) (sample₀ O.k' q c.rate) := by
  choose s hs using O.surj
  have cosets : Fibers (↑) O.lab X := .of_le O.le fun x y => by rw [← sub_eq_zero, ← map_sub, O.ker, Submodule.coe_sub]
  let center (b : ℝ) := (c.σ * (b / c.χ / cOf c.u ^ 2)) • c.u
  have label : Measurable (Prod.map O.lab id : O.Y × ℝ → _) := .prodMap .of_discrete measurable_id
  have shear := (O.measurePreserving_shear c.offset).measurable
  let base : Measure ((Fin O.k' → ZMod q) × ℝ) := Measure.count.prod volume
  let noise (p : (Fin O.k' → ZMod q) × ℝ) : ℝ≥0∞ := .ofReal (gaussianWeight c.rate p.2)
  let mass p := noise p * ∑' v : X, .ofReal (gaussianWeight 1 (c.scaledJ (v + (s p.1 - center p.2))))
  have fibers : (O.haar.withDensity fun y => .ofReal (exp (-π * ‖lin c.mat (O.pt (.unit n) y)‖ ^ 2))).map
      (Prod.map O.lab id) = base.withDensity mass := by
    have dens := (measurable_exponent O (c := c)).exp.ennreal_ofReal
    rw [Over.haar, ((Unfolds.count O.lab).prod_right volume).map_withDensity dens]
    congr with ⟨a, b⟩
    rw [lintegral_map dens measurable_prodMk_right]
    simp only [gaussianWeight_mat O hc.σ_pos hc.χ_pos, ENNReal.ofReal_mul (gaussianWeight_pos ..).le, mass, noise,
      ← ENNReal.tsum_mul_left, ← add_sub_assoc]
    exact cosets.lintegral_count
      (fun z => .ofReal (gaussianWeight c.rate b) * .ofReal (gaussianWeight 1 (c.scaledJ (z - center b)))) (hs a)
  let pairs := ((ptLaw O c.σ c.χ).map (O.shear c.offset)).map (Prod.map O.lab id)
  let samples := (uniformLaw (Fin O.k' → ZMod q)).toMeasure.prod (gaussianMeasure ℝ c.rate)
  have points : Proportional 1 pairs (base.withDensity mass) := fibers ▸ (Proportional.of_eq_smul
    ((map_shear_ptLaw O hc.σ_pos hc.χ_pos).trans (tilted_eq_smul _ (measurable_exponent O)))).map label
  have masses : Proportional (nearRatio e) mass noise := by
    simpa only [mul_one] using (proportional_fiber_mass h hc he fun p : (Fin O.k' → ZMod q) × ℝ =>
      sub_mem (O.le_sp _ (s p.1).2) (smul_mem _ _ hc.mem : center p.2 ∈ _)).mul_left noise
  have density : Proportional 1 samples (base.withDensity noise) := by
    have uniform : (uniformLaw (Fin O.k' → ZMod q)).toMeasure = Measure.count.tilted fun _ => 0 := by
      rw [toMeasure_uniform, tilted_const', ProbabilityTheory.uniformOn, ProbabilityTheory.cond, Measure.restrict_univ]
    have tilt : samples = base.tilted fun p => -π * (‖p.2‖ ^ 2 / c.rate ^ 2) := by
      simp only [samples, base, uniform, gaussianMeasure_eq_tilted (c.rate_pos hc.χ_pos)]
      rw [prod_tilted _ _ measurable_const (by fun_prop), funext fun _ => zero_add _]
    exact .of_eq_smul (tilt.trans (tilted_eq_smul _ (by fun_prop)))
  have near : Proportional (nearRatio e) pairs samples :=
    (points.one_trans (masses.withDensity _)).trans_one density.symm
  have circle : Measurable (Prod.map id (↑) : _ × ℝ → Pair O.k' q) := measurable_id.prodMap AddCircle.measurable_mk'
  have reduced : Proportional (nearRatio e) (pairs.map (Prod.map id (↑) : _ → Pair O.k' q))
      (samples.map (Prod.map id (↑) : _ → Pair O.k' q)) := near.map circle
  unfold pairs samples at reduced
  rwa [Measure.map_map label shear, Measure.map_map circle (label.comp shear),
    ← Measure.map_prod_map _ _ measurable_id AddCircle.measurable_mk', Measure.map_id, ← sample₀_eq] at reduced

/-- Proposition 20.9 (c), for every bound `e` for the mass of the dual of `σ⁻¹ J X`. -/
theorem abs_log_accProb_sub_le_of_mass (T : Test k m q p) (he' : e ≤ 1 / 3) :
    |log (accProb O T c) - log (F0 T c.rate)| ≤ 3 * m * e := by
  have e0 : 0 ≤ e := (gaussianMass_nonneg ..).trans he
  have pair : Measurable fun x : O.Y × ℝ => O.pair c.offset x.1 x.2 :=
    O.measurable_pair.comp (f := fun x => (c.offset, x)) (by fun_prop)
  have e1 : 0 < 1 - e := by linarith
  obtain ⟨le₁, le₂⟩ := (proportional_pair O h hc he).measure_le_smul e0 (by linarith)
  set r := (1 + e) / (1 - e)
  have r0 : 0 < r := by positivity
  have log_r : m * log r ≤ 3 * m * e := by
    grw [log_le_sub_one_of_pos r0]
    logs [r]
  let Φ (y : Fin m → Pair O.k' q) : ℝ := (1 + accR T y) / 2
  have compare {μ ν : Measure (Pair O.k' q)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (le : μ ≤ ENNReal.ofReal r • ν) :
        ∫ y, Φ y ∂(Measure.pi fun _ => μ) ≤ r ^ m * ∫ y, Φ y ∂Measure.pi fun _ => ν := by
    have nonneg (y) : 0 ≤ Φ y := div_nonneg (add_nonneg zero_le_one ((isAccept_accR T).nonneg y)) zero_le_two
    refine (integral_mono_measure ((Fintype.card_fin m ▸ pi_le_smul fun _ => le)) (.of_forall nonneg)
      ((((integrable_const 1).add (isAccept_accR T).integrable).div_const 2).smul_measure (by simp))).trans_eq ?_
    rw [integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal r0.le, smul_eq_mul]
  have pairs : ∫ y, Φ y ∂(Measure.pi fun _ => (ptLaw O c.σ c.χ).map fun x => O.pair c.offset x.1 x.2) =
      accProb O T c := by
    rw [accProb_eq, ← Measure.pi_map_pi fun _ => pair.aemeasurable, integral_map (Measurable.aemeasurable (by fun_prop))
      (((isAccept_accR T).measurable.const_add 1).div_const 2).aestronglyMeasurable]
    rfl
  have samples : ∫ y, Φ y ∂(Measure.pi fun _ => sample₀ O.k' q c.rate) = F0 T c.rate :=
    integral_acceptPairs_sample₀ T O.k'_le
  have F := accProb_pos O T c
  have F₀ := one_half_pos.trans_le (F0_mem T c.rate).1
  have upper : accProb O T c ≤ r ^ m * F0 T c.rate := pairs ▸ samples ▸ compare le₁
  have lower : F0 T c.rate ≤ r ^ m * accProb O T c := pairs ▸ samples ▸ compare le₂
  have upper' : log (accProb O T c) ≤ m * log r + log (F0 T c.rate) := by
    rw [← log_pow, ← log_mul (by positivity) F₀.ne']
    exact log_le_log F upper
  have lower' : log (F0 T c.rate) ≤ m * log r + log (accProb O T c) := by
    rw [← log_pow, ← log_mul (by positivity) F.ne']
    exact log_le_log F₀ lower
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

end QL.P02
