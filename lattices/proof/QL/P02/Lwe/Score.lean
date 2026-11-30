/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Lwe.Triple
import QL.Gauss.Family.Tilted
import QL.Prob.Measure.Kernel
import QL.Analysis.Matrix.OpNorm
import QL.Lattice.Smoothing.Closure
import QL.P02.Hidden
import QL.Prob.Tail.Variance
import QL.Num.Logs.Basic
import QL.Analysis.Measure.Inequalities
import QL.LinAlg.Euclid.Norm
public import QL.P02.Lwe.Response

/-! # Paper 2, Proposition 20.9: second moments for a circuit with one output bit -/

public section

namespace QL.P02

open Euclid InnerProductSpace Real Submodule MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator Pointwise

/-! ## Frobenius norms -/

section
variable {a b : Type} [Fintype a] [Fintype b]

theorem norm_col_le_frob (A : Matrix a b ℝ) (j) : ‖(WithLp.toLp 2 (A.col j) : Vec a)‖ ≤ frob A := by
  classical
  exact (norm_col_le A j).trans (l2_opNorm_le_frob A)

theorem frob_le_of_lin [DecidableEq b] (A : Matrix a b ℝ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ w, ‖lin A w‖ ≤ c * ‖w‖) :
    frob A ≤ √(Fintype.card b) * c := by
  grw [frob_le_sqrt_mul, (l2_opNorm_le_iff hc).2 h]

/-- Entries of a random matrix whose squared norm is integrable. -/
theorem integrable_entry {β : Type} [MeasurableSpace β] {ν : Measure β} [IsFiniteMeasure ν] {M : β → Matrix a b ℝ}
    (hM : Measurable M) (h : Integrable (fun y => frob (M y) ^ 2) ν) (i j) : Integrable (fun y => M y i j) ν := by
  refine ((integrable_const 1).add h).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun y => ?_)
  have le_sq : frob (M y) ≤ 1 + frob (M y) ^ 2 := by nlinarith [sq_nonneg (frob (M y) - 1)]
  exact (abs_le_frob (M y) i j).trans le_sq

end

variable {n : ℕ}

/-- PAPER. P02 (20.2). -/
theorem regression {A : EMat n} (hA : A.IsSymm) (u : Vec (Fin n)) :
    (∀ i, A i.castSucc (.last n) = A (.last n) (.last n) * u i + ((matJ u)ᵀ * A) i (.last n)) ∧
      A.trace = cOf u ^ 2 * A (.last n) (.last n) + u ⬝ᵥ ((matJ u)ᵀ * A).col (.last n) +
        ((matJ u)ᵀ * A * matK n).trace := by
  refine ⟨fun i => by rw [matJ_transpose_mul_apply, add_sub_cancel], ?_⟩
  rw [cOf_sq, EuclideanSpace.real_norm_sq_eq]
  simp only [trace, diag, mul_matK_apply, matJ_transpose_mul_apply, hA.apply _ (.last n), dotProduct, col_apply,
    Fin.sum_univ_castSucc, add_mul, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, sq, mul_comm (A _ _), mul_assoc]
  ring

variable {X : Submodule ℤ (Vec (Fin n))} {k m q p : ℕ} {O : Over X k q} {c : Conf n}

theorem Conf.Valid.ray (hc : c.Valid X) (μ : ℝ) : Conf.Valid ⟨exp μ * c.σ, c.u, exp μ * c.χ⟩ X :=
  ⟨mul_pos (exp_pos μ) hc.σ_pos, hc.mem, mul_pos (exp_pos μ) hc.χ_pos⟩

theorem Conf.Valid.path (hc : c.Valid X) (l : ℝ) : Conf.Valid ⟨exp l * c.σ, c.u, c.χ⟩ X :=
  ⟨mul_pos (exp_pos l) hc.σ_pos, hc.mem, hc.χ_pos⟩

private theorem rk_img_le {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (h : IsDiscreteLattice X) {f : Vec (Fin n) →ₗ[ℝ] F} (ker : LinearMap.ker f = ⊥) :
    latticeRank (linearImage f X) ≤ n :=
  (h.rk_linearImage (ker ▸ disjoint_bot_right)).trans_le h.rk_le_fin

/-! ## The lattice `Λ(u)` and the invariant function -/

/-- The lattice `Λ(u)` in the coordinates of `ℝ^(n+1)`. -/
private noncomputable def kerLat (X : Submodule ℤ (Vec (Fin n))) (c : Conf n) : Submodule ℤ (Vec (Fin (n + 1))) :=
  linearImage ((Conf.unit n).pointL ∘ₗ (WithLp.linearEquiv 2 ℝ _).toLinearMap) (lamOf X c.σ c.χ c.offset)

private theorem mem_kerLat {g} : g ∈ kerLat X c ↔ ∃ v ∈ X, ∃ i : ℤ, g = c.pointL (v, i - ⟪c.offset, v⟫_ℝ) := by
  have scale (v : Vec (Fin n)) (t : ℝ) : (Conf.unit n).pointL (c.σ⁻¹ • v, t / c.χ) = c.pointL (v, t) := by
    ext i
    induction i using Fin.lastCases <;> simp [div_eq_inv_mul]
  constructor
  · rintro ⟨_, ⟨v, hv, i, rfl⟩, rfl⟩
    exact ⟨v, hv, i, scale ..⟩
  · rintro ⟨v, hv, i, rfl⟩
    exact ⟨_, ⟨v, hv, i, rfl⟩, scale ..⟩

private theorem isLat_kerLat (h : IsDiscreteLattice X) (hc : c.Valid X) : IsDiscreteLattice (kerLat X c) := by
  refine (isLat_lamOf h hc.σ_pos hc.χ_pos).isLat_linearImage
    (disjoint_bot_right.mono_right (LinearMap.ker_eq_bot.2 ?_).le)
  exact (Conf.pointL_injective one_pos one_pos).comp (WithLp.linearEquiv 2 ℝ _).injective

/-- The pair does not change under `Λ(u)`, which is the kernel (Lemma 20.7). -/
private theorem Over.pair_add_ker (hc : c.Valid X) (x : O.Y × ℝ) {v} (hv : v ∈ X) (j : ℤ) :
    O.pair c.offset (x.1 + ⟨v, O.le hv⟩) (x.2 + (j - ⟪c.offset, v⟫_ℝ)) = O.pair c.offset x.1 x.2 := by
  have kernel : O.pair c.offset ⟨v, O.le hv⟩ (j - ⟪c.offset, v⟫_ℝ) = 0 :=
    (O.pair_eq_zero_iff hc.σ_pos hc.χ_pos ..).2 ⟨v, hv, j, rfl⟩
  rw [O.pair_onto.1, kernel, add_zero]

variable [NeZero q] (T : Test k m q p)

/-- The conditional probability of acceptance as a function of the points. -/
private noncomputable def acceptPt (O : Over X k q) (c : Conf n) (T : Test k m q p) : (Fin m → Vec (Fin (n + 1))) → ℝ :=
  Function.extend (fun (y : Fin m → O.Y × ℝ) i => O.pt c (y i)) (accept O T c.offset) fun _ => 0

private theorem acceptPt_pt (hc : c.Valid X) (x : Fin m → O.Y × ℝ) :
    acceptPt O c T (fun i => O.pt c (x i)) = accept O T c.offset x :=
  (O.isClosedEmbedding_pi hc.σ_pos hc.χ_pos).injective.extend_apply ..

private theorem invAccept (h : IsDiscreteLattice X) (hc : c.Valid X) :
    InvAccept (O.pt c).range (kerLat X c) ((ptLaw O c.σ c.χ).map (O.pt c)) (acceptPt O c T) where
  closed := (O.isClosedEmbedding_pt hc.σ_pos hc.χ_pos).isClosed_range
  isLat := isLat_kerLat h hc
  le g hg := by
    obtain ⟨v, hv, i, rfl⟩ := mem_kerLat.1 hg
    exact ⟨(⟨v, O.le hv⟩, _), rfl⟩
  gauss := isGaussPoint_pt O hc.σ_pos hc.χ_pos
  meas := (O.isClosedEmbedding_pi hc.σ_pos hc.χ_pos).measurableEmbedding.measurable_extend
    (measurable_accept O T measurable_const measurable_id) measurable_const
  mem g := by
    by_cases hg : ∃ x : Fin m → O.Y × ℝ, (fun i => O.pt c (x i)) = g
    · obtain ⟨x, rfl⟩ := hg
      exact acceptPt_pt T hc x ▸ accept_mem' ..
    · simp [acceptPt, Function.extend_apply' _ _ _ hg]
  inv g y hg hy := by
    choose x hx using hg
    choose v hv j hj using fun i => mem_kerLat.1 (hy i)
    have sum : g + y = fun i => O.pt c (x i + (⟨v i, O.le (hv i)⟩, j i - ⟪c.offset, v i⟫_ℝ)) := by
      funext i
      rw [map_add, hx, Pi.add_apply, hj]
      rfl
    rw [sum, ← funext hx, acceptPt_pt T hc, acceptPt_pt T hc]
    simp only [accept, Prod.fst_add, Prod.snd_add, Over.pair_add_ker hc _ (hv _)]

/-- PAPER. P02 Section 20.4: `Γ(𝔠)` is the second-moment difference of the conditional probability of acceptance; `Λ` is
the lattice `Λ(u)`, and `G` the closed group with `D_G = ν`, the law of `(z/σ, e/χ)` (in print `σ⁻¹ Y × ℝ`). -/
theorem exists_invariant {q : ℕ} {O : Over X k q} [NeZero q] (T : Test k m q p) (h : IsDiscreteLattice X)
    (hc : c.Valid X) :
    ∃ (G : AddSubgroup (Vec (Fin (n + 1))))
    (Λ : Submodule ℤ (Vec (Fin (n + 1)))) (ν : Measure (Vec (Fin (n + 1)))) (Φ : (Fin m → Vec (Fin (n + 1))) → ℝ),
      InvAccept G Λ ν Φ ∧ ν = (ptLaw O c.σ c.χ).map (fun x => WithLp.toLp 2 (c.point x.1 x.2)) ∧
      (∀ x : Fin m → O.Y × ℝ, Φ (fun i => WithLp.toLp 2 (c.point (x i).1 (x i).2)) = accept O T c.offset x) ∧
      (∀ g, g ∈ Λ ↔ ∃ v ∈ X, ∃ i : ℤ, g = WithLp.toLp 2 (c.point v (i - ⟪c.offset, v⟫_ℝ))) ∧
      ∫ g, Φ g ∂(Measure.pi fun _ => ν) = accProb O T c ∧ ⇑(lin (gam O T c)) = response ν Φ := by
  have inv := invAccept (O := O) T h hc
  have pull {F : (Fin m → Vec (Fin (n + 1))) → ℝ} : ∫ g, F g ∂(Measure.pi fun _ => (ptLaw O c.σ c.χ).map (O.pt c)) =
      ∫ x, F (fun i => O.pt c (x i)) ∂Measure.pi fun _ => ptLaw O c.σ c.χ := by
    rw [← Measure.pi_map_pi fun _ => O.continuous_pt.measurable.aemeasurable,
      (O.isClosedEmbedding_pi hc.σ_pos hc.χ_pos).measurableEmbedding.integral_map]
  have prob : ∫ g, acceptPt O c T g ∂(Measure.pi fun _ => (ptLaw O c.σ c.χ).map (O.pt c)) = accProb O T c := by
    simp only [pull, acceptPt_pt T hc, accProb_eq]
  refine ⟨_, _, _, _, inv, rfl, acceptPt_pt T hc, fun _ => mem_kerLat, prob,
    funext fun w => ext_inner_left ℝ fun y => ?_⟩
  have bilinear : ⟪y, lin (gam O T c) w⟫_ℝ = (vecMulVec w y * gam O T c).trace := by
    rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec, EuclideanSpace.inner_eq_dot, lin_apply]
  have quadratic (g : Vec (Fin (n + 1))) : ⟪g, lin (vecMulVec w y) g⟫_ℝ = ⟪w, g⟫_ℝ * ⟪y, g⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_dot, lin_apply, vecMulVec_mulVec, dotProduct_comm g.ofLp, smul_dotProduct,
      op_smul_eq_mul]
  rw [bilinear, trace_mul_gam O T hc.σ_pos hc.χ_pos, inv.inner_response, prob,
    ← integral_finsetSum _ fun i _ => inv.integrable_mul w y i,
    ← integral_finsetSum _ fun i _ => by simpa using inv.one.integrable_mul w y i, pull, pull]
  simp only [quadratic, acceptPt_pt T hc, ← Finset.mul_sum]

/-! ## Proposition 20.9 -/

section
variable (hc : c.Valid X)
include hc

theorem isSymm_gam : (gam O T c).IsSymm := by
  ext i j
  simp only [transpose_apply, gam_apply O T hc.σ_pos hc.χ_pos, mul_comm (O.pt c _ i)]

/-- The columns of `Γ(𝔠)` lie in `V ⊕ ℝ`. -/
theorem gam_mem (j : Fin (n + 1)) : WithLp.toLp 2 (fun i => gam O T c i.castSucc j) ∈ linearSpan X := by
  refine (linearSpan X).orthogonal_orthogonal.le ((mem_orthogonal _ _).2 fun w hw => ?_)
  let A : EMat n := vecMulVec (Pi.single j 1) (Fin.snoc (α := fun _ => ℝ) w 0)
  have kills (x : O.Y × ℝ) : lin A (O.pt c x) = 0 := by
    have orth : ∑ i, w i * (x.1 : Vec (Fin n)) i = 0 :=
      (EuclideanSpace.inner_eq_dot ..).symm.trans (inner_left_of_mem_orthogonal (O.le_sp _ x.1.2) hw)
    ext i
    simp [A, lin_apply, vecMulVec_mulVec, dotProduct, Fin.sum_univ_castSucc, Over.pt_apply, ← mul_div_assoc,
      ← Finset.sum_div, orth]
  have zero : (A * gam O T c).trace = 0 := by simp [trace_mul_gam O T hc.σ_pos hc.χ_pos, kills]
  rw [← zero, EuclideanSpace.inner_eq_dot]
  simp [A, trace, mul_apply, vecMulVec_apply, Pi.single_apply, dotProduct,
    Fin.sum_univ_castSucc (f := fun i => _ * gam O T c i _)]

/-- Proposition 20.9 (a), the derivative in `μ`, at every point. -/
theorem hasDerivAt_log_accProb_ray (μ : ℝ) : HasDerivAt (fun μ => log (accProb O T ⟨exp μ * c.σ, c.u, exp μ * c.χ⟩))
    (gam O T ⟨exp μ * c.σ, c.u, exp μ * c.χ⟩).trace μ := by
  simpa using hasDerivAt_log_accProb O T hc.σ_pos (a := fun μ => exp μ * c.χ) (θ := 1)
    (fun t => by simpa using (hasDerivAt_exp t).mul_const c.χ) (fun t => (hc.ray t).χ_pos) μ

/-- Proposition 20.9 (a), the derivative in `λ`, at every point. -/
theorem hasDerivAt_log_accProb_path (l : ℝ) : HasDerivAt (fun l => log (accProb O T ⟨exp l * c.σ, c.u, c.χ⟩))
    ((matJ c.u)ᵀ * gam O T ⟨exp l * c.σ, c.u, c.χ⟩ * matK n).trace l := by
  convert hasDerivAt_log_accProb O T hc.σ_pos (a := fun _ => c.χ) (θ := 0)
    (fun t => by simpa using hasDerivAt_const t c.χ) (fun _ => hc.χ_pos) l using 1
  rw [zero_smul, add_zero, projJ, ← trace_transpose, transpose_mul, transpose_mul, (isSymm_gam T (hc.path l)).eq,
    transpose_transpose, ← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

theorem continuous_gam_ray : Continuous fun μ => gam O T ⟨exp μ * c.σ, c.u, exp μ * c.χ⟩ :=
  continuous_gam O T (by fun_prop) (by fun_prop) (fun t => (hc.ray t).σ_pos) (fun t => (hc.ray t).χ_pos) _

theorem continuous_gam_path : Continuous fun l => gam O T ⟨exp l * c.σ, c.u, c.χ⟩ :=
  continuous_gam O T (by fun_prop) continuous_const (fun t => (hc.path t).σ_pos) (fun _ => hc.χ_pos) _

theorem continuous_trace_gam_ray : Continuous fun μ => (gam O T ⟨exp μ * c.σ, c.u, exp μ * c.χ⟩).trace :=
  (continuous_gam_ray T hc).matrix_trace

theorem continuous_trace_gam_path :
    Continuous fun l => ((matJ c.u)ᵀ * gam O T ⟨exp l * c.σ, c.u, c.χ⟩ * matK n).trace :=
  ((continuous_const.matrix_mul (continuous_gam_path T hc)).matrix_mul continuous_const).matrix_trace

omit hc in
/-- PAPER. P02 Proposition 20.9 (a). -/
theorem derivatives_accProb {q : ℕ} {O : Over X k q} [NeZero q] (T : Test k m q p) (hc : c.Valid X) :
    let ray (μ : ℝ) : Conf n := ⟨exp μ * c.σ, c.u, exp μ * c.χ⟩
    let path (l : ℝ) : Conf n := ⟨exp l * c.σ, c.u, c.χ⟩
    let alongRay (μ : ℝ) := log (accProb O T (ray μ))
    let alongPath (l : ℝ) := log (accProb O T (path l))
    HasDerivAt alongRay (gam O T c).trace 0 ∧ HasDerivAt alongPath ((matJ c.u)ᵀ * gam O T c * matK n).trace 0 ∧
      ((Continuous fun μ => gam O T (ray μ)) ∧ Differentiable ℝ alongRay ∧ Continuous (deriv alongRay)) ∧
      (Continuous fun l => gam O T (path l)) ∧ Differentiable ℝ alongPath ∧ Continuous (deriv alongPath) := by
  have inRay := hasDerivAt_log_accProb_ray (O := O) T hc
  have inPath := hasDerivAt_log_accProb_path (O := O) T hc
  exact ⟨by simpa using inRay 0, by simpa using inPath 0,
    ⟨continuous_gam_ray T hc, fun μ => (inRay μ).differentiableAt,
      (continuous_trace_gam_ray T hc).congr fun μ => (inRay μ).deriv.symm⟩,
    continuous_gam_path T hc, fun l => (inPath l).differentiableAt,
    (continuous_trace_gam_path T hc).congr fun l => (inPath l).deriv.symm⟩

end

section
variable {ε κ s : ℝ}

/-- PAPER. P02 Proposition 20.9 (b); `ε' = (1 + ε)^n - 1`. -/
theorem norm_gam_matJ_le {q : ℕ} {O : Over X k q} [NeZero q] (T : Test k m q p) (h : IsDiscreteLattice X)
    (hc : c.Valid X) (hε : 0 < ε) (hε' : (1 + ε) ^ n - 1 ≤ 1 / 2) (hκ : 1 ≤ κ) (hs : 0 < s)
    (hσ : √2 * κ * cOf c.u * s ≤ c.σ) {X' : Submodule ℤ (Vec (Fin n))} (le : X' ≤ X) (sm : IsSmooth ε s X') {w}
    (hw : w ∈ linearSpan X') :
    ‖lin (gam O T c) (lin (matJ c.u) w)‖ ≤ 21 * m * ((1 + ε) ^ n - 1) ^ (κ ^ 2) * ‖lin (matJ c.u) w‖ := by
  obtain ⟨G, Λ, ν, Φ, inv, -, -, mem_Λ, prob, eq⟩ := exists_invariant (O := O) T h hc
  have sub := h.mono le
  have c0 := cOf_pos c.u
  have lat := sub.isLat_linearImage (f := lin (matJ c.u.ofLp)) (ker_matJ c.u ▸ disjoint_bot_right)
  have smooth : IsSmooth ε (cOf c.u * s) (linearImage (lin (matJ c.u.ofLp)) X') :=
    sm.of_img hε hs c0 sub (fun x _ => (norm_matJ_mem c.u x).2) lat le_rfl fun y hy => subset_span hy
  set Λ' := c.σ⁻¹ • linearImage (lin (matJ c.u.ofLp)) X'
  have mass : gaussianMass √2 ((dual Λ' : Set (Vec (Fin (n + 1)))) \ {0}) ≤ ((1 + ε) ^ n - 1) ^ κ ^ 2 :=
    smooth.rhoSet_scale_le hε (by positivity) lat (rk_img_le sub (ker_matJ c.u)) hκ (by rwa [← mul_assoc])
  have nonneg : 0 ≤ (1 + ε) ^ n - 1 := sub_nonneg.2 (one_le_pow₀ (by linarith))
  have small := (rpow_le_self_of_le_one nonneg (by linarith) (one_le_pow₀ (n := 2) hκ)).trans hε'
  have sublattice : Λ' ≤ Λ := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine (mem_Λ _).2 ⟨v, le hv, 0, ?_⟩
    ext i
    induction i using Fin.lastCases <;> simp [lin_matJ, Conf.point, Conf.offset, real_inner_smul_left, div_eq_inv_mul]
    field_simp
  have mem : lin (matJ c.u) w ∈ linearSpan Λ' := by
    rw [linearSpan_smul (inv_ne_zero hc.σ_pos.ne'), linearSpan_linearImage]
    exact ⟨w, hw, rfl⟩
  grw [eq, inv.norm_response_le (prob ▸ (accProb_mem O T c).1) sublattice (mass.trans small) mem, mass]

/-- PAPER. P02 Section 20.4: Proposition 20.9 (b) bounds the inner products of the columns of `Jᵀ Γ(𝔠)` with the vectors
of `span X'`. -/
theorem abs_inner_col_matJ_gam_le {q : ℕ} {O : Over X k q} [NeZero q] (T : Test k m q p) (h : IsDiscreteLattice X)
    (hc : c.Valid X) (hε : 0 < ε) (hε' : (1 + ε) ^ n - 1 ≤ 1 / 2) (hκ : 1 ≤ κ) (hs : 0 < s)
    (hσ : √2 * κ * cOf c.u * s ≤ c.σ) {X' : Submodule ℤ (Vec (Fin n))} (le : X' ≤ X) (sm : IsSmooth ε s X') {w}
    (hw : w ∈ linearSpan X') (j) : |⟪(WithLp.toLp 2 (((matJ c.u)ᵀ * gam O T c).col j) : Vec (Fin n)), w⟫_ℝ| ≤
      21 * m * ((1 + ε) ^ n - 1) ^ (κ ^ 2) * ‖lin (matJ c.u) w‖ := by
  have entry : ⟪(WithLp.toLp 2 (((matJ c.u)ᵀ * gam O T c).col j) : Vec (Fin n)), w⟫_ℝ =
      lin (gam O T c) (lin (matJ c.u) w) j := by
    rw [← lin_mul, ← (isSymm_gam T hc).eq, ← transpose_transpose (matJ _), ← transpose_mul, EuclideanSpace.inner_eq_dot,
      (isSymm_gam T hc).eq, transpose_transpose]
    rfl
  exact entry ▸ (PiLp.norm_apply_le _ j).trans (norm_gam_matJ_le T h hc hε hε' hκ hs hσ le sm hw)

/-- PAPER. P02 Proposition 20.9 (c). -/
theorem abs_log_accProb_sub_le {q : ℕ} {O : Over X k q} [NeZero q] (T : Test k m q p) (h : IsDiscreteLattice X)
    (hc : c.Valid X) (hε : 0 < ε) (hε' : (1 + ε) ^ n - 1 ≤ 1 / 3) (hs : 0 < s) (hσ : s ≤ c.σ / cOf c.u)
    (sm : IsSmooth ε s X) :
    |log (accProb O T c) - log (F0 T c.rate)| ≤ 3 * m * ((1 + ε) ^ n - 1) := by
  have c0 := cOf_pos c.u
  have σ0 := hc.σ_pos
  have lat := h.isLat_linearImage (f := c.scaledJ) (c.ker_scaledJ σ0 ▸ disjoint_bot_right)
  have stretch (x) : ‖c.scaledJ x‖ ≤ c.σ⁻¹ * cOf c.u * ‖x‖ := by
    grw [LinearMap.smul_apply, norm_smul, norm_of_nonneg (inv_pos.2 σ0).le, mul_assoc, (norm_matJ_mem ..).2]
  have width : c.σ⁻¹ * cOf c.u * s ≤ 1 := by logs
  have smooth : IsSmooth ε 1 (linearImage c.scaledJ X) :=
    (sm.of_img hε hs (by positivity) h (fun x _ => stretch x) lat le_rfl fun y hy => subset_span hy).mono hε
      (by positivity) lat width
  have mass : gaussianMass 1⁻¹ ((dual (linearImage c.scaledJ X) : Set (Vec (Fin (n + 1)))) \ {0}) ≤
      (1 + ε) ^ n - 1 := by
    refine (smooth.gaussianMass_dual_le one_pos lat).trans ?_
    gcongr
    exacts [by linarith, rk_img_le h (c.ker_scaledJ σ0)]
  exact abs_log_accProb_sub_le_of_mass O h hc mass T hε'

end

section
variable (hc : c.Valid X)
include hc

/-- An expectation that is at most `4π² m · 2 𝔼‖g₁‖⁴ ≤ 19 m (n + 1)²` is at most doubled by conditioning on
acceptance. -/
private theorem integral_accLaw_le {f : EMat n → ℝ} (hf : Measurable f) (nonneg : ∀ A, 0 ≤ f A)
    (int : Integrable (fun x => f (score O c x)) (expLaw O m c))
    (le : ∫ x, f (score O c x) ∂expLaw O m c ≤ (2 * π) ^ 2 * (2 * m * ∫ x, ‖O.pt c x‖ ^ 4 ∂ptLaw O c.σ c.χ)) :
    Integrable f (accLaw O T c) ∧ ∫ A, f A ∂accLaw O T c ≤ K0 m n := by
  refine ⟨integrable_accLaw O T hf int, ?_⟩
  have pi_sq : (2 * π) ^ 2 ≤ 40 := by nlinarith [pi_lt_d2, pi_pos]
  have plain : ∫ x, f (score O c x) ∂expLaw O m c ≤ 19 * m * (n + 1) ^ 2 := by
    grw [le, pi_sq, (moments_pt O hc.σ_pos hc.χ_pos).2]
    nlinarith [show (0 : ℝ) ≤ m * (n + 1) ^ 2 by positivity]
  rw [integral_accLaw O T hf, inv_mul_le_iff₀ (accProb_pos O T c)]
  calc _ ≤ ∫ x, f (score O c x) ∂expLaw O m c := integral_mono (integrable_accept_mul O T measurable_fst int _) int
        fun x => mul_le_of_le_one_left (nonneg _) (accept_mem' ..).2
    _ ≤ 19 * m * (n + 1) ^ 2 := plain
    _ = 1 / 2 * K0 m n := by
      simp only [K0]
      push_cast
      ring
    _ ≤ _ := by grw [(accProb_mem O T c).1]

omit [NeZero q] in
private theorem integral_frob_score : Integrable (fun x => frob (score O c x) ^ 2) (expLaw O m c) ∧
    ∫ x, frob (score O c x) ^ 2 ∂expLaw O m c ≤ (2 * π) ^ 2 * (2 * m * ∫ x, ‖O.pt c x‖ ^ 4 ∂ptLaw O c.σ c.χ) := by
  have sq (x : Fin (n + 1) × Fin (n + 1)) := memLp_pt_mul O hc.σ_pos hc.χ_pos x.1 x.2
  have entry (x) := integral_sum_sub_sq_le (sq x) m
  have fourth (x : O.Y × ℝ) : ‖O.pt c x‖ ^ 4 = ∑ y : _ × _, (O.pt c x y.1 * O.pt c x y.2) ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, EuclideanSpace.real_norm_sq_eq, _root_.sq, Finset.sum_mul_sum]
    simp only [mul_pow, Fintype.sum_prod_type]
  simp only [frob_sq, ← Fintype.sum_prod_type', score_apply, mul_pow (2 * π), ← Finset.mul_sum, fourth, expLaw]
  refine ⟨(integrable_finsetSum _ fun x _ => (entry x).1).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun x _ => (entry x).1,
    integral_finsetSum _ fun x _ => (sq x).integrable_sq, Finset.mul_sum _ _ (2 * m : ℝ)]
  gcongr with x
  exact (entry x).2

omit [NeZero q] in
private theorem integral_trace_score : Integrable (fun x => (score O c x).trace ^ 2) (expLaw O m c) ∧
    ∫ x, (score O c x).trace ^ 2 ∂expLaw O m c ≤ (2 * π) ^ 2 * (2 * m * ∫ x, ‖O.pt c x‖ ^ 4 ∂ptLaw O c.σ c.χ) := by
  have sq : MemLp (fun x => ‖O.pt c x‖ ^ 2) 2 (ptLaw O c.σ c.χ) :=
    (memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))).2
      (by simpa only [← pow_mul] using (moments_pt O hc.σ_pos hc.χ_pos).1)
  obtain ⟨int, le⟩ := integral_sum_sub_sq_le sq m
  simp only [trace_score, mul_pow (2 * π), expLaw, ← pow_mul] at le ⊢
  exact ⟨int.const_mul _, (integral_const_mul ..).trans_le (by gcongr)⟩

omit hc in
/-- PAPER. P02 Proposition 20.9 (d). -/
theorem moments_accLaw {q : ℕ} {O : Over X k q} [NeZero q] (T : Test k m q p) (hc : c.Valid X) :
    (Integrable (fun A => frob A ^ 2) (accLaw O T c) ∧ ∫ A, frob A ^ 2 ∂accLaw O T c ≤ K0 m n) ∧
    Integrable (fun A : EMat n => A.trace ^ 2) (accLaw O T c) ∧ ∫ A, A.trace ^ 2 ∂accLaw O T c ≤ K0 m n :=
  ⟨integral_accLaw_le T hc (by fun_prop) (fun _ => sq_nonneg _) (integral_frob_score hc).1 (integral_frob_score hc).2,
    integral_accLaw_le T hc (by unfold trace diag; fun_prop) (fun _ => sq_nonneg _) (integral_trace_score hc).1
      (integral_trace_score hc).2⟩

theorem trace_gam : (gam O T c).trace = ∫ A, A.trace ∂accLaw O T c :=
  (map_meanMat (integrable_ofMat (integrable_entry measurable_id (moments_accLaw T hc).1.1)) (traceLinearMap _ ℝ ℝ)).2

/-- `|tr Γ(𝔠)| ≤ √K₀`, by Proposition 20.9 (d). -/
theorem abs_trace_gam_le_sqrt : |(gam O T c).trace| ≤ √(K0 m n) := by
  obtain ⟨-, int, le⟩ := moments_accLaw (O := O) T hc
  have meas : Measurable fun A : EMat n => A.trace := by unfold trace diag; fun_prop
  grw [trace_gam T hc, abs_integral_le_integral_abs,
    integral_abs_le_sqrt ((memLp_two_iff_integrable_sq meas.aestronglyMeasurable).2 int), le]

end

/-! ## Dependence on the widths -/

section
variable {α : Type} [MeasurableSpace α] {σ χ : α → ℝ} (hσ : Measurable σ) (hχ : Measurable χ) (u : Vec (Fin n))
include hσ hχ

omit [NeZero q]

private theorem measurable_latPoint {x : α → O.Y × ℝ} (hx : Measurable x) (j) :
    Measurable fun a => O.pt ⟨σ a, u, χ a⟩ (x a) j := by
  induction j using Fin.lastCases <;> simp only [Over.pt_apply, Conf.pointL_last, Conf.pointL_castSucc] <;> fun_prop

private theorem measurable_lintegral_expLaw (pos : ∀ t, 0 < σ t ∧ 0 < χ t)
    {f : α × (Fin m → O.Y × ℝ) × (Fin m → O.Y × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun t => ∫⁻ x, f (t, x) ∂expLaw O m ⟨σ t, u, χ t⟩ := by
  have point : Measurable fun t => ptLaw O (σ t) (χ t) := by
    have := measurable_latPoint (hσ.fun_comp measurable_fst) (hχ.fun_comp measurable_fst) u (O := O) measurable_snd
    rw [funext fun t => ptLaw_eq O (c := ⟨σ t, u, χ t⟩) (pos t).1 (pos t).2]
    refine measurable_tilted _ ?_
    simp only [Function.uncurry_def, EuclideanSpace.real_norm_sq_eq]
    fun_prop
  have half := measurable_measure_pi fun _ : Fin m => point
  let κ : ProbabilityTheory.Kernel α _ := ⟨fun t => expLaw O m ⟨σ t, u, χ t⟩, Measure.measurable_prod₂ half half⟩
  have : ProbabilityTheory.IsMarkovKernel κ := ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (expLaw ..))⟩
  exact hf.lintegral_kernel_prod_right' (κ := κ)

end

/-- The distribution of the score matrix of an accepting experiment depends measurably on the widths. -/
theorem measurable_accLaw {σ χ : ℝ → ℝ} (hσ : Measurable σ) (hχ : Measurable χ) (pos : ∀ t, 0 < σ t ∧ 0 < χ t)
    (u : Vec (Fin n)) : Measurable fun t => accLaw O T ⟨σ t, u, χ t⟩ := by
  have weight : Measurable fun a : ℝ × (Fin m → O.Y × ℝ) × (Fin m → O.Y × ℝ) =>
      ENNReal.ofReal (accept O T (Conf.offset ⟨σ a.1, u, χ a.1⟩) a.2.1) := by
    simp only [Conf.offset]
    fun_prop
  have matrix : Measurable fun a : ℝ × (Fin m → O.Y × ℝ) × (Fin m → O.Y × ℝ) => score O ⟨σ a.1, u, χ a.1⟩ a.2 := by
    have point {x : ℝ × (Fin m → O.Y × ℝ) × (Fin m → O.Y × ℝ) → O.Y × ℝ} (hx : Measurable x) :=
      measurable_latPoint (hσ.fun_comp measurable_fst) (hχ.fun_comp measurable_fst) u hx
    refine .of_eval fun i => .of_eval fun j => ?_
    simp only [score_apply]
    refine .const_mul (.fun_sub ?_ ?_) _ <;>
      exact Finset.measurable_fun_sum _ fun l _ => .fun_mul (point (by fun_prop) i) (point (by fun_prop) j)
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  convert (measurable_lintegral_expLaw hσ hχ u pos weight).inv.fun_mul
    (measurable_lintegral_expLaw hσ hχ u pos (weight.indicator (matrix hB))) using 2 with t
  rw [accLaw_apply O T hB, ← lintegral_indicator (measurable_score O hB), ofReal_accProb]
  rfl

/-! ## Proof of Proposition B.2, «Rounding of the parameters» -/

/-- A change of `μ` changes `ln F(𝔠_μ)` by at most `√K₀` times as much, by Proposition 20.9 (a) and (d). -/
theorem abs_log_accProb_ray_sub_le (hc : c.Valid X) (μ μ' : ℝ) :
    |log (accProb O T ⟨exp μ' * c.σ, c.u, exp μ' * c.χ⟩) - log (accProb O T ⟨exp μ * c.σ, c.u, exp μ * c.χ⟩)| ≤
      √(K0 m n) * |μ' - μ| :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun t _ => (hasDerivAt_log_accProb_ray T hc t).hasDerivWithinAt)
    (fun t _ => abs_trace_gam_le_sqrt T (hc.ray t)) convex_univ trivial trivial

/-- A change of the noise rate by a factor in `[1 - 4η, 1 + 4η]` changes `ln F₀` by at most `√m · 16 η`. -/
theorem abs_log_F0_sub_le {ς ς' η : ℝ} (hς : 0 < ς) (hη : η ≤ 2⁻¹ ^ 8)
    (h : ς' ∈ Set.Icc ((1 - 4 * η) * ς) ((1 + 4 * η) * ς)) : |log (F0 T ς') - log (F0 T ς)| ≤ √m * (16 * η) := by
  have pos : 0 < ς' := (mul_pos (by linarith) hς).trans_le h.1
  have ratio : |ς' / ς - 1| ≤ 4 * η := by logs
  have η0 : 0 ≤ η := by linarith [abs_nonneg (ς' / ς - 1)]
  calc _ ≤ |F0 T ς' - F0 T ς| / (1 / 2) := abs_log_sub_log_le one_half_pos (F0_mem T ς').1 (F0_mem T ς).1
    _ = |aT T ς' - aT T ς| := by logs [F0]
    _ ≤ √m * |log (ς' / ς)| := abs_aT_sub_le T pos hς
    _ ≤ √m * (16 * η) := by
      gcongr
      linarith [abs_log_le_two_mul ratio (by linarith)]

end QL.P02
