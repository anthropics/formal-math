/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Levels.Coupling
import QL.Prob.Measure.Kernel
import QL.P02.Decoder.Decode
public import QL.P03.Quotient.Accept
import QL.P03.Levels.Perturb
import QL.Num.Logs.Basic
import QL.LinAlg.Form.Rational
import QL.Prob.Measure.Interval

/-! # Paper 3, Appendix B.2: the advantages (16.1) of the distinguishers with random bits -/

public section

namespace QL.P03

open P02 Draw Alg Euclid Matrix MeasureTheory Real
open scoped InnerProductSpace

variable {n n₁ k k' m q p₀ p : ℕ} {ε₁ τ : ℝ}

/-! ## The point `P̂` and the vector `P'` -/

private theorem approx_cellPt {B : QMat n} (hτ : 0 < τ) (hε : ε₁ ≤ 1) (hp : Prec B τ k m p₀ p ε₁) (y : Grid p n) :
    Approx (cellPt B p y) (cellLaw (matR B) p y) (fun a b => ‖b - toSpace a‖ ≤ 2⁻¹ ^ p * (τ / 10)) 0 := by
  have diam : 2⁻¹ ^ p * ∑ j, ‖toSpace (B.col j)‖ ≤ τ / 10 := by
    logs [hp.cell.trans (div_le_div_of_nonneg_right hε (by norm_num))]
  have unit : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := ⟨by simp⟩
  let point (u : Fin n → ℝ) : Vec (Fin n) := WithLp.toLp 2 (matR B *ᵥ fun i => ((y i).val + u i - 1 / 2) / 2 ^ p)
  have hpoint : Measurable point := Continuous.measurable (by fun_prop)
  have bits := approx_tab le_rfl fun _ : Fin n => approx_bits p
  rw [mul_zero] at bits
  refine (bits.step _ fun a b h => ?_).map_right ⟨hpoint, rfl⟩ fun _ _ => id
  have cast : toSpace (B *ᵥ fun i => ((y i).val + (a i : ℚ) / 2 ^ p - 1 / 2) / 2 ^ p) =
      point fun i => a i / 2 ^ p := by
    ext i
    simp [point, toSpace, toSpace, mulVec, dotProduct, -ZMod.natCast_val]
  grw [cast, ← WithLp.toLp_sub, ← mulVec_sub, ← diam, ← mul_assoc]
  refine norm_mulVec_le fun j => ?_
  rw [Pi.sub_apply, ← sub_div, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub, abs_div,
    abs_of_pos (a := (2 : ℝ) ^ p) (by positivity), div_eq_mul_inv, ← inv_pow]
  gcongr
  exact h j

private theorem abs_sub_sqrtBelow {a : ℚ} (ha : 0 < a) {c : ℝ} (hc : 0 < c) (e : c ^ 2 = a) :
    |sqrtBelow p a - c| ≤ 2⁻¹ ^ p * c := by
  simpa [← e, sqrt_sq hc.le, div_eq_inv_mul] using (abs_sqrtBelow_sub p ha.le).1

/-- The map `Mᵀ`. -/
private noncomputable def mapM (ub : QVec n) (p : ℕ) : Vec (Fin (n + 1)) →ₗ[ℝ] Ext (Vec (Fin n)) :=
  (toExt n).toLinearEquiv.toLinearMap ∘ₗ lin (matR (chol (sigmaQ ub) p)ᵀ)

section
variable {ub : QVec n}

private theorem norm_adjoint_mapM (g : Vec (Fin (n + 1))) : ‖LinearMap.adjoint (mapM ub p) (toExt n g)‖ ^ 2 =
    quad (matR ((chol (sigmaQ ub) p)ᵀ * chol (sigmaQ ub) p)) g.ofLp := by
  have adjoint : LinearMap.adjoint (mapM ub p) (toExt n g) = WithLp.toLp 2 (matR (chol (sigmaQ ub) p) *ᵥ g.ofLp) := by
    refine ext_inner_left ℝ fun v => ?_
    rw [LinearMap.adjoint_inner_right]
    refine ((toExt n).inner_map_map _ g).trans ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_mulVec, transpose_map, vecMul_transpose, matR]
  rw [adjoint, matR, matR, Matrix.map_mul, quad_apply, ← mulVec_mulVec, transpose_map, dotProduct_mulVec,
    vecMul_transpose, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

private theorem quad_le_of_posSemidef {A B : QMat n} {c : ℚ} (h : (A - c • B).PosSemidef) (g : Fin n → ℝ) :
    c * quad (matR B) g ≤ quad (matR A) g := by
  have nonneg := Matrix.PosSemidef.quad_nonneg (Matrix.posSemidef_map_ratCast_iff.2 h) g
  have cast : (A - c • B).map (↑) = matR A - (c : ℝ) • matR B := by
    ext
    simp
  simpa [cast, quad_apply, sub_mulVec, smul_mulVec] using nonneg

variable (hu : P02.normSq ub ≤ 1)
include hu

/-- `(1 - 2^(-p)) Σ' ⪯ Mᵀ M ⪯ Σ'`, by Lemma B.1. -/
private theorem norm_adjoint_mapM_mem (hp : 1 ≤ p) (G : Ext (Vec (Fin n))) :
    ‖LinearMap.adjoint (mapM ub p) G‖ ^ 2 ∈
      Set.Icc ((1 - 2⁻¹ ^ p) * ⟪sigma' (toSpace ub) G, G⟫_ℝ) ⟪sigma' (toSpace ub) G, G⟫_ℝ := by
  obtain ⟨g, rfl⟩ := (toExt n).surjective G
  obtain ⟨lower, upper⟩ := chol_spec (posDef_sigmaQ hu) hp
  rw [← one_smul ℚ (_ * _)] at upper
  rw [norm_adjoint_mapM, inner_sigma'_toExt]
  exact ⟨by simpa using quad_le_of_posSemidef lower g.ofLp, by simpa using quad_le_of_posSemidef upper g.ofLp⟩

private theorem norm_mapM_le (hp : 1 ≤ p) (v) : ‖mapM ub p v‖ ≤ ‖v‖ := by
  have adjoint (G) : ‖LinearMap.adjoint (mapM ub p) G‖ ≤ ‖G‖ := by
    refine le_of_sq_le_sq ((norm_adjoint_mapM_mem hu hp G).2.trans ?_) (norm_nonneg _)
    simp only [inner_sigma', real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖G.fst‖, sq_nonneg ‖G.fst - G.snd • toSpace ub‖]
  have sq : ‖mapM ub p v‖ * ‖mapM ub p v‖ ≤ ‖v‖ * ‖mapM ub p v‖ := by
    grw [← real_inner_self_eq_norm_mul_norm, ← LinearMap.adjoint_inner_right, real_inner_le_norm, adjoint]
  obtain zero | pos := (norm_nonneg (mapM ub p v)).eq_or_lt
  · exact zero.ge.trans (norm_nonneg v)
  · exact le_of_mul_le_mul_right sq pos

open Operator in
/-- P03 Appendix B.2: the distribution of `Mᵀ x'` is within `C n 2^(-p)` of that of `P'`. -/
private theorem tv_mapM_le (hp : 1 ≤ p) :
    ((gaussianMeasure (Vec (Fin (n + 1))) 1).map (mapM ub p)).totalVariation
      (normal (sigma' (toSpace ub)).toContinuousLinearMap) ≤
      (n + 1) * 2⁻¹ ^ p := by
  let M := (mapM ub p).toContinuousLinearMap
  have pos : IsPositiveDefinite (sigma' (toSpace ub)).toContinuousLinearMap :=
    .of_qf (isPositive_sigma' (norm_vecR_le_one hu)).isSymmetric fun G hG =>
      (inner_sigma'_pos (norm_vecR_le_one hu) hG).trans_eq (congrFun (qf_sigma' _) G).symm
  have symm : (M ∘L M.adjoint).IsSymmetric := (ContinuousLinearMap.isPositive_self_comp_adjoint M).isSymmetric
  have form (G) : qf (M ∘L M.adjoint) G = ‖LinearMap.adjoint (mapM ub p) G‖ ^ 2 :=
    (M.adjoint_inner_left ..).symm.trans (real_inner_self_eq_norm_sq _)
  have lower : (1 - 2⁻¹ ^ p : ℝ) • (sigma' (toSpace ub)).toContinuousLinearMap ≤ M ∘L M.adjoint :=
    (le_iff_of_symm (smul_symm pos.symm _) symm).2 fun G => by
      simpa only [qf_smul, qf_sigma', form] using (norm_adjoint_mapM_mem hu hp G).1
  have upper : M ∘L M.adjoint ≤ (sigma' (toSpace ub)).toContinuousLinearMap :=
    (le_iff_of_symm symm pos.symm).2 fun G => by simpa only [qf_sigma', form] using (norm_adjoint_mapM_mem hu hp G).2
  have small : (2⁻¹ : ℝ) ^ p < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  grw [show Measure.map (mapM ub p) _ = _ from (normal_comp_adjoint M).symm, tv_normal_le pos
    (by positivity) small lower upper,
    ← (toExt n).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin, Nat.cast_succ]

end

/-- P03 Appendix B.2: a sample from `ν_1` on `ℝ^n`; the entries are drawn with `p + ⌈lg n⌉` for `p`. -/
private theorem approx_gaussVec (hp : 8 ≤ p) : Approx (tab fun _ : Fin n => cont (p + Nat.clog 2 n))
    (gaussianMeasure (Vec (Fin n)) 1) (fun x v => ‖v - toSpace x‖ ≤ 2⁻¹ ^ p / √n) (2⁻¹ ^ p) := by
  have small : (n : ℝ) * 2⁻¹ ^ (p + Nat.clog 2 n) ≤ 2⁻¹ ^ p := by logs
  have toLp : MeasurePreserving (WithLp.toLp 2) (Measure.pi fun _ : Fin n => gaussianMeasure ℝ 1)
      (gaussianMeasure (Vec _) 1) :=
    ⟨WithLp.measurable_toLp .., by simp only [gaussianMeasure_eq_pi, gaussianMeasure_real]⟩
  have coords := approx_tab (by positivity) fun _ : Fin n => approx_cont_one (hp.trans (p.le_add_right (Nat.clog 2 n)))
  refine (coords.map_right toLp fun x x' h => ?_).le small
  have squares : ∑ i, ‖x' i - x i‖ ^ 2 ≤ n * (2⁻¹ ^ (p + Nat.clog 2 n)) ^ 2 := by
    grw [Finset.sum_le_card_nsmul _ _ _ fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2, Finset.card_fin,
      nsmul_eq_mul]
  calc _ = √(∑ i, ‖x' i - x i‖ ^ 2) := EuclideanSpace.norm_eq _
    _ ≤ √(n * (2⁻¹ ^ (p + Nat.clog 2 n)) ^ 2) := sqrt_le_sqrt squares
    _ ≤ _ := by logs

private theorem approx_normal {ub : QVec n} (hu : P02.normSq ub ≤ 1) (hp : 8 ≤ p) :
    Approx (tab fun _ : Fin (n + 1) => cont (p + Nat.clog 2 (n + 1)))
    (normal (sigma' (toSpace ub)).toContinuousLinearMap)
      (fun x G => ‖G - toExt n (toSpace ((chol (sigmaQ ub) p)ᵀ *ᵥ x))‖ ≤ 2⁻¹ ^ p / √(n + 1)) ((n + 2) * 2⁻¹ ^ p) := by
  have one : 1 ≤ p := by omega
  have hM : Measurable (mapM ub p) := (mapM ub p).continuous_of_finiteDimensional.measurable
  refine (((approx_gaussVec hp).map_right ⟨hM, rfl⟩ fun x v h => ?_).of_tv (by positivity) (tv_mapM_le hu one)).le
    (le_of_eq (by ring))
  rw [vecR_mulVec, ← Nat.cast_succ]
  exact (congrArg _ (map_sub (mapM ub p) ..).symm).trans_le ((norm_mapM_le hu one _).trans h)

/-! ## The point `G` -/

/-- P03 Appendix B.2, for Lemma 16.2 (a): `G` is replaced by a rational vector within distance `2^(-p)`, if `P` is the
rational point of the cell. -/
theorem approx_pointEmb (hp : 8 ≤ p) {P : QVec (n + 1)} {z} (near : ‖z - toSpace P‖ ≤ 2⁻¹ ^ p / 10) :
    Approx (cont p) (gaussianMeasure ℝ (1 / √2)) (fun r r' => ‖toExt n z + WithLp.toLp 2 (0, r') -
      toExt n (toSpace (P + Pi.single (.last n) (sqrtBelow p (1 / 2) * r)))‖ ≤ 2⁻¹ ^ p) (3 * 2⁻¹ ^ p) := by
  have pos : 0 < 1 / √2 := by positivity
  have le : 1 / √2 ≤ 0.75 := by logs
  have sq : (1 / √2) ^ 2 = (1 / 2 : ℚ) := by logs
  have last (a : ℚ) : toExt n (toSpace (Pi.single (.last n) a)) = WithLp.toLp 2 (0, (a : ℝ)) :=
    WithLp.ofLp_injective 2 (Prod.ext (by ext; simp [Fin.init, Fin.castSucc_ne_last]) (by simp))
  refine (approx_cont hp pos (abs_sub_sqrtBelow one_half_pos pos sq)).mono (fun r r' hr => ?_) le_rfl
  grw [map_add toSpace, map_add, last, add_sub_add_comm, norm_add_le, ← map_sub, LinearIsometryEquiv.norm_map, near,
    ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, WithLp.norm_toLp_snd, Real.norm_eq_abs, Rat.cast_mul, hr, le]
  linarith [pow_pos (inv_pos.2 (two_pos (α := ℝ))) p]

/-- P03 Appendix B.2, for Lemma 16.2 (b); the error includes that of the distribution of `P'`. -/
theorem approx_pointTorus (hp : 8 ≤ p) {σ : ℚ} (hσ : (0 : ℝ) < σ) {ub c : QVec n} (hu : P02.normSq ub ≤ 1) {z}
    (near : ‖z - toSpace c‖ ≤ 2⁻¹ ^ p * (σ / 2 / 10)) :
    Approx (tab fun _ : Fin (n + 1) => cont (p + Nat.clog 2 (n + 1)))
    (normal (sigma' (toSpace ub)).toContinuousLinearMap)
      (fun x P' => ‖(σ : ℝ)⁻¹ • mapJ (toSpace ub) z + P' -
        toExt n (toSpace (σ⁻¹ • matJ ub *ᵥ c + (chol (sigmaQ ub) p)ᵀ *ᵥ x))‖ ≤ 2⁻¹ ^ p) ((n + 2) * 2⁻¹ ^ p) := by
  have unit : ‖toSpace ub‖ ≤ 1 := norm_vecR_le_one hu
  have cast : toExt n (toSpace (matJ ub *ᵥ c)) = mapJ (toSpace ub) (toSpace c) := by
    rw [vecR_mulVec, ← toExt_matJ]
    rfl
  have norm_J (v) : ‖mapJ (toSpace ub) v‖ ≤ 2 * ‖v‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    grw [norm_mapJ_sq_le, unit]
    linarith [sq_nonneg ‖v‖]
  refine (approx_normal hu hp).mono (fun x G hx => ?_) le_rfl
  grw [map_add toSpace, toSpace_smul, map_add, map_smul, cast, Rat.cast_inv, add_sub_add_comm, ← smul_sub,
    ← map_sub, norm_add_le,
    norm_smul, norm_inv, Real.norm_of_nonneg hσ.le, norm_J, hx]
  obtain rfl | hn := n.eq_zero_or_pos
  · simp [Subsingleton.elim z (toSpace c)]
  · have root : 1.4 ≤ √(n + 1) := by logs
    grw [near, ← root]
    field_simp
    norm_num

/-! ## The advantages -/

/-- A bound for the error in one pair, apart from that of the uniform elements of `ℤ_q`. -/
private noncomputable def pairErr (n₁ p₀ p : ℕ) : ℝ := (n₁ + 16 * 2 ^ p₀) * 2⁻¹ ^ p

private theorem le_pairErr {b : ℝ} (le : b ≤ 16) : b * 2 ^ p₀ * 2⁻¹ ^ p ≤ pairErr n₁ p₀ p := by
  grw [le, pairErr, ← n₁.cast_nonneg, zero_add]

/-- The errors in the cell, in the `m` pairs (twice) and in the coins add up to at most `ε₁`. -/
private theorem Prec.errors_le {B₁ : QMat n₁} (hp : Prec B₁ τ k m p₀ p ε₁) (hm : 1 ≤ m) :
    ε₁ / 10 + 2 * (m * pairErr n₁ p₀ p + ((m + 1) * k + 1) * 2⁻¹ ^ p) ≤ ε₁ := by
  have eight : (8 : ℝ) ≤ p := mod_cast hp.eight
  have one : (1 : ℝ) ≤ m := mod_cast hm
  have digits : (1 : ℝ) ≤ 2 ^ p₀ := one_le_pow₀ one_le_two
  have pairs : (n₁ + 16 * 2 ^ p₀ : ℝ) ≤ 2 * (n₁ + k + p) * 2 ^ p₀ := by
    nlinarith [n₁.cast_nonneg (α := ℝ), k.cast_nonneg (α := ℝ)]
  have coins : ((m + 1) * k + 1 : ℝ) ≤ 2 * m * (n₁ + k + p) * 2 ^ p₀ := by
    grw [← digits]
    nlinarith [n₁.cast_nonneg (α := ℝ), k.cast_nonneg (α := ℝ)]
  have nonneg : (0 : ℝ) ≤ m * (n₁ + k + p) * 2 ^ p₀ * 2⁻¹ ^ p := by positivity
  grw [coins, pairErr, pairs]
  linarith [hp.digits]

variable [NeZero q] (T : Common.RandomFunction (Query k m q p₀) fun _ => Bool)

/-- From the pairs to the advantage. -/
private theorem abs_gridAdv_hybQ_sub_le {B₁ : QMat n₁} (hB : IsUnit B₁.det) (hm : 1 ≤ m) (hτ : 0 < τ) (hε : ε₁ ≤ 1)
    (hk : k' ≤ k) (hp : Prec B₁ τ k m p₀ p ε₁) {t₁ t₃ : Alg coinSig (PairQ k' q)}
    {t₂ : QVec n₁ → Alg coinSig (PairQ k' q)}
    {κ₁ κ₃ : Measure (P02.Pair k' q)} [IsProbabilityMeasure κ₁] [IsProbabilityMeasure κ₃]
    {K : Vec (Fin n₁) → Measure (P02.Pair k' q)} (hK : Measurable K) [∀ z, IsProbabilityMeasure (K z)]
    (per : Periodic (latM (matR B₁)) K) (h₁ : Close p₀ t₁ κ₁ (pairErr n₁ p₀ p))
    (h₂ : ∀ P z, ‖z - toSpace P‖ ≤ 2⁻¹ ^ p * (τ / 10) → Close p₀ (t₂ P) (K z) (pairErr n₁ p₀ p))
    (h₃ : Close p₀ t₃ κ₃ (pairErr n₁ p₀ p + k' * 2⁻¹ ^ p)) {μ : Grid p n₁ → PMF (Query k m q p₀)}
    (hμ : ∀ y, (hybQ k m p₀ p t₁ ((cellPt B₁ p y).bind t₂) t₃).Dist .fair (μ y)) :
    |gridAdv (matR B₁) p (fun y => T.accepts (μ y)) τ - adv (latM (matR B₁)) (fun z => accHyb T κ₁ (K z) κ₃) τ| ≤
      ε₁ := by
  have acc : IsAcceptOn (latM (matR B₁)) fun z => accHyb T κ₁ (K z) κ₃ :=
    ⟨isAccept_accHyb T _ _ hK, fun y hy z => by rw [per y hy]⟩
  have nonneg : 0 ≤ pairErr n₁ p₀ p := by
    unfold pairErr
    positivity
  have cells (y) : |T.accepts (μ y) - ∫ z, accHyb T κ₁ (K z) κ₃ ∂cellLaw (matR B₁) p y| ≤
      m * pairErr n₁ p₀ p + ((m + 1) * k + 1) * 2⁻¹ ^ p := by
    have more : pairErr n₁ p₀ p ≤ pairErr n₁ p₀ p + k' * 2⁻¹ ^ p := le_add_of_nonneg_right (by positivity)
    have inst := Measure.isProbabilityMeasure_bind_of_measurable (μ := cellLaw (matR B₁) p y) hK
    have challenge : Close p₀ ((cellPt B₁ p y).bind t₂) ((cellLaw (matR B₁) p y).bind K) (0 + pairErr n₁ p₀ p) :=
      fun c => (approx_cellPt hτ hε hp y).bind_kernel upper_fair le_rfl nonneg hK fun P z h => h₂ P z h c
    rw [integral_accHyb T κ₁ κ₃ hK]
    exact abs_accepts_hybQ_sub_le nonneg (h₁.mono more) (challenge.mono (by rwa [zero_add])) h₃ hk hm (hμ y) T
  exact (abs_gridAdv_sub_le (isUnit_det_map (Rat.castHom ℝ) hB) acc hτ cells).trans
    ((add_le_add_left hp.cell _).trans (hp.errors_le hm))

variable {B : QMat n} {O : Over (latM (matR B)) k q} {Y : List (QVec n)} {lab : QVec n → Fin O.k' → ZMod q} {σ χ : ℚ}

/-- P03 Appendix B.2, for Lemma 16.2 (a). -/
theorem OverBy.close_chEmbQ (h : OverBy B O Y lab σ χ ε₁) (hp : 8 ≤ p) (x : QVec n) {P : QVec (n + 1)} {z}
    (near : ‖z - toSpace P‖ ≤ 2⁻¹ ^ p / 10) :
    Close p₀ (chEmbQ Y lab σ χ p (drawData Y σ) x P) (chEmb O σ χ (toSpace x) (toExt n z))
    (16 * 2 ^ p₀ * 2⁻¹ ^ p) := by
  suffices unmarked : Close p₀ ((cont p).bind fun r => pairAtQ Y lab σ χ p (drawData Y σ) x
    (P + Pi.single (.last n) (sqrtBelow p (1 / 2) * r))) _ _ from fun c => unmarked c
  refine (h.close_pairAtQ hp x (by fun_prop) (by positivity) (by positivity) (dens_chEmb O h.toSmooth.χ_pos _ _)
    (approx_pointEmb hp near)).mono ?_
  calc _ = (4 + 2 * π + 5 * 2 ^ p₀) * 2⁻¹ ^ p := by ring
    _ ≤ 16 * 2 ^ p₀ * 2⁻¹ ^ p := by gcongr; num

/-- P03 Appendix B.2, for Lemma 16.2 (b); `n 2^(-p)` is the error of the distribution of `P'`. -/
theorem OverBy.close_chTorusQ (h : OverBy B O Y lab σ χ ε₁) (hp : 8 ≤ p) {ub c : QVec n} (hu : P02.normSq ub ≤ 1) {z}
    (near : ‖z - toSpace c‖ ≤ 2⁻¹ ^ p * (σ / 2 / 10)) :
    Close p₀ (chTorusQ Y lab σ χ p (drawData Y σ) ub ((χ / σ) • ub) c) (chTorus O σ χ (toSpace ub) z)
      ((n + 16 * 2 ^ p₀) * 2⁻¹ ^ p) := by
  obtain ⟨-, hσ, hχ, -⟩ := h.toSmooth
  have dens : Dens (chTorus O σ χ (toSpace ub) z) (1 + √2 / χ) := dens_chTorus O hχ (norm_vecR_le_one hu) z
  rw [chTorus, ← Rat.cast_div, ← toSpace_smul] at dens ⊢
  suffices unmarked : Close p₀ ((Alg.tab fun _ : Fin (n + 1) => cont (p + Nat.clog 2 (n + 1))).bind fun x =>
    pairAtQ Y lab σ χ p (drawData Y σ) ((χ / σ) • ub) (σ⁻¹ • matJ ub *ᵥ c + (chol (sigmaQ ub) p)ᵀ *ᵥ x)) _ _ from
      fun c f g hg h1 hf => (wp_cholText_bind (posDef_sigmaQ hu) f).trans_le (unmarked c f g hg h1 hf)
  refine (h.close_pairAtQ hp _ (by fun_prop) (by positivity) (by positivity) dens
    (approx_pointTorus hp hσ hu near)).mono ?_
  calc _ = (n + (3 + 2 * π + 5 * 2 ^ p₀)) * 2⁻¹ ^ p := by ring
    _ ≤ (n + 16 * 2 ^ p₀) * 2⁻¹ ^ p := by gcongr; num

variable {lab : QVec n → Fin k' → ZMod q} (h : OverBy B O Y lab σ χ ε₁) (hm : 1 ≤ m)
include h hm

/-- P03 Equation 16.1, first line, for the circuit `𝒟_(x,χ)`. -/
theorem OverBy.adv_inEmb {x : QVec n} (hp : Prec (lamBasis B σ χ x) (1 / √2) k m p₀ p ε₁)
    {μ : _ → PMF _} (hμ : ∀ y, (inEmb Y lab σ χ p k m p₀ B x y).Dist .fair (μ y)) {ub : Vec (Fin n)}
    (hx : toSpace x - ((χ : ℝ) / σ) • ub ∈ dual (latM (matR B))) :
    |gridAdv (matR (lamBasis B σ χ x)) p (fun y => T.accepts (μ y)) (1 / √2) - |aBar T O σ χ ub - aTop T| / m| ≤
      5 * ε₁ := by
  obtain rfl := h.rank
  obtain ⟨spans, hσ, hχ, ε_pos, ε_lt, -⟩ := h.toSmooth
  have det : IsUnit (lamBasis B σ χ x).det := isUnit_det_lamBasis h.det h.wide.pos h.χ_pos
  have before : Close p₀ _ (O.pairLaw (toSpace x) σ χ) (pairErr (n + 1) p₀ p) :=
    (h.close_pairQ hp.eight x).mono (le_pairErr (by norm_num))
  have challenge (P z) (near : ‖z - toSpace P‖ ≤ 2⁻¹ ^ p * (1 / √2 / 10)) :
      Close p₀ (chEmbQ Y lab σ χ p (drawData Y σ) x P) (chEmb O σ χ (toSpace x) (toExt n z))
        (pairErr (n + 1) p₀ p) := by
    grw [← one_le_sqrt.2 one_le_two, div_one, mul_one_div] at near
    exact (h.close_chEmbQ hp.eight x near).mono (le_pairErr le_rfl)
  have after : Close p₀ (unifPairQ O.k' q p) (unifPair O.k' q) (pairErr (n + 1) p₀ p + O.k' * 2⁻¹ ^ p) :=
    close_unifPairQ.mono (add_le_add_left (le_pairErr (by norm_num)) _)
  have per : Periodic (latM (matR (lamBasis B σ χ x))) fun z => chEmb O σ χ (toSpace x) (toExt n z) :=
    fun y hy z => by
    simp only [map_add, (h.toSmooth.challenge_emb _).1 _ (toExt_mem_lamOf.2 hy) _]
  have bits := abs_gridAdv_hybQ_sub_le T det hm (by positivity) ε_lt.le O.k'_le hp
    ((measurable_chEmb O).fun_comp (toExt n).continuous.measurable) per before challenge after hμ
  have reals := adv_accEmb T h.toSmooth hx
  rw [← (adv_comp (isFullRankLattice_latM (isUnit_det_map (Rat.castHom ℝ) det).ne_zero) (spans_lamOf spans hσ hχ _)
    (toExt n)
    (fun _ => toExt_mem_lamOf.2)
    (isAcceptOn_accEmb T O hσ hχ) _).2] at reals
  exact (abs_sub_le ..).trans ((add_le_add bits reals).trans (by linarith))

/-- P03 Equation 16.1, second line, for the circuit `𝒟'_(ū,χ)`. -/
theorem OverBy.adv_inTorus {ub : QVec n} (hu : P02.normSq ub ≤ 1) (hp : Prec B (σ / 2) k m p₀ p ε₁)
    {μ : _ → PMF _} (hμ : ∀ y, (inTorus Y lab σ χ p k m p₀ B ub y).Dist .fair (μ y)) :
    |gridAdv (matR B) p (fun y => T.accepts (μ y)) (σ / 2) -
      |aBar T O σ χ (toSpace ub) - aT T (χ * √(1 + ‖toSpace ub‖ ^ 2))| / m| ≤ 5 * ε₁ := by
  obtain rfl := h.rank
  obtain ⟨-, hσ, hχ, -, ε_lt, -⟩ := h.toSmooth
  have unit : ‖toSpace ub‖ ≤ 1 := norm_vecR_le_one hu
  have pos : 0 < χ * √(1 + ‖toSpace ub‖ ^ 2) := by positivity
  have sq : (χ * √(1 + ‖toSpace ub‖ ^ 2)) ^ 2 = (χ ^ 2 * (1 + P02.normSq ub) : ℚ) := by
    logs [norm_vecR_sq ub]
  have le_two : χ * √(1 + ‖toSpace ub‖ ^ 2) ≤ 2 := by logs [h.χ_le]
  have before : Close p₀ (pairQ Y lab χ p (drawData Y σ) ((χ / σ) • ub))
      (O.pairLaw (((χ : ℝ) / σ) • toSpace ub) σ χ) (pairErr n p₀ p) := by
    rw [← Rat.cast_div, ← toSpace_smul]
    exact (h.close_pairQ hp.eight _).mono (le_pairErr (by norm_num))
  have width := abs_sub_sqrtBelow (p := p) (Rat.cast_pos.1 ((pow_pos pos 2).trans_eq sq)) pos sq
  have after := (close_sampleQ (k := O.k') (q := q) hp.eight pos le_two width).mono
    (add_le_add_left (le_pairErr (n₁ := n) (p₀ := p₀) (by norm_num)) _)
  have bits := abs_gridAdv_hybQ_sub_le T h.det hm (half_pos hσ) ε_lt.le O.k'_le hp (measurable_chTorus O)
    (h.toSmooth.challenge_torus unit).1 before (fun _ _ => h.close_chTorusQ hp.eight hu) after hμ
  exact (abs_sub_le ..).trans ((add_le_add bits (adv_accTorus T h.toSmooth unit)).trans_eq (by ring))

end QL.P03
