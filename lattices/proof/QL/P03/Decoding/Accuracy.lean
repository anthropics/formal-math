/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Decoding.Means
public import QL.P03.Finite.Points
import QL.P03.Quotient.Frame
import QL.P03.ExtrapolateWeights
import QL.Num.Logs.Basic

/-! # Paper 3, Proposition 11.4: the estimates are accurate -/

public section

namespace QL.P03

open InnerProductSpace (gramSchmidt)
open QL.Common P02 Matrix Real Alg
open scoped ENNReal

variable {n p m : ℕ} {B : Matrix (Fin n) (Fin n) ℚ} {τ2 : ℚ} {J hψ : ℕ} {ψ : Rep ℚ n}
  {ε ε' : ℚ} {D : Grid p n → PMF Bool} {g : Bool} {t : Fin ψ.k → ℚ}

/-- The probabilities of error add up. -/
private theorem askAll_prob {e : Fin m → Est n} {β : Type} [Enc β] {l} {g : _ → β} {P : β → Prop} (he : Errs ε ε')
    (hP : ∀ y, (∀ i, (meanTask p D).Good (e i, ε, ε' / m) (y i)) → ¬P (g y)) :
    ((askAll e ε ε').bind fun a => .step l (g a)).prob (meanTask p D).laws P ≤ .ofReal ε' := by
  refine (prob_mono (t := askAll e ε ε') fun y _ bad good => hP y good bad).trans
    ((prob_tab fun i => Task.prob_ask (T := meanTask p D) (q := (e i, ε, ε' / m)) (he.div i.pos)).trans ?_)
  simp only [meanTask, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul m.cast_nonneg]
  exact ENNReal.ofReal_le_ofReal (by logs [he.pos'])

private theorem half_pow_hEst_le (hε : 0 < ε) (pos : 0 < n * m * J) :
    (2⁻¹ : ℝ) ^ hEst n m J ε ≤ ε / (n * m * J) / 16 := by logs [hEst, le_two_pow_ceilLog (n * m * J / ε)]

private theorem sqrtUp_le (hm : 0 < m) : (sqrtUp m : ℝ) ≤ 2 * m :=
  mod_cast sqrtUp_le_iff.2 ⟨by omega, mod_cast by nlinarith⟩

/-- The estimate is within `ε₀/2 + ε₀/4` of the expectation of the value of the estimator, if `2^h ≥ 8/ε₀`. -/
private theorem near_mean {e : Est n} {y : ℚ} (good : (meanTask p D).Good (e, ε, ε') y) (u : e.V) (v : e.Valid p u)
    (hh : (2⁻¹ : ℝ) ^ e.h ≤ ε / 8) : |y - (e.ideal u).mean (e.ψ.acc e.B e.τ2 (accOf e.B D))| ≤ 3 / 4 * ε := by
  have estimate : |(y : ℝ) - _| ≤ ε / 2 := good
  have finite := v.isFinite.abs_sub_le (by positivity) v.data.unit v.J (e.signed_ideal u) D
  grw [abs_sub_le _ (signMean _), estimate, finite, hh]
  exact le_of_eq (by ring)

private theorem Site.accept (h : Site B τ2 J hψ ψ) : IsAcceptanceFunction (ψ.acc B τ2 (accOf B D)) :=
  (Rep.frame h.data h.bounded.valid (isAcceptOn_accOf h.data.unit D)).1.toIsAcceptanceFunction

/-- Errors of at most `ε / √m` in `m` coordinates. -/
private theorem le_of_sum_sq {x : ℝ} {a : Fin m → ℝ} (hε : 0 < ε) (hx : ∑ i, a i ^ 2 = x ^ 2)
    (h : ∀ i, |a i| ≤ ε / √m) : x ≤ ε := by
  refine le_of_sq_le_sq ?_ (by positivity)
  calc x ^ 2 = ∑ i, a i ^ 2 := hx.symm
    _ ≤ ∑ _ : Fin m, (ε / √m) ^ 2 := Finset.sum_le_sum fun i _ => sq_le_sq' (abs_le.1 (h i)).1 (abs_le.1 (h i)).2
    _ = m / m * ε ^ 2 := by
      simp [div_pow]
      ring
    _ ≤ ε ^ 2 := by grw [div_self_le_one, one_mul]

/-! ## Gradients -/

section
variable {w : Fin ψ.k → ℚ}

private theorem pt_row (h : Site B τ2 J hψ ψ) (i : Fin ψ.k) :
    ψ.pt B τ2 (ψ.gram B τ2 *ᵥ gsCoef (ψ.gram B τ2) i) = gramSchmidt ℝ (Sp.c (ψ.G B τ2)) i := by
  rw [← row_gsCoef h.posDef]
  refine congrArg (Sp.of _) (funext fun j => (RingHom.map_mulVec re ..).trans ?_)
  exact congrArg (fun v => (ψ.G B τ2 *ᵥ v) j) (funext fun l => cast_gsCoef _ i l)

private theorem row_sum (h : Site B τ2 J hψ ψ) (a : Fin ψ.k → ℚ) :
    ψ.row B τ2 (∑ i, a i • gsCoef (ψ.gram B τ2) i) = ∑ i, (a i : ℝ) • gramSchmidt ℝ (Sp.c (ψ.G B τ2)) i := by
  simp only [← row_gsCoef h.posDef, Rep.row, Sp.row, ← map_smul, ← map_sum, ← mulVec_smul,
    ← mulVec_sum]
  congr 2
  ext j
  simp [cast_gsCoef, Rep.G]

private theorem quad_single {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (i) : quad M (Pi.single i 1) = M i i := by
  simp [quad_apply]

/-- `2^(-h_ψ) ≤ ‖c̃_i‖² ≤ 2^(h_ψ)`, by (8.1) and (Bounded size). -/
private theorem Site.normSq_gs_mem (h : Site B τ2 J hψ ψ) (i) :
    ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) i‖ ^ 2 ∈ Set.Icc (2 ^ hψ)⁻¹ (2 ^ hψ) := by
  obtain ⟨⟨y, ⟨one, -⟩, attained⟩, least⟩ := Sp.isLeast_gs h.posDef i
  constructor
  · have lower := Matrix.PosSemidef.quad_nonneg h.bounded.eigen.1 y
    have long : 1 ≤ y ⬝ᵥ y :=
      le_of_eq_of_le (by simp [one]) (Finset.single_le_sum (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i))
    rw [quad_apply, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, ← quad_apply, attained,
      smul_eq_mul, sub_nonneg] at lower
    exact (le_mul_of_one_le_right (by positivity) long).trans lower
  · have unit := least (Set.mem_image_of_mem _ (x := Pi.single i 1) ⟨by simp, fun j hj => by simp [hj.ne']⟩)
    have upper := Matrix.PosSemidef.quad_nonneg h.bounded.eigen.2 (Pi.single i 1)
    rw [quad_single] at unit upper
    exact unit.trans (by simpa using upper)

private theorem Site.norm_gs_pos (h : Site B τ2 J hψ ψ) (i) : 0 < ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) i‖ :=
  norm_pos_iff.2 fun zero => (h.normSq_gs_mem i).1.not_gt (by simp [zero])

/-- The orthonormal basis `μ_i = c̃_i / ‖c̃_i‖`. -/
private theorem Site.exists_basis (h : Site B τ2 J hψ ψ) : ∃ μ : OrthonormalBasis (Fin ψ.k) ℝ (ψ.V B τ2),
    ∀ i, μ i = ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) i‖⁻¹ • gramSchmidt ℝ (Sp.c (ψ.G B τ2)) i :=
  ⟨_, fun i => InnerProductSpace.gramSchmidtOrthonormalBasis_apply (by simp [Sp.finrank_eq])
    (smul_ne_zero (inv_pos.2 (h.norm_gs_pos i)).ne' (norm_pos_iff.1 (h.norm_gs_pos i)))⟩

private theorem Site.valid_row (h : Site B τ2 J hψ ψ) (hw : ψ.Mid B τ2 w) (i) :
    (rowQuery B τ2 J hψ ψ w ε (fun i => ψ.gram B τ2 *ᵥ gsCoef (ψ.gram B τ2) i) i).Valid p 0 := by
  refine ⟨h.data, h.bounded, h.J, by simp [hEst], hw.1, hw.2, fun zero => (h.norm_gs_pos i).ne' ?_⟩
  rw [← pt_row h, show _ *ᵥ _ = _ from zero, norm_eq_zero]
  exact (map_eq_zero_iff _ (Sp.of _).injective).2 (by ext; simp)

/-- Part (a): `2^h ≥ 8/ε₀`. -/
private theorem half_pow_le_rowErr (hJ : 1 ≤ J) (hε : 0 < ε) : (2⁻¹ : ℝ) ^ hEst n 1 J ε ≤ rowErr ψ.k ε / 8 := by
  have dim_pos := ψ.pos.trans_le ψ.le
  grw [← (rowErr_mem hε ψ.pos).1]
  logs [half_pow_hEst_le (n := n) (m := 1) (J := J) hε (by positivity), ψ.pos, ψ.le]

/-- The numbers `x_i` of the proof. -/
private theorem Site.abs_scale_sub_le (h : Site B τ2 J hψ ψ) (c : ℕ) (i) :
    |dyad √(((gsSq (ψ.gram B τ2) i)⁻¹ : ℚ) : ℝ) (c + hψ) * ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) i‖ - 1| ≤ 2⁻¹ ^ c := by
  have near := abs_dyad_sub_le √(((gsSq (ψ.gram B τ2) i)⁻¹ : ℚ) : ℝ) (c + hψ)
  generalize dyad √(((gsSq (ψ.gram B τ2) i)⁻¹ : ℚ) : ℝ) _ = x at near ⊢
  rw [Rat.cast_inv, ← re_rat (gsSq _ _), ← Rep.normSq_gs h.data h.bounded.valid, sqrt_inv,
    sqrt_sq (norm_nonneg _)] at near
  have norm_le : ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) i‖ ≤ 2 ^ hψ := by logs [(h.normSq_gs_mem i).2]
  grw [← inv_mul_cancel₀ (h.norm_gs_pos i).ne', ← sub_mul, abs_mul, abs_norm, near, norm_le, half_pow_add]

/-- The numbers `y_i` of the proof are within `e/3` of `a = ⟪g_f(ζ), μ_i⟫` and at most `1` in absolute value, and
`|x_i ‖c̃_i‖ - 1| ≤ e/4`, for `e = ε/√k`; so the coordinate `y_i x_i ‖c̃_i‖` of `g` is within `e` of `a`. -/
private theorem row_err {y a x r N e : ℝ} (ha : |a| ≤ 1 / π) (hy : |y - π * a| ≤ 3 / 4 * e) (hr : |r - π| ≤ e / 16)
    (he : e ≤ 1) (hx : |x * N - 1| ≤ e / 4) : |max (-1) (min 1 (y / r)) * x * N - a| ≤ e := by
  have pos : 0 ≤ e := by linarith [abs_nonneg (r - π)]
  have one : |a| ≤ 1 := ha.trans (div_le_one_of_le₀ (by linarith [pi_gt_three]) pi_pos.le)
  have three : 3 ≤ r := by linarith [(abs_le.1 hr).1, pi_gt_d2]
  have quot : |y / r - a| ≤ e / 3 := by
    rw [show y / r - a = (y - π * a - (r - π) * a) / r by field_simp; ring, abs_div,
      abs_of_nonneg (a := r) (by linarith)]
    gcongr
    grw [abs_sub, hy, abs_mul, hr, one]
    linarith
  have clip : |max (-1) (min 1 (y / r)) - a| ≤ e / 3 := by
    simp only [abs_le, max_def, min_def] at quot one ⊢
    split_ifs <;> constructor <;> linarith [quot.1, quot.2, one.1, one.2]
  have size : |max (-1) (min 1 (y / r))| ≤ 1 := abs_le.2 ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩
  generalize max (-1) (min 1 (y / r)) = z at *
  grw [show z * x * N - a = z * (x * N - 1) + (z - a) by ring, abs_add_le, abs_mul, clip, size, hx]
  linarith

/-- Part (a): the output is within `ε` of `g_f(ζ)`, except with probability `ε'`. -/
private theorem rowEst_prob (h : Site B τ2 J hψ ψ) (hw : ψ.Mid B τ2 w) (he : Errs ε ε') :
    (rowEst B τ2 J hψ ψ w ε ε').prob (meanTask p D).laws
      (fun g => ε < ‖ψ.row B τ2 g - grd (ψ.acc B τ2 (accOf B D)) (ψ.zeta B τ2 w)‖) ≤ .ofReal ε' := by
  refine askAll_prob (e := rowQuery B τ2 J hψ ψ w ε fun i => ψ.gram B τ2 *ᵥ gsCoef (ψ.gram B τ2) i)
    (g := rowRead _ (gsCoef (ψ.gram B τ2)) (gsSq (ψ.gram B τ2))) (he.row _) fun y good => not_lt.2 ?_
  obtain ⟨μ, hμ⟩ := h.exists_basis
  refine le_of_sum_sq he.pos (μ.sum_sq_inner_right _) fun i => ?_
  have scale j : gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j = ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j‖ • μ j := by
    rw [hμ, smul_inv_smul₀ (h.norm_gs_pos j).ne']
  have prec := half_pow_le_rowErr (ψ := ψ) h.J he.pos
  have window := (rowErr_mem he.pos ψ.pos).2
  have hy := near_mean (good i) 0 (h.valid_row hw i) prec
  simp only [Est.ideal, pt_row h, ← hμ] at hy
  grw [mean_gradEst h.J h.accept (μ.orthonormal.1 i), window] at hy
  rw [rowRead, row_sum h, inner_sub_right, Finset.sum_congr rfl fun j _ => by rw [scale j, smul_smul],
    μ.orthonormal.inner_right_fintype, real_inner_comm]
  push_cast
  have small : (2⁻¹ : ℝ) ^ (hEst n 1 J ε + 1) ≤ ε / √ψ.k / 16 := by linarith [pow_succ (2⁻¹ : ℝ) (hEst n 1 J ε)]
  refine row_err ?_ hy ?_ (by logs [he.le_one, ψ.pos]) ?_
  · grw [abs_real_inner_le_norm, μ.orthonormal.1 i, mul_one, norm_grd_le h.accept]
  · grw [abs_dyad_sub_le, half_pow_le (Nat.le_add_right ..), small]
  · grw [h.abs_scale_sub_le, small]
    gcongr
    norm_num

/-- P03 Proposition 11.4, part (a): the numbers of runs and of coherent calls, in every execution, and the output,
whichever algorithm answers the calls for means (`Uses.prob_meanC_le`, `MeanQ.prob_subst`). The printed count of calls
is the case `m = k`; it is stated with the accuracy for any `m ≥ k` coordinates. (Precision): `small_rowEst`; (Time),
(Worst-case bounds): `rowEst.brisk` with `time_meanC`, `MeanQ.subst`. -/
theorem rowEst_spec (he : Errs ε ε') : (∀ m, ψ.k ≤ m → Uses (rowEst B τ2 J hψ ψ w ε ε') (rowErr m ε)
      (80 * ψ.k ^ 2 / ε ^ 2 * log (2 * ψ.k / ε')) (740 * ψ.k * √m / ε * log (2 * ψ.k / ε'))) ∧
    ∀ {p} (D : Grid p n → PMF Bool), Site B τ2 J hψ ψ → ψ.Mid B τ2 w →
      (rowEst B τ2 J hψ ψ w ε ε').prob (meanTask p D).laws
        (fun g => ε < ‖ψ.row B τ2 g - grd (ψ.acc B τ2 (accOf B D)) (ψ.zeta B τ2 w)‖) ≤ .ofReal ε' := by
  refine ⟨fun m le => ?_, fun _ h hw => rowEst_prob h hw he⟩
  have root : sqrtUp ψ.k ≤ sqrtUp m :=
    sqrtUp_le_iff.2 ((isLeast_sqrtUp m).1.imp_right (Nat.cast_le.2 le).trans)
  have finer : rowErr m ε ≤ rowErr ψ.k ε :=
    div_le_div_of_nonneg_left he.pos.le (mod_cast sqrtUp_pos _) (mod_cast root)
  have counted : Uses (rowEst B τ2 J hψ ψ w ε ε') _ _ _ :=
    .step_bind <| .step_bind (.step_bind ((Uses.askAll (he.row _) (he.row m).pos finer).step _))
  refine { (counts_rowEst he).uses with
    longest := counted.longest, calls := counted.calls.trans (ENNReal.ofReal_le_ofReal ?_) }
  exact_mod_cast ((he.row m).mul_calls_le _).trans (calls_rowErr_le he (ψ.pos.trans_le le) _)

end

/-! ## Extrapolated central differences -/

variable {w : Fin m → Fin ψ.k → ℚ}

/-- Part (b): `2^h ≥ 8/ε₀`, as `C_J ≤ 2 J`. -/
private theorem half_pow_le_tiltErr (hn : 0 < n) (hm : 0 < m) (hJ : 1 ≤ J) (he : Errs ε ε') :
    (2⁻¹ : ℝ) ^ hEst n m J ε ≤ tiltErr m J ε / 8 := by
  have small := half_pow_hEst_le he.pos (show 0 < n * m * J by positivity)
  rw [tiltErr, le_div_iff₀ (by norm_num), Rat.cast_min, le_min_iff]
  have weights : cJ J ≤ 2 * J := cJ_le_two_mul
  logs [he.pos, he.le_one, cJ_pos hJ, sqrtUp_le hm, weights]

/-- Part (b): the output is within `ε` of `Y^g(u)` or `Y^w(u)`, except with probability `ε'`. -/
private theorem tiltEst_prob (h : Site B τ2 J hψ ψ) (hw : ∀ i, ψ.Mid B τ2 (w i)) (he : Errs ε ε') {u : ψ.V B τ2}
    (ht : ∀ i, |t i - Sp.co u i| ≤ 2⁻¹ ^ hTarget n p m J hψ ε) :
    (tiltEst B τ2 J hψ ψ w g t ε ε').prob (meanTask p D).laws (fun y => ε <
      ‖toSpace y - extraVec g J (ψ.acc B τ2 (accOf B D)) (fun i => ψ.zeta B τ2 (w i)) u‖) ≤ .ofReal ε' := by
  refine askAll_prob (he.tilt h.J m) fun y good => not_lt.2 ?_
  refine le_of_sum_sq he.pos (EuclideanSpace.real_norm_sq_eq _).symm fun i => ?_
  have hC : (0 : ℝ) < cJ J := mod_cast cJ_pos h.J
  have hy := near_mean (good i) u ⟨h.data, h.bounded, h.J, by simp [hEst], (hw i).1, (hw i).2, ht⟩
    (half_pow_le_tiltErr (ψ.pos.trans_le ψ.le) i.pos h.J he)
  simp only [Est.ideal] at hy
  have size : |(y i : ℝ)| ≤ 2 := by
    have near := (abs_sub_abs_le_abs_sub ..).trans hy
    grw [(signed_extraEst g).abs_mean_le h.data.unit h.J, (he.tilt h.J m).le_one] at near
    num
  rw [mean_extraEst h.J h.accept] at hy
  have window : (tiltErr m J ε : ℝ) ≤ 2 * π * ε / (√m * cJ J) :=
    (tiltErr_mem h.J he.pos i.pos).2.trans (min_le_right ..)
  have factor := abs_factor_sub_le i.pos he.pos ((cJ J : ℝ) * (2 * π)⁻¹)
  simp only [PiLp.sub_apply, castPoint_apply, eq_ratCast, extraVec, tiltRead, Rat.cast_mul]
  generalize extra g J _ u = F at hy ⊢
  generalize dyad ((cJ J : ℝ) * (2 * π)⁻¹) _ = r at factor ⊢
  have split : y i * r - F = y i * (r - cJ J * (2 * π)⁻¹) + (y i - 2 * π * F / cJ J) * (cJ J * (2 * π)⁻¹) := by
    field
  calc _ ≤ 3 / 4 * tiltErr m J ε * cJ J / (2 * π) + ε / (4 * √m) := by
        grw [split, abs_add_le, abs_mul, abs_mul, size, factor, hy, abs_of_pos (a := cJ J * (2 * π)⁻¹) (by positivity)]
        exact le_of_eq (by ring)
    _ ≤ 3 / 4 * (2 * π * ε / (√m * cJ J)) * cJ J / (2 * π) + ε / (4 * √m) := by gcongr
    _ = ε / √m := by field

/-- P03 Proposition 11.4, part (b): the coordinates of the target `u` are given with additive error at most `2^(-h₁)`.
(Precision): `pbd_hTarget`, `hTarget_mono`, `small_tiltRead`; (Time): `tiltEst.brisk`; `calls_aeRun`. -/
theorem tiltEst_spec (h : Site B τ2 J hψ ψ) (he : Errs ε ε') : Uses (tiltEst B τ2 J hψ ψ w g t ε ε') (tiltErr m J ε)
      (40 * m ^ 2 * (1 + cJ J) ^ 2 / ε ^ 2 * log (2 * m / ε')) (520 * m * √m * (1 + cJ J) / ε * log (2 * m / ε')) ∧
    ∀ {p} (D : Grid p n → PMF Bool) {u : ψ.V B τ2}, (∀ i, ψ.Mid B τ2 (w i)) →
      (∀ i, |t i - Sp.co u i| ≤ 2⁻¹ ^ hTarget n p m J hψ ε) →
        (tiltEst B τ2 J hψ ψ w g t ε ε').prob (meanTask p D).laws (fun y => ε <
          ‖toSpace y - extraVec g J (ψ.acc B τ2 (accOf B D)) (fun i => ψ.zeta B τ2 (w i)) u‖) ≤ .ofReal ε' :=
  ⟨(counts_tiltEst h.J he).uses, fun _ _ hw ht => tiltEst_prob h hw he ht⟩

end QL.P03
