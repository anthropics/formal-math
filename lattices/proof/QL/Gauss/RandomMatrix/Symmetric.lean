/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.CStarAlgebra.Matrix
import QL.Analysis.Matrix.Spectral
import QL.Gauss.Process.Gordon
import QL.Gauss.Inequality.Concentration
import QL.Gauss.Continuous.Std
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Distributions.Gaussian.Fernique
import QL.Analysis.Metric.Supremum
public import PaperDetails.Common.Gram

/-! # The norm of a symmetric Gaussian matrix ([BvH16], proof of Lemma 2.2)

Slepian's lemma bounds the mean of the largest eigenvalue, and Gaussian concentration gives the tail. -/

namespace QL

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

variable {r : ℕ}

local notation "𝔼" => EuclideanSpace ℝ

/-- The matrix `v vᵀ`. -/
private abbrev outer (v : 𝔼 (Fin r)) : 𝔼 (Fin r × Fin r) := matVec (Matrix.vecMulVec v v)

/-- The index of the variable `⟪v, Y v⟫`, where `Y` has the entry `G s(i, j)` at the place `(i, j)`. -/
private def square (v : 𝔼 (Fin r)) : 𝔼 (Sym2 (Fin r)) :=
  WithLp.toLp 2 fun e => ∑ p : Fin r × Fin r with s(p.1, p.2) = e, outer v p

private theorem inner_square (v : 𝔼 (Fin r)) (G : 𝔼 (Sym2 (Fin r))) :
    ⟪square v, G⟫ = quad (Matrix.of fun i j => G s(i, j)) v := by
  calc ⟪square v, G⟫ = ∑ e, ∑ p : Fin r × Fin r with s(p.1, p.2) = e, G s(p.1, p.2) * outer v p := by
        simp only [square, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
    _ = _ := by
        simp only [Finset.sum_fiberwise, Fintype.sum_prod_type, matVec_apply, Matrix.vecMulVec_apply, quad_apply,
          dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A variable occurs at two places at most. -/
private theorem sum_sq_fold_le (M : Fin r × Fin r → ℝ) :
    ∑ e, (∑ p : Fin r × Fin r with s(p.1, p.2) = e, M p) ^ 2 ≤ 2 * ∑ p, M p ^ 2 := by
  rw [← Finset.sum_fiberwise Finset.univ fun p : Fin r × Fin r => s(p.1, p.2), Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => sq_sum_le_card_mul_sum_sq.trans ?_
  induction e using Sym2.ind with | _ i j =>
  have places : Finset.univ.filter (fun p : Fin r × Fin r => s(p.1, p.2) = s(i, j)) ⊆ {(i, j), (j, i)} := by
    simp [Finset.subset_iff]
  gcongr
  exact_mod_cast (Finset.card_le_card places).trans Finset.card_le_two

private theorem norm_square_le {v : 𝔼 (Fin r)} (hv : ‖v‖ = 1) : ‖square v‖ ≤ √2 := by
  refine le_sqrt_of_sq_le ?_
  calc ‖square v‖ ^ 2 ≤ 2 * ‖outer v‖ ^ 2 := by
        simpa only [EuclideanSpace.real_norm_sq_eq, square] using sum_sq_fold_le (outer v)
    _ = 2 := by simp [Matrix.frob_vecMulVec, hv]

/-- The natural distance of the process `⟪v, Y v⟫` is at most that of `2 ⟪v, g⟫`. -/
private theorem norm_square_sub_le {v w : 𝔼 (Fin r)} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖square v - square w‖ ≤ 2 * ‖v - w‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  calc ‖square v - square w‖ ^ 2 ≤ 2 * ‖outer v - outer w‖ ^ 2 := by
        simpa only [EuclideanSpace.real_norm_sq_eq, square, PiLp.sub_apply, Finset.sum_sub_distrib] using
          sum_sq_fold_le fun p => outer v p - outer w p
    _ = 4 * (1 - ⟪v, w⟫ ^ 2) := by
        simp only [norm_sub_sq_real, Matrix.inner_vecMulVec_vecMulVec, Matrix.frob_vecMulVec, hv, hw]
        ring
    _ ≤ 8 * (1 - ⟪v, w⟫) := by nlinarith [sq_nonneg (1 - ⟪v, w⟫)]
    _ = (2 * ‖v - w‖) ^ 2 := by
        rw [mul_pow, norm_sub_sq_real, hv, hw]
        ring

/-- `λ₊ = sup ⟪v, Y v⟫`. -/
private noncomputable def top (G : 𝔼 (Sym2 (Fin r))) : ℝ := ⨆ v : Metric.sphere (0 : 𝔼 (Fin r)) 1, ⟪square v.1, G⟫

private theorem le_top (G : 𝔼 (Sym2 (Fin r))) {v : 𝔼 (Fin r)} (hv : ‖v‖ = 1) : ⟪square v, G⟫ ≤ top G := by
  refine le_ciSup (f := fun v : Metric.sphere (0 : 𝔼 (Fin r)) 1 => ⟪square v.1, G⟫) ⟨√2 * ‖G‖, ?_⟩ ⟨v, by simpa⟩
  rintro _ ⟨v, rfl⟩
  dsimp only
  grw [real_inner_le_norm, norm_square_le (norm_eq_of_mem_sphere v)]

/-- `‖Y‖ = λ₊ ∨ λ₋`, where `λ₋` is `λ₊` for `-Y`. -/
private theorem norm_le_top (G : 𝔼 (Sym2 (Fin r))) [NeZero r] :
    ‖Matrix.of fun i j => G s(i, j)‖ ≤ max (top G) (top (-G)) := by
  have symm : (Matrix.of fun i j => G s(i, j)).IsSymm := .ext fun i j => by simp [Sym2.eq_swap (a := i)]
  obtain ⟨O, d, h⟩ := symm.exists_spectral
  have eigen (i) : |d i| ≤ max (top G) (top (-G)) := by
    have unit : ‖WithLp.toLp 2 (O.col i)‖ = 1 := by
      rw [EuclideanSpace.norm_eq, sqrt_eq_one]
      simpa [dotProduct, sq] using Matrix.col_dotProduct_self h.left i
    have value : ⟪square (WithLp.toLp 2 (O.col i)), G⟫ = d i := (inner_square ..).trans (h.quad_col i)
    have upper := le_top G unit
    have lower := le_top (-G) unit
    rw [inner_neg_right] at lower
    exact value ▸ max_le_max upper lower
  exact (h.norm_le_iff ((abs_nonneg _).trans (eigen 0))).2 eigen

section
variable [NeZero r]

private theorem lipschitz_top : LipschitzWith 1 fun G : 𝔼 (Sym2 (Fin r)) => top G / √2 := by
  refine .of_le_add fun G G' => ?_
  rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  refine ciSup_le fun v => ?_
  have unit := norm_eq_of_mem_sphere v
  calc ⟪square v.1, G⟫ = ⟪square v.1, G'⟫ + ⟪square v.1, G - G'⟫ := by rw [inner_sub_right]; ring
    _ ≤ top G' + dist G G' * √2 := by
      grw [le_top G' unit, real_inner_le_norm, norm_square_le unit, dist_eq_norm, mul_comm]

/-- `E λ₊ ≤ 2 E ‖g‖ ≤ 2 √r`, by Slepian's lemma. -/
private theorem integral_top_le : ∫ G, top G ∂stdGaussian (𝔼 (Sym2 (Fin r))) ≤ 2 * √r := by
  have fst := measurePreserving_fst_stdGaussian (E := 𝔼 (Sym2 (Fin r))) (E' := 𝔼 (Fin r))
  have snd := measurePreserving_snd_stdGaussian (E := 𝔼 (Sym2 (Fin r))) (E' := 𝔼 (Fin r))
  have mean : ∫ g, ‖g‖ ∂stdGaussian (𝔼 (Fin r)) ≤ √r := by simpa using integral_norm_stdGaussian_le (E := 𝔼 (Fin r))
  have int_top : Integrable top (stdGaussian (𝔼 (Sym2 (Fin r)))) := by
    simpa using (integrable_of_lipschitz lipschitz_top).mul_const √2
  grw [← mean, ← fst.hasLaw.integral_comp int_top.1,
    ← snd.hasLaw.integral_comp continuous_norm.aestronglyMeasurable, ← integral_const_mul]
  refine gordon (V := Unit) abs_one (x := fun (u : Metric.sphere 0 1) _ => WithLp.toLp 2 (square u.1, (0 : 𝔼 (Fin r))))
    (y := fun u _ => WithLp.toLp 2 (0, (2 : ℝ) • u.1)) (by unfold square; fun_prop)
    (by fun_prop) (by simp) (by simp) (fun u _ u' _ => ?_) (fst.integrable_comp_of_integrable int_top)
    ((snd.integrable_comp_of_integrable IsGaussian.integrable_fun_id.norm).const_mul 2) (fun ω => by simp [top])
    fun ω => ciSup_le fun u => ?_
  · simpa [← WithLp.toLp_sub, ← smul_sub, norm_smul] using
      norm_square_sub_le (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere u')
  · simpa [real_inner_smul_left] using real_inner_le_norm u.1 ω.snd

private theorem top_tail {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (𝔼 (Sym2 (Fin r)))).real {G | 2 * √r + t ≤ top G} ≤ exp (-(t / √2) ^ 2 / 2) := by
  refine (measureReal_mono fun G (hG : _ ≤ _) => ?_).trans (concentration (lipschitz_top (r := r)) (by positivity))
  rw [Set.mem_ofPred_eq, integral_div, ← add_div]
  grw [integral_top_le, hG]

end

/-- The norm of the symmetric matrix with independent standard Gaussian entries on and
above the diagonal, by Gaussian concentration for `λ₊` and `λ₋`, which have the same distribution. -/
public theorem gaussianSymmetricTail (r : ℕ) (hr : 1 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Sym2 (Fin r) => gaussianReal 0 1).real
      {g | 2 * √r + t ≤ ‖Matrix.of fun i j => g s(i, j)‖} ≤ 2 * exp (-(t / √2) ^ 2 / 2) := by
  have : NeZero r := ⟨by omega⟩
  let large : Set (EuclideanSpace ℝ (Sym2 (Fin r))) := {G | 2 * √r + t ≤ top G}
  have continuous : Continuous (top (r := r)) := by simpa using lipschitz_top.continuous.mul_const √2
  have closed : IsClosed large := isClosed_le continuous_const continuous
  calc _ ≤ (stdGaussian _).real (large ∪ -large) := by
        rw [← measurePreserving_toLp_stdGaussian.measureReal_preimage
          (closed.union closed.neg).measurableSet.nullMeasurableSet]
        exact measureReal_mono fun g hg => le_max_iff.1 (hg.trans (norm_le_top (WithLp.toLp 2 g)))
    _ ≤ _ := by
        grw [measureReal_union_le, measureReal_def _ (-large), Measure.measure_neg, ← measureReal_def, top_tail ht]
        ring_nf
        rfl

end QL
