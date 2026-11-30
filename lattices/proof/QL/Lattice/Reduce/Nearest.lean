/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Short.Minima
public import QLStatement.Base.Routines.Reduce
import QL.Lattice.Reduce.Gram.Plane
import QL.Lattice.Reduce.Gram.Profile
import QL.Lattice.Reduce.Reduced
import QL.Num.Round.Floor
public import QL.LinAlg.Euclid.Numbers
import QL.Num.Rat.Denominator

/-! # The nearest plane, on vectors -/

public section

namespace QL.Euclid

open InnerProductSpace Real Submodule Matrix Finset

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k : ℕ} {b : Fin k → F} {X : Submodule ℤ F}

/-- `y = NP_B(t)` -/
@[expose] def IsNearest (b : Fin k → F) (t y : F) : Prop :=
  y ∈ spannedLattice b ∧ ∃ x : Fin k → ℝ, (∀ i, x i ∈ Set.Ico (-(1 / 2) : ℝ) (1 / 2)) ∧
    t = y + ∑ i, x i • gramSchmidt ℝ b i

theorem IsNearest.unique (hb : LinearIndependent ℝ b) {t y y' : F} (h : IsNearest b t y) (h' : IsNearest b t y') :
    y = y' := by
  obtain ⟨hy, x, hx, e⟩ := h
  obtain ⟨hy', x', hx', e'⟩ := h'
  by_contra ne
  obtain ⟨j, -, z, hz, last, -⟩ :=
    exists_inner_gramSchmidtVector_eq_int ((spannedLattice_eq_span_univ b).le (sub_mem hy hy'))
    (sub_ne_zero.2 ne)
  rw [show y - y' = ∑ i, (x' i - x i) • gramSchmidt ℝ b i by
    simp only [sub_smul, Finset.sum_sub_distrib]; linear_combination (norm := module) e' - e,
    inner_sum_gramSchmidtVector _ _ (Finset.mem_univ j), mul_left_inj'
      (by simpa using gramSchmidt_ne_zero j hb)] at last
  exact (one_le_abs_intCast (K := ℝ) hz).not_gt
    (last ▸ abs_lt.2 ⟨by linarith [(hx j).2, (hx' j).1], by linarith [(hx j).1, (hx' j).2]⟩)

theorem isNearest_of_coords (hb : LinearIndependent ℝ b) {τ : Fin k → ℝ} {z : Fin k → ℤ}
    (h : ∀ i, τ i - z i - gsCenter (Matrix.gram ℝ b) (fun j => τ j - z j) i ∈ Set.Ico (-(1 / 2) : ℝ) (1 / 2)) :
    IsNearest b (∑ i, τ i • b i) (∑ i, (z i : ℝ) • b i) := by
  refine ⟨mem_spannedLattice.2 ⟨z, rfl⟩, _, h, ?_⟩
  have := eq_sum_gramSchmidtVector (b := b) (v := ∑ i, (τ i - z i) • b i)
    (sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩))
  simp only [real_inner_comm (∑ i, (τ i - z i) • b i), sum_inner_gramSchmidtVector hb,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 (gramSchmidt_ne_zero _ hb)))] at this
  rw [← this]
  simp [sub_smul]

/-- The nearest plane algorithm, run on coordinates and a Gram matrix in an ordered subfield of `ℝ`. -/
theorem isNearest_nearestPlane {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
    (hb : LinearIndependent ℝ b) {f : K →+* ℝ} (mono : StrictMono f) {G : Matrix (Fin k) (Fin k) K}
    (hG : Matrix.gram ℝ b = G.map f) (τ : Fin k → K) :
    IsNearest b (∑ i, f (τ i) • b i) (∑ i, ((-nearestPlane G (-τ) i : ℤ) : ℝ) • b i) := by
  refine isNearest_of_coords hb fun i => ?_
  obtain ⟨lower, upper⟩ := nearestPlane_neg_mem G τ i
  have center_eq := gsCenter_map f G (fun j => τ j - (-nearestPlane G (-τ) j : ℤ)) i
  rw [hG, show (fun j => f (τ j) - (-nearestPlane G (-τ) j : ℤ)) = castVec f
    (fun j => τ j - (-nearestPlane G (-τ) j : ℤ)) from funext fun j => by simp, center_eq]
  exact ⟨by simpa [map_ofNat] using mono.monotone lower, by simpa [map_ofNat] using mono upper⟩

/-- PAPER. P02 Fact 2.1 (d): the decomposition `t = NP_B(t) + ∑ x_i b̃_i` exists and is unique. -/
theorem existsUnique_nearest (hb : IsBasis b X) {t : F} (ht : t ∈ linearSpan X) :
    ∃! p : F × (Fin k → ℝ), p.1 ∈ X ∧ (∀ i, p.2 i ∈ Set.Ico (-(1 / 2) : ℝ) (1 / 2)) ∧
      t = p.1 + ∑ i, p.2 i • gramSchmidt ℝ b i := by
  obtain ⟨τ, rfl⟩ := (mem_span_range_iff_exists_fun ℝ).1 (hb.linearSpan_eq ▸ ht)
  have h := isNearest_of_coords hb.indep (nearestPlane_neg_mem (Matrix.gram ℝ b) τ)
  obtain ⟨hy, x, hx, e⟩ := id h
  refine ⟨(_, x), ⟨hb.spannedLattice_eq.le hy, hx, e⟩, fun p hp => ?_⟩
  have e₁ := IsNearest.unique hb.indep ⟨hb.spannedLattice_eq.ge hp.1, _, hp.2⟩ h
  refine Prod.ext e₁ (funext fun i => ?_)
  have := hp.2.2.symm.trans e
  rw [e₁, add_right_inj] at this
  simpa [inner_sum_gramSchmidtVector, gramSchmidt_ne_zero i hb.indep] using congrArg (⟪gramSchmidt ℝ b i, ·⟫_ℝ) this

/-- P02 Fact 2.1 (d): `NP_B(t + x) = NP_B(t) + x`. -/
theorem IsNearest.add {t y x : F} (h : IsNearest b t y) (hx : x ∈ spannedLattice b) : IsNearest b (t + x) (y + x) :=
  have ⟨hy, c, hc, e⟩ := h; ⟨add_mem hy hx, c, hc, by rw [e]; abel⟩

/-- P02 Fact 2.1 (d): `NP_B(t) = 0` for short `t`. -/
theorem isNearest_zero (hb : LinearIndependent ℝ b) {t : F} (ht : t ∈ span ℝ (Set.range b))
    (lt : ∀ i, ‖t‖ < 1 / 2 * ‖gramSchmidt ℝ b i‖) : IsNearest b t 0 := by
  refine ⟨zero_mem _, _, fun i => ?_, (eq_sum_gramSchmidtVector ht).trans (zero_add _).symm⟩
  have pos : 0 < ‖gramSchmidt ℝ b i‖ := norm_pos_iff.2 (gramSchmidt_ne_zero i hb)
  have small : |⟪gramSchmidt ℝ b i, t⟫_ℝ / ‖gramSchmidt ℝ b i‖ ^ 2| < 1 / 2 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg ‖gramSchmidt ℝ b i‖), div_lt_iff₀ (by positivity)]
    calc |⟪gramSchmidt ℝ b i, t⟫_ℝ| ≤ ‖gramSchmidt ℝ b i‖ * ‖t‖ := abs_real_inner_le_norm ..
      _ < ‖gramSchmidt ℝ b i‖ * (1 / 2 * ‖gramSchmidt ℝ b i‖) := by gcongr; exact lt i
      _ = 1 / 2 * ‖gramSchmidt ℝ b i‖ ^ 2 := by ring
  exact ⟨(abs_lt.1 small).1.le, (abs_lt.1 small).2⟩

/-- P02 Fact 2.1 (d): the approximation factor for a reduced basis. -/
theorem IsNearest.norm_sub_le (hb : LinearIndependent ℝ b) (red : IsSiegelReduced b) {t y : F} (h : IsNearest b t y) :
    ∀ x ∈ spannedLattice b, ‖t - y‖ ≤ √2 ^ k * ‖t - x‖ := by
  intro x hx
  obtain ⟨z, rfl⟩ := mem_spannedLattice.1 hx
  obtain ⟨τ, rfl⟩ : ∃ τ : Fin k → ℝ, ∑ i, τ i • b i = t := by
    obtain ⟨hy, c, -, rfl⟩ := h
    exact (mem_span_range_iff_exists_fun ℝ).1 (add_mem (span_subset_span ℤ ℝ _ hy)
      (sum_mem fun i _ => smul_mem _ _ ((span_gramSchmidt ℝ b).le (subset_span ⟨i, rfl⟩))))
  obtain rfl := h.unique hb (isNearest_of_coords hb (nearestPlane_neg_mem (Matrix.gram ℝ b) τ))
  have hG := Matrix.posDef_gram_of_linearIndependent hb
  have coords (w : Fin k → ℤ) : ‖∑ i, τ i • b i - ∑ i, ((-w i : ℤ) : ℝ) • b i‖ ^ 2 =
      quad (Matrix.gram ℝ b) fun j => (-τ) j - w j := by
    rw [quad_gram, ← norm_neg]
    simp [add_comm, sub_eq_add_neg, add_smul, Finset.sum_add_distrib]
  have sums (i) : ∑ j ∈ Iic i, gsSq (Matrix.gram ℝ b) j ≤ 2 ^ k * gsSq (Matrix.gram ℝ b) i :=
    sum_Iic_le_two_pow_card (fun j hj => by simpa only [gsSq_gram] using red.sq_gramSchmidtVector_le hj)
      (gsSq_pos hG i).le
  have factor := nearestPlane_le_mul hG (one_le_pow₀ one_le_two) sums (-τ) (-z)
  refine le_sqrt_two_pow_mul (norm_nonneg _) ((coords _).trans_le (factor.trans_eq ?_))
  rw [← coords]
  simp

variable {t : F}

/-- The nearest plane bound for independent vectors of `L`. -/
theorem distanceTo_sq_le (mem : ∀ i, b i ∈ X) (hb : LinearIndependent ℝ b) (ht : t ∈ span ℝ (Set.range b)) :
    Metric.infDist t X ^ 2 ≤ (∑ i, ‖gramSchmidt ℝ b i‖ ^ 2) / 4 := by
  obtain ⟨a, rfl⟩ := (mem_span_range_iff_exists_fun ℝ).1 ht
  have hG := posDef_gram_of_linearIndependent hb
  have := nearestPlane_spec hG a
  simp only [quad_gram, gsSq_gram, sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul] at this
  rw [norm_sub_rev] at this
  exact (pow_le_pow_left₀ (distanceTo_nonneg ..) (distanceTo_le (X.sum_mem fun i _ => X.smul_mem _ (mem i)) _) 2).trans
    (this.trans_eq (by ring))

/-- The covering radius is at most `√r λ_r / 2`. -/
theorem distanceTo_le_sqrt_mul_lam [FiniteDimensional ℝ F] (h : IsDiscreteLattice X) (ht : t ∈ linearSpan X) :
    Metric.infDist t X ≤ √(latticeRank X) * successiveMinimum X (latticeRank X) / 2 := by
  obtain ⟨v, mem, hv, e⟩ := exists_minima h le_rfl
  refine le_of_sq_le_sq ((distanceTo_sq_le mem hv (h.span_range_eq mem hv (Fintype.card_fin _).ge ▸ ht)).trans ?_)
    (by positivity)
  have : ∑ i, ‖gramSchmidt ℝ v i‖ ^ 2 ≤ latticeRank X * successiveMinimum X (latticeRank X) ^ 2 :=
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      ((norm_gramSchmidtVector_le v i).trans ((e i).trans_le (lam_mono h i.2 le_rfl))) 2).trans_eq (by simp)
  rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith

end QL.Euclid
