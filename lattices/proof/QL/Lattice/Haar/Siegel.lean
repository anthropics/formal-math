/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Haar.Lattice
import QL.Lattice.Euclid.Sub.Multiples
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import QL.Lattice.Haar.Primitive
import QL.Gauss.Continuous.Density
import QL.Lattice.Gauss.Mass.Basic
import QL.Num.Special.Zeta
import QL.Lattice.Euclid.Minkowski

/-! # Siegel's mean value theorem and the volume of `SL_n(ℝ)/SL_n(ℤ)`

Summing over the multiples of the primitive vectors gives `V_(n+1) E[∑_(v ≠ 0) f(v)] = ζ(n+1) n/(n+1) V_n ∫ f`.
Minkowski's theorem shows that `V_n` is finite, and Poisson summation shows that `V_(n+1) = ζ(n+1) n/(n+1) V_n`. -/

public section

namespace QL.Haar

open MeasureTheory Matrix QuotientGroup Euclid
open scoped ENNReal

variable {n : ℕ}

/-- Every nonzero vector of a lattice is in exactly one way a positive multiple of a primitive vector. -/
private theorem tsum_ne_zero (hn : n ≠ 0) (x : LatticeSpace (n + 1)) (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞) :
    ∑' v : {v // v ∈ lattice x ∧ v ≠ 0}, f v =
      ∑' k : ℕ, ∑' u : {u // ∃ g, mk g = x ∧ vecs g 0 = u}, f ((k + 1 : ℝ) • u.1) := by
  rw [(isLat_lattice x).tsum_ne_zero, ENNReal.tsum_comm]
  exact tsum_congr fun k => tsum_congr_set_coe (fun u => f ((k + 1 : ℝ) • u))
    (by simpa [linearImage] using! isPrim_eq (L := .id) (Nat.pos_of_ne_zero hn) LinearMap.ker_id x)

private theorem measurable_tsum (hn : n ≠ 0) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun x : LatticeSpace (n + 1) => ∑' v : {v // v ∈ lattice x ∧ v ≠ 0}, f v := by
  simp only [tsum_ne_zero hn]
  exact .tsum fun k => measurable_tsum_prim hn (hf.fun_comp (measurable_const_smul _))

variable {F : Set (SL (n + 1))} {F' : Set (SL n)}

/-- The mean value theorem up to the constant. -/
private theorem lintegral_domain (hn : n ≠ 0) (hF : IsDomain F) (hF' : IsDomain F')
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ B in F, ∑' v : {v // v ∈ lattice (mk B) ∧ v ≠ 0}, f v ∂coneMeasure (n + 1) =
      .ofReal (n / (n + 1)) * coneMeasure n F' * .ofReal (riemannZeta (n + 1 : ℕ)).re * ∫⁻ u, f u := by
  simp only [tsum_ne_zero hn]
  rw [lintegral_tsum fun k => ((measurable_tsum_prim hn (hf.fun_comp (measurable_const_smul _))).fun_comp
      measurable_mk).aemeasurable, Real.ofReal_zeta (by omega), mul_assoc, ← ENNReal.tsum_mul_right,
      ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => (lintegral_prim hn hF hF' (hf.fun_comp (measurable_const_smul _))).trans (congrArg _ ?_)
  rw [← lintegral_map hf (measurable_const_smul _), Measure.map_addHaar_smul _ (by positivity), lintegral_smul_measure,
    finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul, one_div]

private theorem coneMeasure_succ_ne_top (hn : n ≠ 0) (hF : IsDomain F) (hF' : IsDomain F') (h : coneMeasure n F' ≠ ∞) :
    coneMeasure (n + 1) F ≠ ∞ := by
  have hB := measurableSet_closedBall (x := (0 : EuclideanSpace ℝ (Fin (n + 1)))) (ε := √(n + 1 : ℕ))
  have unfolded := lintegral_domain hn hF hF' (measurable_one.indicator hB)
  rw [lintegral_indicator_one hB] at unfolded
  refine ne_top_of_le_ne_top (unfolded.trans_ne (ENNReal.mul_ne_top (by finiteness) measure_closedBall_lt_top.ne)) ?_
  rw [← setLIntegral_one]
  refine lintegral_mono fun B => ?_
  have full := isFullRankLattice_lattice (mk B)
  obtain ⟨v, hv, nonzero, shortest⟩ := exists_shortest full.isLattice (full.ne_bot_fin (by omega))
  have short := shortest.trans_le (lam_one_le_sqrt_mul_nd full.isLattice)
  rw [rk_lattice, normalizedDet, covol_lattice, Real.one_rpow, mul_one] at short
  refine le_trans ?_ (ENNReal.le_tsum ⟨v, hv, nonzero⟩)
  rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 short)]
  rfl

private theorem one_add_tsum {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (h : IsDiscreteLattice L) {s : ℝ}
    (hs : 0 < s) :
    1 + ∑' v : {v // v ∈ L ∧ v ≠ 0}, ENNReal.ofReal (gaussianWeight s v.1) =
      .ofReal (gaussianMass s (L : Set (EuclideanSpace ℝ (Fin n)))) := by
  change 1 + ∑' v : ↥((L : Set (EuclideanSpace ℝ (Fin n))) \ {0}), ENNReal.ofReal (gaussianWeight s v.1) = _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (gaussianWeight_pos _ _).le)
    (summable_gaussianWeight_subset h hs (Z := (L : Set _) \ {0}) Set.sdiff_subset), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (tsum_nonneg fun _ => (gaussianWeight_pos _ _).le)]
  exact congrArg _ (eq_sub_iff_add_eq'.1 (gaussianMass_diff_zero h hs))

/-- The constant, by Poisson summation. -/
private theorem coneMeasure_succ (hn : n ≠ 0) (hF : IsDomain F) (hF' : IsDomain F') (h : coneMeasure n F' ≠ ∞) :
    coneMeasure (n + 1) F = .ofReal (n / (n + 1)) * coneMeasure n F' * .ofReal (riemannZeta (n + 1 : ℕ)).re := by
  have hV := coneMeasure_succ_ne_top hn hF hF' h
  obtain ⟨μ, hμ⟩ : ∃ μ, IsHaarRandom μ := ⟨_, hF.isHaarRandom hV⟩
  have := hμ.isProbability
  obtain ⟨τ, hτ, hd⟩ := hμ.exists_dual
  have hm (s : ℝ) := measurable_tsum hn (f := fun v => .ofReal (gaussianWeight s v)) (by fun_prop)
  have average {s : ℝ} (hs : 0 < s) := (hμ.setLIntegral hF (hm s)).symm.trans
    ((lintegral_domain hn hF hF' (f := fun v => .ofReal (gaussianWeight s v)) (by fun_prop)).trans (congrArg _
      ((ofReal_integral_eq_lintegral_ofReal (integrable_gaussianWeight hs)
        (.of_forall fun _ => (gaussianWeight_pos _ _).le)).symm.trans
        (congrArg _ (integral_gaussianWeight hs)))))
  have poisson := lintegral_congr (μ := μ) fun x =>
    show 1 + ∑' v : {v // v ∈ lattice x ∧ v ≠ 0}, ENNReal.ofReal (gaussianWeight 2 v.1) =
      .ofReal (2 ^ (n + 1)) * (1 + ∑' v : {v // v ∈ lattice (τ x) ∧ v ≠ 0}, ENNReal.ofReal (gaussianWeight 2⁻¹ v.1)) by
    rw [one_add_tsum (isLat_lattice _) two_pos, one_add_tsum (isLat_lattice _) (by positivity), hd,
      gaussianMass_eq_dual (isLat_lattice _) two_pos, rk_lattice, covol_lattice, div_one,
      ENNReal.ofReal_mul (by positivity)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
    lintegral_add_left measurable_const, hτ.lintegral_comp (hm _), lintegral_one, measure_univ] at poisson
  replace poisson := congrArg (coneMeasure (n + 1) F * ·) poisson
  simp only [mul_add, mul_left_comm (coneMeasure (n + 1) F), average two_pos, average (inv_pos.2 two_pos),
    finrank_euclideanSpace_fin] at poisson
  have hC : ENNReal.ofReal (n / (n + 1)) * coneMeasure n F' * .ofReal (riemannZeta (n + 1 : ℕ)).re ≠ ∞ := by finiteness
  generalize ENNReal.ofReal (n / (n + 1)) * coneMeasure n F' * .ofReal (riemannZeta (n + 1 : ℕ)).re = C at poisson hC
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)] at poisson
  simp only [ENNReal.toReal_mul, ENNReal.toReal_one, ENNReal.toReal_ofReal (pow_pos two_pos _).le,
    ENNReal.toReal_ofReal (pow_pos (inv_pos.2 two_pos) _).le] at poisson
  have hq : (1 : ℝ) < 2 ^ (n + 1) := one_lt_pow₀ one_lt_two n.succ_ne_zero
  rw [← ENNReal.toReal_eq_toReal_iff' hV hC]
  rw [inv_pow, mul_left_comm _ C.toReal, mul_inv_cancel₀ (by positivity)] at poisson
  exact mul_left_cancel₀ (sub_pos.2 hq).ne' (by linarith)

private theorem coneMeasure_one {F : Set (SL 1)} (hF : IsDomain F) : coneMeasure 1 F = 1 := by
  obtain rfl : F = Set.univ := Set.eq_univ_of_forall fun B => Subsingleton.elim (hF.sec (mk B)) B ▸ hF.sec_mem _
  rw [coneMeasure_apply .univ, show cone Set.univ = Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 from ?_]
  · exact (volume_pi_pi _).trans (by simp [volume_pi_pi, -Set.pi_univ_Icc])
  · ext A
    refine ⟨?_, fun h => ⟨A 0 0, h 0 trivial 0 trivial, 1, trivial, ?_⟩⟩
    · rintro ⟨u, hu, B, -, rfl⟩ i - j -
      simpa [Subsingleton.elim B 1, Subsingleton.elim i j] using hu
    · ext i j
      simp [Subsingleton.elim i 0, Subsingleton.elim j 0]

private theorem coneMeasure_domain (hn : 1 ≤ n) :
    ∀ F : Set (SL n), IsDomain F → coneMeasure n F = .ofReal (1 / n * ∏ k ∈ Finset.Icc 2 n, (riemannZeta k).re) := by
  induction n, hn using Nat.le_induction with
  | base => exact fun F hF => by simp [coneMeasure_one hF]
  | succ n hn ih =>
    intro F hF
    obtain ⟨F', hF'⟩ := exists_isDomain n
    have h : 0 ≤ ∏ k ∈ Finset.Icc 2 n, (riemannZeta k).re :=
      Finset.prod_nonneg fun k hk => zero_le_one.trans (Real.one_le_re_zeta (Finset.mem_Icc.1 hk).1)
    rw [coneMeasure_succ (by omega) hF hF' (ih F' hF' ▸ ENNReal.ofReal_ne_top), ih F' hF',
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), Finset.prod_Icc_succ_top (by omega)]
    congr 1
    push_cast
    field_simp

/-- The volume of a fundamental domain [Sie45, p. 341 and (24)]. -/
theorem siegelVolume (n : ℕ) (hn : 2 ≤ n) (F : Set (SL n)) (hF : IsDomain F) :
    lebesgue n (cone F) = .ofReal (1 / n * ∏ k ∈ Finset.Icc 2 n, (riemannZeta k).re) :=
  (coneMeasure_apply hF.1).symm.trans (coneMeasure_domain (by omega) F hF)

/-- Siegel's mean value theorem [Sie45, p. 341, Theorem], for nonnegative Borel functions. -/
theorem siegelMean (n : ℕ) (hn : 2 ≤ n) (μ : Measure (LatticeSpace n)) (hμ : IsHaarRandom μ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, ∑' v : {v // v ∈ lattice x ∧ v ≠ 0}, f v ∂μ = ∫⁻ v, f v := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨F, hF⟩ := exists_isDomain (n + 1)
  obtain ⟨F', hF'⟩ := exists_isDomain n
  rw [← ENNReal.mul_right_inj hF.coneMeasure_ne_zero (hμ.coneMeasure_ne_top hF),
    ← hμ.setLIntegral hF (measurable_tsum (by omega) hf), lintegral_domain (by omega) hF hF' hf,
    ← coneMeasure_succ (by omega) hF hF' (coneMeasure_domain (by omega) F' hF' ▸ ENNReal.ofReal_ne_top)]

theorem exists_isHaarRandom (n : ℕ) : ∃ μ : Measure (LatticeSpace n), IsHaarRandom μ := by
  rcases le_or_gt 2 n with hn | hn
  · obtain ⟨F, hF⟩ := exists_isDomain n
    exact ⟨_, hF.isHaarRandom (by rw [coneMeasure_apply hF.1, siegelVolume n hn F hF]; exact ENNReal.ofReal_ne_top)⟩
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
    refine ⟨.dirac (mk 1), inferInstance, fun g => ?_⟩
    rw [Subsingleton.elim g 1]
    simp

end QL.Haar
