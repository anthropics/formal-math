/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.NumberField.Cyclo.Canonical
public import QLStatement.P01.Abstract
public import QL.P01.Oracle.GivenSolver
import QL.Num.Logs.Basic
import QL.P01.Decode.Lattice.VJ
import QL.Lattice.Module.Ideals
import QL.P01.MLWE.Lattice
import QL.Analysis.Asymp.Tactic.Rules
import QL.Lattice.Smoothing.Slopes
import QL.Prob.Measure.Density
import QL.Lattice.Smoothing.Bounds
import QL.Lattice.Gauss.Op.Modulo
public import PaperDetails.Common.GaussianMeasure
public import PaperDetails.Common.Mixtures
public import QLStatement.Base.Math.Measure

/-! # Proposition 13.5: noise rates in the reduction of Langlois and Stehlé -/

public section

namespace QL.LS15

open Euclid MeasureTheory ProbabilityTheory Real Filter
open scoped Pointwise

/-! ## Part (a), the mathematics -/

section

variable {n d : ℕ} {f α ε γ : ℝ}

/-- Proposition 13.5 (a), the inequalities `γ ≥ √8 N ≥ (3/2) Φ_N`. -/
theorem le_gamma (hα : 0 < α) (hN : 9 ≤ n * d) (h : α ≤ f / √n) :
    √8 * (n * d : ℕ) ≤ gamma n d f α ∧ 3 / 2 * Phi (n * d) ≤ √8 * (n * d : ℕ) := by
  obtain ⟨hn, hd⟩ : 0 < n ∧ 0 < d := CanonicallyOrderedAdd.mul_pos.1 (by omega)
  constructor
  · have ratio : √n ≤ f / α := by rwa [le_div_iff₀' hα, ← le_div_iff₀ (by positivity)]
    calc √8 * (n * d : ℕ) = √(8 * (n * d) * d) * √n := by logs
      _ ≤ gamma n d f α := by rw [gamma, mul_div_assoc]; gcongr
  · generalize n * d = N at *
    have root : √N + 7 ≤ 3.44 * √N := by logs [3 ≤ √(N : ℝ)]
    calc 3 / 2 * Phi N = 3 / (4 * π) * (√N + 7) ^ 2 := by unfold Phi; field
      _ ≤ 3 / (4 * π) * (3.44 * √N) ^ 2 := by gcongr
      _ ≤ √8 * N := by logs

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {M : Submodule ℤ F}

/-- Proof of Proposition 13.5 (a), the chain of inequalities: vectors as in Theorem B (b) solve Mod-GIVP. -/
theorem isGIVP_of_le (h : IsDiscreteLattice M) (hr : latticeRank M = n * d) {N : ℕ} (card : N = n * d) (hα : 0 < α)
    (hN : 9 ≤ n * d) (hf : α ≤ f / √n) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {y : Fin N → F} (mem : ∀ j, y j ∈ M)
    (indep : LinearIndependent ℝ y) (le : ∀ j, ‖y j‖ ≤ Phi (n * d) * successiveNormalizedDet M (j + 1)) :
    IsGIVP ε (gamma n d f α) M y := by
  subst card
  have minima := ndj_last_le_smoothing h (h.rk_eq_zero_iff.not.1 (by omega))
  have factor := (le_gamma hα hN hf).2.trans (le_gamma hα hN hf).1
  have hΦ : 0 ≤ Phi (n * d) := by unfold Phi; positivity
  refine ⟨hr.symm, mem, indep, fun j => ?_⟩
  calc ‖y j‖ ≤ Phi (n * d) * successiveNormalizedDet M (j + 1) := le j
    _ ≤ Phi (n * d) * successiveNormalizedDet M (latticeRank M) := by
        gcongr
        exact ndj_mono h (by omega) (j.2.trans_eq hr.symm) le_rfl
    _ ≤ Phi (n * d) * (3 / 2 * smoothingParameter (1 / 2) M) := by gcongr; linarith
    _ = 3 / 2 * Phi (n * d) * smoothingParameter (1 / 2) M := by ring
    _ ≤ 3 / 2 * Phi (n * d) * smoothingParameter ε M := by
        gcongr
        exact eta_anti h hε hε'
    _ ≤ gamma n d f α * smoothingParameter ε M := by gcongr

/-- Mod-GIVP does not change if the norm is multiplied by a constant. -/
theorem isGIVP_smul_iff (h : IsDiscreteLattice M) {c : ℝ} (hc : 0 < c) {N : ℕ} {y : Fin N → F} :
    IsGIVP ε γ (c • M) (fun j => c • y j) ↔ IsGIVP ε γ M y := by
  have mem (j) : c • y j ∈ c • M ↔ y j ∈ M := by rw [mem_smul_iff hc.ne', inv_smul_smul₀ hc.ne']
  have indep : LinearIndependent ℝ (fun j => c • y j) ↔ LinearIndependent ℝ y :=
    (LinearMap.lsmul ℝ F c).linearIndependent_iff (LinearMap.ker_lsmul hc.ne')
  have le (j) : ‖c • y j‖ ≤ γ * smoothingParameter ε (c • M) ↔ ‖y j‖ ≤ γ * smoothingParameter ε M := by
    rw [eta_smul hc, norm_smul, norm_of_nonneg hc.le, mul_left_comm, mul_le_mul_iff_right₀ hc]
  have rank := h.rk_smul hc.ne'
  exact ⟨fun H => ⟨H.card.trans rank, fun j => (mem j).1 (H.mem j), indep.1 H.indep, fun j => (le j).1 (H.le j)⟩,
    fun H => ⟨H.card.trans rank.symm, fun j => (mem j).2 (H.mem j), indep.2 H.indep, fun j => (le j).2 (H.le j)⟩⟩

/-- Text after Definition 13.4: the instances, given as `(1/m) M ⊆ K^d` for a common denominator `m` and an `M ⊆ R^d` of
finite index. With the norm induced by the canonical embedding such a module is a module lattice of rank `d` with
rational inner products. -/
theorem isModLat_canon {a m : ℕ} (hm : 1 ≤ m) {M : Submodule (Negacyclic ℤ (2 ^ a)) (Fin d → Negacyclic ℤ (2 ^ a))}
    (hM : M.toAddSubgroup.index ≠ 0) :
    IsModLat (2 ^ a) d (modLat (fun _ => √(2 ^ a : ℕ) / m) M) (zetaVec _ (2 ^ a)) ∧
      IsRational (modLat (fun _ => √(2 ^ a : ℕ) / m) M) ∧ ∀ y : Fin d → Negacyclic ℤ (2 ^ a),
        ‖embedVec (fun _ => √(2 ^ a : ℕ) / m) y‖ ^ 2 = ∑ i, ‖canon ((m : ℝ)⁻¹ • embed (y i))‖ ^ 2 := by
  refine ⟨by simpa using isModLat_modLat (w := fun _ => √(2 ^ a : ℕ) / m) (fun _ => by positivity) hM, ?_, fun y => ?_⟩
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
    refine ⟨∑ p : Fin d × Fin _, (2 ^ a : ℕ) / m ^ 2 * ((y p.1).coefficients p.2 * (x p.1).coefficients p.2), ?_⟩
    rw [PiLp.inner_apply, Rat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [embedVec_apply, embedVec_apply, RCLike.inner_apply, conj_trivial, mul_mul_mul_comm, ← sq, div_pow,
      sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    ring
  · simp only [norm_embedVec_sq, norm_canon, norm_smul, norm_inv, Real.norm_natCast, ← mul_pow, div_eq_mul_inv,
      mul_assoc]

/-- PAPER. Proof of Proposition 13.5 (a), last sentence, for the module `(1/m) M ⊆ K^d`: the norm induced by the
canonical embedding is `√n` times the norm of the vector of coefficients; hence vectors solve Mod-GIVP for one norm if
and only if they solve it for the other. -/
theorem isGIVP_canon_iff {a d m N : ℕ} {ε γ : ℝ} (hm : 1 ≤ m)
    {M : Submodule (Negacyclic ℤ (2 ^ a)) (Fin d → Negacyclic ℤ (2 ^ a))} (hM : M.toAddSubgroup.index ≠ 0)
    (y : Fin N → Fin d → Negacyclic ℤ (2 ^ a)) :
    (∀ z : Fin d → Negacyclic ℤ (2 ^ a), ∑ i, ‖canon ((m : ℝ)⁻¹ • embed (z i))‖ ^ 2 =
      (2 ^ a : ℕ) * ‖embedVec (fun _ => (m : ℝ)⁻¹) z‖ ^ 2 ∧
      embedVec (fun _ => √(2 ^ a : ℕ) * (m : ℝ)⁻¹) z = √(2 ^ a : ℕ) • embedVec (fun _ => (m : ℝ)⁻¹) z) ∧
    (IsGIVP ε γ (modLat (fun _ => √(2 ^ a : ℕ) * (m : ℝ)⁻¹) M)
        (fun j => embedVec (fun _ => √(2 ^ a : ℕ) * (m : ℝ)⁻¹) (y j)) ↔
      IsGIVP ε γ (modLat (fun _ => (m : ℝ)⁻¹) M) fun j => embedVec (fun _ => (m : ℝ)⁻¹) (y j)) := by
  have vector (z : Fin d → Negacyclic ℤ (2 ^ a)) : embedVec (fun _ => √(2 ^ a : ℕ) * (m : ℝ)⁻¹) z =
      √(2 ^ a : ℕ) • embedVec (fun _ => (m : ℝ)⁻¹) z := by
    ext p
    simp [mul_assoc]
  have norm (z : Fin d → Negacyclic ℤ (2 ^ a)) : ∑ i, ‖canon ((m : ℝ)⁻¹ • embed (z i))‖ ^ 2 =
      (2 ^ a : ℕ) * ‖embedVec (fun _ => (m : ℝ)⁻¹) z‖ ^ 2 := by
    refine ((isModLat_canon hm hM).2.2 z).symm.trans ((congrArg (‖·‖ ^ 2) (vector z)).trans ?_)
    rw [norm_smul, mul_pow, norm_of_nonneg (sqrt_nonneg _), sq_sqrt (Nat.cast_nonneg _)]
  refine ⟨fun z => ⟨norm z, vector z⟩, ?_⟩
  have lattice : modLat (fun _ => √(2 ^ a : ℕ) * (m : ℝ)⁻¹) M = √(2 ^ a : ℕ) • modLat (fun _ => (m : ℝ)⁻¹) M := by
    ext x
    simp only [modLat, Submodule.mem_map, vector, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨z, hz, e⟩ => ⟨_, ⟨z, hz, rfl⟩, e⟩, fun ⟨_, ⟨z, hz, rfl⟩, e⟩ => ⟨z, hz, e⟩⟩
  simp only [vector, lattice]
  exact isGIVP_smul_iff (isModLat_modLat (fun _ => by positivity) hM).isLat (by positivity)

end

/-! ## A spherical Gaussian above the smoothing parameter is almost uniform modulo `R^∨` -/

section

variable {n : ℕ} [NeZero n] {ε α : ℝ}

private noncomputable def bas (n : ℕ) [NeZero n] : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.unitsSMul fun _ => (Units.mk0 (n : ℝ) (NeZero.ne _))⁻¹

private theorem repr_bas (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) : (bas n).repr x j = n * x j := by
  simp [bas, Module.Basis.repr_unitsSMul, Units.smul_def]

private theorem codiff_eq : codiff n = Submodule.span ℤ (Set.range (bas n)) := by
  ext x
  simp [Module.Basis.mem_span_iff_repr_mem ℤ, repr_bas, codiff, integerLattice, eq_comm]

/-- PAPER. Text before Definition 13.4: `R^∨ = (1/n) R` is the dual of `R` with respect to the trace form of `K / ℚ`. -/
theorem mem_codiff_iff {n : ℕ} [NeZero n] (x : Negacyclic ℚ n) : (.toLp 2 fun j => (x.coefficients j : ℝ)) ∈ codiff n ↔
    ∀ y : Negacyclic ℤ n, ∃ z : ℤ, Algebra.trace ℚ (Negacyclic ℚ n) (x * Negacyclic.toRat y) = z := by
  refine .trans ?_ (Negacyclic.trace_dual_iff x).symm
  have coef (j) (z : ℤ) : n * (x.coefficients j : ℝ) = z ↔ ((n : Negacyclic ℚ n) * x).coefficients j = z := by
    rw [Negacyclic.coefficients_natCast_mul]
    norm_cast
  refine ⟨fun mem => ?_, fun ⟨y, e⟩ j => ⟨y.coefficients j, ?_⟩⟩
  · choose z hz using mem
    exact ⟨ofCoefficients z, Negacyclic.ext fun j => by simpa using (coef j _).1 (by simpa using hz j)⟩
  · simpa using (coef j _).2 (by simp [e])

instance : DiscreteTopology (codiff n) := codiff_eq (n := n) ▸ isLat_span (bas n).linearIndependent

instance : IsZLattice ℝ (codiff n) := ⟨by rw [codiff_eq, Submodule.span_span_of_tower, Module.Basis.span_eq]⟩

instance : IsProbabilityMeasure (haar (codiff n)) := inferInstance

theorem map_add_haar (t : Torus n) : (haar (codiff n)).map (t + ·) = haar (codiff n) := map_add_left_eq_self ..

omit [NeZero n] in
private theorem lintegral_gaussianWeight {s : ℝ} (hs : 0 < s) :
    ∫⁻ x : EuclideanSpace ℝ (Fin n), .ofReal (gaussianWeight s x) = .ofReal (s ^ n) := by
  have h : ∫ x : EuclideanSpace ℝ (Fin n), gaussianWeight s x = s ^ n := by
    rw [integral_gaussianWeight hs, finrank_euclideanSpace_fin]
  rw [← h, ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero (h ▸ (pow_pos hs n).ne'))
    (.of_forall fun _ => (gaussianWeight_pos _ _).le)]

private theorem prod_exp (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∏ j, exp (-π * ‖canon x j‖ ^ 2 / r ^ 2) = gaussianWeight (r / √n) x := by
  rw [← exp_sum, ← Finset.sum_div, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, norm_canon, gaussianWeight, mul_pow,
    div_pow, div_div_eq_mul_div, mul_div_assoc, mul_comm (_ ^ 2)]

/-- With one width `α` for all embeddings the error is spherical, of width `α / √n` in the coefficients. -/
theorem ellipt_const (hα : 0 < α) : ellipt (fun _ : Fin n => α) = gaussianMeasure _ (α / √n) := by
  have hs : 0 < α / √n := div_pos hα (sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos n)))
  simp only [ellipt, prod_exp, ProbabilityTheory.cond, Measure.restrict_univ, withDensity_apply _ .univ,
      lintegral_gaussianWeight hs]
  rw [gaussMeasure_eq_withDensity hs, finrank_euclideanSpace_fin, ← ENNReal.ofReal_inv_of_pos (by positivity),
    smul_withDensity_ofReal (by positivity)]
  simp only [inv_mul_eq_div]

theorem isProbabilityMeasure_ellipt {r : Fin n → ℝ} (hr : ∀ j, 0 < r j) : IsProbabilityMeasure (ellipt r) := by
  have hle (j) : r j ≤ ∑ i, r i := Finset.single_le_sum (fun i _ => (hr i).le) (Finset.mem_univ j)
  have hs := (hr 0).trans_le (hle 0)
  refine cond_isProbabilityMeasure_of_finite ?_
    (ne_top_of_le_ne_top (b := .ofReal (((∑ i, r i) / √n) ^ n)) (by simp) ?_)
  · rw [withDensity_apply _ .univ, Measure.restrict_univ, ← pos_iff_ne_zero,
      lintegral_pos_iff_support (by unfold canon; fun_prop),
      Function.support_eq_univ fun x => (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact isOpen_univ.measure_pos _ Set.univ_nonempty
  · rw [withDensity_apply _ .univ, Measure.restrict_univ, ← lintegral_gaussianWeight (by positivity)]
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    rw [← prod_exp]
    simp only [neg_mul, neg_div]
    gcongr with j
    exacts [pow_pos (hr j) 2, (hr j).le, hle j]

theorem isProbabilityMeasure_of_mem_Psi {ψ : Measure (Torus n)} (h : ψ ∈ Psi n α) : IsProbabilityMeasure ψ := by
  obtain ⟨r, hr, rfl⟩ := h
  have := isProbabilityMeasure_ellipt fun j => (hr j).1
  exact (Measure.isProbabilityMeasure_map_iff measurable_pr.aemeasurable).2 this

/-- PAPER. Proof of Proposition 13.5 (b), first sentence: in the canonical embedding `R` is `√n` times a rotation of
`ℤⁿ`. -/
theorem canon_rotation {n : ℕ} [NeZero n] : (∀ x : EuclideanSpace ℝ (Fin n), ‖canon x‖ = √n * ‖x‖) ∧
    ∀ x, x ∈ integerLattice (Fin n) ↔ ∃ y : Negacyclic ℤ n, embed y = x := by
  refine ⟨norm_canon, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · choose z hz using hx
    exact ⟨ofCoefficients z, by ext j; simpa using (hz j).symm⟩
  · rintro ⟨y, rfl⟩ j
    exact ⟨y.coefficients j, rfl⟩

/-- Proof of Proposition 13.5 (b): `η_ε(R^∨) = n^(-1/2) η_ε(ℤⁿ)`; in the canonical embedding lengths
are multiplied by `√n`. -/
theorem smoothing_codiff :
    √n * smoothingParameter ε (codiff n) = smoothingParameter ε (integerLattice (Fin n)) / √n := by
  have h0 : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have e : codiff n = (n : ℝ)⁻¹ • integerLattice (Fin n) := by
    ext x
    rw [mem_smul_iff (inv_ne_zero h0.ne'), inv_inv, Nat.cast_smul_eq_nsmul]
    rfl
  rw [e, eta_smul (inv_pos.2 h0), ← mul_assoc, ← div_eq_mul_inv, sqrt_div_self, div_eq_inv_mul]

/-- Proof of Proposition 13.5 (b): [MR07, Lemma 4.1] for `R^∨`. -/
theorem within_uniform (hε : 0 < ε) (h : √n * smoothingParameter ε (codiff n) ≤ α) :
    Within (ε / 2) (elliptMod fun _ : Fin n => α) (haar (codiff n)) := by
  have h0 : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hL : IsDiscreteLattice (codiff n) := inferInstance
  have ne : codiff n ≠ ⊥ := fun e => NeZero.ne n (by simpa [rk_full] using hL.rk_eq_zero_iff.2 e)
  obtain ⟨pos, flat⟩ := (isLeast_smoothing hL ne hε).1
  have le := (le_div_iff₀' (sqrt_pos.2 h0)).2 h
  have hs := pos.trans_le le
  have mass : gaussianMass (α / √n)⁻¹ ((dual (codiff n) : Set (EuclideanSpace ℝ (Fin n))) \ {0}) ≤ ε := by
    rw [one_div, gaussianMass_diff_zero hL.isLat_dual (inv_pos.2 pos)] at flat
    rw [gaussianMass_diff_zero hL.isLat_dual (inv_pos.2 hs)]
    linarith [gaussianMass_mono_width hL.isLat_dual (inv_pos.2 hs) (inv_anti₀ pos le)]
  have close := tv_gaussianMeasure_map_pr_le (L := codiff n) hs 0
  simp only [zero_add, Measure.map_id'] at close
  intro A hA
  rw [elliptMod, ellipt_const ((div_pos_iff_of_pos_right (sqrt_pos.2 h0)).1 hs)]
  exact (Measure.abs_real_sub_le_tv _ _ hA).trans (close.trans (div_le_div_of_nonneg_right mass zero_le_two))

end

/-! ## Part (b) -/

private theorem within_iff_tv_le {Ω : Type} [MeasurableSpace Ω] {ε : ℝ} {μ ν : Measure Ω} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : Within ε μ ν ↔ μ.totalVariation ν ≤ ε :=
  ⟨fun h => μ.tv_le_of_real_le ν fun B hB => by linarith [abs_le.1 (h B hB)],
    fun h _ hB => (μ.abs_real_sub_le_tv ν hB).trans h⟩

section
variable {n q d m : ℕ} [NeZero n] {ε α : ℝ}

/-- PAPER. Definition 13.4, the samples: for all representatives `â` in `R^d` and `ŝ / n` in `(R^∨)^d`, `phase` is the
class of `(1/q) ∑ âᵢ (ŝᵢ / n)`. -/
theorem phase_eq {n : ℕ} [NeZero n] [NeZero q] (a s : Fin d → Negacyclic ℤ n) :
    phase (fun i => (reduceVector q a i).coefficients) (fun i => (reduceVector q s i).coefficients) =
      pr _ ((q : ℝ)⁻¹ • (n : ℝ)⁻¹ • embed (∑ i, a i * s i)) := by
  refine QuotientAddGroup.eq.2 fun j => ?_
  have same : (((∑ i, a i * s i).coefficients j : ℤ) : ZMod q) =
      (∑ i, reduceVector q a i * reduceVector q s i).coefficients j := by
    simp only [← map_mul, ← map_sum, Negacyclic.coefficients_map, eq_intCast]
  obtain ⟨z, hz⟩ := (ZMod.intCast_eq_iff q _ _).1 same
  have lifted :
      (((∑ i, a i * s i).coefficients j : ℤ) : ℝ) =
        ((∑ i, reduceVector q a i * reduceVector q s i).coefficients j).val + q * z := mod_cast hz
  refine ⟨z, ?_⟩
  change (n : ℤ) • (-(_ / _) + (q : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ((∑ i, a i * s i).coefficients j : ℤ))) = (z : ℝ)
  simp only [Negacyclic.ofCoefficients_coefficients, lifted, natCast_zsmul, nsmul_eq_mul]
  field_simp
  ring

omit [NeZero n] in
theorem spherical_mem_Psi (hα : 0 < α) : (elliptMod fun _ : Fin n => α) ∈ Psi n α :=
  ⟨_, fun _ => ⟨hα, le_rfl, rfl⟩, rfl⟩

private theorem measurable_phase_add [NeZero q] (s : Vec n q d) :
    Measurable (Function.uncurry fun a (e : Torus n) => phase a s + e) :=
  measurable_from_prod_countable_right fun a => measurable_const_add (phase a s)

private theorem isProbabilityMeasure_sampleLaw [NeZero q] (s : Vec n q d) (ψ : Measure (Torus n))
    [IsProbabilityMeasure ψ] : IsProbabilityMeasure (sampleLaw s ψ) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.map ..))

/-- Proof of Proposition 13.5 (b): if `ψ` is close to the uniform distribution, `m` samples are close to
a distribution that does not depend on `s`. -/
theorem within_samples [NeZero q] {ψ : Measure (Torus n)} [IsProbabilityMeasure ψ] (h : Within ε ψ (haar (codiff n)))
    (s : Vec n q d) : Within (m * ε) (Measure.pi fun _ : Fin m => sampleLaw s ψ)
      (Measure.pi fun _ : Fin m => (uniformOn Set.univ).prod (haar (codiff n))) := by
  have := isProbabilityMeasure_sampleLaw s ψ
  have one : (sampleLaw s ψ).totalVariation ((uniformOn Set.univ).prod (haar (codiff n))) ≤ ε := by
    rw [← ((MeasurePreserving.id _).skew_product (measurable_phase_add s) (.of_forall fun _ => map_add_haar _)).map_eq]
    refine (Measure.tv_map_le _ _ (measurable_fst.prodMk (measurable_phase_add s))).trans ?_
    exact (Measure.tv_prod_le ..).trans (by simpa using within_iff_tv_le.1 h)
  exact within_iff_tv_le.2 ((Measure.tv_pi_le _ _).trans (by simpa using mul_le_mul_of_nonneg_left one m.cast_nonneg))

/-- Proof of Proposition 13.5 (b), last sentence: there are `q^N` secrets. -/
theorem exists_success_le [NeZero q] {ψ : Measure (Torus n)} [IsProbabilityMeasure ψ] (h : Within ε ψ (haar (codiff n)))
    (𝒜 : ProbabilityTheory.Kernel (Fin m → Sample n q d) (Vec n q d)) [IsMarkovKernel 𝒜] :
    ∃ s, success 𝒜 s ψ ≤ 1 / q ^ (n * d) + m * ε := by
  let ν := 𝒜 ∘ₘ Measure.pi fun _ : Fin m => (uniformOn Set.univ).prod (haar (codiff n))
  have hc : (Fintype.card (Vec n q d) : ℝ) = q ^ (n * d) := by
    simp [pow_mul]
  obtain ⟨s, -, hs⟩ := Finset.exists_le_of_sum_le (f := fun s => ν.real {s}) (g := fun _ => 1 / (q : ℝ) ^ (n * d))
    Finset.univ_nonempty (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]; simp [ν, NeZero.ne])
  have := isProbabilityMeasure_sampleLaw s ψ
  have near := (Measure.tv_bind_le _ _ 𝒜.measurable).trans (within_iff_tv_le.1 (within_samples (m := m) h s))
  have := (Measure.real_le_add_tv _ _ (measurableSet_singleton s)).trans (add_le_add_right near _)
  exact ⟨s, by unfold success; linarith⟩

end

variable {f : ℕ → ℝ} (hf : IsOmegaSqrtLog f)
include hf

theorem tendsto_of_isOmega : Tendsto (fun a : ℕ => f (2 ^ a)) atTop atTop := by
  unfold IsOmegaSqrtLog at hf
  asymp

/-- Proof of Proposition 13.5 (b): `f(n)² / log n → ∞`. -/
theorem tendsto_sq_div_log : Tendsto (fun a : ℕ => f (2 ^ a) ^ 2 / log (2 ^ a : ℕ)) atTop atTop := by
  refine ((tendsto_pow_atTop two_ne_zero).comp hf).congr fun a => ?_
  rw [Function.comp_apply, div_pow, sq_sqrt (log_natCast_nonneg _)]

/-- Proof of Proposition 13.5 (b): `ε' = 4n exp(-π f(n)²)` is negligible because `f(n)² / log n → ∞`. -/
theorem negligible_eps (c : ℕ) :
    ∀ᶠ a : ℕ in atTop, 4 * (2 ^ a : ℕ) * exp (-π * f (2 ^ a) ^ 2) ≤ 1 / (2 ^ a : ℕ) ^ c := by
  filter_upwards [(tendsto_sq_div_log hf).eventually_ge_atTop (c + 3), eventually_ge_atTop 1] with a large one
  have two : (2 : ℝ) ≤ (2 ^ a : ℕ) := mod_cast Nat.le_self_pow (by omega) 2
  generalize ((2 ^ a : ℕ) : ℝ) = n, f (2 ^ a) ^ 2 = y at large two ⊢
  have pos : 0 < log n := log_pos (by linarith)
  rw [le_div_iff₀ pos] at large
  have exponent : (c + 3) * log n ≤ π * y :=
    large.trans (le_mul_of_one_le_left (le_trans (by positivity) large) (by linarith [pi_gt_three]))
  calc 4 * n * exp (-π * y) ≤ n ^ 2 * n * exp (-((c + 3 : ℕ) * log n)) := by
        gcongr
        · nlinarith
        · push_cast
          linarith
    _ = 1 / n ^ c := by
        rw [exp_neg, exp_nat_mul, exp_log (by linarith)]
        field

omit hf in
/-- Proof of Proposition 13.5 (b): by [MR07, Lemma 3.3], `η_ε'(R^∨)` in the canonical embedding is at most `x / √n` for
`ε' = 4n exp(-π x²) ≤ 1`. -/
theorem smoothing_codiff_le {n : ℕ} [NeZero n] {x ε : ℝ} (hx : 0 ≤ x) (he : ε = 4 * n * exp (-π * x ^ 2))
    (le_one : ε ≤ 1) : √n * smoothingParameter ε (codiff n) ≤ x / √n := by
  have hε : 0 < ε := by rw [he]; positivity
  have bound : 2 * n * (1 + 1 / ε) ≤ exp (π * x ^ 2) :=
    calc 2 * n * (1 + 1 / ε) ≤ 2 * n * (1 / ε + 1 / ε) := by
          gcongr
          exact one_le_one_div hε le_one
      _ = exp (π * x ^ 2) := by
          rw [he, neg_mul, exp_neg]
          field
  calc √n * smoothingParameter ε (codiff n) = smoothingParameter ε (integerLattice (Fin n)) / √n := smoothing_codiff
    _ ≤ √(log (2 * n * (1 + 1 / ε)) / π) / √n := by
        gcongr
        simpa only [Fintype.card_fin] using eta_integerLattice_le (ι := Fin n) hε
    _ ≤ x / √n := by
        gcongr
        rwa [sqrt_le_left hx, div_le_iff₀' pi_pos, log_le_iff_le_exp (by positivity)]

/-- Proposition 13.5 (b), first sentence: for every `c` and all large `n` the distance is at most `n^(-c)`, for all
`α > f(n)/√n`. -/
theorem within_spherical (c : ℕ) : ∀ᶠ a : ℕ in atTop, ∀ α : ℝ, f (2 ^ a) / √(2 ^ a : ℕ) < α →
    (elliptMod fun _ : Fin (2 ^ a) => α) ∈ Psi (2 ^ a) α ∧
      Within (1 / (2 ^ a : ℕ) ^ c) (elliptMod fun _ : Fin (2 ^ a) => α) (haar _) := by
  filter_upwards [negligible_eps hf c, negligible_eps hf 0, (tendsto_of_isOmega hf).eventually_ge_atTop 1]
    with a negligible le_one hf1 α hα
  refine ⟨spherical_mem_Psi (lt_trans (by positivity) hα), fun A hA => ?_⟩
  have smooth := smoothing_codiff_le (n := 2 ^ a) (zero_le_one.trans hf1) rfl (by simpa using le_one)
  refine (within_uniform (by positivity) (smooth.trans hα.le) A hA).trans (le_trans (half_le_self ?_) negligible)
  positivity

omit hf in
/-- The two terms in the proof of Proposition 13.5 (b): one of `q^N ≥ 2^n` secrets is guessed, and `m ≤ n^e` samples are
within `m n^(-c-e-1)` of samples that do not depend on the secret. -/
theorem eventually_guess_add_lt (c e : ℕ) : ∀ᶠ a : ℕ in atTop, ∀ d q m : ℕ, 1 ≤ d → 2 ≤ q → m ≤ (2 ^ a) ^ e →
    1 / (q : ℝ) ^ (2 ^ a * d) + m * (1 / ((2 ^ a : ℕ) : ℝ) ^ (c + e + 1)) < 1 / (2 ^ a : ℕ) ^ c := by
  have exponential : ∀ᶠ a : ℕ in atTop, 1 / (2 : ℝ) ^ 2 ^ a < 1 / 2 * (1 / (2 ^ a : ℕ) ^ c) := by asymp
  filter_upwards [exponential, eventually_ge_atTop 1] with a exponential one d q m hd hq hm
  have two : (2 : ℝ) ≤ (2 ^ a : ℕ) := mod_cast Nat.le_self_pow (by omega) 2
  have secrets : 1 / (q : ℝ) ^ (2 ^ a * d) ≤ 1 / 2 ^ 2 ^ a := by
    gcongr
    exact (pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_right _ hd)).trans (by gcongr; exact_mod_cast hq)
  have samples : m * (1 / ((2 ^ a : ℕ) : ℝ) ^ (c + e + 1)) ≤ 1 / 2 * (1 / (2 ^ a : ℕ) ^ c) :=
    calc _ ≤ ((2 ^ a : ℕ) : ℝ) ^ e * (1 / ((2 ^ a : ℕ) : ℝ) ^ (c + e + 1)) := by gcongr; exact_mod_cast hm
      _ = 1 / (2 ^ a : ℕ) * (1 / (2 ^ a : ℕ) ^ c) := by field
      _ ≤ _ := by gcongr
  linarith

/-- Proposition 13.5 (b), second sentence: for all `c`, `e` and all large `n`, no algorithm solves M-SLWE from at most
`n^e` samples with probability `n^(-c)`. -/
theorem not_determined (c e : ℕ) : ∀ᶠ a : ℕ in atTop, ∀ (d q : ℕ) (α : ℝ), 1 ≤ d → InRange d q (f (2 ^ a)) α →
    f (2 ^ a) / √(2 ^ a : ℕ) < α → ¬Determined (2 ^ a) q d α ((2 ^ a) ^ e) (1 / (2 ^ a : ℕ) ^ c) := by
  filter_upwards [within_spherical hf (c + e + 1), (tendsto_of_isOmega hf).eventually_ge_atTop 1,
    eventually_guess_add_lt c e] with a near hf1 small d q α hd ⟨_, hα, hq⟩ hfα ⟨m, hm, 𝒜, _, solves⟩
  obtain ⟨mem, near⟩ := near α hfα
  have := isProbabilityMeasure_of_mem_Psi mem
  have root : 1 ≤ √(d : ℝ) := one_le_sqrt.2 (mod_cast hd)
  have two_le : 2 ≤ α * q := le_trans (by nlinarith) hq.le
  have : NeZero q := ⟨by rintro rfl; norm_num at two_le⟩
  have two_lt : (2 : ℝ) < q := two_le.trans_lt (mul_lt_of_lt_one_left (by positivity) hα)
  obtain ⟨s, le⟩ := exists_success_le near 𝒜
  exact ((solves s _ mem).trans le).not_gt (small d q m hd (mod_cast two_lt.le) hm)

omit hf in
/-- Proposition 13.5 (b). -/
theorem largeRates : LargeRates := fun _ hf c e => by
  filter_upwards [within_spherical hf c, not_determined hf c e] with a near void d q α hd range large
  exact ⟨(near α large).1, (near α large).2, void d q α hd range large⟩

end QL.LS15
