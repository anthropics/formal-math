/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Haar.Typical
import QL.P02.Haar.Hom
import QL.P02.Background.Basic
import QL.Num.Logs.Basic
import QL.Lattice.Euclid.Flag.Basic
import QL.Prob.Pmf.Bits
public import QL.Text.Alg.Course.Meets
import QL.LinAlg.Matrix.Inverse
public import QL.Prob.Sampling.Retry

/-! # Paper 2, Section 14.1: the query procedure, its parameters and its lattices

Each algorithm is ONE text (QLStatement/P02/Text/Two) over a monad `m` and a family `D` of samplers. For `m = PMF` and
`D = exact` it is the distribution of the output of the idealized algorithm; for `m = Alg S` and samplers with random
bits it is the algorithm of Appendix A.3. The last part treats step 2 (Lemma 14.2 (a), Remark 14.3). -/

public section

namespace PMF

variable {α β ι : Type} (μ : PMF α) {f : α → ℝ}

theorem tsum_subtype_mul (A : Set α) (f : α → ℝ) : ∑' a : A, μ.real a * f a = μ.expectation (A.indicator f) :=
  (tsum_subtype A fun a => μ.real a * f a).trans (tsum_congr fun _ => Set.indicator_mul_right ..)

/-- A function of the first component, on an event. -/
theorem ex_bind_fst (K : α → PMF β) (A : Set (α × β)) (hf : μ.HasEx f) :
    (μ.bind fun a => (K a).map (a, ·)).expectation (A.indicator fun p => f p.1) =
      μ.expectation fun a => (K a).prob {b | (a, b) ∈ A} * f a := by
  have first : (μ.bind fun a => (K a).map (a, ·)).HasEx fun p => f p.1 :=
    .bind (fun a => HasEx.map_iff.2 (.const (f a))) (by simpa only [ex_map_eq, ex_const] using hf.abs)
  rw [(first.indicator A).ex_bind]
  exact ex_congr fun a _ => (ex_map_eq ..).trans (ex_indicator_const _ {b | (a, b) ∈ A} (f a))

/-- Disjoint events on which a function is bounded below. -/
theorem tsum_le_ex {A : ι → Set α} (hA : Pairwise (Function.onFun Disjoint A)) {c x : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hf : ∀ a, f a ∈ Set.Icc 0 1) (le : ∀ i, ∀ a ∈ A i, c i ≤ f a) (hx : ∀ i, x i ∈ Set.Icc 0 (μ.prob (A i) * c i)) :
    ∑' i, x i ≤ μ.expectation f := by
  classical
  have pointwise (u : Finset ι) (a) : ∑ i ∈ u, (A i).indicator (fun _ => c i) a ≤ f a := by
    by_cases mem : ∃ i, a ∈ A i
    · obtain ⟨i, ha⟩ := mem
      have other (j) (ne : j ≠ i) : a ∉ A j := fun h => Set.disjoint_left.1 (hA ne) h ha
      grw [Finset.sum_le_sum_of_subset_of_nonneg (u.subset_insert i) fun j _ _ =>
        Set.indicator_nonneg (fun _ _ => hc j) a,
          Finset.sum_eq_single_of_mem i (u.mem_insert_self i) fun j _ ne => Set.indicator_of_notMem (other j ne) _,
        Set.indicator_of_mem ha, le i a ha]
    · exact (Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (not_exists.1 mem i) _).trans_le (hf a).1
  refine Real.tsum_le_of_sum_le (fun i => (hx i).1) fun u => (Finset.sum_le_sum fun i _ => (hx i).2).trans ?_
  simp only [← ex_indicator_const]
  rw [← HasEx.ex_sum]
  exact ex_le_ex fun a _ => pointwise u a

end PMF

namespace QL.P02.Rand

open Euclid Module Real Submodule Matrix End
open scoped Matrix.Norms.L2Operator ENNReal Pointwise

/-! ## Notation for Algorithms 14.1, 16.2 and 17.3 -/

section
variable {n : ℕ}

/-- The lattice `h₀ ℤ^(n × n)`. -/
noncomputable abbrev gridLat (n : ℕ) (s : ℚ) : Submodule ℤ (MS n) := colLat (Common.latticeOf (hZero n s • 1 : QMat n))

/-- `positivity` knows the parameters. -/
@[positivity hZero _ _, sZero _ _, tZero _, sOne _] meta def evalProbe := unfoldPositivity

/-! ### Valid answers -/

/-- `u ∈ ℒ` and `‖u‖ ≤ g nd ℒ`, as in `HermiteSVPOrDual` and `PrimalDualPair` -/
@[expose] def ShortIn (g : ℚ) (H : IMat n) (u : QVec n) : Prop :=
  toSpace u ∈ Common.latticeOf (ratM H) ∧ ‖toSpace u‖ ≤ g * normalizedDet (Common.latticeOf (ratM H))

/-- `u ∈ ℒ^*` and `‖u‖ ≤ g / nd ℒ` -/
@[expose] def ShortDual (g : ℚ) (H : IMat n) (u : QVec n) : Prop :=
  toSpace u ∈ dual (Common.latticeOf (ratM H)) ∧ ‖toSpace u‖ ≤ g / normalizedDet (Common.latticeOf (ratM H))

theorem sol_hsvp_iff {g : ℚ} {H : IMat n} {u} : (HSVP n g).IsSolution (ratM H) u ↔ u ≠ 0 ∧ ShortIn g H u :=
  and_left_comm

theorem sol_hermiteSVPOrDual_iff {g : ℚ} {H : IMat n} {a} : (HermiteSVPOrDual n g).IsSolution (ratM H) a ↔
    a.1 ≠ 0 ∧ if a.2 then ShortDual g H a.1 else ShortIn g H a.1 := by
  obtain ⟨u, _ | _⟩ := a <;> exact and_left_comm

end

/-! ### Marks do not change distributions -/

section
variable {n : ℕ} {α : Type} (l : List ℕ)

@[simp] theorem exact_step [Enc α] (a : α) : (exact n).step l a = pure a := rfl

@[simp] theorem exact_reduce (B : QMat n) : (exact n).reduce B = pure (redOf B) := rfl

@[simp] theorem exact_orth (G L : List (QVec n)) : (exact n).orth G L = pure (gsFrom G L) := rfl

theorem exact_bernW (τ : ℚ) : (exact n).bernW τ = PMF.bernoulliReal (tent τ) := rfl

@[simp] theorem exact_draw [Enc α] (μ : PMF α) : (exact n).draw l μ = μ := bind_pure μ

@[simp] theorem exact_failIf (p : Prop) [Decidable p] (μ : PMF (Option α)) :
    (exact n).failIf l p μ = if p then pure none else μ := by simp [Draws.failIf]

end

/-! ## Section 14.1: the parameters and the lattices of the query procedure -/

section
variable {n : ℕ} {B B' C U : QMat n} {H H' : IMat n} {s : ℚ} {σ g t : ℝ}

/-! ### The parameters -/

theorem rW_pos (hn : 1 ≤ n) : 0 < rW n := by positivity

theorem rW_sq (n : ℕ) : rW n ^ 2 = 1 / (100 * n) := by
  rw [rW, div_pow, mul_pow, sq_sqrt n.cast_nonneg]
  norm_num

theorem inv_rW (n : ℕ) : (rW n)⁻¹ = 10 * √n := by rw [rW, one_div, inv_inv]

theorem sqrt_cast_sq {q : ℚ} (hq : 0 ≤ q) : √((q ^ 2 : ℚ) : ℝ) = q := by rw [Rat.cast_pow, sqrt_sq (by positivity)]

theorem exact_cols {q : ℚ} (hq : 0 ≤ q) : (exact n).cols B (q ^ 2) C = colsLaw B q (matR C) :=
  congrArg (colsLaw B · _) (sqrt_cast_sq hq)

theorem sqrt_noise (hn : 1 ≤ n) {σ : ℚ} (hσ : 0 < σ) : √((σ ^ 2 / (100 * n) : ℚ) : ℝ) = rW n * σ := by logs [rW]

/-- Step 1 for a rational `σ`. -/
theorem noise_exact (hn : 1 ≤ n) (s : ℚ) {σ : ℚ} (hσ : 0 < σ) : noise (exact n) s σ = noiseLaw n s σ := by
  change colsLaw _ _ (matR _) = colsLaw _ _ _
  rw [sqrt_noise hn hσ, matR, map_smul_ringHom, Matrix.map_one _ (map_zero _) (map_one _), Rat.coe_castHom]

@[sign] theorem ProbeInput.one_le (h : ProbeInput B s σ) : 1 ≤ n := one_le_of_large h.large

@[sign] theorem ProbeInput.sigma_pos (h : ProbeInput B s σ) : 0 < σ := (Rat.cast_pos.2 h.pos).trans_le h.le

theorem probeInput_same (hn : nZero ≤ n) (hB : B.det ≠ 0) (hs : 0 < s) : ProbeInput B s s :=
  ⟨hn, hB, hs, le_rfl, le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)⟩

/-- PAPER. P02 Section 14.1, after (14.1): `r σ ≥ 2^(11 n) h₀`. -/
theorem ProbeInput.grid_le (h : ProbeInput B s σ) : 2 ^ (11 * n) * (hZero n s : ℝ) ≤ rW n * σ := by
  logs [hZero, rW, h.le, h.pos, large_real h.large]

theorem ProbeInput.sZero_le (h : ProbeInput B s σ) : (sZero n s : ℝ) ≤ 2⁻¹ ^ (9 * n) * σ := by
  logs [sZero, h.le, h.pos]

theorem tZero_cast (n : ℕ) : (tZero n : ℝ) = 2⁻¹ ^ (5 * n) := by simp [tZero]

theorem sOne_cast (n : ℕ) : (sOne n : ℝ) = 2 ^ (8 * n) * dilation n := by simp [sOne]

/-- PAPER. P02 Section 15: `t₀ S² = 2^n s₁`. -/
theorem tZero_mul (n : ℕ) : (tZero n : ℝ) * dilation n ^ 2 = 2 ^ n * sOne n := by logs [tZero, sOne, dilation]

theorem tZero_le (hn : nZero ≤ n) : (tZero n : ℝ) ≤ 10⁻¹ ^ 30 := tZero_cast n ▸ inv_pow_le_of_large hn (by omega)

/-! ### The hypothesis of Fact 2.3 (e) -/

/-- The hypothesis of Lemma A.2 (a) for a basis of full rank. -/
structure ColsOk (B : QMat n) (sq : ℚ) : Prop where
  det_ne : B.det ≠ 0
  pos : 0 < sq
  le : gsOf B * √(log (2 * n + 4) / π) ≤ √sq

/-- PAPER. P02 Section 14.1, after (14.1): the hypothesis of Fact 2.3 (e) holds in step 1, because `r σ ≥ 2^(11n) h₀`;
for one column of `U₁`. -/
theorem ProbeInput.klein_noise (h : ProbeInput B s σ) :
    gsOf (hZero n s • (1 : QMat n)) * √(log (2 * n + 4) / π) ≤ rW n * σ := by
  have factor : (4 * n : ℝ) ≤ 2 ^ (11 * n) := by logs
  grw [sqrt_log_le h.one_le, ← h.grid_le, gsOf_grid_le (by positivity), factor, mul_comm]
  exact maxGramSchmidtNorm_nonneg _

/-- PAPER. P02 Section 14.1: the same for `U₁` as one sample on `h₀ ℤ^(n × n)`, with the basis `h₀ e_i ⊗ e_j`. -/
theorem ProbeInput.klein_grid (h : ProbeInput B s σ) : ∃ b : Fin (n * n) → MS n,
    IsBasis b (latTensor (Common.latticeOf (hZero n s • (1 : QMat n))) (integerLattice (Fin n))) ∧
    maxGramSchmidtNorm b * √(log (2 * (n * n : ℕ) + 4) / π) ≤ rW n * σ := by
  have grid : (0 : ℝ) < hZero n s := by positivity
  let e (i : Fin n) : Vec (Fin n) := WithLp.toLp 2 ((1 : RMat n).col i)
  have unit : Orthonormal ℝ e := by
    convert (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal with i
    ext j
    simp [e, Matrix.one_apply]
  let v (p : Fin n × Fin n) : MS n := tmul (e p.1) (e p.2)
  have orth : Orthonormal ℝ v := by
    refine orthonormal_iff_ite.2 fun p q => ?_
    simp only [v, inner_tmul, orthonormal_iff_ite.1 unit, Prod.ext_iff, ite_and, ite_zero_mul_ite_zero, mul_one]
  have lattice : gridLat n s = spannedLattice fun p => (hZero n s : ℝ) • v p := by
    rw [gridLat, colLat, lat_smul, latTensor, tensorBy_smul_left, lat_eq_latM, matR,
      Matrix.map_one _ (map_zero _) (map_one _), ← latM_one, latM, tensorBy_spannedLattice,
      smul_eq_linearImage, linearImage_spannedLattice]
    rfl
  have basis : IsBasis (fun p => (hZero n s : ℝ) • v p) (gridLat n s) :=
    lattice ▸ isBasis_spannedLattice (orth.linearIndependent.units_smul fun _ => .mk0 _ grid.ne')
  refine ⟨_, basis.comp_equiv finProdFinEquiv.symm, ?_⟩
  have factor : (4 * n ^ 2 : ℝ) ≤ 2 ^ (11 * n) := by logs
  have short : maxGramSchmidtNorm ((fun p => (hZero n s : ℝ) • v p) ∘ finProdFinEquiv.symm) ≤ hZero n s :=
    maxGramSchmidtNorm_le_of_norm_le grid.le fun i => by
      rw [Function.comp_apply, norm_smul_of_nonneg grid.le, orth.norm_eq_one, mul_one]
  grw [short, sqrt_log_le (Nat.mul_pos h.one_le h.one_le), ← h.grid_le, ← factor]
  exact le_of_eq (by push_cast; ring)

theorem colsOk_noise {σ : ℚ} (h : ProbeInput B s σ) : ColsOk (hZero n s • (1 : QMat n)) (σ ^ 2 / (100 * n)) := by
  have hn : 1 ≤ n := h.one_le
  have hσ : 0 < σ := Rat.cast_pos.1 h.sigma_pos
  exact ⟨det_grid_ne (by positivity), by positivity, sqrt_noise hn hσ ▸ h.klein_noise⟩

theorem det_smul_ne (hB : B.det ≠ 0) : ((dilation n : ℚ)⁻¹ • B).det ≠ 0 := by
  rw [det_smul]
  exact mul_ne_zero (by positivity) hB

theorem det_mul_ratM_ne (hB : B.det ≠ 0) (hH : H.det ≠ 0) : (B * ratM H).det ≠ 0 := by
  rw [det_mul]
  exact mul_ne_zero hB (det_ratM_ne hH)

/-- P02 (14.1) is the test of step 3, which is made in rational numbers. -/
theorem test_iff (hB : B.det ≠ 0) (hs : 0 < s) :
    ¬(sZero n s * dilation n) ^ 2 < (4 * n) ^ 2 * gsMaxSq (cols B) ↔ 4 * n * gsOf B ≤ sZero n s * dilation n := by
  rw [not_lt, ← Rat.cast_le (K := ℝ)]
  push_cast
  rw [(indep_cols_iff.2 hB).gsMaxSq_eq, ← mul_pow,
    sq_le_sq₀ (mul_nonneg (by positivity) (maxGramSchmidtNorm_nonneg _)) (by positivity)]

/-- Eligibility is decided with rational numbers. -/
theorem eligible_iff (h : IsHermiteForm H) :
    Eligible H ↔ ((dilation n ^ n : ℤ) < 2 * H.det ∧ H.det < 2 * dilation n ^ n) ∧
    gsMaxSq (cols (redOf (ratM H))) ≤ (2 ^ n * dilation n) ^ 2 ∧ gsMaxSq (cols (redOf (ratM H)⁻¹ᵀ)) ≤
      (2 ^ n / dilation n) ^ 2 := by
  have primal : (ratM H).det ≠ 0 := det_ratM_ne h.det_ne_zero
  rw [← gsOf_le_iff (det_redOf_ne primal) (by positivity), ← gsOf_le_iff (det_redOf_ne (by simpa)) (by positivity)]
  push_cast
  exact ⟨fun e => ⟨e.range, e.primal, e.dual⟩, fun e => ⟨h, e.1, e.2.1, e.2.2⟩⟩

/-- If (14.1) holds, the basis `S⁻¹ B'` has Gram-Schmidt norms at most `s₀ / (4 n)`. -/
theorem gsOf_round_le (le : 4 * n * gsOf B' ≤ sZero n s * dilation n) :
    4 * n * gsOf ((dilation n : ℚ)⁻¹ • B') ≤ sZero n s := by
  grw [gsOf_smul_le (by positivity)]
  rwa [Rat.cast_inv, Rat.cast_natCast, mul_left_comm, inv_mul_le_iff₀' (by positivity)]

/-- PAPER. P02 Section 14.1: if (14.1) holds, the hypothesis of Fact 2.3 (e) holds in step 3. -/
theorem klein_round (hn : 1 ≤ n) (le : 4 * n * gsOf B' ≤ sZero n s * dilation n) :
    gsOf ((dilation n : ℚ)⁻¹ • B') * √(log (2 * n + 4) / π) ≤ sZero n s :=
  (mul_le_mul_of_nonneg_left (sqrt_log_le hn) (maxGramSchmidtNorm_nonneg _)).trans
  ((mul_comm ..).trans_le (gsOf_round_le le))

theorem colsOk_round (hn : 1 ≤ n) (hB : B'.det ≠ 0) (hs : 0 < s) (le : 4 * n * gsOf B' ≤ sZero n s * dilation n) :
    ColsOk ((dilation n : ℚ)⁻¹ • B') (sZero n s ^ 2) :=
  ⟨det_smul_ne hB, by positivity, (klein_round hn le).trans_eq (sqrt_cast_sq (by positivity)).symm⟩

/-- PAPER. P02, after Algorithm 15.2: the hypothesis of Fact 2.3 (e) holds for the LLL-reduced basis, as
`s₁ ≥ 2^n S √(ln(2n + 4)/π)`. -/
theorem Eligible.wide (hn : nZero ≤ n) (h : Eligible H) : 2 ^ n * dilation n * √(log (2 * n + 4) / π) ≤ sOne n ∧
    gsOf (redOf (ratM H)) * √(log (2 * n + 4) / π) ≤ sOne n := by
  have factor : (4 * n : ℝ) ≤ 2 ^ (7 * n) := by logs
  have wide : 2 ^ n * dilation n * √(log (2 * n + 4) / π) ≤ sOne n := by
    grw [sqrt_log_le (one_le_of_large hn), factor, sOne_cast]
    exact le_of_eq (by ring)
  exact ⟨wide, by grw [h.primal, wide]⟩

theorem Eligible.colsOk (hn : nZero ≤ n) (h : Eligible H) : ColsOk (redOf (ratM H)) (sOne n ^ 2) :=
  ⟨det_redOf_ne (det_ratM_ne h.hnf.det_ne_zero), by positivity, sqrt_cast_sq (q := sOne n) (by positivity) ▸
    (h.wide hn).2⟩

/-! ### The lattice `Nᵀ ℤ^n` for `U = C N` -/

theorem eq_mul_coords (hC : C.det ≠ 0) (le : Common.latticeOf U ≤ Common.latticeOf C) : U = C * ratM (coords C U) := by
  obtain ⟨N, rfl⟩ := Common.latP_le_latP_iff.1 le
  rw [coords, nonsing_inv_mul_cancel_left _ _ hC.isUnit, Matrix.map_num_intCast]

theorem det_coords_ne (hC : C.det ≠ 0) (hU : U.det ≠ 0) (le : Common.latticeOf U ≤ Common.latticeOf C) :
    (coords C U).det ≠ 0 :=
  fun e =>
  hU (by rw [eq_mul_coords hC le, det_mul, det_map_ringHom, e, map_zero, mul_zero])

/-- The lattice `ℒ = Uᵀ Γ^*` of `dualHnf C U`, for `Γ = C ℤ^n`; `U ℒ^* = Γ`. -/
theorem dualHnf_spec (hC : C.det ≠ 0) (hU : U.det ≠ 0) (le : Common.latticeOf U ≤ Common.latticeOf C) :
    IsHermiteForm (dualHnf C U) ∧
    latI (dualHnf C U) = linearImage (lin (matR Uᵀ)) (dual (Common.latticeOf C)) ∧
      linearImage (lin (matR U)) (dual (latI (dualHnf C U))) =
      Common.latticeOf C ∧ (dualHnf C U).det = |(coords C U).det| := by
  have hN := det_coords_ne hC hU le
  have e := eq_mul_coords hC le
  unfold dualHnf
  generalize coords C U = N at *
  have hN' : Nᵀ.det ≠ 0 := by rwa [det_transpose]
  obtain ⟨hermite, lattice, index⟩ := hnfCols_spec hN'
  refine ⟨hermite, ?_, ?_, index.trans (by rw [det_transpose])⟩
  · rw [lattice, dual_lat hC, ← lat_mul, ← transpose_mul, e, nonsing_inv_mul_cancel_left _ _ hC.isUnit, ← lat_ratM]
    rfl
  · rw [lattice, dual_latI hN', ← lat_mul, e, transpose_nonsing_inv]
    exact congrArg _ (mul_nonsing_inv_cancel_right _ _ (det_ratM_ne hN).isUnit)

/-- Conversely, if `U ℒ^* = Γ`, then the columns of `U` lie in `Γ`, as `ℤ^n ⊆ ℒ^*`; and `ℒ` is determined. -/
theorem dualHnf_eq (hC : C.det ≠ 0) (hU : U.det ≠ 0) (hH : IsHermiteForm H)
    (e : linearImage (lin (matR U)) (dual (latI H)) = Common.latticeOf C) :
    Common.latticeOf U ≤ Common.latticeOf C ∧ dualHnf C U = H := by
  have le : Common.latticeOf U ≤ Common.latticeOf C := by
    rw [← e, dual_latI hH.det_ne_zero, ← lat_mul, Common.latP_le_latP_iff, transpose_nonsing_inv]
    exact ⟨Hᵀ, (nonsing_inv_mul_cancel_right _ _ (by simpa using det_ratM_ne hH.det_ne_zero)).symm⟩
  obtain ⟨hermite, -, image, -⟩ := dualHnf_spec hC hU le
  have duals := congrArg dual (img_lin_injective (det_matR_ne hU) (image.trans e.symm))
  rw [(full_latI hermite.det_ne_zero).isLattice.dual_dual, (full_latI hH.det_ne_zero).isLattice.dual_dual] at duals
  exact ⟨le, hermite.unique hH duals⟩

/-! ### The lattice `Y = S ℒ^*` -/

theorem img_yLat_eq_iff {A : RMat n} :
    linearImage (lin A) (yLat H) = Common.latticeOf B' ↔ linearImage (lin A) (dual (latI H)) =
      Common.latticeOf ((dilation n : ℚ)⁻¹ • B') := by
  have hS : (dilation n : ℝ) ≠ 0 := by positivity
  have comm : linearImage (lin A) (yLat H) = (dilation n : ℝ) • linearImage (lin A) (dual (latI H)) := by
    simp only [smul_eq_linearImage, linearImage, ← Submodule.map_comp]
    exact congrArg (Submodule.map · _) (LinearMap.ext fun y => map_smul (lin A) _ y)
  rw [comm, lat_smul, Rat.cast_inv, Rat.cast_natCast]
  exact (eq_inv_smul_iff₀ hS).symm

theorem full_yLat (hH : H.det ≠ 0) : IsFullRankLattice (yLat H) := (full_latI hH).dual.smul (by positivity)

theorem covol_yLat (hH : IsHermiteForm H) : covolume (yLat H) = dilation n ^ n / H.det := by
  have f := full_latI hH.det_ne_zero
  rw [f.dual.covol_smul_fin (by positivity), eq_inv_of_mul_eq_one_left f.isLattice.covol_dual,
    covol_latI hH.det_ne_zero, abs_of_pos hH.det_cast_pos, div_eq_mul_inv]

theorem covol_yLat_mem (hH : IsHermiteForm H) (range : InRange H) : covolume (yLat H) ∈ Set.Ioo (1 / 2 : ℝ) 2 := by
  rw [covol_yLat hH, Set.mem_Ioo, lt_div_iff₀ hH.det_cast_pos, div_lt_iff₀ hH.det_cast_pos]
  exact ⟨by linarith [range.cast.2], range.cast.1⟩

/-- PAPER. P02 Section 14.1, before (14.2): `det Y ∈ (1/2, 2)` for `Y = S ℒ^*`; and `nd(Y) = S / nd(ℒ)`. -/
theorem covol_mem_of_eligible (hn : 1 ≤ n) (hH : Eligible H) :
    covolume (yLat H) ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ normalizedDet (yLat H) = dilation n / normalizedDet (latI H) := by
  have pos := hH.hnf.det_cast_pos
  have f := full_yLat hH.hnf.det_ne_zero
  refine ⟨covol_yLat_mem hH.hnf hH.range,
    (pow_left_inj₀ f.isLattice.nd_pos.le (by positivity) (by omega : n ≠ 0)).1 ?_⟩
  rw [f.nd_pow_fin, covol_yLat hH.hnf, div_pow, nd_latI_pow hH.hnf.det_ne_zero, abs_of_pos pos]

/-- PAPER. P02 (14.2), for `y = S u` and `Y = S ℒ^*`. -/
theorem Valid.short {u : QVec n} (hu : Valid g H u) (hg : 0 < g) (hn : nZero ≤ n) (hH : Eligible H) :
    toSpace ((dilation n : ℚ) • u) ∈ yLat H ∧ (dilation n : ℚ) • u ≠ 0 ∧ ‖toSpace ((dilation n : ℚ) • u)‖ ≤
      1.01 * g * normalizedDet (yLat H) ∧ 1.01 * g * normalizedDet (yLat H) ≤ 1.1 * g := by
  obtain ⟨mem, ne, le⟩ := hu
  rw [lat_ratM] at mem le
  have e := (covol_mem_of_eligible (one_le_of_large hn) hH).2
  refine ⟨⟨_, mem, by simp [toSpace_smul]⟩, smul_ne_zero (by positivity) ne, ?_, ?_⟩
  · rw [toSpace_smul, norm_smul, Rat.cast_natCast, norm_natCast, e]
    exact (mul_le_mul_of_nonneg_left le (by positivity)).trans_eq (by ring)
  · have lower := (hH.range.nd_mem (one_le_of_large hn)).1
    rw [div_lt_iff₀' (by positivity), ← div_lt_iff₀ (nd_latI_pos hH.hnf.det_ne_zero), ← e] at lower
    nlinarith [two_rpow_inv_le hn]

/-- `w̄ = Ũ y ∈ Γ` if `Ũ ∈ Hom(Y, Γ)` -/
theorem smul_mulVec_mem {Γ} (hU : toMS U ∈ homLat (yLat H) Γ) {u : QVec n} (hu : toSpace u ∈ dual (latI H)) :
    toSpace ((dilation n : ℚ) • U *ᵥ u) ∈ Γ := by
  rw [← mulVec_smul, vecR_mulVec, ← evalAt_ofMat]
  exact hU _ ⟨_, hu, (toSpace_smul ..).symm⟩

/-- What holds of `(S⁻¹ B', Ũ)` after step 3, if step 2 has drawn `H'`. -/
structure Rounded (B : QMat n) (H' : IMat n) (x : QMat n × QMat n) : Prop where
  basis : x.1 = (dilation n : ℚ)⁻¹ • redOf (B * ratM H')
  det_ne : x.2.det ≠ 0
  le : Common.latticeOf x.2 ≤ Common.latticeOf x.1

/-- The query is eligible, and `Ũ ∈ Hom(Y, M)`. -/
structure Reached (B : QMat n) (H : IMat n) (U : QMat n) : Prop where
  eligible : Eligible H
  det_ne : U.det ≠ 0
  mem : toMS U ∈ homLat (yLat H) (Common.latticeOf B)

section
variable {x : QMat n × QMat n} (h : Rounded B H' x) (hB : B.det ≠ 0) (hH : H'.det ≠ 0)
include h hB hH

theorem Rounded.det_smul_ne : x.1.det ≠ 0 := h.basis ▸ Rand.det_smul_ne (det_redOf_ne (det_mul_ratM_ne hB hH))

/-- `Y = S ℒ^*` has the basis `S N⁻¹ = Ũ⁻¹ B'`. -/
theorem Rounded.yLat_eq : (dilation n : ℚ) • (ratM (coords x.1 x.2))⁻¹ = x.2⁻¹ * redOf (B * ratM H') ∧
    (x.2⁻¹ * redOf (B * ratM H')).det ≠ 0 ∧
      yLat (dualHnf x.1 x.2) = Common.latticeOf (x.2⁻¹ * redOf (B * ratM H')) := by
  have scaled := h.det_smul_ne hB hH
  have basis := det_redOf_ne (det_mul_ratM_ne hB hH)
  have hN : (coords x.1 x.2)ᵀ.det ≠ 0 := (det_transpose _).trans_ne (det_coords_ne scaled h.det_ne h.le)
  have inverse : x.1⁻¹ = (dilation n : ℚ) • (redOf (B * ratM H'))⁻¹ := by
    rw [h.basis, Matrix.inv_smul_of_ne (by positivity), inv_inv]
  have same : (dilation n : ℚ) • (ratM (coords x.1 x.2))⁻¹ = x.2⁻¹ * redOf (B * ratM H') := by
    conv_rhs => rw [eq_mul_coords scaled h.le, Matrix.mul_inv_rev, inverse, Matrix.mul_smul, Matrix.smul_mul,
      nonsing_inv_mul_cancel_right _ _ basis.isUnit]
  refine ⟨same, by simp [h.det_ne, basis], ?_⟩
  rw [← same, yLat, dualHnf, (hnfCols_spec hN).2.1, dual_latI hN, transpose_nonsing_inv, lat_smul, Rat.cast_natCast]
  rfl

/-- So `Ũ Y = M'`. -/
theorem Rounded.img_yLat : linearImage (lin (matR x.2)) (yLat (dualHnf x.1 x.2)) = Common.latticeOf (B * ratM H') := by
  rw [(h.yLat_eq hB hH).2.2, ← lat_mul, mul_nonsing_inv_cancel_left _ _ h.det_ne.isUnit,
    lat_redOf (det_mul_ratM_ne hB hH)]

/-- `w̄ = Ũ y ∈ M'` -/
theorem Rounded.smul_mulVec_mem {u : QVec n} (hu : toSpace u ∈ dual (latI (dualHnf x.1 x.2))) :
    toSpace ((dilation n : ℚ) • x.2 *ᵥ u) ∈ Common.latticeOf (B * ratM H') :=
  Rand.smul_mulVec_mem (ofMat_mem_homLat.2 (h.img_yLat hB hH).le) hu

theorem Rounded.reached (el : Eligible (dualHnf x.1 x.2)) : Reached B (dualHnf x.1 x.2) x.2 :=
  ⟨el, h.det_ne, ofMat_mem_homLat.2 ((h.img_yLat hB hH).trans_le (Common.latP_le_latP_iff.2 ⟨H', rfl⟩))⟩

end

/-- PAPER. P02 (14.4), the bound. -/
theorem opNorm_score_le {U : RMat n} (h : ‖U - 1‖ ≤ t) : ‖score U‖ ≤ 700 * t * (1 + t) * n + n := by
  have one : ‖(1 : RMat n)‖ ≤ 1 := l2_opNorm_one_le
  have ht := (norm_nonneg _).trans h
  have transp : ‖Uᵀ‖ ≤ 1 + t := by grw [l2_opNorm_transpose, ← add_sub_cancel 1 U, norm_add_le, one, h]
  have factor : 2 * π / rW n ^ 2 ≤ 700 * n := by
    rw [rW_sq, div_div_eq_mul_div, div_one]
    nlinarith [pi_lt_d2, n.cast_nonneg (α := ℝ)]
  grw [score, norm_sub_le, norm_smul, norm_smul, norm_of_nonneg (by positivity), norm_natCast, norm_mul_le, factor, h,
    transp, one]
  exact le_of_eq (by ring)

end

/-! ## Section 14.1: step 2 of the query procedure (Lemma 14.2 (a), Remark 14.3) -/

variable {n : ℕ}

section
variable {α β : Type} {μ : PMF α}

/-- Only one value of the first part leads to `b`. -/
theorem real_bind_single {f : α → PMF β} {b : β} (a : α) (h : ∀ a' ∈ μ.support, b ∈ (f a').support → a' = a) :
    (μ >>= f).real b = μ.real a * (f a).real b := by
  refine (PMF.real_bind ..).trans (tsum_eq_single a fun a' ne => ?_)
  exact mul_eq_zero.2 ((em (a' ∈ μ.support)).symm.imp PMF.real_eq_zero fun ha => PMF.real_eq_zero (mt (h a' ha) ne))

theorem real_orFail {μ : PMF (Option α)} {k : α → PMF (Option β)} {b : β} (a : α)
    (h : ∀ a', some a' ∈ μ.support → some b ∈ (k a').support → a' = a) :
    (μ >>= orFail k).real (some b) = μ.real (some a) * (k a).real (some b) :=
  real_bind_single (some a) fun
    | none, _, hb => nomatch (PMF.mem_support_pure_iff ..).1 hb
    | some a', ha, hb => congrArg some (h a' ha hb)

theorem real_bind_pure {f : α → β} (a : α) (h : ∀ a', f a = f a' → a' = a) :
    (μ >>= fun a' => pure (f a')).real (f a) = μ.real a := by
  refine (real_bind_single a fun a' _ ha => h a' ((PMF.mem_support_pure_iff ..).1 ha)).trans ?_
  simp [PMF.real_pure]

theorem real_keep {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) (a : α) :
    (PMF.bernoulliReal θ >>= fun keep => pure (if keep then some a else none)).real (some a) = θ :=
  (real_bind_pure (f := fun keep : Bool => if keep then some a else none) true (by simp)).trans
    (PMF.real_bernoulliReal hθ).1

theorem eq_of_mem_keep {μ : PMF Bool} {a b : α}
    (h : some b ∈ (μ >>= fun keep => pure (if keep then some a else none)).support) : a = b := by
  obtain ⟨_ | _, -, e⟩ := (PMF.mem_support_bind_iff ..).1 h <;> cases (PMF.mem_support_pure_iff ..).1 e
  rfl

end

/-- The set `I` of step 2. -/
theorem mem_range_iff {x : ℚ} (hx : 0 < x) (d : ℕ) :
    ⌊49 / 100 * x⌋₊ + 1 ≤ d ∧ d < ⌈205 / 100 * x⌉₊ ↔ 49 / 100 * x < d ∧ d < 205 / 100 * x := by
  rw [Nat.succ_le_iff, Nat.floor_lt (by positivity), Nat.lt_ceil]

/-- PAPER. P02 Section 14.1, after Algorithm 14.1: `|I| ≤ 4 d` for all `d ∈ I`, where `x = m₀ / d_*`; step 2 counts `I`
by the ends of the interval. -/
theorem card_le_four_mul {x : ℚ} (hx : 0 < x) :
    let I : Set ℕ := {d | 49 / 100 * x < d ∧ d < 205 / 100 * x}
    I.ncard = ⌈205 / 100 * x⌉₊ - (⌊49 / 100 * x⌋₊ + 1) ∧ ∀ d ∈ I, I.ncard ≤ 4 * d := by
  intro I
  have count : I.ncard = ⌈205 / 100 * x⌉₊ - (⌊49 / 100 * x⌋₊ + 1) := by
    rw [← Nat.card_Ico, ← Set.ncard_coe_finset]
    exact congrArg _ (Set.ext fun d => (mem_range_iff hx d).symm.trans (by simp))
  refine ⟨count, fun d ⟨hd, _⟩ => count ▸ ?_⟩
  rcases le_or_gt (5 / 2) x with large | small
  · have card : ((⌈205 / 100 * x⌉₊ - (⌊49 / 100 * x⌋₊ + 1) : ℕ) : ℚ) < 156 / 100 * x + 1 := by
      have ceil : (⌈205 / 100 * x⌉₊ : ℚ) < 205 / 100 * x + 1 := Nat.ceil_lt_add_one (by positivity)
      have floor : 49 / 100 * x < ⌊49 / 100 * x⌋₊ + 1 := Nat.lt_floor_add_one _
      obtain le | lt := le_or_gt (⌊49 / 100 * x⌋₊ + 1) ⌈205 / 100 * x⌉₊
      · push_cast [Nat.cast_sub le]
        linarith
      · rw [Nat.sub_eq_zero_of_le lt.le, Nat.cast_zero]
        positivity
    exact Nat.cast_le (α := ℚ).1 (by push_cast [-Nat.cast_sub]; linarith)
  · have within (k) (hk : k < ⌈205 / 100 * x⌉₊) : k ≤ 5 :=
      Nat.lt_succ_iff.1 (hk.trans_le (Nat.ceil_le.2 (by push_cast; linarith)))
    have five (h : 5 < ⌈205 / 100 * x⌉₊) : 243 / 100 < x := by
      linarith [Nat.lt_ceil.1 h, Nat.cast_ofNat (R := ℚ) (n := 5)]
    have not_one (h : 243 / 100 < x) : 1 ≤ ⌊49 / 100 * x⌋₊ := Nat.le_floor (by push_cast; linarith)
    have pos : 0 < d := Nat.cast_pos (α := ℚ).1 (by linarith)
    have := within 6
    have := not_one ∘ five
    omega

theorem keep_le_one {x : ℚ} (hx : 0 < x) (j : ℕ) :
    ((⌈205 / 100 * x⌉₊ - (⌊49 / 100 * x⌋₊ + 1) : ℕ) / (4 * (⌊49 / 100 * x⌋₊ + 1 + j : ℕ)) : ℚ) ≤ 1 := by
  rw [div_le_one (by positivity)]
  obtain ⟨count, le⟩ := card_le_four_mul hx
  have least (h : ⌊49 / 100 * x⌋₊ + 1 < ⌈205 / 100 * x⌉₊) := count ▸ le _ ((mem_range_iff hx _).1 ⟨le_rfl, h⟩)
  norm_cast
  omega

theorem div_prod_pos {m₀ : ℚ} (hm : 0 < m₀) {z : Fin n → ℕ} (hz : ∀ i, 1 ≤ z i) : 0 < m₀ / (∏ i, z i : ℕ) :=
  div_pos hm (Nat.cast_pos.2 (Finset.prod_pos fun i _ => hz i))

theorem one_le_withFirst {d : ℕ} {z : Fin n → ℕ} (hd : 1 ≤ d) (hz : ∀ i, 1 ≤ z i) (i) : 1 ≤ withFirst d z i := by
  unfold withFirst
  split
  exacts [hd, hz i]

/-- PAPER. P02 Section 14.1, after Algorithm 14.1: for each `d ∈ I` the probability that `d_1 = d` and the step does not
fail is `1 / (4 d)`; `x = m₀ / d_*`. -/
theorem firstEntry_real {x : ℚ} (hx : 0 < x) (d : ℕ) :
    (firstEntry (exact n) x).real (some d) = if 49 / 100 * x < d ∧ d < 205 / 100 * x then 1 / (4 * (d : ℝ)) else 0 := by
  have keep := keep_le_one hx
  simp only [← mem_range_iff hx, firstEntry, exact_step, exact_draw, exact_failIf, pure_bind]
  generalize ⌊49 / 100 * x⌋₊ + 1 = lo, ⌈205 / 100 * x⌉₊ = hi at *
  split_ifs with zero mem mem
  · omega
  · exact (PMF.real_pure ..).trans (ite_eq_right nofun)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le mem.1
    have pos : 1 ≤ hi - lo := by omega
    rw [real_bind_single j fun j' _ h => Nat.add_left_cancel (eq_of_mem_keep h), exact, real_uniformBelow pos,
      ite_eq_left (by omega), real_keep ⟨by positivity, mod_cast keep j⟩]
    push_cast [-Nat.cast_sub]
    field_simp
  · refine PMF.real_eq_zero fun h => mem ?_
    obtain ⟨j, hj, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    have lt : j < hi - lo := by_contra fun e => hj (by rw [exact, uniformBelow_apply (by omega), ite_eq_right e])
    have := eq_of_mem_keep h
    omega

theorem hnfLaw_real {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i) {H : IMat n} (hH : IsHermiteForm H) (diag : ∀ i, H i i = d i) :
    (hnfLaw d).real H = ∏ i, (d i : ℝ)⁻¹ ^ (n - 1 - i) := by
  simp [PMF.real, hnfLaw_apply d hd, hH, diag, ENNReal.toReal_prod]

/-- The probability that `d_j = m_j` for all `j ≥ 2`. -/
theorem zetasLaw_real_withFirst {k : ℕ} {d : Fin (k + 1) → ℕ} (hd : ∀ i, 1 ≤ d i) :
    (zetasLaw (k + 1)).real (withFirst 1 d) = (∏ i : Fin k, (d i.succ : ℝ)⁻¹ ^ (i.1 + 1 + 1)) / Zn (k + 1) := by
  rw [zetasLaw, PMF.real_pi, Fin.prod_univ_succ, Zn_succ_eq_prod, ← Finset.prod_div_distrib]
  simp [withFirst, PMF.real_pure, zetaLaw_real, Nat.one_le_iff_ne_zero.1 (hd _)]

theorem mem_support_hnfLaw {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i) {H : IMat n} (h : H ∈ (hnfLaw d).support) :
    IsHermiteForm H ∧ ∀ i, H i i = d i := by_contra fun no => h (by rw [hnfLaw_apply d hd, ite_eq_right no])

/-- The choices that lead to `H` in step 2 are determined by the diagonal of `H`. -/
private theorem eq_of_mem_support {x : ℚ} (hx : 0 < x) {z : Fin n → ℕ} (hz : ∀ i, 1 ≤ z i) {d : ℕ} {H : IMat n}
    (hd : some d ∈ (firstEntry (exact n) x).support)
    (hH : some H ∈ ((exact n).hnf (withFirst d z) >>= fun H => pure (some H)).support) :
    IsHermiteForm H ∧ ∀ i, H i i = withFirst d z i := by
  obtain ⟨H', mem, e⟩ := (PMF.mem_support_bind_iff ..).1 hH
  obtain rfl : H = H' := Option.some.inj ((PMF.mem_support_pure_iff ..).1 e)
  refine mem_support_hnfLaw (one_le_withFirst (Nat.pos_of_ne_zero ?_) hz) mem
  rintro rfl
  exact PMF.mem_support_iff_real.1 hd (by simp [firstEntry_real hx])

/-- The computation in the proof of Lemma 14.2 (a), for `M' = B H ℤ^n`, which has index `det H`. -/
theorem sparsify_real (hn : 1 ≤ n) {m₀ : ℚ} (hm : 0 < m₀) {H : IMat n} (hH : IsHermiteForm H) :
    (sparsify (exact n) m₀).real (some H) =
      if 0.49 < H.det / m₀ ∧ H.det / m₀ < 2.05 then (H.det : ℝ)⁻¹ ^ n / (4 * Zn n) else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨d, hd⟩ : ∃ d : Fin (k + 1) → ℕ, ∀ i, H i i = d i := ⟨_, fun i => (Int.toNat_of_nonneg (hH.pos i).le).symm⟩
  have pos (i) : 1 ≤ d i := Int.natCast_pos.1 (hd i ▸ hH.pos i)
  have pos' : ∀ i, 1 ≤ withFirst 1 d i := one_le_withFirst le_rfl pos
  have same : withFirst (d 0) (withFirst 1 d) = d := funext (Fin.cases rfl fun _ => rfl)
  have index : H.det = (d 0 * ∏ i, withFirst 1 d i : ℕ) := by simp [hH.det_eq, hd, Fin.prod_univ_succ, withFirst]
  have range :
      49 / 100 * (m₀ / (∏ i, withFirst 1 d i : ℕ)) < d 0 ∧ d 0 < 205 / 100 * (m₀ / (∏ i, withFirst 1 d i : ℕ)) ↔
      0.49 < H.det / m₀ ∧ H.det / m₀ < 2.05 := by
    have rest : (0 : ℚ) < (∏ i, withFirst 1 d i : ℕ) := Nat.cast_pos.2 (Finset.prod_pos fun i _ => pos' i)
    rw [index, lt_div_iff₀ hm, div_lt_iff₀ hm, ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ rest, lt_div_iff₀ rest]
    norm_num
  have product : (∏ i : Fin k, (d i.succ : ℝ)⁻¹ ^ (i.1 + 1 + 1)) / Zn (k + 1) *
      (1 / (4 * (d 0 : ℝ)) * ∏ i, (d i : ℝ)⁻¹ ^ (k + 1 - 1 - i)) = (∏ i, (d i : ℝ)⁻¹ ^ (k + 1)) / (4 * Zn (k + 1)) := by
    have split (i : Fin k) :
        (d i.succ : ℝ)⁻¹ ^ (k + 1) = (d i.succ : ℝ)⁻¹ ^ (i.1 + 1 + 1) * (d i.succ : ℝ)⁻¹ ^ (k - i.succ) := by
      rw [← pow_add, Fin.val_succ, show i.1 + 1 + 1 + (k - (i + 1)) = k + 1 by omega]
    simp only [Fin.prod_univ_succ, split, Finset.prod_mul_distrib, Nat.add_sub_cancel, Fin.val_zero, Nat.sub_zero]
    ring
  simp only [sparsify, exact_step, exact_draw, pure_bind]
  rw [real_bind_single (withFirst 1 d) fun z hz h => ?_, real_orFail (d 0) fun d' hd' h => ?_,
    real_bind_pure H fun _ e => (Option.some.inj e).symm, firstEntry_real (div_prod_pos hm pos'),
    if_congr range rfl rfl, same, exact, hnfLaw_real pos hH hd, zetasLaw_real_withFirst pos]
  · split_ifs
    · rw [product, hH.det_eq, Int.cast_prod, ← Finset.prod_inv_distrib, ← Finset.prod_pow]
      simp only [hd, Int.cast_natCast]
    · simp
  · exact_mod_cast ((eq_of_mem_support (div_prod_pos hm pos') pos' hd' h).2 0).symm.trans (hd 0)
  · obtain ⟨_ | d', hd', h⟩ := (PMF.mem_support_bind_iff ..).1 h
    · exact nomatch (PMF.mem_support_pure_iff ..).1 h
    have diag :=
      (eq_of_mem_support (div_prod_pos hm fun i => (zetasLaw_pos hz i).1) (fun i => (zetasLaw_pos hz i).1) hd' h).2
    exact funext (Fin.cases ((zetasLaw_pos hz 0).2 rfl) fun i => mod_cast (diag i.succ).symm.trans (hd i.succ))

theorem isHermite_of_mem_support {m₀ : ℚ} (hm : 0 < m₀) {H : IMat n} (h : some H ∈ (sparsify (exact n) m₀).support) :
    IsHermiteForm H := by
  simp only [sparsify, exact_step, exact_draw, pure_bind] at h
  obtain ⟨z, hz, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨_ | d, hd, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  · exact nomatch (PMF.mem_support_pure_iff ..).1 h
  · exact (eq_of_mem_support (div_prod_pos hm fun i => (zetasLaw_pos hz i).1) (fun i => (zetasLaw_pos hz i).1) hd h).1

/-- Step 2 produces the sublattice `B H ℤ^n` exactly when it draws `H`. -/
theorem pr_sparsify_hnf {m₀ : ℚ} (hm : 0 < m₀) {B : RMat n} (hB : B.det ≠ 0) {H : IMat n} (h : IsHermiteForm H) :
    (sparsify (exact n) m₀).prob {o | ∃ H' ∈ o, latM (B * realM H') = latM (B * realM H)} =
      (sparsify (exact n) m₀).real (some H) := by
  rw [← PMF.pr_singleton]
  refine le_antisymm (PMF.pr_le_of_support ?_) (PMF.pr_mono _ (by rintro _ rfl; exact ⟨H, rfl, rfl⟩))
  rintro _ mem ⟨H', rfl, e⟩
  exact congrArg some ((isHermite_of_mem_support hm mem).eq_of_latM h hB e)

/-- PAPER. P02 Lemma 14.2 (a); step 2 is run with `m₀ = |det U₁| / det M`. -/
theorem pr_sparsify (hn : 1 ≤ n) {B U₁ : QMat n} (hB : B.det ≠ 0) (hU : U₁.det ≠ 0) (M' : Subs (Common.latticeOf B)) :
    let m₀ := |U₁.det| / |B.det|
    (m₀ : ℝ) = |(U₁.det : ℝ)| / covolume (Common.latticeOf B) ∧
    (sparsify (exact n) m₀).prob {o | ∃ H ∈ o, Common.latticeOf (B * ratM H) = M'} =
      if 0.49 < M'.index / m₀ ∧ M'.index / m₀ < 2.05 then (M'.index : ℝ)⁻¹ ^ n / (4 * Zn n) else 0 := by
  intro m₀
  have hm : 0 < m₀ := by positivity
  obtain ⟨H, ⟨hermite, lattice, index⟩, -⟩ := existsUnique_hnf (det_matR_ne hB) M'.2.1 M'.2.2
  refine ⟨by simp [m₀, covol_lat hB], ?_⟩
  simp only [lat_eq_latM, Matrix.map_mul, map_intCast_map]
  rw [← lattice, pr_sparsify_hnf hm (det_matR_ne hB) hermite, sparsify_real hn hm hermite, index]
  simp [Subs.index, lat_eq_latM]

/-- PAPER. P02 Remark 14.3; step 2 is that of Lemma 14.2 (a) with `m₀ = S^n`. -/
theorem sampleWn_real (hn : nZero ≤ n) : (sampleWn (exact n)).prob {o | o ≠ none} = cW n / 4 ∧ 0.17 < cW n / 4 ∧
    ∀ H, (sampleWn (exact n)).real (some H) / (sampleWn (exact n)).prob {o | o ≠ none} = (WnZ n).real H := by
  have hc : 0.69 ≤ cW n := (cW_mem hn).2.1
  have one (H) : (sampleWn (exact n)).real (some H) = cW n / 4 * (WnZ n).real H := by
    simp only [sampleWn, exact_draw, exact_bernW]
    rw [real_orFail H fun H' _ => eq_of_mem_keep, real_keep (tent_mem _)]
    by_cases hH : IsHermiteForm H
    · rw [sparsify_real (one_le_of_large hn) (by positivity) hH, WnZ_real_of_isHermite (one_le_of_large hn) hH]
      simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_natCast]
      split_ifs with range
      · field_simp
      · rw [(tent_eq_zero (div_pos hH.det_cast_pos (by positivity))).2, mul_zero, mul_zero, zero_div, mul_zero]
        generalize H.det = d at range
        simp only [← Rat.cast_lt (K := ℝ), not_and_or, not_lt] at range
        push_cast at range
        exact range.imp (by intro; linarith) (by intro; linarith)
    · rw [PMF.real_eq_zero (mt (isHermite_of_mem_support (by positivity)) hH), WnZ_real (one_le_of_large hn),
        latticeWeight, ite_eq_right hH]
      simp
  have success : (sampleWn (exact n)).prob {o | o ≠ none} = cW n / 4 := by
    rw [show {o : Option (IMat n) | o ≠ none} = {none}ᶜ from rfl, PMF.pr_compl, PMF.pr_singleton,
      PMF.real_none_eq one, sub_sub_cancel]
  exact ⟨success, by linarith, fun H => by rw [one, success, mul_div_cancel_left₀ _ (by linarith)]⟩

end QL.P02.Rand
