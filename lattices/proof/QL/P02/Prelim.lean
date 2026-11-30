/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Probe.Coins
import QL.Lattice.Lwe.SIS
public import QL.Algo.Draw.Gaussian.Cdf
public import QL.Lattice.Geometry.Transference
public import QL.Data.Real.Closure
import QL.Algo.Lattice.Qary
import QL.P02.Background.Basic
import QL.Text.Alg.Law.Chance
import QL.Lattice.Smoothing.Bounds
import QL.Gauss.Continuous.Tail
import QL.Lattice.Euclid.Flag.DualBasis
public import QL.Lattice.Euclid.Flag.Basic
import QL.Lattice.Reduce.Reduced
public import QL.Lattice.Smoothing.Moment

/-! # Paper 2, Sections 1.1 and 2, single items of Sections 3, 5, 12, 13 and Appendix A; paper 3, Sections 1 and 4.1

Indices start at `0`: the member `i` of a family is the paper's member `i + 1`. A rational basis is the list of its
columns, and `Poly` says that a function is computed in polynomial time. -/

public section

namespace QL.P02.Prelim

open Euclid InnerProductSpace Real ProbabilityTheory Topology Finset
open scoped Pointwise

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X X₁ Λ : Submodule ℤ F} {k m n q : ℕ}
  {b : Fin k → F} {s : ℝ} {c : F}

/-! ## Lattices -/

/-- PAPER. P02 Section 2.1; P03 Section 1.1: Siegel's condition follows from size reduction and Lovász's condition. -/
theorem isRed_of_lovasz (size : ∀ i j, j < i → |⟪b i, gramSchmidt ℝ b j⟫_ℝ| ≤ 1 / 2 * ‖gramSchmidt ℝ b j‖ ^ 2)
    (lovasz : ∀ i j : Fin k, (j : ℕ) = i + 1 →
      3 / 4 * ‖gramSchmidt ℝ b i‖ ^ 2 ≤
        ‖gramSchmidt ℝ b j + (⟪b j, gramSchmidt ℝ b i⟫_ℝ / ‖gramSchmidt ℝ b i‖ ^ 2) • gramSchmidt ℝ b
          i‖ ^ 2) : IsSiegelReduced b := by
  refine ⟨size, fun i j e => ?_⟩
  have lt : i < j := Fin.lt_def.2 (by omega)
  have h := lovasz i j e
  have le : |⟪b j, gramSchmidt ℝ b i⟫_ℝ / ‖gramSchmidt ℝ b i‖ ^ 2| ≤ 1 / 2 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg ‖_‖)]
    exact div_le_of_le_mul₀ (sq_nonneg _) (by norm_num) (size j i lt)
  rw [norm_add_sq_real, inner_smul_right, gramSchmidt_orthogonal ℝ b lt.ne', norm_smul, mul_pow, norm_eq_abs] at h
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) le 2) (sq_nonneg ‖gramSchmidt ℝ b i‖)]

/-- PAPER. P02 Section 13.2; P03 Section 1.1: the Hermite normal form of a sublattice of `ℤ^n` of finite index exists,
is unique, and is `hnfCols N`. -/
theorem hermite_iff {N : Rand.IMat n} (h : N.det ≠ 0) (H) :
    IsHermiteForm H ∧ latI H = latI N ↔ H = hnfCols N :=
  have h' := hnfCols_spec h
  ⟨fun e => e.1.unique h'.1 (e.2.trans h'.2.1.symm), fun e => e ▸ ⟨h'.1, h'.2.1⟩⟩

/-- PAPER. P02 Section 2.1; P03 Section 1.1: `b̃_i` is the component of `b_i` orthogonal to the earlier members. -/
theorem gs_eq_component [FiniteDimensional ℝ F] (b : Fin k → F) (i : Fin k) :
    gramSchmidt ℝ b i = (Submodule.span ℝ (b '' Set.Iio i))ᗮ.starProjection (b i) :=
      gramSchmidtVector_eq_projAlong b i

/-- PAPER. P02, after Fact 2.1: `‖b_l‖² ≤ ‖b̃_l‖² + ¼ ∑ ‖b̃_j‖² ≤ 2^(l-1) ‖b̃_l‖²`. -/
theorem norm_sq_chain (red : IsSiegelReduced b) (l : Fin k) :
    ‖b l‖ ^ 2 ≤ ‖gramSchmidt ℝ b l‖ ^ 2 + 1 / 4 * ∑ j ∈ Iio l, ‖gramSchmidt ℝ b j‖ ^ 2 ∧
    ‖gramSchmidt ℝ b l‖ ^ 2 + 1 / 4 * ∑ j ∈ Iio l, ‖gramSchmidt ℝ b j‖ ^ 2 ≤
      2 ^ (l : ℕ) * ‖gramSchmidt ℝ b l‖ ^ 2 :=
  ⟨red.size.norm_sq_le l, red.add_quarter_sum_le l⟩

variable [FiniteDimensional ℝ F]

/-- PAPER. P02 Section 2.1; P03 Section 1.1: the lattices are the sets `B ℤ^n` for a basis `B`, and the subgroups of a
lattice are lattices. -/
theorem isLat_iff :
    (IsDiscreteLattice X ↔ ∃ (k : ℕ) (b : Fin k → F), IsBasis b X) ∧
      (IsDiscreteLattice X → X₁ ≤ X → IsDiscreteLattice X₁) :=
  ⟨⟨fun h => ⟨_, exists_isBasis h⟩, fun ⟨_, _, hb⟩ => hb.isLat⟩, fun h => h.mono⟩

/-- PAPER. P02 Section 2.1; P03 Section 1.1: `det X = det(Bᵀ B)^(1/2)`, the dual basis is a basis of the dual lattice,
and `det {0} = 1`. -/
theorem covol_eq_sqrt (hb : IsBasis b X) :
    covolume X = √(Matrix.gram ℝ b).det ∧ IsBasis (dualFamily b) (dual X) ∧ covolume (⊥ : Submodule ℤ F) = 1 :=
  ⟨by rw [← hb.covol_sq, sqrt_sq hb.isLat.covol_pos.le], hb.dual, covol_bot⟩

/-- PAPER. P02 Section 2.1: `Λ ⊗ Π` is a lattice. -/
theorem isLat_tensor {P : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (h : IsDiscreteLattice Λ) (hP : IsDiscreteLattice P) :
    IsDiscreteLattice (latTensor Λ P) := (isLat_latTensor h hP).1

/-- PAPER. P02 Section 2.1; P03 Section 1.1: the quotient is a lattice of rank `rk X - rk X₁` and determinant
`det X / det X₁`. -/
theorem along_spec (h : IsDiscreteLattice X) (hs : IsSaturated X₁ X) :
    IsDiscreteLattice (quotientLattice X₁ X) ∧ latticeRank (quotientLattice X₁ X) = latticeRank X - latticeRank X₁ ∧
      covolume (quotientLattice X₁ X) = covolume X / covolume X₁ :=
  ⟨hs.isLat_along h, eq_tsub_of_add_eq (hs.rk_along_add h), by
    rw [hs.covol_eq_mul h, mul_div_cancel_left₀ _ (h.mono hs.le).covol_pos.ne']⟩

/-- PAPER. P02 Fact 2.1 (a); P03 Fact 1.1 (a): the inequalities. -/
theorem lll_bounds (hb : IsBasis b X) (red : IsSiegelReduced b) :
    (∀ i j : Fin k, i ≤ j → ‖gramSchmidt ℝ b i‖ ≤ √2 ^ ((j : ℕ) - i) * ‖gramSchmidt ℝ b j‖) ∧
      (∀ i, ‖b i‖ ≤ √k * maxGramSchmidtNorm b) ∧ ∀ i : Fin k,
        (√2 ^ (k - (i + 1)))⁻¹ * ‖gramSchmidt ℝ b i‖ ≤ successiveMinimum X (i + 1) ∧
          successiveMinimum X (i + 1) ≤ (Iic i).sup' nonempty_Iic (‖b ·‖) ∧
        (Iic i).sup' nonempty_Iic (‖b ·‖) ≤ √2 ^ (i : ℕ) * ‖gramSchmidt ℝ b i‖ := by
  refine ⟨fun _ _ => red.norm_gramSchmidtVector_le, red.size.norm_le, fun i => ?_⟩
  obtain ⟨lower, ⟨l, hl, middle⟩, upper⟩ := red.lam_mem hb i
  exact ⟨lower, middle.trans (le_sup' (‖b ·‖) (mem_Iic.2 hl)), sup'_le _ _ fun l hl => upper l (mem_Iic.1 hl)⟩

/-- PAPER. P02 Fact 2.1 (b); P03 Fact 1.1 (b): the basis exists, for real lattices. -/
theorem exists_basis_gs_le (h : IsDiscreteLattice X) {u : Fin k → F} (hu : IsFull X u) :
    ∃ b' : Fin k → F, IsBasis b' X ∧ ∀ j, ‖gramSchmidt ℝ b' j‖ ≤ ‖gramSchmidt ℝ u j‖ ∧
      ‖gramSchmidt ℝ u j‖ ≤ ‖u j‖ :=
  (exists_isBasis_gramSchmidtVector_le h hu).imp fun _ h => ⟨h.1, fun j => ⟨h.2 j, norm_gramSchmidtVector_le u j⟩⟩

omit [FiniteDimensional ℝ F] in
/-- PAPER. P02 Fact 2.1 (d), without the computation (`BasisAlgorithms`). -/
theorem nearest_plane (hb : IsBasis b X) : ∃ (NP : F → F) (x : F → Fin k → ℝ), ∀ t ∈ linearSpan X,
    (∀ y x', y ∈ X ∧ (∀ i, x' i ∈ Set.Ico (-(1 / 2) : ℝ) (1 / 2)) ∧ t = y + ∑ i, x' i • gramSchmidt ℝ b i ↔
      y = NP t ∧ x' = x t) ∧
    (∀ y ∈ X, NP (t + y) = NP t + y) ∧ (‖t‖ < 1 / 2 * ⨅ i, ‖gramSchmidt ℝ b i‖ → NP t = 0) ∧
      (IsSiegelReduced b → ‖t - NP t‖ ≤ √2 ^ k * Metric.infDist t X) := by
  choose! p decomposes unique using fun t (ht : t ∈ linearSpan X) => existsUnique_nearest hb ht
  obtain rfl := hb.spannedLattice_eq
  have nearest (t) (ht : t ∈ linearSpan (spannedLattice b)) : IsNearest b t (p t).1 :=
    ⟨(decomposes t ht).1, _, (decomposes t ht).2⟩
  refine ⟨fun t => (p t).1, fun t => (p t).2, fun t ht =>
    ⟨fun y x' => ?_, fun x hx => ?_, fun short => ?_, fun red => ?_⟩⟩
  · exact ⟨fun h => Prod.ext_iff.1 (unique t ht (y, x') h), fun ⟨hy, hx⟩ => hy ▸ hx ▸ decomposes t ht⟩
  · exact (nearest _ (add_mem ht (Submodule.subset_span hx))).unique hb.indep ((nearest t ht).add hx)
  · refine (nearest t ht).unique hb.indep (isNearest_zero hb.indep (hb.linearSpan_eq ▸ ht) fun i => short.trans_le ?_)
    gcongr
    exact ciInf_le (Set.finite_range _).bddBelow i
  · rw [← inv_mul_le_iff₀ (by positivity)]
    refine (Metric.le_infDist ⟨0, zero_mem _⟩).2 fun x hx => ?_
    rw [inv_mul_le_iff₀ (by positivity), dist_eq_norm]
    exact (nearest t ht).norm_sub_le hb.indep red x hx

/-- PAPER. P02 Fact 2.1 (f); P03 Fact 1.1 (e). The last claim holds for every linear map. -/
theorem gs_norms {F' : Type} [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']
    (hb : IsBasis b X) :
    covolume X = ∏ i, ‖gramSchmidt ℝ b i‖ ∧
      (∀ i : Fin k, (Ici i).inf' nonempty_Ici (‖gramSchmidt ℝ b ·‖) ≤ successiveMinimum X (i + 1)) ∧
      ∀ (A : F →L[ℝ] F') i, ‖gramSchmidt ℝ (A ∘ b) i‖ ≤ ‖A‖ * ‖gramSchmidt ℝ b i‖ := by
  refine ⟨hb.covol_eq, fun i => hb.le_lam i fun j hj => inf'_le (‖gramSchmidt ℝ b ·‖) (mem_Ici.2 hj), fun A => ?_⟩
  exact norm_gramSchmidtVector_map_le (A := (A : F →ₗ[ℝ] F')) fun x _ => A.le_opNorm x

/-- PAPER. P02 Fact 2.1 (g), for the rank `k + 1`. -/
theorem dual_bases {b : Fin (k + 1) → F} (hb : IsBasis b X) : 1 / ⨆ j, ‖dualFamily b j‖ ≤ successiveMinimum X 1 ∧
    dualFamily b (.last k) = (‖gramSchmidt ℝ b (.last k)‖ ^ 2)⁻¹ • gramSchmidt ℝ b (.last k) ∧
      ∀ i, ‖gramSchmidt ℝ (dualFamily b ∘ Fin.rev) i‖ = 1 / ‖gramSchmidt ℝ b i.rev‖ := by
  refine ⟨?_, dualFamily_last hb.indep, fun i => (norm_gs_dualFamily_rev hb.indep i).trans (one_div _).symm⟩
  obtain ⟨j, le⟩ := hb.exists_inv_dual_le k.succ_pos
  rw [one_div]
  exact (inv_anti₀ (norm_pos_iff.2 (hb.dual.indep.ne_zero j)) (Finite.le_ciSup (‖dualFamily b ·‖) j)).trans le

private theorem ofFn_blocks {α : Type} {m : ℕ → ℕ} (c : ∀ i, Fin (m i) → α) (j : ℕ) :
    List.ofFn (blocks c j) = (List.range j).flatMap fun i => List.ofFn (c i) := by
  induction j with
  | zero => rfl
  | succ j ih => exact (List.ofFn_fin_append ..).trans (by simp [List.range_succ, ih])

/-- PAPER. P02 Fact 2.1 (h); P03 Fact 1.1 (f): `c i` lifts a basis of `Y (i + 1) / Y i`, and `b` is the
concatenation. -/
theorem basis_of_blocks (_h : IsDiscreteLattice X) {Y : ℕ → Submodule ℤ F} {j : ℕ} (first : Y 0 = ⊥) (last : Y j = X)
    (primitive : ∀ i ≤ j, IsSaturated (Y i) X) (chain : ∀ i < j, Y i < Y (i + 1)) {m : ℕ → ℕ} {c : ∀ i, Fin (m i) → F}
    (mem : ∀ i < j, ∀ l, c i l ∈ Y (i + 1))
    (bases : ∀ i < j, IsBasis ((linearSpan (Y i))ᗮ.starProjection ∘ c i) (quotientLattice (Y i) (Y (i + 1))))
    (concat : List.ofFn b = (List.range j).flatMap fun i => List.ofFn (c i)) :
    IsBasis b X ∧ List.ofFn (‖gramSchmidt ℝ b ·‖) =
      (List.range j).flatMap fun i => List.ofFn (‖gramSchmidt ℝ ((linearSpan (Y i))ᗮ.starProjection ∘ c i) ·‖) := by
  obtain ⟨basis, same⟩ := isBasis_blocks first primitive (fun i hi => (chain i hi).le) mem bases
  rw [← ofFn_blocks] at concat
  obtain rfl : k = blockLen m j := by simpa using congrArg List.length concat
  obtain rfl := List.ofFn_injective concat
  refine ⟨last ▸ basis, ?_⟩
  have norms := congrArg (List.map norm ∘ List.ofFn) same
  simpa only [ofFn_blocks, List.map_flatMap, List.map_ofFn, Function.comp_def] using norms

/-! ## Problems -/

/-- PAPER. P02, after Definition 1.1; P03, after Definition 1.3: the solutions are the nonzero vectors of `Λ^⊥(𝐀)` of
norm at most `β`. -/
theorem sis_sol_iff {β : ℝ} {A : Matrix (Fin n) (Fin m) (ZMod q)} {z : Fin m → ℤ} :
    (Common.SIS n m q β).IsSolution A z ↔
    toSpace (fun j => z j) ∈ Common.kernelLattice A ∧ toSpace (fun j => (z j : ℚ)) ≠ 0 ∧
      ‖toSpace fun j => (z j : ℚ)‖ ≤ β := by
  have e : ‖toSpace fun j => (z j : ℚ)‖ = √(∑ j, (z j : ℝ) ^ 2) := by simp [EuclideanSpace.norm_eq]
  have e' : toSpace (fun j => (z j : ℚ)) = 0 ↔ z = 0 := by simp [PiLp.ext_iff, funext_iff]
  rw [Common.SIS.sol_iff, e, ne_eq, ne_eq, e', Common.mem_qperp]
  refine ⟨fun h => ⟨⟨z, h.2.2, by simp⟩, h.2.1, h.1⟩, fun ⟨⟨y, h, e⟩, h'⟩ => ⟨h'.2, h'.1, ?_⟩⟩
  rwa [show z = y from funext fun j => by simpa using e j]

/-- PAPER. P02, after Definition 1.1; P03, after Definition 1.3: `Λ^⊥(𝐀)` is a `q`-ary lattice. -/
theorem qperp_qary (A : Matrix (Fin n) (Fin m) (ZMod q)) :
    (q : ℝ) • integerLattice (Fin m) ≤ Common.kernelLattice A ∧ Common.kernelLattice A ≤ integerLattice (Fin m) := by
  refine ⟨?_, relationLattice_le_integerLattice _⟩
  rintro _ ⟨x, hx, rfl⟩
  choose z e using hx
  exact Common.mem_qperp.2 ⟨fun j => q * z j, by simp [← Pi.zero_def], fun j => by simp [e]⟩

/-! ## Gaussian masses -/

/-- PAPER. P02 Section 2.2; P03 Section 1.3: `D_(Λ + c, s)` assigns to `x ∈ Λ + c` the probability
`ρ_s(x) / ρ_s(Λ + c)`. -/
theorem real_dgauss (h : IsDiscreteLattice Λ) (hs : 0 < s) {x : F} (hx : x - c ∈ Λ) :
    (cosetLaw Λ s c).real x = gaussianWeight s x / gaussianMass s {y | y - c ∈ Λ} := by
  have := real_cosetLaw_add h hs c ⟨_, hx⟩
  rwa [sub_add_cancel, ← gaussianMass_sub_mem] at this

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
/-- PAPER. P02 Section 2.2; P03 Section 1.3: `latticeGaussian Λ s c` is the discrete Gaussian with center `c`. -/
theorem map_latticeLaw (Λ : Submodule ℤ F) (s : ℝ) (c : F) :
    (latticeGaussian Λ s c).map (↑) = (cosetLaw Λ s (-c)).map (c + ·) := by
  rw [cosetLaw, neg_neg, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun y => by simp)

/-- PAPER. P02 Section 2.2; P03 Section 1.3: `ν_s` has the density `s^(-r) ρ_s` in dimension `r`. -/
theorem density_cgauss [MeasurableSpace F] [BorelSpace F] (hs : 0 < s) :
    gaussianMeasure F s = MeasureTheory.volume.withDensity fun x =>
      .ofReal (s⁻¹ ^ Module.finrank ℝ F * gaussianWeight s x) :=
  gaussianMeasure_eq_withDensity_inv hs

/-- PAPER. P02 Sections 1.1 and 2.2; P03 Section 1.3: `η_ε(Λ)` is the least `s` with
`ρ_(1/s)(Λ^* ∖ 0) ≤ ε`. -/
theorem least_smoothing (h : IsDiscreteLattice Λ) (ne : Λ ≠ ⊥) {ε : ℝ} (hε : 0 < ε) :
    IsLeast {s | 0 < s ∧ gaussianMass (1 / s) ((dual Λ : Set F) \ {0}) ≤ ε} (smoothingParameter ε Λ) :=
  isLeast_smoothing h ne hε

/-- PAPER. P02 Section 2.2; P03 Section 1.3: the coordinates of `ν_s` in an orthonormal basis have the standard
deviation `s / √(2π)`. -/
theorem variance_cgauss [MeasurableSpace F] [BorelSpace F] {ι : Type} [Fintype ι] (u : OrthonormalBasis ι ℝ F)
    (hs : 0 < s) (i) : Var[fun x => u.repr x i; gaussianMeasure F s] = (s / √(2 * π)) ^ 2 := by
  have m : Measurable fun x : F => ⟪u i, x⟫_ℝ := by fun_prop
  simp only [u.repr_apply_apply]
  rw [← variance_id_map m.aemeasurable, gaussianMeasure_map_inner, Common.realGaussian, variance_id_gaussianReal,
    u.orthonormal.1, mul_one, coe_toNNReal _ (by positivity), div_pow, sq_sqrt (by positivity)]

/-- PAPER. P02 Section 2.2; P03 Section 1.3: `𝔅` decreases from `1` to `0` for `t ≥ 1/√(2π)`, and `𝔅(1) < 0.18`. -/
theorem tailFn_spec :
    let 𝔅 (t : ℝ) := t * √(2 * π * exp 1) * exp (-π * t ^ 2)
    StrictAntiOn 𝔅 (Set.Ici (1 / √(2 * π))) ∧ 𝔅 (1 / √(2 * π)) = 1 ∧ Filter.Tendsto 𝔅 .atTop (𝓝 0) ∧ 𝔅 1 < 0.18 := by
  change StrictAntiOn tailFn _ ∧ tailFn _ = 1 ∧ Filter.Tendsto tailFn _ _ ∧ tailFn 1 < 0.18
  refine ⟨one_div (√(2 * π)) ▸ tailFn_strictAntiOn, ?_, ?_, tailFn_one_lt.trans (by norm_num)⟩
  · rw [tailFn_eq, div_pow, sq_sqrt (by positivity), one_div_mul_cancel (by positivity)]
    rw [show 1 / 2 - π * (1 ^ 2 / (2 * π)) = 0 by field_simp; ring, exp_zero, mul_one]
  · have := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg pi_pos 1).tendsto_zero_of_tendsto
      (tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num)))
    convert this.const_mul √(2 * π * exp 1) using 2
    · simp [tailFn]; ring
    · simp

/-- PAPER. P02 Section 3: `η_ε(Λ) ≤ s` means `ρ_(1/s)(Λ^*) ≤ 1 + ε`, and the condition passes from a primitive
sublattice and the quotient to the lattice with a larger `ε`. -/
theorem eta_le_iff {ε : ℝ} (h : IsDiscreteLattice Λ) (hs : 0 < s) (hε : 0 < ε) :
    (smoothingParameter ε Λ ≤ s ↔ gaussianMass s⁻¹ (dual Λ : Set F) ≤ 1 + ε) ∧
      ∀ Λ₁, IsSaturated Λ₁ Λ → smoothingParameter ε Λ₁ ≤ s → smoothingParameter ε (quotientLattice Λ₁ Λ) ≤ s →
        smoothingParameter ((1 + ε) ^ 2 - 1) Λ ≤ s := by
  refine ⟨by rw [← flatness_le_iff h hs hε, ← one_add_flatness h hs, add_le_add_iff_left], fun Λ₁ sat sub quot => ?_⟩
  have product := sat.one_add_flatness_le h hs
  grw [(flatness_le_iff (h.mono sat.le) hs hε).2 sub, (flatness_le_iff (sat.isLat_along h) hs hε).2 quot] at product
  exact eta_le_of_flatness_le hs (by linarith)

/-- PAPER. P02, after Lemma 5.2: under `D_(𝒩 + g)` the component orthogonal to `span 𝒩` is that of `g`, and the other
component has a discrete Gaussian distribution on a coset of `𝒩`. -/
theorem cosetLaw_components (h : IsDiscreteLattice Λ) (g : F) (A : Set F) : (cosetLaw Λ 1 g).prob A =
    (cosetLaw Λ 1 ((linearSpan Λ).starProjection g)).prob {z | z + (linearSpan Λ)ᗮ.starProjection g ∈ A} :=
  pr_cosetLaw_proj h one_pos g A

/-- PAPER. P02 Fact 2.3 (a)(i); P03 Fact 1.5 (a)(i). -/
theorem poisson (h : IsDiscreteLattice Λ) (hs : 0 < s) (hc : c ∈ linearSpan Λ) :
    let ε := gaussianMass s⁻¹ ((dual Λ : Set F) \ {0})
    rhoCoset s Λ c = s ^ latticeRank Λ / covolume Λ * ∑' w : dual Λ,
      gaussianWeight s⁻¹ (w : F) * cos (2 * π * ⟪(w : F), c⟫_ℝ) ∧
      rhoCoset s Λ c ∈ Set.Icc (s ^ latticeRank Λ / covolume Λ * (1 - ε)) (s ^ latticeRank Λ / covolume Λ * (1 + ε)) :=
  ⟨rhoCoset_eq_cos h hs hc, rhoCoset_mem h hs hc le_rfl⟩

/-- PAPER. P02 Fact 2.3 (b); P03 Fact 1.5 (b); `𝔅` is the number `𝔅(t)`. -/
theorem tail_bounds (hs : 0 < s) {t : ℝ} (ht : 1 / √(2 * π) ≤ t) :
    let 𝔅 := t * √(2 * π * exp 1) * exp (-π * t ^ 2)
    (IsDiscreteLattice Λ → latticeRank Λ ≤ n → ∀ c, gaussianMass s {x | x - c ∈ Λ ∧ t * √n * s ≤ ‖x‖} ≤
      𝔅 ^ n * gaussianMass s (Λ : Set F)) ∧ ∀ [MeasurableSpace F] [BorelSpace F], Module.finrank ℝ F ≤ n →
        (gaussianMeasure F s).real {x | t * √n * s ≤ ‖x‖} ≤ 𝔅 ^ n :=
  ⟨fun h hr => gaussianMass_tail h hs hr (one_div (√(2 * π)) ▸ ht), fun hr =>
    gaussianMeasure_tail hs hr (one_div (√(2 * π)) ▸ ht)⟩

/-- PAPER. P02 Fact 2.3 (c). `Le f a` says that the expectation of `f` exists and is at most `a`. -/
theorem moment_bounds (h : IsDiscreteLattice Λ) (hs : 0 < s) (y : F) :
    let Le (f : F → ℝ) (a : ℝ) := (Summable fun x => (cosetLaw Λ s 0).real x * f x) ∧ (cosetLaw Λ s 0).expectation f ≤ a
    Le (fun x => exp (2 * π * ⟪x, y⟫_ℝ / s)) (exp (π * ‖y‖ ^ 2)) ∧
      Le (fun x => ⟪x, y⟫_ℝ ^ 2) (s ^ 2 * ‖y‖ ^ 2 / (2 * π)) ∧ Le (fun x => ⟪x, y⟫_ℝ ^ 4) (0.235 * s ^ 4 * ‖y‖ ^ 4) ∧
      Le (fun x => exp (π * ‖x‖ ^ 2 / (2 * s ^ 2))) (√2 ^ latticeRank Λ) ∧
      Le (fun x => ‖x‖ ^ 2) (latticeRank Λ * s ^ 2 / (2 * π)) ∧
        Le (fun x => ‖x‖ ^ 4) (0.235 * latticeRank Λ ^ 2 * s ^ 4) := by
  obtain ⟨linear_sum, linear, square_sum, square⟩ := cosetLaw_ex_exp h hs y
  obtain ⟨second, fourth, norm_second, norm_fourth⟩ := cosetLaw_ex_pow h hs y
  have inner_sum (j : ℕ) := (by fun_prop : Mild fun x => ⟪x, y⟫_ℝ ^ j).summable_cosetLaw h hs 0
  have norm_sum (j : ℕ) := (by fun_prop : Mild fun x : F => ‖x‖ ^ j).summable_cosetLaw h hs 0
  exact ⟨⟨linear_sum, linear⟩, ⟨inner_sum 2, second⟩, ⟨inner_sum 4, fourth⟩, ⟨square_sum, square⟩,
    ⟨norm_sum 2, norm_second⟩, norm_sum 4, norm_fourth⟩

/-- PAPER. P02 Fact 2.3 (d)(i). The map is the restriction of `A` to `V = span Λ`; `a` is its norm, and on `span A Λ`
the map `A'` is its adjoint. -/
theorem linear_maps {F' : Type} [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']
    (h : IsDiscreteLattice Λ) (hs : 0 < s) {A : F →ₗ[ℝ] F'} (ne : A.domRestrict (linearSpan Λ) ≠ 0)
    {Λ' : Submodule ℤ F'} (h' : IsDiscreteLattice Λ') (le : linearImage A Λ ≤ Λ')
    (le' : ∀ y ∈ Λ', y ∈ linearSpan (linearImage A Λ)) :
    let a := ‖LinearMap.toContinuousLinearMap (A.domRestrict (linearSpan Λ))‖
    let A' (w : F') : F := (A.domRestrict (linearSpan Λ)).adjoint w
    Set.MapsTo A' (dual Λ') (dual Λ) ∧ Set.InjOn A' (dual Λ') ∧
      (∀ W ⊆ (dual Λ' : Set F'), gaussianMass (a * s)⁻¹ W ≤ gaussianMass s⁻¹ (A' '' W)) ∧ ∀ ε > 0,
        smoothingParameter ε Λ' ≤ a * smoothingParameter ε Λ := by
  intro a A'
  have pos : 0 < a :=
    norm_pos_iff (a := LinearMap.toContinuousLinearMap (A.domRestrict (linearSpan Λ))).2 (by simpa using ne)
  have bound (x) (hx : x ∈ linearSpan Λ) : ‖A x‖ ≤ a * ‖x‖ :=
    (LinearMap.toContinuousLinearMap (A.domRestrict (linearSpan Λ))).le_opNorm ⟨x, hx⟩
  have adjoint : A' = ((linearSpan Λ).starProjection : F →ₗ[ℝ] F) ∘ₗ LinearMap.adjoint A := funext fun w =>
    (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Subtype.prop _) fun x hx => by
      rw [inner_sub_left, LinearMap.adjoint_inner_left, sub_eq_zero]
      exact ((A.domRestrict (linearSpan Λ)).adjoint_inner_left ⟨x, hx⟩ w).symm).symm
  obtain ⟨maps, injective, masses⟩ := adjoint_dual h hs pos bound h' le le'
  rw [adjoint]
  exact ⟨fun w hw => maps ⟨w, hw, rfl⟩, LinearMap.injOn_of_disjoint_ker (fun _ hw => hw.1) injective, masses,
    fun ε hε => eta_le_of_linearImage h hε pos bound h' le le'⟩

/-- PAPER. P02 Fact 2.3 (d)(ii). -/
theorem scaling (h : IsDiscreteLattice Λ) (hs : 0 < s) {μ : ℝ} (hμ : 1 ≤ μ) :
    gaussianMass (μ * s)⁻¹ ((dual Λ : Set F) \ {0}) ≤ gaussianMass s⁻¹ ((dual Λ : Set F) \ {0}) ^ (μ ^ 2) :=
  gaussianMass_diff_le_rpow h.isLat_dual hs hμ

/-- PAPER. P02 Lemma 5.3; P03 Lemma 1.6: the expectations `E x` and `E[x xᵀ]` exist, and `E[x xᵀ] - Id_W / 2π` is a
self-adjoint map, as `traceNorm_cov_cosetLaw_le` asks. -/
theorem exists_moments (h : IsDiscreteLattice Λ) (c : F) : (Summable fun x => (cosetLaw Λ 1 c).real x • x) ∧
    (∀ p p', Summable fun x => (cosetLaw Λ 1 c).real x * (⟪p, x⟫_ℝ * ⟪p', x⟫_ℝ)) ∧
      ∃ T : F →ₗ[ℝ] F, T.IsSymmetric ∧ ∀ p p', ⟪p, T p'⟫_ℝ =
        (cosetLaw Λ 1 c).expectation (fun x => ⟪p, x⟫_ℝ * ⟪p', x⟫_ℝ) - ⟪p, (linearSpan Λ).starProjection p'⟫_ℝ /
          (2 * π) :=
  ⟨Mild.id.summable_cosetLaw h one_pos c, fun _ _ => Mild.summable_cosetLaw h one_pos (by fun_prop) c,
    covMap Λ c, isSymmetric_covMap h c, inner_covMap h c⟩

/-! ## Random bits and rational approximations -/

/-- PAPER. P02 Appendix A, before Fact A.1; P03 Section 1.4: a `p`-bit uniform variable is drawn with `p` bits. -/
theorem distributed_bitUniform {p : ℕ} :
    ((Draw.bits p).bind fun x => .pure ((x : ℚ) / 2 ^ p)).Distributed (.fresh fairBits)
      ((uniformBelow (2 ^ p)).map fun x : ℕ => (x : ℚ) / 2 ^ p) :=
  Alg.Law.distributed ((Draw.dist_bits p).map _)

end QL.P02.Prelim
