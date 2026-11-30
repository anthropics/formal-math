/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Gauss.Mass.Basic
public import Mathlib.Algebra.Module.ZLattice.Covolume
import QL.Analysis.Operator.Spectral
import QL.Gauss.Form.Ball
import QL.Lattice.Euclid.Short.Minima
public import QLStatement.P01.Lemmas.Forms.Embedding
import QL.Ket.Measure.Measurement
import Mathlib.Analysis.InnerProductSpace.Trace
import QL.Lattice.Smoothing.Subspace
import QL.Lattice.Torus.Haar

/-! # Gaussian masses (Section A.2): the notation, and A.3, A.5, A.6 (b), A.7 without coordinates; Fact A.10 (c)

A Euclidean lattice is a discrete subgroup `L` that spans the Euclidean space `F = L_ℝ` (Mathlib's `IsZLattice ℝ L`).
Its rank is `latticeRank L`, its dual `dual L`, its covolume `covolume L` (`covol_eq_covolume`), its first minimum
`successiveMinimum L 1` (`isLeast_lam_one`). -/

public section

namespace QL.Part1.AppA

open Euclid Module InnerProductSpace Real Matrix
open scoped Pointwise MatrixOrder

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {s x : ℝ}

section Masses
variable (L : Submodule ℤ F) [DiscreteTopology L]

/-! ## Notation of Appendix A.2 -/

private theorem not_sp_le [IsZLattice ℝ L] {E : Submodule ℝ F} (hE : E ≠ ⊤) : ¬linearSpan L ≤ E :=
  fun le => hE (top_unique ((IsZLattice.span_top (K := ℝ) (L := L)).ge.trans le))

variable [FiniteDimensional ℝ F]

/-- PAPER. Section A.2, notation: the probabilities of `D_{L,s,c}` are proportional to `ρ_s(y - c)`, and the mass
`ρ_s(L - c)` is finite. -/
theorem latticeLaw_eq (L : Submodule ℤ F) [DiscreteTopology L] (hs : 0 < s) (c : F) :
    (Summable fun y : L => gaussianWeight s (y - c)) ∧
    ∀ y : L, (latticeGaussian L s c).real y = gaussianWeight s (y - c) / gaussianMass s (-c +ᵥ (L : Set F)) := by
  refine ⟨?_, fun y => by rw [gaussianMass_vadd, latticeGaussian_real inferInstance hs]⟩
  simpa only [sub_eq_add_neg] using summable_rho inferInstance hs (-c)

/-- PAPER. The sentence before Theorem 1.4: for a symmetric operator `A ≥ 0` on a nonzero space, the norm is the largest
eigenvalue. -/
theorem isGreatest_norm [Nontrivial F] {A : F →L[ℝ] F} (hA : A.IsPositive) :
    IsGreatest {μ | End.HasEigenvalue (A : F →ₗ[ℝ] F) μ} ‖A‖ := by
  have le_norm (μ) (hμ : End.HasEigenvalue (A : F →ₗ[ℝ] F) μ) : μ ≤ ‖A‖ := by
    obtain ⟨y, hy⟩ := hμ.exists_hasEigenvector
    refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hy.2)
    calc μ * ‖y‖ ≤ ‖μ • y‖ := by rw [norm_smul]; gcongr; exact le_abs_self μ
      _ = ‖A y‖ := congrArg norm hy.apply_eq_smul.symm
      _ ≤ ‖A‖ * ‖y‖ := A.le_opNorm y
  let a := hA.isSymmetric.eigenvalues rfl
  have nonneg (i) : 0 ≤ a i := hA.toLinearMap.nonneg_eigenvalues rfl i
  have : Nonempty (Fin (finrank ℝ F)) := ⟨⟨0, finrank_pos⟩⟩
  obtain ⟨k, largest⟩ := Finite.exists_max a
  have eigen : End.HasEigenvalue (A : F →ₗ[ℝ] F) (a k) := hA.isSymmetric.hasEigenvalue_eigenvalues rfl k
  have norm_le : ‖A‖ ≤ a k :=
    (Operator.IsEigenbasis.norm_le_iff (hA.isSymmetric.apply_eigenvectorBasis rfl) (nonneg k)).2 fun i =>
      (abs_of_nonneg (nonneg i)).trans_le (largest i)
  exact ⟨norm_le.antisymm (le_norm _ eigen) ▸ eigen, le_norm⟩

variable [IsZLattice ℝ L]

/-- The rank is the dimension of `L_ℝ`. -/
theorem rk_eq : latticeRank L = finrank ℝ F := ZLattice.rank ℝ L

/-- PAPER. Section A.2, notation: the dual lattice, and the first minimum of `L ≠ 0`. -/
theorem dual_first (L : Submodule ℤ F) [DiscreteTopology L] [IsZLattice ℝ L] :
    (∀ y, y ∈ dual L ↔ ∀ x ∈ L, ∃ z : ℤ, ⟪y, x⟫_ℝ = z) ∧
    (L ≠ ⊥ → IsLeast (norm '' {x | x ∈ L ∧ x ≠ 0}) (successiveMinimum L 1)) :=
  ⟨fun _ => mem_dual.trans (and_iff_right ((IsZLattice.span_top (K := ℝ) (L := L)).ge trivial)),
    isLeast_lam_one inferInstance⟩

/-- PAPER. Lemma A.6 (b), for a lattice that spans the space: `latticeLaw_subspace_le`. -/
theorem proper_space (L : Submodule ℤ F) [DiscreteTopology L] [IsZLattice ℝ L] (hs : 0 < s) {E : Submodule ℝ F}
    (hE : E ≠ ⊤) : (latticeGaussian L s 0).prob {y | (y : F) ∈ E} ≤ 1 / 2 * gaussianMass (2 / s) (dual L : Set F) :=
  latticeLaw_subspace_le inferInstance hs (not_sp_le L hE)

/-- PAPER. Lemma A.7 without coordinates: `formLaw_subspace_le_of_dual`. -/
theorem subspace (L : Submodule ℤ F) [DiscreteTopology L] [IsZLattice ℝ L] {ς : ℝ} (hς : 0 < ς)
    (h : √(latticeRank L) + 5 ≤ √(2 * π) * ς * successiveMinimum (dual L) 1) {E : Submodule ℝ F} (hE : E ≠ ⊤) :
    (latticeGaussian L ς 0).prob {y | (y : F) ∈ E} ≤ 3 / 4 :=
  latticeGaussian_subspace_le_of_dual inferInstance hς (fun _ => lam_one_le) h (not_sp_le L hE)

end Masses

/-! ## Gaussian masses for a positive definite form -/

/-- PAPER. The display before Lemma A.5: `ρ_S = ρ_{1/ς}` for `S = ς² b`. -/
theorem rhoForm_smul (ς : ℝ) (Z : Set F) : rhoForm (ς ^ 2 • innerₗ F) Z = gaussianMass (1 / ς) Z :=
  tsum_congr fun z => by simp [gaussianWeight, mul_comm]

/-- In the coordinates of a basis `b` of the lattice `L`. -/
theorem rhoForm_lat (S : LinearMap.BilinForm ℝ F) {L : Submodule ℤ F} {n : ℕ} (b : Basis (Fin n) ℤ L) :
    rhoForm S L = formMass (gramOn S fun i => b i) 0 := by
  rw [formMass_zero, rhoForm, ← gaussianSum_equiv b.equivFun.symm.toEquiv]
  simp only [quad_gramOn, ← coe_equivFun_symm b, LinearEquiv.coe_toEquiv]

variable {S : LinearMap.BilinForm ℝ F} {τ α : ℝ}

private theorem gramOn_eq_conj {ι : Type} [Fintype ι] (S : LinearMap.BilinForm ℝ F) (u : Basis ι ℝ F) (w : ι → F) :
    gramOn S w = (u.toMatrix w)ᵀ * gramOn S u * u.toMatrix w :=
  (congrArg _ (funext fun j => u.sum_toMatrix_smul_self w j).symm).trans (gramOn_comb S u (u.toMatrix w)ᵀ)

private theorem gramOn_eq_mul {ι : Type} [Fintype ι] [DecidableEq ι] {u : Basis ι ℝ F}
    (hu : LinearMap.BilinForm.toMatrix u S = 1) (w : ι → F) :
    gramOn S w = (u.toMatrix w)ᵀ * u.toMatrix w := by
  have orthonormal : gramOn S u = 1 := hu ▸ Matrix.ext fun i j => (LinearMap.BilinForm.toMatrix_apply ..).symm
  rw [gramOn_eq_conj S u, orthonormal, Matrix.mul_one]

variable [FiniteDimensional ℝ F]

private theorem exists_orthonormal (hS : IsInner S) :
    ∃ u : Basis (Fin (finrank ℝ F)) ℝ F, LinearMap.BilinForm.toMatrix u S = 1 := by
  let v := finBasis ℝ F
  obtain ⟨P, frame⟩ := exists_isFrame (hS.posDef v.linearIndependent)
  let change := P.toLinearEquiv' (P.invertibleOfIsUnitDet (isUnit_det_of_left_inverse frame.orthonormal))
  refine ⟨v.map (v.equivFun ≪≫ₗ change ≪≫ₗ v.equivFun.symm), ?_⟩
  rw [← frame.orthonormal]
  ext i j
  simp [change, toLinearEquiv', gramOn, mul_apply, Finsupp.single_eq_pi_single, Finset.mul_sum, mul_comm]

/-- The trace and the norm of `S⁻¹b`, read on the Gram matrices of `S` and `b` in any basis `w`. -/
private theorem isTraceNorm_iff (hS : IsInner S) {w : Fin (finrank ℝ F) → F} (hw : LinearIndependent ℝ w) :
    IsTraceNorm S τ α ↔
    ((gramOn S w)⁻¹ * gram ℝ w).trace = τ ∧ IsGreatest (spectrum ℝ ((gramOn S w)⁻¹ * gram ℝ w)) α := by
  have similar {u : Basis _ ℝ F} (hu : LinearMap.BilinForm.toMatrix u S = 1) :
      ∃ P : (Matrix _ _ ℝ)ˣ, (gramOn S w)⁻¹ * gram ℝ w = P⁻¹.1 * gram ℝ u * P.1 := by
    obtain ⟨P, hP⟩ : IsUnit (u.toMatrix w) := isUnit_of_mul_isUnit_right (gramOn_eq_mul hu w ▸ (hS.posDef hw).isUnit)
    refine ⟨P, ?_⟩
    simp only [gramOn_eq_mul hu, ← gramOn_innerₗ, gramOn_eq_conj (innerₗ F) u w, ← hP, Matrix.mul_inv_rev,
      Matrix.mul_assoc, coe_units_inv, nonsing_inv_mul_cancel_left _ _ (isUnit_det_transpose _ (isUnits_det_units P))]
  refine ⟨fun ⟨u, hu, numbers⟩ => ?_, fun numbers => (exists_orthonormal hS).imp fun u hu => ⟨hu, ?_⟩⟩
  all_goals
    obtain ⟨P, e⟩ := similar hu
    simpa only [e, trace_units_conj', spectrum.units_conjugate'] using numbers

private theorem IsTraceNorm.coords (h : IsTraceNorm S τ α) (hS : IsInner S) {w : Fin (finrank ℝ F) → F}
    (hw : LinearIndependent ℝ w) :
    ((gramOn S w)⁻¹ * gram ℝ w).trace = τ ∧ 0 < α ∧ (α • gramOn S w - gram ℝ w).PosSemidef := by
  obtain ⟨_, a, d⟩ := exists_simDiag (hS.posDef hw) (isHermitian_gram ℝ w)
  obtain ⟨trace_eq, ⟨i, rfl⟩, largest⟩ := d.spectrum_inv_mul ▸ (isTraceNorm_iff hS hw).1 h
  refine ⟨trace_eq, ?_, le_iff.1 ((d.le_smul_iff _).2 (Set.forall_mem_range.1 largest))⟩
  simpa using (d.posDef_iff 0 (-1)).1 (by simpa using posDef_gram_of_linearIndependent hw) i

/-- PAPER. Before Lemma A.5: the numbers `Tr(S⁻¹b)` and `‖S⁻¹b‖` exist, and do not depend on the basis. -/
theorem existsUnique_isTraceNorm [Nontrivial F] (symm : ∀ x y, S x y = S y x) (pos : ∀ x ≠ 0, 0 < S x x) :
    ∃! p : ℝ × ℝ, IsTraceNorm S p.1 p.2 := by
  have hS : IsInner S := ⟨symm, pos⟩
  have indep := (finBasis ℝ F).linearIndependent
  obtain ⟨_, a, d⟩ := exists_simDiag (hS.posDef indep) (isHermitian_gram ℝ (finBasis ℝ F))
  have : Nonempty (Fin (finrank ℝ F)) := ⟨⟨0, finrank_pos⟩⟩
  obtain ⟨k, largest⟩ := Finite.exists_max a
  have greatest : IsGreatest (Set.range a) (a k) := ⟨⟨k, rfl⟩, Set.forall_mem_range.2 largest⟩
  simp only [isTraceNorm_iff hS indep, d.spectrum_inv_mul]
  exact ⟨(_, a k), ⟨rfl, greatest⟩, fun p hp => Prod.ext hp.1.symm (hp.2.unique greatest)⟩

variable (L : Submodule ℤ F) [DiscreteTopology L]

/-- PAPER. The series `ρ_S(Z)` of Lemma A.5 converges for every subset `Z` of a lattice. -/
theorem summable_rhoForm (L : Submodule ℤ F) [DiscreteTopology L] (symm : ∀ x y, S x y = S y x)
    (pos : ∀ x ≠ 0, 0 < S x x) {Z : Set F} (hZ : Z ⊆ L) :
    Summable fun z : Z => exp (-π * S z z) := by
  have hS : IsInner S := ⟨symm, pos⟩
  let u := finBasis ℤ L
  have on_lattice : GaussSummable fun z : L => S z z := by
    rw [← gaussSummable_equiv u.equivFun.symm.toEquiv]
    simpa only [quad_gramOn, ← coe_equivFun_symm u, LinearEquiv.coe_toEquiv]
      using gaussSummable_form_zero (hS.posDef (IsDiscreteLattice.isBasis inferInstance u).indep)
  exact (on_lattice.comp_injective (Set.inclusion_injective hZ)).congr fun _ => rfl

omit [FiniteDimensional ℝ F] [DiscreteTopology L] in
/-- The mass of the points of `L` with the property `p`, in the coordinates of a basis. -/
private theorem rhoForm_sep {n : ℕ} (b : Basis (Fin n) ℤ L) (S : LinearMap.BilinForm ℝ F) {p : F → Prop}
    {q : (Fin n → ℤ) → Prop} (same : ∀ z, q z ↔ p (b.equivFun.symm z)) : rhoForm S {y | y ∈ L ∧ p y} =
      gaussianSum fun z : {z // q z} => quad (gramOn S fun i => b i) fun i => (z.1 i : ℝ) := by
  let restrict : {z // q z} ≃ {y | y ∈ L ∧ p y} :=
    (b.equivFun.symm.toEquiv.subtypeEquiv same).trans (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ L) p)
  simp only [quad_gramOn, ← coe_equivFun_symm b]
  exact (restrict.tsum_eq _).symm

/-- PAPER. Lemma A.5 without coordinates: `formMass_sub_one_le` and `gaussMass_ball_le`. As `‖S⁻¹b‖` is an eigenvalue
(`hτ`), the space is not zero, and `λ₁(Λ)` is defined. -/
theorem conc (L : Submodule ℤ F) [DiscreteTopology L] [IsZLattice ℝ L] (Λ : Submodule ℤ F) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (symm : ∀ x y, S x y = S y x) (pos : ∀ x ≠ 0, 0 < S x x) {l₀ : ℝ} (hτ : IsTraceNorm S τ α)
    (h₀ : 0 < l₀) (h₁ : l₀ ≤ successiveMinimum Λ 1) (hx : 1 ≤ x) (h : √τ + √(2 * x * α) ≤ √(2 * π) * l₀) :
    rhoForm S ((Λ : Set F) \ {0}) ≤ 2 * exp (-x) ∧
    rhoForm ((4 : ℝ) • S) {z | z ∈ L ∧ 1 / 2 * l₀ ≤ ‖z‖} ≤ exp (-x) * rhoForm ((4 : ℝ) • S) L := by
  have hS : IsInner S := ⟨symm, pos⟩
  constructor
  · let b := (finBasis ℤ Λ).reindex (finCongr (rk_eq Λ))
    have indep := (IsDiscreteLattice.isBasis inferInstance b).indep
    obtain ⟨trace_eq, α_pos, norm_le⟩ := hτ.coords hS indep
    have long (z : Fin (finrank ℝ F) → ℤ) (hz : z ≠ 0) :
        l₀ ^ 2 ≤ quad (gram ℝ fun i => (b i : F)) fun i => (z i : ℝ) := by
      rw [quad_gram, ← coe_equivFun_symm b]
      gcongr
      exact h₁.trans (lam_one_le (b.equivFun.symm z).2 (by simpa [-Basis.equivFun_symm_apply] using hz))
    refine le_trans (le_of_eq ?_)
      (formMass_sub_one_le (hS.posDef indep) (posSemidef_gram ℝ _) trace_eq.le α_pos norm_le hx long h)
    exact (rhoForm_sep Λ b S (p := (· ≠ 0)) (by simp [-Basis.equivFun_symm_apply])).trans
      (formMass_zero_sub_one (hS.posDef indep)).symm
  · let b := (finBasis ℤ L).reindex (finCongr (rk_eq L))
    have indep := (IsDiscreteLattice.isBasis inferInstance b).indep
    obtain ⟨trace_eq, α_pos, norm_le⟩ := hτ.coords hS indep
    have outside (z : Fin (finrank ℝ F) → ℤ) : ((l₀ / 2) ^ 2 ≤ quad (gram ℝ fun i => (b i : F)) fun i => (z i : ℝ)) ↔
        1 / 2 * l₀ ≤ ‖(b.equivFun.symm z : F)‖ := by
      rw [quad_gram, ← coe_equivFun_symm b, sq_le_sq₀ (by positivity) (norm_nonneg _), one_div, div_eq_inv_mul]
    rw [rhoForm_sep L b _ outside, rhoForm_lat _ b]
    exact gaussMass_ball_le (hS.posDef indep) (posSemidef_gram ℝ _) trace_eq.le α_pos norm_le (by linarith) h

omit [DiscreteTopology L] in
/-- PAPER. Remark A.3, second sentence. -/
theorem trace_norm_rankOne (v : F) : LinearMap.trace ℝ F (rankOne ℝ v v) = ‖v‖ ^ 2 ∧ ‖rankOne ℝ v v‖ = ‖v‖ ^ 2 :=
  ⟨by rw [trace_rankOne, real_inner_self_eq_norm_sq], by rw [norm_rankOne, sq]⟩

/-- PAPER. Fact A.10 (c), written out; P02, P03 (Close states). A measurement is a family of positive operators `E i`
with the sum `1`; on a unit vector `Φ` the outcome `i` has the probability `⟨E i Φ, Φ⟩`. -/
theorem close_outcomes {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {E : I → H →ₗ[ℂ] H}
    (pos : ∀ i, (E i).IsPositive) (sum : ∀ x, HasSum (fun i => (⟪E i x, x⟫_ℂ).re) (‖x‖ ^ 2)) {Φ Ψ : H} {ε : ℝ}
    (hΦ : ‖Φ‖ = 1) (hΨ : ‖Ψ‖ = 1) (near : ‖Φ - Ψ‖ ≤ ε) :
    1 / 2 * ∑' i, |(⟪E i Φ, Φ⟫_ℂ).re - (⟪E i Ψ, Ψ⟫_ℂ).re| ≤ ε := by
  simpa only [PMF.totalVariation, Ket.Measurement.law_real] using
    (⟨E, pos, sum⟩ : Ket.Measurement _ _).tv_le_norm hΦ hΨ near

end QL.Part1.AppA
