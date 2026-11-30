/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Lattice.Rat.Plane
public import QL.Lattice.Euclid.Integer.Hermite
public import QL.Algo.Lattice.Basis.Babai
public import QL.Algo.Lattice.Basis.Lists
public import QL.Algo.Num.AKS.Check
public import QL.Data.Real.Rounding
public import QL.Lattice.Filtration.Polygon
import QL.Run.Texts.Euclid
import QL.Algo.Lattice.Rat.Chol
public import QLStatement.Base.Routines.Elimination
import QL.Algo.Lattice.Rat.Elimination
import QL.LinAlg.Integer.Content
import QL.Data.Number.Root
import QL.Data.ZModule.Subgroup
public import QLStatement.Base.Tasks.Echelon
import QL.Lattice.Euclid.Sub.Primitive
public import QL.LinAlg.Field.Pinv
import QL.LinAlg.Echelon.Reduced

/-! # The routines of the trusted texts are the textbook notions

The texts of algorithms read Gram-Schmidt data off a Gram matrix by a recursion on Schur complements. Here these data,
reduced bases and the nearest plane algorithm are stated for vectors `b` with the Gram matrix `G` and Mathlib's
Gram-Schmidt vectors. Then Hermite forms, canonical bases, solutions of linear systems, projections and roots. -/

public section

namespace QL.Consistency

open Matrix InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} {b : Fin n → F}
  {G : Matrix (Fin n) (Fin n) ℚ}

/-! ## Gram-Schmidt data -/

/-- PAPER. [LLL82, (1.2)]: `gsSq G i = ‖b̃_i‖²`. -/
theorem cast_gsSq (h : IsGram G b) (i : Fin n) : (gsSq G i : ℚ) = ‖gramSchmidt ℝ b i‖ ^ 2 := h.gsSq_eq i

/-- PAPER. [LLL82, (1.3)]: `gsMu G j i = ⟨b_j, b̃_i⟩ / ⟨b̃_i, b̃_i⟩` for `i < j`; the other entries are zero. -/
theorem cast_gsMu (h : IsGram G b) (j i : Fin n) :
    (gsMu G j i : ℚ) = if i < j then ⟪b j, gramSchmidt ℝ b i⟫_ℝ / ‖gramSchmidt ℝ b i‖ ^ 2 else 0 := by
  split_ifs with lt
  · rw [← gsMu_gram lt, h.gram_eq]
    exact (gsMu_map (Rat.castHom ℝ) ..).symm
  · simp [gsMu_eq_zero G (not_lt.1 lt)]

/-- PAPER. [LLL82, (1.2)]: `b_j = b̃_j + ∑_(i < j) μ_ji b̃_i`, with the matrix `ldlU G` of these coefficients. -/
theorem eq_sum_ldlU (h : IsGram G b) (j : Fin n) : b j = ∑ i, ((ldlU G i j : ℚ) : ℝ) • gramSchmidt ℝ b i :=
  Euclid.eq_sum_ldlU h.gram_eq j

/-- PAPER. [LLL82, after (1.3)]: the Schur complement is the Gram matrix of the projections along `b_0`. -/
theorem cast_schur {b : Fin (n + 1) → F} {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ} (h : IsGram G b) :
    (schur G).map (↑) = gram ℝ fun j : Fin n => (ℝ ∙ b 0)ᗮ.starProjection (b j.succ) := by
  have entry (i j) : (G i j : ℝ) = ⟪b i, b j⟫_ℝ := (congrFun₂ h.gram_eq i j).symm
  have ne : ‖b 0‖ ≠ 0 := norm_ne_zero_iff.2 (h.linearIndependent.ne_zero 0)
  ext i j
  simp only [schur, map_apply, of_apply, gram_apply, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  push_cast
  simp only [entry, real_inner_self_eq_norm_sq, real_inner_comm (b 0), RCLike.ofReal_real_eq_id, id]
  field

/-- PAPER. `x_i - gsCenter G x i` is the coordinate of `∑ x_j b_j` along `b̃_i` (P02 Lemma A.2, proof). -/
theorem cast_sub_center (h : IsGram G b) (x : Fin n → ℚ) (i : Fin n) :
    (x i - gsCenter G x i : ℚ) = ⟪∑ j, (x j : ℝ) • b j, gramSchmidt ℝ b i⟫_ℝ / ‖gramSchmidt ℝ b i‖ ^ 2 := by
  have ne : ‖gramSchmidt ℝ b i‖ ^ 2 ≠ 0 := by simpa using gramSchmidt_ne_zero i h.linearIndependent
  have cast : gsCenter (gram ℝ b) (fun j => (x j : ℝ)) i = (gsCenter G x i : ℚ) :=
    h.gram_eq ▸ gsCenter_map (Rat.castHom ℝ) G x i
  rw [sum_inner_gramSchmidtVector h.linearIndependent, mul_div_cancel_left₀ _ ne, cast, Rat.cast_sub]

/-- PAPER. [LLL82, (1.2)], solved for `b̃_i`: from the numbers `⟨y, b_j⟩`, `gsDual` gives the numbers `⟨y, b̃_i⟩`. -/
theorem cast_gsDual (h : IsGram G b) {y : F} {c : Fin n → ℚ} (hc : ∀ j, (c j : ℝ) = ⟪y, b j⟫_ℝ) (i : Fin n) :
    (gsDual G c i : ℚ) = ⟪y, gramSchmidt ℝ b i⟫_ℝ := by
  induction i using WellFoundedLT.induction with | ind i ih => ?_
  have earlier (j) : ((gsMu G i j : ℚ) : ℝ) * (gsDual G c j : ℚ) = (gsMu G i j : ℚ) * ⟪y, gramSchmidt ℝ b j⟫_ℝ := by
    obtain lt | ge := lt_or_ge j i
    · rw [ih j lt]
    · simp [gsMu_eq_zero G ge]
  have expand : ⟪y, b i⟫_ℝ = ⟪y, gramSchmidt ℝ b i⟫_ℝ + ∑ j, (gsMu G i j : ℚ) * ⟪y, gramSchmidt ℝ b j⟫_ℝ := by
    rw [eq_sum_ldlU h i, inner_sum]
    simp [ldlU_eq, real_inner_smul_right, one_apply, add_mul, Finset.sum_add_distrib, apply_ite (Rat.cast : ℚ → ℝ)]
  rw [gsDual_eq]
  push_cast
  rw [hc, expand, Finset.sum_congr rfl fun j _ => earlier j, add_sub_cancel_right]

/-- PAPER. [LLL82, (1.2)]: `gsCoef G i` holds the coefficients of `b̃_i` in the basis `b`. -/
theorem gramSchmidt_eq_sum_gsCoef (h : IsGram G b) (i : Fin n) :
    gramSchmidt ℝ b i = ∑ j, ((gsCoef G i j : ℚ) : ℝ) • b j := by
  induction i using WellFoundedLT.induction with | ind i ih => ?_
  have earlier (j) : ∑ l, ((gsMu G i j : ℚ) * (gsCoef G j l : ℚ) : ℝ) • b l =
      ((gsMu G i j : ℚ) : ℝ) • gramSchmidt ℝ b j := by
    obtain lt | ge := lt_or_ge j i
    · simp [ih j lt, Finset.smul_sum, smul_smul]
    · simp [gsMu_eq_zero G ge]
  have expand : b i = gramSchmidt ℝ b i + ∑ j, ((gsMu G i j : ℚ) : ℝ) • gramSchmidt ℝ b j := by
    rw [eq_sum_ldlU h i]
    simp [ldlU_eq, one_apply, add_smul, Finset.sum_add_distrib, apply_ite (Rat.cast : ℚ → ℝ), ite_smul]
  rw [gsCoef_eq]
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul,
    sub_smul, Finset.sum_sub_distrib, Finset.sum_smul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => earlier j, eq_sub_iff_add_eq, ← expand]
  simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ), ite_smul]

/-- GUARD. Reading of `Alg.ldl`: every output of Gaussian elimination is `U = ldlU G`, `d = gsSq G`, and
`G = Uᵀ diag(d) U`. -/
theorem ldl_spec {S : Interface} {ans : AllowedAnswers S} (line : List ℕ) (hG : G.PosDef) :
    (Alg.ldl line G).Sure ans (· = (ldlU G, gsSq G)) ∧ G = (ldlU G)ᵀ * diagonal (gsSq G) * ldlU G :=
  ⟨Alg.sure_ldl hG, eq_ldlU hG.isHermitian.isSymm (gsSq_ne_zero hG)⟩

/-! ## Reduced bases -/

/-- PAPER. Before P01 Lemma A.1: `|⟨b_i, b̃_j⟩| ≤ ⟨b̃_j, b̃_j⟩ / 2` for all `j < i`. -/
theorem isSizeReduced_iff (h : IsGram G b) : IsSizeReduced G ↔
    ∀ i j, j < i → |⟪b i, gramSchmidt ℝ b j⟫_ℝ| ≤ 1 / 2 * ⟪gramSchmidt ℝ b j, gramSchmidt ℝ b j⟫_ℝ := by
  simp only [← h.sizeReduced_iff, real_inner_self_eq_norm_sq]
  rfl

/-- PAPER. [LLL82, (1.4), (1.5)], with the numbers `μ_ij` of (1.3). -/
theorem isLLL_iff (h : IsGram G b) {μ : Fin n → Fin n → ℝ}
    (hμ : ∀ i j, μ i j = ⟪b i, gramSchmidt ℝ b j⟫_ℝ / ⟪gramSchmidt ℝ b j, gramSchmidt ℝ b j⟫_ℝ) :
    IsLLL G ↔ (∀ i j, j < i → |μ i j| ≤ 1 / 2) ∧ ∀ i j : Fin n, (i : ℕ) = j + 1 →
      3 / 4 * ‖gramSchmidt ℝ b j‖ ^ 2 ≤ ‖gramSchmidt ℝ b i + μ i j • gramSchmidt ℝ b j‖ ^ 2 := by
  have coefficient {i j} (lt : j < i) : μ i j = (gsMu G i j : ℚ) := by
    rw [hμ, cast_gsMu h, ite_eq_left lt, real_inner_self_eq_norm_sq]
  have size {i j} (lt : j < i) : |μ i j| ≤ 1 / 2 ↔ |gsMu G i j| ≤ 1 / 2 := by
    rw [coefficient lt, ← Rat.cast_le (K := ℝ)]
    simp
  have lovasz {i j : Fin n} (e : (i : ℕ) = j + 1) : (3 / 4 - gsMu G i j ^ 2) * gsSq G j ≤ gsSq G i ↔
      3 / 4 * ‖gramSchmidt ℝ b j‖ ^ 2 ≤ ‖gramSchmidt ℝ b i + μ i j • gramSchmidt ℝ b j‖ ^ 2 := by
    have lt : j < i := by omega
    rw [norm_add_sq_real, real_inner_smul_right, gramSchmidt_orthogonal ℝ b lt.ne', norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, coefficient lt, ← cast_gsSq h, ← cast_gsSq h, ← Rat.cast_le (K := ℝ)]
    push_cast
    constructor <;> intro <;> linarith
  refine ⟨fun red => ⟨fun i j lt => (size lt).2 (red.size i j), fun i j e => (lovasz e).1 (red.lovasz j i e)⟩,
    fun ⟨small, long⟩ => ⟨fun i j => ?_, fun j i e => (lovasz e).2 (long i j e)⟩⟩
  obtain lt | ge := lt_or_ge j i
  · exact (size lt).1 (small i j lt)
  · simp [gsMu_eq_zero G ge]

open Submodule in
/-- PAPER. Proof of P01 Lemma A.1: size reduction adds integer multiples of earlier vectors, does not change the `b̃_i`,
and gives a size-reduced basis. -/
theorem sizeRed_spec (h : IsGram G b) {c : Fin n → F} (hc : ∀ i, c i = ∑ j, (sizeRed G i j : ℝ) • b j) :
    (∀ i, sizeRed G i i = 1) ∧ (∀ i j, i < j → sizeRed G i j = 0) ∧
      gramSchmidt ℝ c = gramSchmidt ℝ b ∧ Euclid.SizeReduced c := by
  have earlier i : c i - b i ∈ span ℝ (b '' Set.Iio i) := by
    rw [hc, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), sizeRed_diag, Int.cast_one, one_smul, add_sub_cancel_right]
    refine sum_mem fun j hj => (lt_or_gt_of_ne (Finset.ne_of_mem_erase hj)).elim
      (fun lt => smul_mem _ _ (subset_span ⟨j, lt, rfl⟩)) fun gt => by simp [sizeRed_lower G gt]
  have same i : gramSchmidt ℝ c i = gramSchmidt ℝ b i := by
    refine Euclid.gramSchmidtVector_eq_of_triangular isLowerSet_univ
      (fun _ _ _ lt => gramSchmidt_orthogonal ℝ b lt.ne) (fun i _ => ?_) trivial
    rw [← sub_add_sub_cancel _ (b i)]
    refine add_mem (span_gramSchmidt_Iio ℝ b i ▸ earlier i) ?_
    rw [gramSchmidt_def'' ℝ b i, add_sub_cancel_left]
    exact sum_mem fun j hj => smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.1 hj, rfl⟩)
  obtain rfl : c = (sizeRed G).comb b := funext (by simpa only [comb_apply, Int.cast_smul_eq_zsmul] using hc)
  exact ⟨sizeRed_diag G, fun _ _ => sizeRed_lower G, funext same, h.sizeRed.2.1⟩

/-- PAPER. P01 Lemma A.1 with its proof, for the full-rank set `v` with the coordinates `V`: the new vectors `c` are a
size-reduced basis with `‖c̃_i‖ ≤ ‖ṽ_i‖`, and the first `i` of them span what `v_1, …, v_i` span. -/
theorem basisOfFullRank_spec (h : IsGram G b) {V : Matrix (Fin n) (Fin n) ℤ} (hV : V.det ≠ 0) {v c : Fin n → F}
    (hv : ∀ i, v i = ∑ j, (V i j : ℝ) • b j) (hc : ∀ i, c i = ∑ j, (basisOfFullRank G V i j : ℝ) • b j) :
    IsBasis c (spannedLattice b) ∧ Euclid.SizeReduced c ∧
      (∀ i, ‖gramSchmidt ℝ c i‖ ≤ ‖gramSchmidt ℝ v i‖) ∧
      ∀ i, Submodule.span ℝ (c '' {j | j.1 < i}) = Submodule.span ℝ (v '' {j | j.1 < i}) := by
  obtain rfl : v = V.comb b := funext (by simpa only [comb_apply, Int.cast_smul_eq_zsmul] using hv)
  obtain rfl : c = (basisOfFullRank G V).comb b :=
    funext (by simpa only [comb_apply, Int.cast_smul_eq_zsmul] using hc)
  exact h.basisOfFullRank hV

/-- PAPER. [LLL82, (1.15)]: the algorithm ends, with one output, a reduced basis of the same lattice. -/
theorem lllText_spec {S : Interface} {ans : AllowedAnswers S} (hG : G.PosDef) :
    (∀ U, (lllText G).Out ans U ↔ U = lllRat G) ∧ IsUnit (lllRat G).det ∧
      IsLLL ((lllRat G).map (↑) * G * ((lllRat G).map (↑))ᵀ) :=
  ⟨fun _ => out_lllText hG, rowsGram_eq G _ ▸ lllRat_spec hG⟩

/-! ## The nearest plane algorithm -/

/-- PAPER. [Bab86, Section 3]; proof of P01 Proposition 6.3, Step 1: `t - v = ∑ a_i b̃_i` with `a_i ∈ (-1/2, 1/2]` holds
for one lattice vector `v`, the output. -/
theorem nearestPlane_eq_iff (h : IsGram G b) (t : Fin n → ℚ) (z : Fin n → ℤ) : nearestPlane G t = z ↔
    ∃ a : Fin n → ℝ, (∀ i, a i ∈ Set.Ioc (-(1 / 2) : ℝ) (1 / 2)) ∧
      ∑ j, (t j : ℝ) • b j - ∑ j, (z j : ℝ) • b j = ∑ i, a i • gramSchmidt ℝ b i := by
  set d : Fin n → ℚ := fun j => t j - z j with hd
  have difference : ∑ j, (t j : ℝ) • b j - ∑ j, (z j : ℝ) • b j = ∑ j, (d j : ℝ) • b j := by simp [hd, sub_smul]
  have box (i) : ((d i - gsCenter G d i : ℚ) : ℝ) ∈ Set.Ioc (-(1 / 2) : ℝ) (1 / 2) ↔
      d i - gsCenter G d i ∈ Set.Ioc (-(1 / 2) : ℚ) (1 / 2) := by
    rw [Set.mem_Ioc, Set.mem_Ioc, ← Rat.cast_lt (K := ℝ), ← Rat.cast_le (K := ℝ)]
    simp
  rw [difference]
  constructor
  · rintro rfl
    refine ⟨_, fun i => (box i).2 (nearestPlane_mem G t i), ?_⟩
    simp only [cast_sub_center h, real_inner_comm (gramSchmidt ℝ b _)]
    exact Euclid.eq_sum_gramSchmidtVector (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  · rintro ⟨a, small, e⟩
    refine nearestPlane_eq fun i => (box i).1 ?_
    have ne : ‖gramSchmidt ℝ b i‖ ^ 2 ≠ 0 := by simpa using gramSchmidt_ne_zero i h.linearIndependent
    rw [cast_sub_center h, e, real_inner_comm, Euclid.inner_sum_gramSchmidtVector b a (Finset.mem_univ i),
      mul_div_cancel_right₀ _ ne]
    exact small i

/-- PAPER. [Bab86, Section 3]: the rounds of the text compute `nearestPlane`. -/
theorem out_planeText_iff {S : Interface} {ans : AllowedAnswers S} (G : Matrix (Fin n) (Fin n) ℚ) (t : Fin n → ℚ)
    (z : Fin n → ℤ) :
    (planeText G t).Out ans z ↔ z = nearestPlane G t := out_planeText

/-! ## Hermite normal forms -/

section
open Module Submodule

variable {r ν : ℕ}

/-- PAPER. After P01 Definition 3.2: a subgroup of rank `r` has exactly one basis in Hermite normal form. -/
theorem hnfBasis_eq_iff {P : Submodule ℤ (Fin ν → ℤ)} (hP : finrank ℤ P = r) (T : Matrix (Fin r) (Fin ν) ℤ) :
    hnfBasis r P = T ↔ IsHNF T ∧ span ℤ (Set.range T.row) = P :=
  ⟨fun e => e ▸ hnfBasis_spec hP, fun ⟨h, e⟩ => e ▸ h.hnfBasis_rowSpan⟩

/-- PAPER. After P01 Definition 3.2: there is exactly one `U ∈ GL_r(ℤ)` with `U⁻¹ M` in Hermite normal form;
`U = hnfTransform M` and `U⁻¹ M = hnf M`. -/
theorem hnf_eq_iff {M : Matrix (Fin r) (Fin ν) ℤ} (hM : LinearIndependent ℤ M.row) (U : Matrix (Fin r) (Fin r) ℤ)
    (T : Matrix (Fin r) (Fin ν) ℤ) : hnfTransform M = U ∧ hnf M = T ↔ IsUnit U.det ∧ IsHNF T ∧ U * T = M := by
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨isUnit_det_hnfTransform hM, isHNF_hnf hM, hnfTransform_mul hM⟩
  · rintro ⟨unit, h, rfl⟩
    exact (hnf_mul unit h).symm

/-- PAPER. P02 Section 13.2 beside P01 Definition 3.2: the form for columns is that for rows, with all indices
reversed. -/
theorem isHermite_iff (H : Matrix (Fin r) (Fin r) ℤ) : IsHermiteForm H ↔ IsHNF (H.submatrix Fin.rev Fin.rev)ᵀ :=
  isHNF_rowForm.symm

/-- PAPER. P02 Section 13.2: `hnfCols N` is the unique basis in Hermite normal form of the lattice that the columns of
`N` generate. -/
theorem hnfCols_eq_iff {N : Matrix (Fin r) (Fin r) ℤ} (hN : N.det ≠ 0) (H : Matrix (Fin r) (Fin r) ℤ) :
    hnfCols N = H ↔ IsHermiteForm H ∧ Euclid.latI H = Euclid.latI N := by
  obtain ⟨hermite, same, -⟩ := hnfCols_spec hN
  exact ⟨fun e => e ▸ ⟨hermite, same⟩, fun ⟨h, e⟩ => hermite.unique h (same.trans e.symm)⟩

/-- PAPER. After P01 Definition 3.4: the remainder modulo the rows is the member of the class with `0 ≤ c_i < T_ii`. -/
theorem reduceByRows_eq_iff {T : Matrix (Fin r) (Fin r) ℤ} (h : IsHNF T) (y c : Fin r → ℤ) :
    reduceByRows T y = c ↔ (∀ i, 0 ≤ c i ∧ c i < T i i) ∧ y - c ∈ rowSpan T :=
  ⟨fun e => e ▸ h.reduceByRows_spec y, (h.existsUnique_rep y).unique (h.reduceByRows_spec y)⟩

/-! ## Finitely generated groups -/

/-- PAPER. P01 Definition C.2: `zBasis X` is a basis of `X`. -/
theorem zBasis_spec {V : Type} [AddCommGroup V] [Module ℚ V] [QCoord V] {X : Submodule ℤ V} (hX : X.FG) :
    LinearIndependent ℚ (zBasis X) ∧ span ℤ (Set.range (zBasis X)) = X :=
  ⟨(isBasis_zBasis hX).indep, (isBasis_zBasis hX).spannedLattice_eq⟩

/-- GUARD. Reading of `intSolve`: an integer solution, if there is one. -/
theorem sum_intSolve {M : Type} [AddCommGroup M] {g : Fin r → M} {x : M} (h : ∃ z : Fin r → ℤ, ∑ k, z k • g k = x) :
    ∑ k, intSolve g x k • g k = x :=
  latticePoint_intSolve ((mem_span_range_iff_exists_fun ℤ).2 h)

/-- GUARD. Reading of `zSolve` and `zLift`, for subgroups of `ℤ^r`: a preimage in `X`, if there is one; the preimages
of a basis of `f X` and the kernel generate `X`. -/
theorem zSolve_spec {r ν : ℕ} (X : Submodule ℤ (Fin r → ℤ)) (f : (Fin r → ℤ) →ₗ[ℤ] Fin ν → ℤ) :
    (∀ y ∈ X.map f, zSolve X f y ∈ X ∧ f (zSolve X f y) = y) ∧
      X ⊓ LinearMap.ker f ⊔ span ℤ (Set.range (zLift X f)) = X :=
  have hX : X.FG := IsNoetherian.noetherian X
  ⟨fun y hy => ⟨zSolve_mem hX f y, map_zSolve hX hy⟩, sup_zLift hX f⟩

/-- The same for finitely generated groups of rational vectors. -/
theorem zSolve_spec_rat {V V' : Type} [AddCommGroup V] [Module ℚ V] [QCoord V] [AddCommGroup V'] [Module ℚ V']
    [QCoord V'] {X : Submodule ℤ V} (hX : X.FG) (f : V →ₗ[ℤ] V') :
    (∀ y ∈ X.map f, zSolve X f y ∈ X ∧ f (zSolve X f y) = y) ∧
      X ⊓ LinearMap.ker f ⊔ span ℤ (Set.range (zLift X f)) = X :=
  ⟨fun y hy => ⟨zSolve_mem hX f y, map_zSolve hX hy⟩, sup_zLift hX f⟩

/-- GUARD. Reading of `content` and `Alg.euclid`: the greatest common divisor; every output of the text is a vector of
coefficients that give it. -/
theorem euclid_spec {S : Interface} {ans : AllowedAnswers S} (line : List ℕ) (z : Fin r → ℤ) :
    (content z : ℤ) = Finset.univ.gcd z ∧ (Alg.euclid line z).Sure ans fun u => ∑ j, u j * z j = content z :=
  ⟨content_eq z, fun _ h => (Alg.abides_euclid (ok := ⊤)).sure _ h ▸ gcdCoef_dotProduct z⟩

/-- GUARD. Reading of `pickBasis`: the members that are kept are a basis of the span of the list. -/
theorem pickBasis_spec {V : Type} [AddCommGroup V] [Module ℚ V] (Δ : List V) :
    (pickBasis Δ).Sublist Δ ∧ (pickBasis Δ).Nodup ∧ LinearIndepOn ℚ id {x | x ∈ pickBasis Δ} ∧
      span ℚ {x | x ∈ pickBasis Δ} = span ℚ {x | x ∈ Δ} :=
  ⟨keepIndep_sublist, nodup_keepIndep, linearIndepOn_keepIndep,
    by simpa only [Set.image_id] using span_keepIndep (v := id)⟩

/-! ## Linear systems and projections -/

/-- GUARD. Reading of `projOf` and `solve`: the orthogonal projector exists, and solvable systems are solved. -/
theorem projOf_solve_spec {K ι κ : Type} [Field K] [IsFormallyReal K] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (W : Submodule K (ι → K)) (A : Matrix κ ι K) :
    IsProj W (projOf W) ∧ ∀ x, A *ᵥ solve A (A *ᵥ x) = A *ᵥ x :=
  ⟨isProj_projOf W, fun x => mulVec_solve ⟨x, rfl⟩⟩

/-- GUARD. Reading of `solveMod`: solvable systems over `ℤ_q` are solved. -/
theorem solveMod_spec {I J : Type} [Enumeration I] [Enumeration J] [DecidableEq J] [Fintype I] [Fintype J] {q : ℕ}
    (A : Matrix J I (ZMod q)) (x : I → ZMod q) : A *ᵥ solveMod A (A *ᵥ x) = A *ᵥ x :=
  mulVec_solveMod ⟨x, rfl⟩

/-- GUARD. Reading of `dualQ`, for subgroups of `ℤ^r`: the dual lattice `{x ∈ ℚ N : ⟨x, N⟩ ⊆ ℤ}`. -/
theorem mem_dualQ_iff {r : ℕ} {G : Matrix (Fin r) (Fin r) ℚ} (hG : G.PosDef) (N : Submodule ℤ (Fin r → ℤ))
    (x : Fin r → ℚ) : x ∈ RatLat.dualQ G N ↔
      x ∈ span ℚ (ratV '' (N : Set (Fin r → ℤ))) ∧ ∀ y ∈ N, ∃ z : ℤ, G.bilin x (ratV y) = z :=
  RatLat.mem_dualQ hG (IsNoetherian.noetherian N)

/-- The same for finitely generated groups of rational vectors. -/
theorem mem_dualQ_iff_rat {G : Matrix (Fin r) (Fin r) ℚ} (hG : G.PosDef) {N : Submodule ℤ (Fin r → ℚ)} (hN : N.FG)
    (x : Fin r → ℚ) : x ∈ RatLat.dualQ G N ↔ x ∈ span ℚ (N : Set (Fin r → ℚ)) ∧ ∀ y ∈ N, ∃ z : ℤ, G.bilin x y = z :=
  (RatLat.mem_dualQ hG hN).trans (and_congr_left' (iff_of_eq (congrArg (x ∈ span ℚ ·) (Set.image_id _))))

open Common in
/-- GUARD. Reading of `dualOf`, `coords` and `lllOf`: the dual basis and the dual lattice, the coordinates of the
projection to the span, an LLL-reduced basis. -/
theorem columns_spec {d : ℕ} {B : RatMatrix d r} (h : HasIndependentColumns B) :
    Bᵀ * dualOf B = 1 ∧
      latticeOf (dualOf B) = Euclid.dual (latticeOf B) ∧ (∀ t, Bᵀ *ᵥ (t - B *ᵥ coords B t) = 0) ∧
      HasIndependentColumns (lllOf B) ∧ latticeOf (lllOf B) = latticeOf B ∧ IsLLL (colGram (lllOf B)) := by
  refine ⟨h.transpose_mul_dualOf, h.lat_dualOf, fun t => ?_, h.isBasis_lllOf, h.latP_lllOf, h.isLLL_lllOf⟩
  rw [mulVec_sub, coords, mulVec_mulVec, mulVec_mulVec, ← colGram,
    mul_nonsing_inv _ (isBasis_iff_det_colGram.1 h).isUnit, one_mulVec, sub_self]

open Common in
/-- GUARD. Reading of `basisMat`: a basis of a finitely generated group of rank `k`. -/
theorem basisMat_spec {d k : ℕ} {X : Submodule ℤ (RatVector d)} (hX : X.FG) (hk : k = finrank ℤ X) :
    HasIndependentColumns (basisMat k X) ∧ qlat (basisMat k X) = X := ⟨isBasis_basisMat hX hk, qlat_basisMat hX hk⟩

/-- GUARD. Reading of `onto`: `onto G V x` lies in the span of the rows of `V`, and `x - onto G V x` is orthogonal to
them. -/
theorem onto_spec {G : Matrix (Fin ν) (Fin ν) ℚ} (hG : G.PosDef) {V : Matrix (Fin r) (Fin ν) ℚ}
    (hV : LinearIndependent ℚ V.row) (x : Fin ν → ℚ) :
    RatLat.onto G V *ᵥ x ∈ span ℚ (Set.range V.row) ∧ (V * G) *ᵥ (x - RatLat.onto G V *ᵥ x) = 0 := by
  constructor
  · rw [RatLat.onto, ← mulVec_mulVec, mulVec_transpose, vecMul_eq_sum]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
  · rw [mulVec_sub, mulVec_mulVec, RatLat.onto, ← Matrix.mul_assoc, RatLat.dualRows, Matrix.mul_assoc _⁻¹,
      ← gramQ_eq, mul_nonsing_inv_cancel_left _ _ (posDef_gramQ hG hV).isUnit_det, sub_self]

/-- PAPER. [Mic08, proof of Lemma 1]: `kerFirst C` is unimodular, and its first columns generate the integer kernel
of `C`. -/
theorem kerFirst_spec [(smithTask r ν).Method] (C : Matrix (Fin r) (Fin ν) ℚ) : IsUnit (RatLat.kerFirst C).det ∧
    ∃ d ≤ ν, ∀ z : Fin ν → ℤ, z ∈ span ℤ ((RatLat.kerFirst C).col '' {j | j.1 < d}) ↔ C *ᵥ ratV z = 0 := by
  have unit (z : Fin ν → ℤ) : latticePoint (fun j => Pi.single j 1) z = z := by
    ext i
    simp [Fintype.linearCombination_apply, Pi.single_apply]
  obtain ⟨d, le, e⟩ := RatLat.exists_span_kerFirst (C := C) (v := fun j : Fin ν => (Pi.single j 1 : Fin ν → ℤ))
    (φ := C.mulVecLin.restrictScalars ℤ ∘ₗ ratV) fun z => by rw [unit]; rfl
  simp only [unit] at e
  refine ⟨RatLat.isUnit_det_kerFirst C, d, le, fun z => (SetLike.ext_iff.1 e z).trans (and_iff_right ?_)⟩
  exact (mem_span_range_iff_exists_fun ℤ).2 ⟨z, unit z⟩

/-- GUARD. Reading of `echelonForm`: the matrix determines its reduced row echelon form. -/
theorem echelonForm_eq_iff {K : Type} [Field K] (A R : Matrix (Fin r) (Fin ν) K) :
    echelonForm A = R ↔ R.IsReducedRowEchelon ∧ span K (Set.range R) = span K (Set.range A) :=
  ⟨fun e => e ▸ ⟨isReducedRowEchelon_echelonForm A, span_echelonForm A⟩, fun ⟨reduced, e⟩ =>
    (isReducedRowEchelon_echelonForm A).eq_of_span_eq reduced ((span_echelonForm A).trans e.symm)⟩

/-- GUARD. Reading of `perpBasis`: a basis in reduced row echelon form of the vectors that are orthogonal to `o`. -/
theorem rref_spec {K : Type} [Field K] (o : List (Fin ν → K)) : (of (perpBasis ν o).get).IsReducedRowEchelon ∧
    LinearIndependent K (perpBasis ν o).get ∧ ∀ z, z ∈ span K {b | b ∈ perpBasis ν o} ↔ ∀ u ∈ o, u ⬝ᵥ z = 0 :=
  ⟨(isReducedList_perpBasis o).echelon, (isReducedList_perpBasis o).linearIndependent,
    fun _ => span_perpBasis o ▸ Submodule.mem_perp_span⟩

end

/-! ## Roots and logarithms -/

/-- GUARD. Reading of `sqrtBelow` and `cholBelow`: `(1 - 2^(-ν)) x ≤ ρ² ≤ x` and `(1 - 2^(-ν)) G ≤ Mᵀ M ≤ G`. -/
theorem below_spec (ν : ℕ) :
    (∀ x : ℚ, 0 ≤ x → 0 ≤ sqrtBelow ν x ∧ (1 - 1 / 2 ^ ν) * x ≤ sqrtBelow ν x ^ 2 ∧ sqrtBelow ν x ^ 2 ≤ x) ∧
      ∀ G : Matrix (Fin n) (Fin n) ℚ, G.PosDef → ∀ x, (1 - 1 / 2 ^ ν) * quad G x ≤
        quad ((cholBelow ν G)ᵀ * cholBelow ν G) x ∧ quad ((cholBelow ν G)ᵀ * cholBelow ν G) x ≤ quad G x :=
  ⟨fun _ hx => sqrtBelow_spec ν hx, fun _ hG x => by simpa using quad_cholBelow (K := ℚ) hG ν x⟩

/-- GUARD. Reading of `rootAbove`: for `L = y^a` the number lies in `(y, (1 + 1/p) y]`. -/
theorem rootAbove_spec {L : ℚ} {a p : ℕ} {y : ℝ} (hy : 0 < y)
    (ha : 1 ≤ a) (hp : 1 ≤ p) (hL : y ^ a = L) :
    (rootAbove L a p : ℝ) ∈ Set.Ioc y ((1 + 1 / p) * y) :=
  QL.rootAbove_spec hy ha hp hL

/-- GUARD. Reading of `intsNear`: the integers `k` with `(k - c)² ≤ ρ`, each once. -/
theorem intsNear_spec (c ρ : ℚ) : (intsNear c ρ).Nodup ∧ ∀ k : ℤ, k ∈ intsNear c ρ ↔ (k - c) ^ 2 ≤ ρ :=
  ⟨nodup_intsNear c ρ, fun _ => mem_intsNear⟩

/-- GUARD. Reading of `logUp` and `lnWithin`: logarithms, up to the stated errors. -/
theorem logarithms_spec : (∀ n : ℕ, 0 < n →
    (AKS.logUp n : ℝ) ∈ Set.Ioc (Real.logb 2 n) (Real.logb 2 n + 1 / n.size ^ 3)) ∧
      ∀ (b : ℕ) (u : ℚ), 0 < u → |lnWithin b u - Real.log u| ≤ 2⁻¹ ^ b :=
  ⟨fun _ => AKS.logUp_mem, fun b _ => abs_lnWithin_sub_le b⟩

/-! ## Further texts and operations on lattices -/

/-- GUARD. Reading of `sizeRedText` and `basisOfFullRankText`: over `ℚ`, every output of the texts is `sizeRed G` or
`basisOfFullRank G V`. -/
theorem sure_texts {S : Interface} {ans : AllowedAnswers S} (G : Matrix (Fin n) (Fin n) ℚ)
    (V : Matrix (Fin n) (Fin n) ℤ) :
    (sizeRedText G).Sure ans (· = sizeRed G) ∧ (basisOfFullRankText G V).Sure ans (· = basisOfFullRank G V) :=
  ⟨sure_sizeRedText, sure_basisOfFullRankText⟩

/-- GUARD. Reading of `gsStep`: the steps from the last coordinate to the first list the `z` whose Gram-Schmidt
coordinates relative to `t` have `x_i² ≤ R / ‖b̃_i‖²`. -/
theorem mem_gsStep (t : Fin n → ℚ) (R : ℚ) (z : Fin n → ℤ) : z ∈ (List.finRange n).foldr (gsStep G t R) [0] ↔
    ∀ i, (z i - (t i + gsCenter G (fun j => z j - t j) i)) ^ 2 ≤ R / gsSq G i := by
  simpa [gsPart] using mem_gsPart (G := G) (t := t) (R := R) (z := z) n.zero_le

/-- GUARD. Reading of `indepRows`: the vectors that are not in the span of their predecessors. -/
theorem mem_indepRows {K V : Type} [Field K] [AddCommGroup V] [Module K V] (v : Fin n → V) (j : Fin n) :
    j ∈ indepRows K v ↔ v j ∉ Submodule.span K (v '' Set.Iio j) := mem_indepRows_fin v

/-- GUARD. Reading of `P02.nearest`: `t = NP_B(t) + ∑ x_i b̃_i` with `x_i ∈ [-1/2, 1/2)`. -/
theorem nearest_spec {B : List (P02.QVec n)} (h : P02.Indep B) {t : P02.QVec n}
    (ht : toSpace t ∈ P02.spanL B) : toSpace (P02.nearest B t) ∈ P02.latL B ∧
      ∃ x : Fin B.length → ℝ, (∀ i, x i ∈ Set.Ico (-(1 / 2) : ℝ) (1 / 2)) ∧
        toSpace t = toSpace (P02.nearest B t) + ∑ i, x i • gramSchmidt ℝ (P02.fam B) i :=
  P02.Indep.isNearest h (P02.mem_spanQ.2 ht)

/-- GUARD. Reading of `successiveNormalizedDet`: on the step from `Y_i` to `Y_(i+1)` of the canonical filtration it is
the normalized determinant of the quotient (P01, after Definition 10.9). -/
theorem ndj_eq [FiniteDimensional ℝ F] {L : Submodule ℤ F} (h : Euclid.IsDiscreteLattice L) {Y : ℕ → Submodule ℤ F}
    {k i j : ℕ} (hY : Euclid.IsCanonical L Y k) (hi : i < k) (lower : latticeRank (Y i) < j)
    (upper : j ≤ latticeRank (Y (i + 1))) :
    Euclid.successiveNormalizedDet L j = Euclid.normalizedDet (Euclid.quotientLattice (Y i) (Y (i + 1))) :=
  hY.ndj_eq h hi lower upper

end QL.Consistency
