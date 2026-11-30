/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Weyl.Rep
import QL.P01.Shape.Dominance
import QL.LinAlg.Tensor.Exterior

/-! # Tensor products of exterior powers; the matrix units

For a family `d` of column lengths, `⨂_i ∧^(d i)` has the basis `e_A`, over the families `A` of sets with `#A i = d i`
(`Word δ d`). For a shape `ν` these are the column-increasing tableaux (`Tab ν`), with the columns numbered from right
to left. -/

public section

namespace QL

/-! ## Tensor products of exterior powers, flag vectors, the spaces `V_ν` (Definition 15.10, Definition 20.1) -/

section Word

open Matrix

variable {δ m n l : ℕ} {R R' : Type*} [CommRing R] [CommRing R'] {F : Type*} [Field F]
  {ι κ : Type} [Fintype ι] [Fintype κ] {d : ι → ℕ} {d' : κ → ℕ}

/-- The Leibniz formula for the coordinates of an exterior product. -/
theorem wedge_eq_sum_perm (x : Fin n → Fin δ → R) (S : IndexSubset δ n) :
    wedge x S = ∑ τ : Equiv.Perm (Fin n), (τ.sign : ℤ) * ∏ r, x r (S.increasingList (τ r)) :=
  (det_transpose _).symm.trans (det_apply' _)

theorem wordVal_apply (h : ∀ i, d i ≤ δ) (x : Matrix (Fin δ) (Fin δ) R) (A : Word δ d) :
    wordVal d x A = wordMat d x A (headWord h) :=
  Finset.prod_congr rfl fun i _ => by rw [headWord, ← wedge_col, increasingList_head]; rfl

theorem wordMat_one : wordMat d (1 : Matrix (Fin δ) (Fin δ) R) = 1 := by
  rw [← diagonal_one, wordMat_diagonal]
  simp

theorem wordMat_smul (z : R) (a : Matrix (Fin m) (Fin n) R) : wordMat d (z • a) = z ^ (∑ i, d i) • wordMat d a := by
  ext A B
  simp [wordMat, compound_apply, submatrix_smul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem wordVal_map (f : R →+* R') (x : Matrix (Fin δ) (Fin δ) R) (A : Word δ d) :
    wordVal d (x.map f) A = f (wordVal d x A) := by
  rw [wordVal_apply fun i => (A i).le, wordVal_apply fun i => (A i).le, wordMat_map, map_apply]

theorem wordVal_mul [DecidableEq ι] (γ x : Matrix (Fin δ) (Fin δ) R) :
    wordVal d (γ * x) = wordMat d γ *ᵥ wordVal d x := by
  ext A
  simp only [mulVec, dotProduct, wordVal_apply fun i => (A i).le, wordMat_mul, mul_apply]

theorem wordVal_one (h : ∀ i, d i ≤ δ) :
    wordVal d (1 : Matrix (Fin δ) (Fin δ) R) = Pi.single (headWord h) 1 := by
  ext A
  rw [wordVal_apply h, wordMat_one, one_apply, Pi.single_apply]

/-- If `t` keeps the span of the first `d i` basis vectors for every `i`, it multiplies the tensor by its principal
minors. -/
theorem wordVal_mul_block (h : ∀ i, d i ≤ δ) (x : Matrix (Fin δ) (Fin δ) R) {t : Matrix (Fin δ) (Fin δ) R}
    (ht : ∀ i, ∀ a b : Fin δ, d i ≤ a → (b : ℕ) < d i → t a b = 0) :
    wordVal d (x * t) = wordVal d t (headWord h) • wordVal d x := by
  classical
  ext A
  rw [wordVal_mul, mulVec, dotProduct, Finset.sum_eq_single (headWord h) (fun B _ hB => ?_) (by simp),
    ← wordVal_apply, mul_comm, Pi.smul_apply, smul_eq_mul]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hB
  obtain ⟨a, ha, ha'⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne _ _).1 hi
  obtain ⟨r, rfl⟩ := (B i).exists_increasingList_eq ha
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (det_eq_zero_of_column_eq_zero r fun s => ?_))
  exact ht i _ _ (not_lt.1 fun hlt => ha' (mem_head.2 hlt)) s.2

/-- The block diagonal matrix `diag(γ₁, γ₂)`. -/
@[expose]
def blk (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) : Matrix (Fin (m + n)) (Fin (m + n)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)

theorem blk_diagonal (t : Fin m → R) (s : Fin n → R) : blk (diagonal t) (diagonal s) = diagonal (Fin.addCases t s) := by
  rw [blk, fromBlocks_diagonal, reindex_apply, submatrix_diagonal_equiv]
  congr 1
  ext a
  induction a using Fin.addCases <;> simp

theorem wordVal_mul_upperUni (x : Matrix (Fin δ) (Fin δ) R) {t : Matrix (Fin δ) (Fin δ) R} (ht : UpperUni t) :
    wordVal d (x * t) = wordVal d x := by
  ext A
  have h i := (A i).le
  have e : wordVal d t (headWord h) = 1 := (wordVal_apply h ..).trans <| Finset.prod_eq_one fun i _ => by
    rw [compound_apply, headWord, increasingList_head]
    refine (det_of_isUpperTriangular fun a b hab => ?_).trans (Finset.prod_eq_one fun a _ => ht.1 _)
    exact ht.2 (b.castLE (h i)) (a.castLE (h i)) hab
  rw [wordVal_mul_block (t := t) h x fun i a b ha hb => ht.2 _ _ (hb.trans_le ha), e, one_smul]

/-! ### Matchings of the factors -/

omit [Fintype ι] [Fintype κ] in
theorem Matching.word_apply (σ : Matching d d') (A : Word δ d) (i : {i // d i ≠ 0}) :
    (σ.word δ A (σ.equiv i)).1 = (A i).1 := by
  simp only [word, Equiv.coe_fn_mk, (σ.equiv i).2, dite_false, IndexSubset.cast]
  exact congrArg (fun i : {i // d i ≠ 0} => (A i).1) (σ.equiv.symm_apply_apply _)

omit [Fintype ι] [Fintype κ] in
private theorem Matching.word_eq_cast (σ : Matching d d') (A : Word δ d) (i : {i // d i ≠ 0}) :
    σ.word δ A (σ.equiv i) = (A i).cast (σ.len_eq i).symm := Subtype.ext (σ.word_apply A i)

/-- A product over the factors in which the factors of degree 0 contribute 1 is a product over the others. -/
@[to_additive]
private theorem prod_eq_prod_ne_zero {M : Type*} [CommMonoid M] {f : ι → M} (h : ∀ i, d i = 0 → f i = 1) :
    ∏ i, f i = ∏ i : {i // d i ≠ 0}, f i := by
  rw [← Finset.prod_subtype ({i | d i ≠ 0} : Finset ι) (by simp)]
  exact (Finset.prod_filter_of_ne (p := (d · ≠ 0)) fun i _ hi h0 => hi (h i h0)).symm

private theorem compound_of_eq_zero {c : ℕ} (h : c = 0) (γ : Matrix (Fin m) (Fin n) R) (S : IndexSubset m c)
    (T : IndexSubset n c) :
    compound c γ S T = 1 := by
  subst h
  exact det_fin_zero

theorem Matching.wordMat_word (σ : Matching d d') (γ : Matrix (Fin m) (Fin n) R) (A : Word m d) (B : Word n d) :
    wordMat d' γ (σ.word m A) (σ.word n B) = wordMat d γ A B := by
  rw [wordMat, wordMat, of_apply, of_apply, prod_eq_prod_ne_zero (d := d') fun _ h => compound_of_eq_zero h _ _ _,
    prod_eq_prod_ne_zero (d := d) fun _ h => compound_of_eq_zero h _ _ _, ← σ.equiv.prod_comp]
  simp only [word_eq_cast, compound_cast]

omit [Fintype ι] [Fintype κ] in
theorem Matching.word_headWord (σ : Matching d d') (h : ∀ i, d i ≤ δ) (h' : ∀ j, d' j ≤ δ) :
    σ.word δ (headWord h) = headWord h' := Word.ext fun j => by
  by_cases hj : d' j = 0
  · rw [Finset.card_eq_zero.1 ((IndexSubset.card _).trans hj), Finset.card_eq_zero.1 ((IndexSubset.card _).trans hj)]
  · obtain ⟨i, hi⟩ := σ.equiv.surjective ⟨j, hj⟩
    obtain rfl : (σ.equiv i).1 = j := congrArg Subtype.val hi
    rw [word_eq_cast, headWord, head_cast, headWord]

theorem Matching.wordVal_word (σ : Matching d d') (x : Matrix (Fin δ) (Fin δ) R) (A : Word δ d) :
    wordVal d' x (σ.word δ A) = wordVal d x A := by
  have h i := (A i).le
  have h' j := (σ.word δ A j).le
  rw [wordVal_apply h', ← σ.word_headWord h, wordMat_word, wordVal_apply]

theorem Matching.comp_mem_VW (σ : Matching d d') {y : Word δ d' → F} : y ∘ σ.word δ ∈ VW δ d F ↔ y ∈ VW δ d' F := by
  have e : (VW δ d' F).map (LinearEquiv.funCongrLeft F F (σ.word δ)).toLinearMap = VW δ d F := by
    rw [VW, Submodule.map_span, VW]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨z, x, hx, rfl⟩, rfl⟩
      exact ⟨z, x, hx, funext fun A => congrArg (z * ·) (σ.wordVal_word x A)⟩
    · rintro ⟨z, x, hx, rfl⟩
      exact ⟨_, ⟨z, x, hx, rfl⟩, funext fun A => congrArg (z * ·) (σ.wordVal_word x A)⟩
  rw [← e]
  exact ⟨fun ⟨_, h, e⟩ => (σ.word δ).surjective.injective_comp_right e ▸ h, Submodule.mem_map_of_mem⟩

/-- PAPER. Definition 15.10: on `V` the identification of products of the same factors does not depend on the
matching. -/
theorem Matching.comp_word_eq (σ σ' : Matching d d') {y : Word δ d' → F} (hy : y ∈ VW δ d' F) :
    y ∘ σ.word δ = y ∘ σ'.word δ := by
  refine (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.funLeft F F (σ.word δ))
    (LinearMap.funLeft F F (σ'.word δ)))).2 ?_ hy
  rintro _ ⟨z, x, -, rfl⟩
  exact funext fun A => congrArg (z * ·) ((σ.wordVal_word x A).trans (σ'.wordVal_word x A).symm)

/-! ### Weights -/

theorem psum_eps (S : Finset (Fin δ)) (g : ℕ) : psum (indicatorVector S) g = Finset.card {a ∈ S | a.1 < g} := by
  simp only [psum, indicatorVector, ← Finset.card_filter, Finset.filter_filter]
  congr 1
  ext
  simp [and_comm]

theorem psum_sum {M : Type*} [AddCommMonoid M] {α : Type*} (s : Finset α) (x : α → Fin δ → M) (g : ℕ) :
    psum (∑ i ∈ s, x i) g = ∑ i ∈ s, psum (x i) g := by
  simp only [psum, Finset.sum_apply]
  exact Finset.sum_comm

/-- The first part of `eps_le_head`. -/
theorem dom_eps_head {c : ℕ} (S : IndexSubset δ c) : Dom (indicatorVector S.1) (indicatorVector (head S.le).1) := by
  simp only [Dom, psum_eps]
  refine ⟨fun g => ?_, by simp⟩
  rcases le_total g c with h | h
  · exact Finset.card_le_card fun a => by simp only [Finset.mem_filter, mem_head]; omega
  · rw [Finset.filter_true_of_mem (s := (head S.le).1) fun a ha => (mem_head.1 ha).trans_le h, IndexSubset.card]
    exact (Finset.card_filter_le _ _).trans S.card.le

/-- PAPER. Before (20.1): `ε_A ≤ ε_[c]` for sets `A` of `c` elements, with equality for `A = [c]` only. -/
theorem eps_le_head {c : ℕ} (A : IndexSubset δ c) :
    Dom (indicatorVector A.1) (indicatorVector (head A.le).1) ∧
      (indicatorVector A.1 = indicatorVector (head A.le).1 → A = head A.le) :=
  ⟨dom_eps_head A, fun same => Subtype.ext (eps_injective same)⟩

/-- PAPER. Before (20.1): the tensor `e_A` has weight `σ(A)`. -/
theorem single_mem_weightSpace {ν : Shape δ} (A : Tab ν) : Pi.single A (1 : F) ∈ (tabRep ν).weightSpace F A.wt :=
  fun B other => Pi.single_eq_of_ne (fun same : B = A => other (congrArg Word.wt same)) _

/-- (20.1): every weight is at most the weight of the head word. -/
theorem Word.dom_wt (h : ∀ i, d i ≤ δ) (A : Word δ d) : Dom A.wt (headWord h).wt := by
  have column (i) := (eps_le_head (A i)).1
  simp only [Dom, Word.wt, psum_sum]
  exact ⟨fun g => Finset.sum_le_sum fun i _ => (column i).1 g, Finset.sum_congr rfl fun i _ => (column i).2⟩

/-- (20.1): the weight of the head word occurs once. -/
theorem Word.eq_headWord (h : ∀ i, d i ≤ δ) {A : Word δ d} (hA : A.wt = (headWord h).wt) : A = headWord h := by
  have column (i) := (eps_le_head (A i)).1
  refine funext fun i => (eps_le_head (A i)).2 ((column i).antisymm ⟨fun g => ?_, (column i).2.symm⟩)
  have sums := congrArg (psum · g) hA
  simp only [Word.wt, psum_sum] at sums
  exact ((Finset.sum_eq_sum_iff_of_le fun i _ => (column i).1 g).1 sums i (Finset.mem_univ i)).ge

/-! ### Flag vectors -/

variable [DecidableEq ι] [DecidableEq κ]

/-- The value of the form `⨂ ∧^(d i) H` at two flag vectors is a product of principal minors of `xᵀ H y`. -/
theorem wordVal_dotProduct (h : ∀ i, d i ≤ δ) (H x y : Matrix (Fin δ) (Fin δ) R) :
    wordVal d x ⬝ᵥ wordMat d H *ᵥ wordVal d y = wordVal d (xᵀ * H * y) (headWord h) := by
  rw [← wordVal_mul, Matrix.mul_assoc, wordVal_mul xᵀ, wordMat_transpose]
  exact Finset.sum_congr rfl fun A _ => by rw [wordVal_apply h]; rfl

theorem mat_wordRep (γ : Matrix (Fin δ) (Fin δ) R) : (wordRep δ d).mat γ = wordMat d γ := by
  rw [Rep.mat, wordRep, ← wordMat_map, genMat_map_evalAt]

private theorem linear_mem_VW [Infinite F] (L : MvPolynomial (Fin δ × Fin δ) F →ₗ[F] F) :
    (fun A => L (wordVal d (genMat δ F) A)) ∈ VW δ d F :=
  linear_mem_of_eval_mem (VW δ d F) _ (det_mvPolynomialX_ne_zero _ _) (fun _ hz => Submodule.subset_span
    ⟨1, _, isUnit_genMat_map_eval hz, funext fun A => by rw [one_smul, wordVal_map]⟩) L

theorem wordVal_mem_VW [Infinite F] (x : Matrix (Fin δ) (Fin δ) F) : wordVal d x ∈ VW δ d F := by
  convert linear_mem_VW (d := d) (MvPolynomial.aeval fun p => x p.1 p.2).toLinearMap using 2 with A
  conv_lhs => rw [← genMat_map_eval₂Hom (RingHom.id F) x, wordVal_map]
  rfl

theorem VW_eq_span [Infinite F] : VW δ d F = Submodule.span F (Set.range (wordVal d)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨z, x, -, rfl⟩
    exact Submodule.smul_mem _ z (Submodule.subset_span (Set.mem_range_self x))
  · rintro _ ⟨x, rfl⟩
    exact wordVal_mem_VW x

theorem invariant_VW : (wordRep δ d).Invariant (VW δ d F) := by
  refine fun γ hγ y hy => (Submodule.span_le (p := (VW δ d F).comap ((wordRep δ d).mat γ).mulVecLin)).2 ?_ hy
  rintro _ ⟨z, x, hx, rfl⟩
  exact Submodule.subset_span ⟨z, _, hγ.mul hx, by rw [map_smul, mulVecLin_apply, mat_wordRep, wordVal_mul]⟩

/-- The coefficients of the polynomial `γ 𝗉` lie in `V`. -/
theorem coeff_wordVal_mem_VW [Infinite F] (e : Fin δ × Fin δ →₀ ℕ) :
    (fun A => (((wordVal d (genMat δ ℤ) A).coeff e : ℤ) : F)) ∈ VW δ d F := by
  convert linear_mem_VW (d := d) (MvPolynomial.lcoeff F e) using 2 with A
  rw [show genMat δ F = (genMat δ ℤ).map (MvPolynomial.map (Int.castRingHom F)) by ext1; simp , wordVal_map,
    MvPolynomial.lcoeff_apply, MvPolynomial.coeff_map, eq_intCast]

/-- Fact 20.2 (Irreducibility): `V(F) = V(ℚ) ⊗ F`. -/
theorem extQ_VW [CharZero F] : extQ F (VW δ d ℚ) = VW δ d F := by
  have e (x : Matrix (Fin δ) (Fin δ) ℚ) : (fun A => ((wordVal d x A : ℚ) : F)) = wordVal d (x.map (Rat.castHom F)) :=
    funext fun A => (wordVal_map (Rat.castHom F) x A).symm
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [VW_eq_span, extQ_span, Submodule.span_le]
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact Set.mem_of_eq_of_mem (e x) (wordVal_mem_VW _)
  · rintro _ ⟨z, x, hx, rfl⟩
    have h := invariant_VW.extQ x hx _ (Submodule.subset_span ⟨_, wordVal_mem_VW (d := d) 1, e 1⟩)
    rw [mat_wordRep, ← wordVal_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at h
    exact Submodule.smul_mem _ z h

/-! ### Identifications of tensor products -/

theorem reindex_sumEquiv :
    (wordRep δ (Sum.elim d d')).Reindex ((wordRep δ d).kron (wordRep δ d')) (Word.sumEquiv d d') :=
  ⟨fun A B => (Fintype.prod_sum_type fun i => compound _ _ (A i) (B i)).symm,
    fun A => (Fintype.sum_sum_type fun i => indicatorVector (A i).1).symm⟩

theorem reindex_sigmaEquiv {J : Type} [Fintype J] [DecidableEq J] {ι' : J → Type} [∀ j, Fintype (ι' j)]
    [∀ j, DecidableEq (ι' j)] (d : ∀ j, ι' j → ℕ) : (wordRep δ fun p : Σ j, ι' j => d p.1 p.2).Reindex
    (Rep.pi fun j => wordRep δ (d j)) (Word.sigmaEquiv d) :=
  ⟨fun A B => (Fintype.prod_sigma fun p : Σ j, ι' j => compound _ _ (A p) (B p)).symm,
    fun A => (Fintype.sum_sigma fun p : Σ j, ι' j => indicatorVector (A p).1).symm⟩

/-- The first factor split off. -/
@[expose] def Word.consEquiv (c : Fin (l + 1) → ℕ) : Word δ c ≃ IndexSubset δ (c 0) × Word δ (Fin.tail c) :=
  (Fin.consEquiv fun i => IndexSubset δ (c i)).symm

theorem reindex_consEquiv (c : Fin (l + 1) → ℕ) :
    (wordRep δ c).Reindex ((colRep δ (c 0)).kron (wordRep δ (Fin.tail c))) (Word.consEquiv c) :=
  ⟨fun A B => (Fin.prod_univ_succ fun i => compound _ _ (A i) (B i)).symm,
    fun A => (Fin.sum_univ_succ fun i => indicatorVector (A i).1).symm⟩

/-- A tensor product with one factor. -/
@[expose]
def Word.uniqueEquiv [Unique ι] (d : ι → ℕ) : Word δ d ≃ IndexSubset δ (d default) :=
  Equiv.piUnique fun i => IndexSubset δ (d i)

theorem reindex_uniqueEquiv [Unique ι] : (wordRep δ d).Reindex (colRep δ (d default)) (Word.uniqueEquiv d) :=
  ⟨fun A B => (Fintype.prod_unique fun i => compound _ _ (A i) (B i)).symm,
    fun A => (Fintype.sum_unique fun i => indicatorVector (A i).1).symm⟩

theorem Matching.reindex (σ : Matching d d') : (wordRep δ d).Reindex (wordRep δ d') (σ.word δ) := by
  refine ⟨σ.wordMat_word _, fun A => ?_⟩
  have e {c : ℕ} (h : c = 0) (S : IndexSubset δ c) : indicatorVector S.1 = 0 := by
    rw [Finset.card_eq_zero.1 (S.card.trans h)]
    rfl
  simp only [wordRep, Word.wt]
  rw [sum_eq_sum_ne_zero (d := d') fun _ h => e h _, sum_eq_sum_ne_zero (d := d) fun _ h => e h _, ← σ.equiv.sum_comp]
  simp only [word_apply]

end Word

/-! ## The matrix units as derivations (Definition 20.1) -/

section MatrixUnit

open Matrix Polynomial

open scoped Kronecker

variable {δ : ℕ} {R : Type*} [CommRing R] {F : Type*} [Field F] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {ρ : Rep δ ι} {ρ' : Rep δ κ} {a b : Fin δ}

private theorem map_unit {R' : Type*} [CommRing R'] (f : R →+* R') (t : R) :
    (1 + single a b t : Matrix (Fin δ) (Fin δ) R).map f = 1 + single a b (f t) := by
  ext i j
  simp [one_apply, single, apply_ite f]

private theorem Rep.deriv_map (ρ : Rep δ ι) (a b : Fin δ) :
    (ρ.deriv a b).map (Int.cast : ℤ → R) = (ρ.mat (1 + single a b (X : R[X]))).map (·.coeff 1) := by
  rw [← map_X (Int.castRingHom R), ← coe_mapRingHom, ← map_unit, mat_map]
  ext i j
  simp [deriv]

theorem Rep.deriv_mulVec (ρ : Rep δ ι) (a b : Fin δ) (x : ι → R) (i : ι) :
    ((ρ.deriv a b).map Int.cast *ᵥ x) i = ((ρ.mat (1 + single a b X) *ᵥ castVec (C : R →+* _) x) i).coeff 1 := by
  rw [ρ.deriv_map]
  simp [mulVec, dotProduct]

theorem Rep.eval_mulVec (ρ : Rep δ ι) (a b : Fin δ) (x : ι → R) (t : R) (i : ι) :
    ((ρ.mat (1 + single a b X) *ᵥ castVec (C : R →+* _) x) i).eval t = (ρ.mat (1 + single a b t) *ᵥ x) i := by
  have e := map_unit (a := a) (b := b) (evalRingHom t) X
  rw [coe_evalRingHom, eval_X] at e
  rw [← e, ← coe_evalRingHom, mat_map]
  simp [mulVec, dotProduct]

theorem Rep.coeff_one_prod {J : Type} [Fintype J] [DecidableEq J] (p : J → R[X]) :
    (∏ j, p j).coeff 1 = ∑ j, ∏ j', Function.update (fun j' => (p j').eval 0) j ((p j).coeff 1) j' := by
  have derivative_at_zero (q : R[X]) : q.coeff 1 = q.derivative.eval 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp
  rw [derivative_at_zero, derivative_prod_finset, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_update_of_mem (Finset.mem_univ j), eval_mul, eval_prod, derivative_at_zero, mul_comm,
    Finset.sdiff_singleton_eq_erase]

/-- PAPER. Definition 20.1: on `∧^c` the matrix unit acts as a derivation. -/
theorem deriv_colRep_mulVec {c : ℕ} (x : Fin c → Fin δ → R) : ((colRep δ c).deriv a b).map Int.cast *ᵥ wedge x =
    ∑ s, wedge (Function.update x s (single a b 1 *ᵥ x s)) := by
  ext S
  rw [Rep.deriv_mulVec, mat_colRep, ← wedge_castVec, compound_mulVec_wedge]
  simp only [wedge_eq_sum_perm, Finset.sum_apply, finsetSum_coeff, ← C_eq_intCast, coeff_C_mul, Rep.coeff_one_prod,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun τ _ => congrArg _ (Finset.prod_congr rfl fun r _ => ?_)
  obtain rfl | hr := eq_or_ne r s
  · simp [add_mulVec, single_mulVec, Function.update_apply, apply_ite (coeff · 1)]
  · simp [hr, add_mulVec, single_mulVec, Function.update_apply]
    split_ifs <;> simp

/-- PAPER. Definition 20.1: on a tensor product of two factors the matrix unit acts as a derivation. -/
theorem deriv_kron : (ρ.kron ρ').deriv a b = ρ.deriv a b ⊗ₖ 1 + 1 ⊗ₖ ρ'.deriv a b := by
  have at_zero {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Rep δ ι) (i j) :
      (ρ.mat (1 + single a b (X : ℤ[X])) i j).coeff 0 = (1 : Matrix ι ι ℤ) i j := by
    rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, ← map_apply (f := evalRingHom 0), ← ρ.mat_map, map_unit]
    simp [Rep.mat_one]
  ext p q
  simp [Rep.deriv, Rep.mat_kron, coeff_mul, Finset.Nat.antidiagonal_succ, at_zero, add_comm]

/-- The matrix unit `ε_ab` maps the vectors of weight `σ` to vectors of weight `σ + ε_a - ε_b`. -/
theorem Rep.wt_of_deriv_ne_zero (hab : a ≠ b) {i j : ι} (h : ρ.deriv a b i j ≠ 0) :
    ρ.wt i + Pi.single b 1 = ρ.wt j + Pi.single a 1 := by
  refine eq_of_prod_pow_eq (F := ℚ) fun z hz => ?_
  have conjugate : diagonal (fun k => C (z k)) * (1 + single a b X) =
      (1 + single a b X : Matrix _ _ ℚ[X]).map (compRingHom (C (z a / z b) * X)) * diagonal fun k => C (z k) := by
    rw [map_unit, coe_compRingHom_apply, X_comp]
    ext1 k l
    simp only [diagonal_mul, mul_diagonal, Matrix.add_apply, one_apply, single, of_apply]
    split_ifs with h₁ h₂ h₂
    · exact (hab (h₂.1.trans (h₁.trans h₂.2.symm))).elim
    · rw [h₁, mul_comm]
    · rw [← h₂.1, ← h₂.2, zero_add, zero_add, mul_right_comm, ← C_mul, div_mul_cancel₀ _ (hz b)]
    · simp
  have entries := congrArg (coeff · 1) (congrFun₂ (congrArg ρ.mat conjugate) i j)
  simp only [mat_mul, mat_diagonal, mat_map, diagonal_mul, mul_diagonal, map_apply, ← C_pow, ← map_prod, coeff_C_mul,
    coeff_mul_C, coe_compRingHom_apply, comp_C_mul_X_coeff, pow_one] at entries
  have entry_ne_zero : (ρ.mat (1 + single a b (X : ℚ[X])) i j).coeff 1 ≠ 0 := by
    rw [← map_apply (f := (coeff · 1)), ← ρ.deriv_map]
    exact Int.cast_ne_zero.2 h
  have character (c : Fin δ) : ∏ k, z k ^ (Pi.single c 1 : Fin δ → ℕ) k = z c := by
    rw [Fintype.prod_eq_single c fun k hk => by simp [hk]]
    simp
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, character]
  refine mul_right_cancel₀ entry_ne_zero ?_
  rw [mul_right_comm, entries]
  field_simp [hz b]

/-- A vector is fixed by all `1 + t ε_ab` if and only if `ε_ab` annihilates it. -/
theorem Rep.deriv_mulVec_eq_zero_iff [CharZero F] (hab : a ≠ b) {x : ι → F} :
    (ρ.deriv a b).map Int.cast *ᵥ x = 0 ↔ ∀ t : F, ρ.mat (1 + single a b t) *ᵥ x = x := by
  refine ⟨fun h t => funext fun i => ?_, fun h => funext fun i => ?_⟩
  · have constant : ((ρ.mat (1 + single a b X) *ᵥ castVec (C : F →+* _) x) i).derivative = 0 := by
      refine Polynomial.funext fun s => ?_
      have additive : (1 + single a b X : Matrix _ _ F[X]).map (taylorAlgHom s).toRingHom =
          (1 + single a b s).map C * (1 + single a b X) := by
        rw [map_unit, map_unit, add_mul, mul_add, mul_add, single_mul_single_of_ne _ _ _ _ hab.symm]
        simp [single_add, add_assoc]
      have shifted : taylor s ((ρ.mat (1 + single a b X) *ᵥ castVec (C : F →+* _) x) i) =
          ((ρ.mat (1 + single a b s)).map C *ᵥ ρ.mat (1 + single a b X) *ᵥ castVec (C : F →+* _) x) i := by
        rw [mulVec_mulVec, ← mat_map, ← mat_mul, ← additive, mat_map]
        simp [mulVec, dotProduct, taylor_mul]
      rw [← taylor_coeff_one, shifted, eval_zero, mulVec, dotProduct, finsetSum_coeff]
      simp only [map_apply, coeff_C_mul, ← ρ.deriv_mulVec, h, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    rw [← ρ.eval_mulVec, eq_C_of_derivative_eq_zero constant, eval_C, coeff_zero_eq_eval_zero, ρ.eval_mulVec]
    simp [mat_one]
  · rw [ρ.deriv_mulVec, show (ρ.mat (1 + single a b X) *ᵥ castVec (C : F →+* _) x) i = C (x i) from
      Polynomial.funext fun t => by rw [ρ.eval_mulVec, h, eval_C], coeff_C]
    rfl

/-- The upper unitriangular matrices are products of matrices `1 + t ε_ab` with `a < b`. -/
private theorem fix_of_units {x : ι → R} (h : ∀ a b, a < b → ∀ t : R, ρ.mat (1 + single a b t) *ᵥ x = x)
    {n : Matrix (Fin δ) (Fin δ) R} (hn : UpperUni n) : ρ.mat n *ᵥ x = x := by
  have partial_sums (s : Finset (Fin δ × Fin δ)) (hs : ∀ p ∈ s, p.1 < p.2) :
      ρ.mat (1 + ∑ p ∈ s, single p.1 p.2 (n p.1 p.2)) *ᵥ x = x := by
    induction s using Finset.induction_on_max_value (ι := Fin δ × Fin δ) (α := ℕ) fun p => p.2.1 with
    | empty => simp [Rep.mat_one]
    | insert p s hp hmax ih =>
      have factors : 1 + ∑ q ∈ insert p s, single q.1 q.2 (n q.1 q.2) =
          (1 + single p.1 p.2 (n p.1 p.2)) * (1 + ∑ q ∈ s, single q.1 q.2 (n q.1 q.2)) := by
        rw [Finset.sum_insert hp, add_mul, one_mul, mul_add, mul_one, Finset.mul_sum, Finset.sum_eq_zero (s := s)
          (f := fun q => single p.1 p.2 _ * _) fun q hq => single_mul_single_of_ne _ _ _ _
            ((hs q (Finset.mem_insert_of_mem hq)).trans_le (Fin.le_def.2 (hmax q hq))).ne' _]
        abel
      rw [factors, Rep.mat_mul, ← mulVec_mulVec, ih fun q hq => hs q (Finset.mem_insert_of_mem hq),
        h _ _ (hs p (Finset.mem_insert_self ..))]
  convert partial_sums {p | p.1 < p.2} (by simp) using 3
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [Matrix.sum_apply, single, hij.ne, ← Prod.ext_iff (y := (i, j)), hij]
  · simp [Matrix.sum_apply, single, ← Prod.ext_iff (y := (i, i)), show n i i = 1 from hn.1 i]
  · simp [Matrix.sum_apply, single, hij.ne', ← Prod.ext_iff (y := (i, j)), hij.not_gt, show n i j = 0 from hn.2 j i hij]

/-- PAPER. Definition 20.1, last item: a nonzero weight vector is a highest weight vector if and only if it is
annihilated by the matrix units `ε_ab` with `a < b`, acting as derivations. -/
theorem Rep.isHighest_iff_deriv [CharZero F] {σ : Fin δ → ℕ} {x : ι → F} : ρ.IsHighest σ x ↔
    x ≠ 0 ∧ x ∈ ρ.weightSpace F σ ∧ ∀ a b, a < b → (ρ.deriv a b).map Int.cast *ᵥ x = 0 := by
  refine ⟨fun h => ⟨h.1, h.2, fun a b hab => (deriv_mulVec_eq_zero_iff hab.ne).2 fun t => h.fix _ ⟨fun i => ?_,
    fun i j hij => ?_⟩⟩, fun h => ⟨h.1, h.2.1, fun n => fix_of_units fun a b hab =>
      (deriv_mulVec_eq_zero_iff hab.ne).1 (h.2.2 a b hab)⟩⟩
  · simp only [transpose_apply, Matrix.add_apply, one_apply_eq, single, of_apply]
    rw [ite_eq_right (by omega), add_zero]
  · simp only [transpose_apply, Matrix.add_apply, one_apply_ne hij.ne', single, of_apply]
    rw [ite_eq_right (by omega), add_zero]

/-- PAPER. Definition 20.1: on a tensor product the matrix unit acts as a derivation. -/
theorem deriv_pi_mulVec {σ : κ → Type} [∀ k, Fintype (σ k)] [∀ k, DecidableEq (σ k)] (ρ : ∀ k, Rep δ (σ k))
    (x : ∀ k, σ k → R) : (((Rep.pi ρ).deriv a b).map Int.cast *ᵥ fun A => ∏ k, x k (A k)) =
      ∑ k, fun A => ∏ k', Function.update x k (((ρ k).deriv a b).map Int.cast *ᵥ x k) k' (A k') := by
  ext A
  have factors : ((Rep.pi ρ).mat (1 + single a b X) *ᵥ castVec (C : R →+* _) fun B => ∏ k, x k (B k)) A =
      ∏ k, ((ρ k).mat (1 + single a b X) *ᵥ castVec (C : R →+* _) (x k)) (A k) := by
    simp [Rep.mat_pi, tensorMatrixOfFamily, mulVec, dotProduct, Finset.prod_univ_sum, Finset.prod_mul_distrib]
  rw [Rep.deriv_mulVec, factors, Rep.coeff_one_prod, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.prod_congr rfl fun k' _ => ?_
  obtain rfl | hk := eq_or_ne k' k
  · simp [Rep.deriv_mulVec]
  · simp [hk, Rep.eval_mulVec, Rep.mat_one]

/-- PAPER. Definition 20.1: `𝒯_μ` is such a tensor product. -/
theorem deriv_wordRep (d : ι → ℕ) : (wordRep δ d).deriv a b = (Rep.pi fun i => colRep δ (d i)).deriv a b := rfl

/-- PAPER. Definition 20.1: on a direct sum the matrix unit acts on each summand. -/
theorem deriv_sigma {σ : κ → Type} [∀ k, Fintype (σ k)] [∀ k, DecidableEq (σ k)] (ρ : ∀ k, Rep δ (σ k)) :
    (Rep.sigma ρ).deriv a b = blockDiagonal' fun k => (ρ k).deriv a b := by
  rw [Rep.deriv, Rep.mat_sigma, blockDiagonal'_map _ _ (coeff_zero 1)]
  rfl

end MatrixUnit

end QL
