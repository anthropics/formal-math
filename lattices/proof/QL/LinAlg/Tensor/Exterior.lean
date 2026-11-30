/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Tensor.IndexSubset
public import QL.LinAlg.Tensor.MultiSpan
public import QL.LinAlg.Form.Matrix
import QL.LinAlg.Field.Rank

/-! # Exterior powers in coordinates (P01 Definition 10.3 (iii), Section 20.1)

Over any commutative ring, `compound c γ` is the matrix of `∧^c γ` in the bases `e_S`; its entries are minors of `γ`.
`wedge x` is the exterior product of vectors. -/

public section

namespace QL

open Matrix Set.powersetCard

variable {R R' : Type*} [CommRing R] [CommRing R'] {m n δ c : ℕ}

theorem compound_one : compound c (1 : Matrix (Fin δ) (Fin δ) R) = 1 := by
  rw [← diagonal_one, compound_diagonal]
  simp

variable (R δ c) in
/-- The compound matrix keeps products and the unit. -/
@[expose] def compoundHom : Matrix (Fin δ) (Fin δ) R →* Matrix (IndexSubset δ c) (IndexSubset δ c) R :=
  ⟨⟨compound c, compound_one⟩, compound_mul⟩

theorem compound_conjTranspose [StarRing R] (g : Matrix (Fin m) (Fin n) R) : compound c gᴴ = (compound c g)ᴴ :=
  (compound_map (starRingEnd R) gᵀ).trans (by rw [compound_transpose]; rfl)

theorem compound_cast {c' : ℕ} (h : c = c') (x : Matrix (Fin m) (Fin n) R) (S : IndexSubset m c) (T : IndexSubset n c) :
    compound c' x (S.cast h) (T.cast h) = compound c x S T := by
  subst h
  rfl

/-- For an upper triangular `g`, `compound c g` scales `e_S` at `S = head h` by `∏ i < c, g i i`. -/
theorem compound_mulVec_head {g : Matrix (Fin δ) (Fin δ) R} (hg : g.IsUpperTriangular) (h : c ≤ δ) :
    compound c g *ᵥ Pi.single (head h) 1 = (∏ i : Fin c, g (i.castLE h) (i.castLE h)) • Pi.single (head h) 1 := by
  ext S
  rw [mulVec_single_one, col_apply, compound_apply, increasingList_head, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs with hS
  · subst hS
    rw [increasingList_head, mul_one]
    exact det_of_isUpperTriangular fun i j hij => hg ((Fin.castLE_lt_castLE_iff h).2 hij)
  · obtain ⟨i, hiS, hi⟩ := (exists_mem_notMem_iff_ne S (head h)).1 hS
    obtain ⟨a, rfl⟩ := S.exists_increasingList_eq hiS
    rw [mul_zero]
    refine det_eq_zero_of_row_eq_zero a fun j => hg (lt_of_not_ge fun hle => hi ?_)
    exact (mem_ofFinEmbEquiv_iff_mem_range _ _).2 ⟨⟨_, (Fin.le_def.1 hle).trans_lt j.2⟩, rfl⟩

theorem wedge_col (g : Matrix (Fin m) (Fin n) R) (T : IndexSubset n c) (S : IndexSubset m c) :
    wedge (fun s => g.col (T.increasingList s)) S = compound c g S T :=
  det_transpose (g.submatrix S.increasingList T.increasingList)

/-- The exterior product of the first `c` columns of `g` is a column of `∧^c g`. -/
theorem wedge_col_castLE (h : c ≤ n) (g : Matrix (Fin m) (Fin n) R) :
    wedge (fun r => g.col (r.castLE h)) = (compound c g).col (head h) :=
  funext fun S => by rw [col_apply, ← wedge_col, increasingList_head]; rfl

private theorem wedge_eq_compound (x : Fin c → Fin δ → R) (S : IndexSubset δ c) :
    wedge x S = compound c (of x)ᵀ S (head le_rfl) := congrFun (wedge_col_castLE le_rfl (of x)ᵀ) S

/-- `∧^c g` maps `x_1 ∧ … ∧ x_c` to `g x_1 ∧ … ∧ g x_c`. -/
theorem compound_mulVec_wedge (g : Matrix (Fin m) (Fin n) R) (x : Fin c → Fin n → R) :
    compound c g *ᵥ wedge x = wedge fun s => g *ᵥ x s := by
  ext S
  have h := congrFun (congrFun (compound_mul (c := c) g (of x)ᵀ) S) (head le_rfl)
  rw [wedge_eq_compound, show (of fun s => g *ᵥ x s)ᵀ = g * (of x)ᵀ from rfl, h, mul_apply]
  exact Finset.sum_congr rfl fun T _ => by rw [wedge_eq_compound]

/-- The inner product of two exterior products is the determinant of the inner products. -/
theorem wedge_dotProduct (x y : Fin c → Fin δ → R) : wedge x ⬝ᵥ wedge y = (of fun r s => x r ⬝ᵥ y s).det := by
  have h := congrFun (congrFun (compound_mul (c := c) (of x) (of y)ᵀ) (head le_rfl)) (head le_rfl)
  rw [compound_apply, increasingList_head] at h
  refine Eq.trans ?_ h.symm
  exact Finset.sum_congr rfl fun T _ => by
    rw [wedge_eq_compound, wedge_eq_compound, compound_transpose, transpose_apply]

/-- The Cauchy-Binet formula, as in P01, proof of Lemma C.1 (a): `det (T Tᵀ)` is the sum of the squares of the maximal
minors. -/
theorem det_mul_transpose_eq_sum (T : Matrix (Fin c) (Fin δ) R) :
    (T * Tᵀ).det = ∑ S : IndexSubset δ c, (T.submatrix id S.increasingList).det ^ 2 := by
  exact (wedge_dotProduct T T).symm.trans (Finset.sum_congr rfl fun S _ => (sq _).symm)

theorem _root_.Matrix.sq_minor_le [LinearOrder R] [IsStrictOrderedRing R] (T : Matrix (Fin c) (Fin δ) R)
    (s : Fin c → Fin δ) : (T.submatrix id s).det ^ 2 ≤ (T * Tᵀ).det := by
  rw [det_mul_transpose_eq_sum]
  by_cases hs : Function.Injective s
  · let e : Fin c ↪o Fin δ := .ofStrictMono (s ∘ Tuple.sort s)
      ((Tuple.monotone_sort s).strictMono_of_injective (hs.comp (Tuple.sort s).injective))
    have sorted : (T.submatrix id e).det ^ 2 = (T.submatrix id s).det ^ 2 := by
      rw [show T.submatrix id e = (T.submatrix id s).submatrix id (Tuple.sort s) from rfl, det_permute', mul_pow,
        ← Int.cast_pow, Int.isUnit_sq (Units.isUnit _), Int.cast_one, one_mul]
    simpa [sorted] using Finset.single_le_sum
      (f := fun S : IndexSubset δ c => (T.submatrix id S.increasingList).det ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ (ofFinEmbEquiv e))
  · have repeated : (T.submatrix id s)ᵀ.det = 0 :=
      detRowAlternating.map_eq_zero_of_not_injective (T.col ∘ s) (mt .of_comp hs)
    rw [← det_transpose, repeated, zero_pow two_ne_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem wedge_castVec (f : R →+* R') (x : Fin c → Fin δ → R) : (wedge fun s => castVec f (x s)) = castVec f (wedge x) :=
  funext fun _ => (f.map_det _).symm

variable {g : ℕ}

/-- The form on `∧^g` at two exterior products is the determinant of the values. -/
theorem bilin_compound_wedge (F : Matrix (Fin δ) (Fin δ) R) (x y : Fin g → Fin δ → R) :
    (compound g F).bilin (wedge x) (wedge y) = (of fun r s => F.bilin (x r) (y s)).det := by
  rw [bilin_apply, compound_mulVec_wedge, wedge_dotProduct]
  rfl

theorem injective_compound_mulVec {E : Type} [Field E] {r : ℕ} {A : Matrix (Fin δ) (Fin r) E}
    (hA : Function.Injective A.mulVec) (g : ℕ) :
    Function.Injective (compound g A).mulVec := by
  obtain ⟨L, e⟩ := mulVec_injective_iff_exists_left_inverse.1 hA
  exact mulVec_injective_iff_exists_left_inverse.2 ⟨compound g L, by rw [← compound_mul, e, compound_one]⟩

theorem wedge_single (c : Fin g → R) (S : IndexSubset δ g) :
    wedge (fun s => (Pi.single (S.increasingList s) (c s) : Fin δ → R)) = Pi.single S (∏ s, c s) := by
  have h : wedge (fun s => (Pi.single (S.increasingList s) 1 : Fin δ → R)) = Pi.single S 1 := funext fun T => by
    have column := wedge_col (diagonal fun _ : Fin δ => (1 : R)) S T
    simp only [col_diagonal] at column
    simp [column, compound_one, one_apply, Pi.single_apply]
  simpa [h, ← Pi.single_smul] using wedge.map_smul_univ c fun s => Pi.single (S.increasingList s) (1 : R)

theorem wedge_mul (T : Matrix (Fin g) (Fin g) R) (e : Matrix (Fin g) (Fin δ) R) :
    wedge (T * e).row = T.det • wedge e.row := funext fun S => det_mul T (e.submatrix id S.increasingList)

/-! ## Exterior powers of modules -/

section
variable {A : Type*} [CommRing A] [Algebra A R] {W : Submodule A (Fin δ → R)}

theorem wedgeSpan_span_eq (s : Set (Fin δ → R)) :
    wedgeSpan g (Submodule.span A s) = multiSpan A wedge fun _ : Fin g => s :=
  multiSpan_span (wedge.toMultilinearMap.restrictScalars A) fun _ => s

theorem fg_wedgeSpan (h : W.FG) : (wedgeSpan g W).FG :=
  fg_multiSpan (wedge.toMultilinearMap.restrictScalars A) fun _ => h

theorem wedgeSpan_map (B : Matrix (Fin n) (Fin δ) R) (W : Submodule A (Fin δ → R)) :
    wedgeSpan g (W.map (B.mulVecLin.restrictScalars A)) =
      (wedgeSpan g W).map ((compound g B).mulVecLin.restrictScalars A) := by
  rw [← Submodule.span_eq (Submodule.map _ (wedgeSpan g W)), Submodule.map_coe]
  exact (span_image_multiSpan (g := fun _ => B.mulVec) (compound_mulVec_wedge B)).symm

end

theorem wedgeSpan_top : wedgeSpan g (⊤ : Submodule R (Fin δ → R)) = ⊤ :=
  multiSpan_eq_top fun S => ⟨_, (wedge_single 1 S).trans (by simp)⟩

theorem wedgeSpan_range (A : Matrix (Fin δ) (Fin n) R) :
    wedgeSpan g (LinearMap.range A.mulVecLin) = LinearMap.range (compound g A).mulVecLin := by
  simpa [wedgeSpan_top] using wedgeSpan_map (g := g) A (⊤ : Submodule R _)

/-- The top exterior power of the span of `g` vectors is spanned by their exterior product. -/
theorem wedgeSpan_span (w : Fin g → Fin δ → R) :
    wedgeSpan g (Submodule.span R (Set.range w)) = Submodule.span R {wedge w} := by
  have col : (compound g (of w)ᵀ).col (head le_rfl) = wedge w := (wedge_col_castLE le_rfl _).symm
  rw [show Set.range w = Set.range (of w)ᵀ.col from rfl, ← range_mulVecLin, wedgeSpan_range, range_mulVecLin]
  refine congrArg _ (Set.eq_singleton_iff_unique_mem.2 ⟨⟨_, col⟩, ?_⟩)
  rintro _ ⟨S, rfl⟩
  rw [Subsingleton.elim S (head le_rfl), col]

end QL
