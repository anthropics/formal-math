/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Basic
public import QL.LinAlg.Euclid.GramSchmidtNorm
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import QL.LinAlg.Gram.Schmidt
import QL.LinAlg.Euclid.Numbers

/-! # The determinant and the normalized determinant of a lattice in a Euclidean space; sublattices of finite index -/

public section

namespace QL.Euclid

open InnerProductSpace (gramSchmidt)
open Module Matrix
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Λ Λ' : Submodule ℤ E} {ι : Type} {k : ℕ} {x : E}

/-- The Gram determinant of a family `w` in `Λ`: `det (b.toMatrix w)²` times that of a basis `b`. -/
private theorem det_gram_toMatrix [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ Λ) (w : ι → Λ) :
    (gram ℝ fun i => ((w i : Λ) : E)).det = ((b.toMatrix w).det : ℝ) ^ 2 * (gram ℝ fun i => ((b i : Λ) : E)).det := by
  have hw : (b.toMatrix w)ᵀ.comb (fun i => ((b i : Λ) : E)) = fun j => ((w j : Λ) : E) := funext fun j => by
    simpa only [Submodule.coe_sum] using! congrArg Subtype.val (b.sum_toMatrix_smul_self w j)
  rw [← hw, ← map_intCast_comb (R := ℝ), ← gramOn_innerₗ, det_gramOn_comb, det_map_ringHom, det_transpose]
  rfl

/-- Two `ℤ`-bases of a submodule have the same Gram determinant. -/
private theorem det_gram_eq [Fintype ι] [DecidableEq ι] (b b' : Basis ι ℤ Λ) :
    (gram ℝ fun i => ((b' i : Λ) : E)).det = (gram ℝ fun i => ((b i : Λ) : E)).det := by
  have hu : ((b.toMatrix b').det : ℝ) ^ 2 = 1 := by exact_mod_cast Int.isUnit_sq (b.isUnit_det b')
  rw [det_gram_toMatrix b b', hu, one_mul]

theorem _root_.QL.IsBasis.posDef_gram [Fintype ι] {b : ι → E} (hb : IsBasis b Λ) : (gram ℝ b).PosDef :=
  posDef_gram_of_linearIndependent hb.indep

variable [FiniteDimensional ℝ E]

/-- An orthonormal basis of the span of a lattice. -/
noncomputable def IsDiscreteLattice.orthonormalBasis (h : IsDiscreteLattice Λ) :
    OrthonormalBasis (Fin (latticeRank Λ)) ℝ (linearSpan Λ) :=
  (stdOrthonormalBasis ℝ _).reindex (finCongr h.rk_eq_finrank_linearSpan.symm)

/-- The square of the determinant is the Gram determinant of any basis. -/
theorem _root_.QL.IsBasis.covol_sq [Fintype ι] [DecidableEq ι] {b : ι → E} (hb : IsBasis b Λ) :
    covolume Λ ^ 2 = (gram ℝ b).det := by
  have h := hb.isLat
  let e : ι ≃ Fin (finrank ℤ Λ) := hb.toBasis.indexEquiv (finBasis ℤ Λ)
  have reindexed : (gram ℝ fun i => ((hb.toBasis.reindex e) i : E)) = (gram ℝ b).submatrix e.symm e.symm := by
    ext i j
    simp [gram_apply]
  rw [covolume, dite_eq_left ⟨inferInstance, inferInstance⟩, Real.sq_sqrt (h.isBasis _).posDef_gram.det_pos.le,
    ← det_gram_eq (finBasis ℤ Λ) (hb.toBasis.reindex e), reindexed, det_submatrix_equiv_self]

@[sign] theorem IsDiscreteLattice.covol_pos (Λ : Submodule ℤ E) [h : IsDiscreteLattice Λ] : 0 < covolume Λ := by
  rw [covolume, dite_eq_left ⟨inferInstance, inferInstance⟩]
  exact Real.sqrt_pos.mpr (h.isBasis _).posDef_gram.det_pos

@[sign] theorem IsDiscreteLattice.covol_pos_of_le [h : IsDiscreteLattice Λ] (le : Λ' ≤ Λ) : 0 < covolume Λ' :=
  (h.mono le).covol_pos

/-- The square of the determinant of the span of independent vectors is their Gram determinant. -/
theorem covol_sq_span [Fintype ι] [DecidableEq ι] {b : ι → E} (hb : LinearIndependent ℝ b) :
    covolume (Submodule.span ℤ (Set.range b)) ^ 2 = (gram ℝ b).det := (isBasis_spannedLattice hb).covol_sq

/-- The zero lattice has determinant `1`. -/
@[simp] theorem covol_bot : covolume (⊥ : Submodule ℤ E) = 1 :=
  (pow_eq_one_iff_of_nonneg (IsDiscreteLattice.covol_pos ⊥).le two_ne_zero).1
    (by simpa using covol_sq_span (b := ![]) linearIndependent_empty_type)

/-- The determinant of the span of orthogonal vectors is the product of their norms. -/
theorem covol_span_of_orthogonal [Fintype ι] {v : ι → E}
    (orth : Pairwise fun i j => ⟪v i, v j⟫_ℝ = 0) (ne : ∀ i, v i ≠ 0) :
    covolume (Submodule.span ℤ (Set.range v)) = ∏ i, ‖v i‖ := by
  classical
  have indep := linearIndependent_of_ne_zero_of_inner_eq_zero ne orth
  have gram_eq : gram ℝ v = diagonal fun i => ‖v i‖ ^ 2 := by
    ext i j
    by_cases same : i = j
    exacts [by simp [gram_apply, same], by simp [gram_apply, same, orth same]]
  refine (pow_left_inj₀ (isLat_span indep).covol_pos.le (by positivity) two_ne_zero).1 ?_
  rw [covol_sq_span indep, gram_eq, det_diagonal, Finset.prod_pow]

theorem covol_span_singleton (hx : x ≠ 0) : covolume (ℤ ∙ x) = ‖x‖ :=
  (pow_left_inj₀ (isLat_span_singleton hx).covol_pos.le (norm_nonneg _) two_ne_zero).1
    (by simpa using (isBasis_single hx).covol_sq)

/-! ## Gram-Schmidt norms -/

section
variable {b : Fin k → E}

omit [FiniteDimensional ℝ E] in
theorem _root_.QL.IsBasis.gramSchmidtVector_ne_zero (hb : IsBasis b Λ) (i : Fin k) : gramSchmidt ℝ b i ≠ 0 :=
  InnerProductSpace.gramSchmidt_ne_zero i hb.indep

/-- P02 Fact 2.1 (f); P03 Fact 1.1 (e): `det Λ = ∏ ‖b̃_i‖`. -/
theorem _root_.QL.IsBasis.covol_eq (hb : IsBasis b Λ) : covolume Λ = ∏ i, ‖gramSchmidt ℝ b i‖ := by
  refine (pow_left_inj₀ hb.isLat.covol_pos.le (by positivity) two_ne_zero).1 ?_
  rw [hb.covol_sq, ← Finset.prod_pow, det_eq_prod_gsSq (gsSq_ne_zero hb.posDef_gram)]
  simp only [gsSq_gram]

theorem _root_.QL.IsBasis.covol_le (hb : IsBasis b Λ) : covolume Λ ≤ maxGramSchmidtNorm b ^ k :=
  hb.covol_eq.trans_le (prod_norm_gramSchmidtVector_le b)

/-- Hadamard's inequality. -/
theorem _root_.QL.IsBasis.covol_le_prod (hb : IsBasis b Λ) : covolume Λ ≤ ∏ i, ‖b i‖ :=
  hb.covol_eq.trans_le (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_gramSchmidtVector_le b i)

end

/-! ## The normalized determinant -/

omit [FiniteDimensional ℝ E] in
@[sign] theorem nd_nonneg (Λ : Submodule ℤ E) : 0 ≤ normalizedDet Λ :=
  Real.rpow_nonneg (by unfold covolume; split <;> simp) _

@[sign] theorem IsDiscreteLattice.nd_pos (Λ : Submodule ℤ E) [h : IsDiscreteLattice Λ] :
    0 < normalizedDet Λ :=
  Real.rpow_pos_of_pos h.covol_pos _

theorem IsDiscreteLattice.nd_pow (Λ : Submodule ℤ E) [h : IsDiscreteLattice Λ] :
    normalizedDet Λ ^ latticeRank Λ = covolume Λ := by
  by_cases h0 : latticeRank Λ = 0
  · rw [h0, pow_zero, h.rk_eq_zero_iff.1 h0, covol_bot]
  · exact Real.rpow_inv_natCast_pow h.covol_pos.le h0

theorem IsDiscreteLattice.le_nd_iff (h : IsDiscreteLattice Λ) {x : ℝ} (h0 : Λ ≠ ⊥) (hx : 0 ≤ x) :
    x ≤ normalizedDet Λ ↔ x ^ latticeRank Λ ≤ covolume Λ := by
  rw [← h.nd_pow, pow_le_pow_iff_left₀ hx h.nd_pos.le (h.rk_eq_zero_iff.not.2 h0)]

theorem IsDiscreteLattice.nd_le_iff (h : IsDiscreteLattice Λ) {x : ℝ} (h0 : Λ ≠ ⊥) (hx : 0 ≤ x) :
    normalizedDet Λ ≤ x ↔ covolume Λ ≤ x ^ latticeRank Λ := by
  rw [← h.nd_pow, pow_le_pow_iff_left₀ h.nd_pos.le hx (h.rk_eq_zero_iff.not.2 h0)]

/-- P01 Lemma 11.6 (a), the criterion: `nd Λ` and `λ` compare as `(det Λ)^(2a)` and `λ^(2a rk Λ)`. -/
theorem IsDiscreteLattice.nd_le_iff_pow (h : IsDiscreteLattice Λ) (h0 : Λ ≠ ⊥) {l : ℝ} (hl : 0 < l) {a : ℕ}
    (ha : 1 ≤ a) :
    (normalizedDet Λ ≤ l ↔ (covolume Λ ^ 2) ^ a ≤ (l ^ (2 * a)) ^ latticeRank Λ) ∧
      (l ≤ normalizedDet Λ ↔ (l ^ (2 * a)) ^ latticeRank Λ ≤ (covolume Λ ^ 2) ^ a) := by
  have e : 2 * a * latticeRank Λ ≠ 0 := by positivity
  rw [← h.nd_pow, ← pow_mul, ← pow_mul, ← pow_mul, show latticeRank Λ * (2 * a) = 2 * a * latticeRank Λ by ring,
    pow_le_pow_iff_left₀ h.nd_pos.le hl.le e, pow_le_pow_iff_left₀ hl.le h.nd_pos.le e]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- PAPER. After P01 Definition 11.1: `nd (ℤ x) = ‖x‖`. -/
theorem nd_span_singleton {x : E} (hx : x ≠ 0) : normalizedDet (ℤ ∙ x) = ‖x‖ := by
  rw [← covol_span_singleton hx, ← (isLat_span_singleton hx).nd_pow, latticeRank_span_singleton hx, pow_one]

/-! ## Sublattices of the same rank -/

/-- `det Λ'² = [Λ : Λ']² det Λ²`, for a sublattice `Λ'` of the same rank. -/
private theorem IsDiscreteLattice.covol_sq_eq (h : IsDiscreteLattice Λ) (hle : Λ' ≤ Λ)
    (hrk : latticeRank Λ' = latticeRank Λ) :
    covolume Λ' ^ 2 = (Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup : ℝ) ^ 2 * covolume Λ ^ 2 := by
  have h' : IsDiscreteLattice Λ' := h.mono hle
  let b : Basis (Fin (latticeRank Λ)) ℤ Λ := finBasis ℤ Λ
  let b' : Basis (Fin (latticeRank Λ)) ℤ Λ' := (finBasis ℤ Λ').reindex (finCongr hrk)
  have hi : (Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup : ℝ) =
      |((b.toMatrix fun j => (⟨b' j, hle (b' j).2⟩ : Λ)).det : ℝ)| := by
    rw [AddSubgroup.relIndex_eq_natAbs_det Λ'.toAddSubgroup Λ.toAddSubgroup hle b' b, Nat.cast_natAbs, Int.cast_abs]
    rfl
  rw [hi, sq_abs, (h'.isBasis b').covol_sq, (h.isBasis b).covol_sq]
  exact det_gram_toMatrix b fun j => ⟨b' j, hle (b' j).2⟩

/-- `det Λ' = [Λ : Λ'] det Λ`. -/
theorem IsDiscreteLattice.covol_eq_relIndex_mul (h : IsDiscreteLattice Λ) (hle : Λ' ≤ Λ)
    (hrk : latticeRank Λ' = latticeRank Λ) :
    covolume Λ' = Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup * covolume Λ := by
  have e := h.covol_sq_eq hle hrk
  rw [← mul_pow] at e
  exact (pow_left_inj₀ (h.mono hle).covol_pos.le (mul_nonneg (Nat.cast_nonneg _) h.covol_pos.le) two_ne_zero).1 e

/-- A sublattice of the same rank has finite index. -/
theorem IsDiscreteLattice.relIndex_ne_zero (h : IsDiscreteLattice Λ) (hle : Λ' ≤ Λ)
    (hrk : latticeRank Λ' = latticeRank Λ) :
    Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup ≠ 0 := fun e => by
  have e' := h.covol_eq_relIndex_mul hle hrk
  rw [e, Nat.cast_zero, zero_mul] at e'
  exact (h.mono hle).covol_pos.ne' e'

/-- A sublattice of the same rank has at least the determinant of the lattice. -/
theorem IsDiscreteLattice.covol_le_of_le (h : IsDiscreteLattice Λ) (hle : Λ' ≤ Λ)
    (hrk : latticeRank Λ' = latticeRank Λ) : covolume Λ ≤ covolume Λ' := by
  rw [h.covol_eq_relIndex_mul hle hrk]
  exact le_mul_of_one_le_left h.covol_pos.le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (h.relIndex_ne_zero hle hrk))

/-- A sublattice of the same rank and no greater determinant is the whole lattice. -/
theorem IsDiscreteLattice.eq_of_covol_le (h : IsDiscreteLattice Λ) (hle : Λ' ≤ Λ)
    (hrk : latticeRank Λ' = latticeRank Λ) (hc : covolume Λ' ≤ covolume Λ) :
    Λ' = Λ := by
  rw [h.covol_eq_relIndex_mul hle hrk, mul_le_iff_le_one_left h.covol_pos, Nat.cast_le_one] at hc
  have := h.relIndex_ne_zero hle hrk
  exact le_antisymm hle (AddSubgroup.relIndex_eq_one.1 (by omega) : Λ.toAddSubgroup ≤ Λ'.toAddSubgroup)

theorem IsDiscreteLattice.nd_le_of_index (h : IsDiscreteLattice Λ) (hY : Λ' ≤ Λ) (hr : latticeRank Λ' = latticeRank Λ) :
    normalizedDet Λ ≤ normalizedDet Λ' := by
  rw [normalizedDet, normalizedDet, hr]
  exact Real.rpow_le_rpow h.covol_pos.le (h.covol_le_of_le hY hr) (by positivity)

/-- The determinant is at most the product of the Gram-Schmidt norms of `rk Λ` independent vectors of the
lattice. -/
theorem _root_.QL.IsFull.covol_le_prod_gramSchmidtVector {u : Fin k → E} (hu : IsFull Λ u) (h : IsDiscreteLattice Λ) :
    covolume Λ ≤ ∏ i, ‖gramSchmidt ℝ u i‖ :=
  (h.covol_le_of_le (Submodule.span_le.2 (Set.range_subset_iff.2 hu.mem))
  ((isBasis_spannedLattice hu.indep).latticeRank_eq.trans hu.card)).trans_eq
    (isBasis_spannedLattice hu.indep).covol_eq

theorem _root_.QL.IsFull.nd_le_maxGramSchmidtNorm {u : Fin k → E} (hu : IsFull Λ u) (h : IsDiscreteLattice Λ)
    (hk : 1 ≤ k) :
    normalizedDet Λ ≤ maxGramSchmidtNorm u := by
  refine le_of_pow_le_pow_left₀ (Nat.one_le_iff_ne_zero.1 hk) (maxGramSchmidtNorm_nonneg u) ?_
  calc normalizedDet Λ ^ k = covolume Λ := hu.card ▸ h.nd_pow
    _ ≤ ∏ i, ‖gramSchmidt ℝ u i‖ := hu.covol_le_prod_gramSchmidtVector h
    _ ≤ maxGramSchmidtNorm u ^ k := prod_norm_gramSchmidtVector_le u

end QL.Euclid
