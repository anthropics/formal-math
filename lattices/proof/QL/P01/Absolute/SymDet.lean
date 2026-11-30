/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Absolute.Ideal
import Mathlib.Data.Sym.Card
import QL.LinAlg.Tensor.Family

/-! # The projection onto the symmetric power, the symmetric tensors and their Gram determinant -/

public section

namespace QL

open Matrix MvPolynomial Module

variable {R F : Type} [CommRing R] [Field F] {ι : Type} {m : ℕ}

/-- The monomial `e_(w_1) ⋯ e_(w_m)`. -/
@[expose] def symOf (w : Fin m → ι) : Sym ι m := ⟨Finset.univ.val.map w, by simp⟩

theorem symOf_surjective (m : ℕ) : Function.Surjective (symOf : (Fin m → ι) → Sym ι m) := by
  rintro ⟨⟨l⟩, rfl⟩
  exact ⟨l.get, Subtype.ext ((Fin.univ_val_map _).trans (congrArg _ (List.ofFn_get l)))⟩

theorem prod_symOf {M : Type*} [CommMonoid M] (t : ι → M) (w : Fin m → ι) : ((symOf w).1.map t).prod = ∏ j, t (w j) :=
  congrArg Multiset.prod (Multiset.map_map t w Finset.univ.val)

variable [DecidableEq ι]

theorem symOf_eq_iff {w w' : Fin m → ι} : symOf w = symOf w' ↔ ∃ σ : Equiv.Perm (Fin m), w = w' ∘ σ := by
  refine ⟨fun h => ?_, ?_⟩
  · have e (i) : Fintype.card {j // w j = i} = Fintype.card {j // w' j = i} := by
      have := congrArg (fun s : Sym ι m => s.1.count i) h
      simp only [symOf, Multiset.count_map] at this
      simpa only [Fintype.card_subtype, eq_comm (b := i), Finset.card, Finset.filter_val] using this
    exact ⟨.ofFiberEquiv fun i => Fintype.equivOfCardEq (e i), funext fun j => (Equiv.ofFiberEquiv_map _ j).symm⟩
  · rintro ⟨σ, rfl⟩
    exact Subtype.ext ((Multiset.map_map ..).symm.trans (congrArg _ (Multiset.map_univ_val_equiv σ)))

theorem symMat_apply (s : Sym ι m) (w : Fin m → ι) : symMat R ι m s w = if symOf w = s then 1 else 0 :=
  if_congr (Subtype.ext_iff (a1 := symOf w)).symm rfl rfl

theorem symMat_map {R' : Type} [CommRing R'] (φ : R →+* R') (m : ℕ) : (symMat R ι m).map φ = symMat R' ι m := by
  ext; simp [symMat_apply, apply_ite φ]

theorem symMat_conjTranspose (m : ℕ) : (symMat ℂ ι m)ᴴ = (symMat ℂ ι m)ᵀ := by
  ext; simp [symMat_apply, apply_ite (starRingEnd ℂ)]

variable [Fintype ι]

theorem symMat_mulVec_single (w : Fin m → ι) :
    symMat R ι m *ᵥ Pi.single w 1 = Pi.single (symOf w) 1 := by
  ext s; simp [symMat_apply, Pi.single_apply, eq_comm]

/-- The number of words of the monomial `s`, a multinomial coefficient. -/
@[expose] def symCount (s : Sym ι m) : ℕ := (Finset.univ.filter fun w => symOf w = s).card

theorem symCount_pos (s : Sym ι m) : 0 < symCount s :=
  Finset.card_pos.2 ((symOf_surjective m s).imp fun w hw => by simpa)

theorem symCount_le (s : Sym ι m) : symCount s ≤ Fintype.card ι ^ m :=
  (Finset.card_le_univ _).trans_eq (by simp)

theorem symMat_mul_transpose (m : ℕ) :
    symMat R ι m * (symMat R ι m)ᵀ = diagonal fun s => (symCount s : R) := by
  ext s s'
  by_cases h : s = s'
  · simp [h, mul_apply, symMat_apply, symCount, ← ite_and]
  · rw [diagonal_apply_ne _ h]
    exact Finset.sum_eq_zero fun w _ => by by_cases e : symOf w = s <;> simp [symMat_apply, e, h]

theorem symMat_transpose_mulVec (y : Sym ι m → R) (w : Fin m → ι) : ((symMat R ι m)ᵀ *ᵥ y) w = y (symOf w) := by
  simp [mulVec, dotProduct, symMat_apply]

/-- The symmetric tensors are the image of the transposed projection. -/
theorem mem_range_symMat {y : (Fin m → ι) → R} : y ∈ LinearMap.range (symMat R ι m)ᵀ.mulVecLin ↔
    ∀ (σ : Equiv.Perm (Fin m)) w, y (w ∘ σ) = y w := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨z, rfl⟩ σ w
    simp only [mulVecLin_apply, symMat_transpose_mulVec, symOf_eq_iff.2 ⟨σ, rfl⟩]
  · choose g hg using symOf_surjective (ι := ι) m
    refine ⟨y ∘ g, funext fun w => (symMat_transpose_mulVec ..).trans ?_⟩
    obtain ⟨σ, e⟩ := symOf_eq_iff.1 (hg (symOf w))
    exact (congrArg y e).trans (h σ w)

private theorem tensForm_eq_zero {f : (Fin m → ι) → F} (h : symMat F ι m *ᵥ f = 0) : tensForm f = 0 := by
  have e : tensForm f = ∑ s, C ((symMat F ι m *ᵥ f) s) * (s.1.map X).prod := by
    simp only [tensForm, mulVec, dotProduct, symMat_apply, map_sum, Finset.sum_mul, ← prod_symOf]
    rw [Finset.sum_comm]
    simp [apply_ite C]
  simp [e, h]

/-- The tensors that the zero ideal annihilates are the symmetric tensors. -/
theorem annih_bot : annih (⊥ : Ideal (MvPolynomial ι F)) m = LinearMap.range (symMat F ι m)ᵀ.mulVecLin := by
  refine le_antisymm (fun t ht => ?_) ?_
  · refine mem_range_symMat.2 fun σ w => ?_
    have := ht (Pi.single (w ∘ σ) 1 - Pi.single w 1) (tensForm_eq_zero (by
      ext s; simp [mulVec_sub, symMat_apply, symOf_eq_iff.2 ⟨σ, rfl⟩]))
    rwa [sub_dotProduct, single_one_dotProduct, single_one_dotProduct, sub_eq_zero] at this
  · rintro _ ⟨y, rfl⟩ f hf
    have e (s : Multiset ι) : (s.map X).prod = monomial s.toFinsupp (1 : F) := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Multiset.singleton_add, map_add,
          Multiset.toFinsupp_singleton, X, monomial_mul_monomial, one_mul]
    have h : symMat F ι m *ᵥ f = 0 := funext fun s => by
      have := congrArg (fun p => p.coeff s.1.toFinsupp) (show tensForm f = 0 from hf)
      simp only [tensForm, ← prod_symOf, e, coeff_sum, coeff_C_mul, coeff_monomial,
        EmbeddingLike.apply_eq_iff_eq] at this
      simpa [mulVec, dotProduct, symMat_apply] using this
    rw [mulVecLin_apply, dotProduct_mulVec, vecMul_transpose, h, zero_dotProduct]

theorem hilb_bot : hilb (⊥ : Ideal (MvPolynomial ι F)) m = Fintype.card (Sym ι m) := by
  rw [hilb, annih_bot, LinearMap.finrank_range_of_inj (injective_transpose_mulVec (symMat_surjective m)),
    finrank_fintype_fun_eq_card]

theorem card_sym_le (m : ℕ) : Fintype.card (Sym ι m) ≤ (m + 1) ^ Fintype.card ι := by
  rw [Sym.card_sym_eq_choose]
  rcases Fintype.card ι with _ | n
  · rcases m with _ | m <;> simp
  · rw [show n + 1 + m - 1 = m + n by omega, Nat.choose_symm_add]
    exact (Nat.choose_add_le_add_one_pow m n).trans (Nat.pow_le_pow_right m.succ_pos n.le_succ)

theorem hilb_le_pow (I : Ideal (MvPolynomial ι F)) (m : ℕ) : hilb I m ≤ (m + 1) ^ Fintype.card ι :=
  (Submodule.finrank_mono (annih_anti bot_le m)).trans (hilb_bot.trans_le (card_sym_le m))

theorem hilb_bot_pos [Nonempty ι] (m : ℕ) : 0 < hilb (⊥ : Ideal (MvPolynomial ι F)) m :=
  hilb_bot.ge.trans_lt' (Fintype.card_pos_iff.2 ⟨.replicate m (Classical.arbitrary ι)⟩)

omit [DecidableEq ι] in
/-- The tensor power of a matrix keeps the symmetric tensors. -/
theorem tensorMatrixOfFamily_mulVec_mem_annih_bot (A : Matrix ι ι F) {t : (Fin m → ι) → F} (ht : t ∈ annih ⊥ m) :
    (tensorMatrixOfFamily fun _ : Fin m => A) *ᵥ t ∈ annih (⊥ : Ideal (MvPolynomial ι F)) m := fun f hf => by
  rw [dotProduct_mulVec]
  refine ht _ (Eq.trans ?_ ((congrArg (aeval fun i => ∑ k, C (A i k) * X k) hf).trans (map_zero _)))
  simp only [tensForm, vecMul, dotProduct, tensorMatrixOfFamily, of_apply, map_sum, map_mul, map_prod, Finset.sum_mul,
    aeval_C, aeval_X, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum, Finset.prod_mul_distrib,
    algebraMap_eq, mul_assoc]
  exact Finset.sum_comm

private theorem exists_tensorMatrixOfFamily_mul (A : Matrix ι ι F) :
    ∃ T, (tensorMatrixOfFamily fun _ : Fin m => A) * (symMat F ι m)ᵀ = (symMat F ι m)ᵀ * T := by
  choose y hy using fun s : Sym ι m => annih_bot.le
    (tensorMatrixOfFamily_mulVec_mem_annih_bot A (annih_bot.ge ⟨Pi.single s 1, rfl⟩))
  refine ⟨(of y)ᵀ, Matrix.ext fun w s => ?_⟩
  simpa [mulVec_mulVec, mul_apply, mulVec, dotProduct, Pi.single_apply, vecMul, mul_comm] using (congrFun (hy s) w).symm

variable (ι m) in
/-- Every variable occurs `k = m r / n` times in the `r` monomials of degree `m` in `n` variables. -/
theorem exists_prod_sym [Nonempty ι] : ∃ k : ℕ, Fintype.card ι * k = Fintype.card (Sym ι m) * m ∧
    ∀ {M : Type} [CommMonoid M] (t : ι → M), ∏ s : Sym ι m, (s.1.map t).prod = (∏ i, t i) ^ k := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have h i : ∑ s : Sym ι m, s.1.count i = ∑ s : Sym ι m, s.1.count j :=
    Fintype.sum_equiv (Sym.equivCongr (Equiv.swap i j)) _ _ fun s => by
      simpa using (Multiset.count_map_eq_count' _ s.1 (Equiv.swap i j).injective i).symm
  refine ⟨∑ s : Sym ι m, s.1.count j, ?_, fun t => ?_⟩
  · rw [← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const, Finset.sum_congr rfl fun i _ => (h i).symm,
      Finset.sum_comm]
    simp [Multiset.sum_count_eq_card]
  · have e (s : Multiset ι) : (s.map t).prod = ∏ i, t i ^ s.count i := by
      rw [Finset.prod_multiset_map_count]
      exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
        simp [Multiset.count_eq_zero.2 (by simpa using hi)]
    simp only [e]
    rw [Finset.prod_comm, ← Finset.prod_pow]
    simp only [Finset.prod_pow_eq_pow_sum, h]

/-- The Gram determinant of the orbit sums. -/
theorem det_symMat_tensorMatrixOfFamily {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {k : ℕ}
    (hk : ∀ t : ι → ℂ, ∏ s : Sym ι m, (s.1.map t).prod = (∏ i, t i) ^ k) :
    (symMat ℂ ι m * (tensorMatrixOfFamily fun _ : Fin m => H) * (symMat ℂ ι m)ᵀ).det =
      (∏ s : Sym ι m, symCount s : ℕ) * H.det ^ k := by
  obtain ⟨U, V, t, e, rfl⟩ : ∃ (U V : Matrix ι ι ℂ) (t : ι → ℂ), U * V = 1 ∧ H = U * diagonal t * V :=
    ⟨_, _, _, hH.eigenvectorUnitary.2.2, hH.spectral_theorem⟩
  obtain ⟨P, hP⟩ := exists_tensorMatrixOfFamily_mul (m := m) U
  obtain ⟨Q, hQ⟩ := exists_tensorMatrixOfFamily_mul (m := m) V
  have hD : (tensorMatrixOfFamily fun _ : Fin m => diagonal t) * (symMat ℂ ι m)ᵀ =
      (symMat ℂ ι m)ᵀ * diagonal fun s => (s.1.map t).prod := by
    ext w s
    rw [tensorMatrixOfFamily_diagonal, diagonal_mul, mul_diagonal, transpose_apply, symMat_apply]
    split_ifs with h
    · rw [← h, prod_symOf, mul_comm, tensorOfFamily_apply]
    · simp
  have hN : (diagonal fun s : Sym ι m => (symCount s : ℂ)).det ≠ 0 := by
    simp [Finset.prod_ne_zero_iff, (symCount_pos _).ne']
  have h1 := congrArg det e
  have h2 : symMat ℂ ι m * (symMat ℂ ι m)ᵀ * P * Q = symMat ℂ ι m * (symMat ℂ ι m)ᵀ := by
    rw [Matrix.mul_assoc _ _ P, ← hP, Matrix.mul_assoc, Matrix.mul_assoc, ← hQ,
      ← Matrix.mul_assoc (tensorMatrixOfFamily _), tensorMatrixOfFamily_mul, e, tensorMatrixOfFamily_one,
        Matrix.one_mul]
  have h3 := congrArg det h2
  rw [det_mul, det_mul, symMat_mul_transpose, mul_assoc, mul_eq_left₀ hN] at h3
  rw [← tensorMatrixOfFamily_mul, ← tensorMatrixOfFamily_mul, Matrix.mul_assoc, Matrix.mul_assoc, hQ,
    ← Matrix.mul_assoc _ _ Q,
    Matrix.mul_assoc (tensorMatrixOfFamily _), hD, ← Matrix.mul_assoc (tensorMatrixOfFamily _), hP, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, symMat_mul_transpose]
  simp only [det_mul, det_one, det_diagonal, hk, Nat.cast_prod] at h1 ⊢
  rw [mul_right_comm U.det, h1, one_mul, mul_right_comm, mul_assoc _ P.det, h3, mul_one]

end QL
