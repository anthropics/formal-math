/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Weyl.Word
import QL.P01.Weyl.Tab
import QL.P01.Weyl.Irreducible
import Mathlib.LinearAlgebra.Matrix.Bilinear
import QL.LinAlg.Tensor.Shuffle

/-! # Elementary natural maps and weak Weyl filtrations (Section 20.2) -/

public section

namespace QL

open Matrix
open scoped Kronecker

/-! ## Elementary natural maps (Definition 20.4)

A tensor product of exterior powers is `Word δ d → ℤ` for a family `d` of degrees. -/

section Elementary

variable {δ : ℕ} {ι κ τ ι' κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ]
  [DecidableEq τ] [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']
  {d : ι → ℕ} {d' : κ → ℕ} {d'' : τ → ℕ} {A : Matrix (Word δ d') (Word δ d) ℤ}

universe u

variable (d d') in
/-- The maps `N n`, one for every rank `n`, commute with the maps that a matrix over a commutative ring induces. -/
private def Natural (N : ∀ n, Matrix (Word n d') (Word n d) ℤ) : Prop :=
  ∀ (R : Type u) [CommRing R] (m n : ℕ) (γ : Matrix (Fin m) (Fin n) R),
    (N m).map Int.cast * wordMat d γ = wordMat d' γ * (N n).map Int.cast

private theorem Natural.transpose {N} (h : Natural.{u} d d' N) : Natural.{u} d' d fun n => (N n)ᵀ := fun R _ m n γ => by
  simpa only [transpose_mul, wordMat_transpose, transpose_transpose, transpose_map] using
    congrArg Matrix.transpose (h R n m γᵀ).symm

omit [DecidableEq ι] [DecidableEq κ] in
private theorem wordMat_sum {R : Type*} [CommRing R] {m n : ℕ} (γ : Matrix (Fin m) (Fin n) R) :
    wordMat (Sum.elim d d') γ = (wordMat d γ ⊗ₖ wordMat d' γ).submatrix (Word.sumEquiv d d') (Word.sumEquiv d d') :=
  Matrix.ext fun _ _ => Fintype.prod_sum_type _

private theorem natural_wedgeWord (a b : ℕ) : Natural.{u} _ _ (wedgeWord · a b) := fun R _ m n γ => by
  let pair (n : ℕ) := (Word.sumEquiv (δ := n) _ _).trans
    ((Word.uniqueEquiv (oneDeg a)).prodCongr (Word.uniqueEquiv (oneDeg b)))
  have e := congrArg (submatrix · (Word.uniqueEquiv (oneDeg (a + b))) (pair n)) (wedgeMat_mul_kronecker (c := a + b) γ)
  simp only [← submatrix_mul_equiv _ _ _ (pair m), ← submatrix_mul_equiv _ _ _ (Word.uniqueEquiv (oneDeg (a + b)))] at e
  have source : wordMat (Sum.elim (oneDeg a) (oneDeg b)) γ =
      (compound a γ ⊗ₖ compound b γ).submatrix (pair m) (pair n) := Matrix.ext fun _ _ => by
    rw [wordMat, of_apply, Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_unique]
    rfl
  have target : wordMat (oneDeg (a + b)) γ = (compound (a + b) γ).submatrix (Word.uniqueEquiv (oneDeg (a + b)))
      (Word.uniqueEquiv (oneDeg (a + b))) := Matrix.ext fun B D => Fintype.prod_unique fun i => compound _ γ (B i) (D i)
  rw [source, target]
  exact e

private theorem IsLayer.natural (h : IsLayer δ d d' A) :
    ∃ N : ∀ n, Matrix (Word n d') (Word n d) ℤ, N δ = A ∧ (∀ n, IsLayer n d d' (N n)) ∧ Natural.{u} d d' N := by
  induction h with
  | comul a b => exact ⟨_, rfl, fun _ => .comul a b, (natural_wedgeWord a b).transpose⟩
  | wedge a b => exact ⟨_, rfl, fun _ => .wedge a b, natural_wedgeWord a b⟩
  | perm σ =>
    refine ⟨σ.mat, rfl, fun _ => .perm σ, fun R _ m n γ => Matrix.ext fun B D => ?_⟩
    obtain ⟨B, rfl⟩ := (σ.word m).surjective B
    simp [Matching.mat, mul_apply, one_apply, σ.wordMat_word]
  | tensor _ _ h h' =>
    obtain ⟨N, rfl, layer, natural⟩ := h
    obtain ⟨N', rfl, layer', natural'⟩ := h'
    refine ⟨fun n => tensorWord (N n) (N' n), rfl, fun n => (layer n).tensor (layer' n), fun R _ m n γ => ?_⟩
    have cast (n) : (tensorWord (N n) (N' n)).map (Int.cast : ℤ → R) =
        ((N n).map Int.cast ⊗ₖ (N' n).map Int.cast).submatrix (Word.sumEquiv ..) (Word.sumEquiv ..) :=
      Matrix.ext fun _ _ => Int.cast_mul _ _
    rw [cast, cast, wordMat_sum, wordMat_sum, submatrix_mul_equiv, submatrix_mul_equiv, ← mul_kronecker_mul,
      ← mul_kronecker_mul, natural, natural']

private theorem IsComposite.natural (h : IsComposite δ d d' A) :
    ∃ N : ∀ n, Matrix (Word n d') (Word n d) ℤ, N δ = A ∧ (∀ n, IsComposite n d d' (N n)) ∧ Natural.{u} d d' N := by
  induction h with
  | layer h => exact h.natural.imp fun _ h => ⟨h.1, fun n => .layer (h.2.1 n), h.2.2⟩
  | mul _ _ h h' =>
    obtain ⟨N, rfl, composite, natural⟩ := h
    obtain ⟨N', rfl, composite', natural'⟩ := h'
    refine ⟨fun n => N n * N' n, rfl, fun n => (composite n).mul (composite' n), fun R _ m n γ => ?_⟩
    simp only [Natural, ← Int.coe_castRingHom, Matrix.map_mul] at natural natural' ⊢
    rw [Matrix.mul_assoc, natural', ← Matrix.mul_assoc, natural, Matrix.mul_assoc]

/-- PAPER. After Definition 20.4: these maps are natural transformations that are defined over `ℤ`. The same formulas
give a map `N n` in every rank `n`, and these commute with the maps that a matrix `γ` induces. -/
theorem IsElementary.natural (h : IsElementary δ d d' A) : ∃ N : ∀ n, Matrix (Word n d') (Word n d) ℤ,
    N δ = A ∧ (∀ n, IsElementary n d d' (N n)) ∧ ∀ (R : Type u) [CommRing R] (m n : ℕ) (γ : Matrix (Fin m) (Fin n) R),
      (N m).map Int.cast * wordMat d γ = wordMat d' γ * (N n).map Int.cast := by
  rcases h with h | h <;> obtain ⟨N, e, composite, natural⟩ := h.natural
  · exact ⟨N, e, fun n => .inl (composite n), natural⟩
  · refine ⟨fun n => -N n, neg_eq_iff_eq_neg.2 e, fun n => .inr ((neg_neg (N n)).symm ▸ composite n),
      fun R _ m n γ => ?_⟩
    rw [Matrix.map_neg _ Int.cast_neg, Matrix.map_neg _ Int.cast_neg, Matrix.neg_mul, Matrix.mul_neg, natural]

/-- PAPER. After Definition 20.4: an elementary natural map is equivariant. -/
theorem IsElementary.isEquivariant (h : IsElementary δ d d' A) (F : Type*) [Field F] :
    IsEquivariant (wordRep δ d) (wordRep δ d') (A.map (Int.cast : ℤ → F)) := fun γ _ => by
  obtain ⟨N, rfl, -, natural⟩ := h.natural
  rw [mat_wordRep, mat_wordRep, natural]

/-- The matching that a bijection of the factors defines. -/
@[expose] def Matching.ofEquiv (f : ι ≃ κ) (h : ∀ i, d' (f i) = d i) : Matching d d' :=
  ⟨f.subtypeEquiv fun i => by rw [h], fun i => h i⟩

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem Matching.ofEquiv_word (f : ι ≃ κ) (h : ∀ i, d' (f i) = d i) (A : Word δ d) (i : ι) :
    ((ofEquiv f h).word δ A (f i)).1 = (A i).1 := by
  by_cases h0 : d i = 0
  · rw [Finset.card_eq_zero.1 ((IndexSubset.card _).trans h0),
      Finset.card_eq_zero.1 ((IndexSubset.card _).trans ((h i).trans h0))]
  · exact (ofEquiv f h).word_apply A ⟨i, h0⟩

omit [DecidableEq ι] [DecidableEq κ] in
private theorem Matching.mat_transpose (σ : Matching d d') :
    (σ.mat δ)ᵀ = (⟨σ.equiv.symm, fun j => by rw [← σ.len_eq, Equiv.apply_symm_apply]⟩ : Matching d' d).mat δ := by
  ext A B
  exact if_congr ((Equiv.symm_apply_eq _).symm.trans eq_comm) rfl rfl

private theorem IsLayer.one : IsLayer δ d d 1 := by
  convert IsLayer.perm (δ := δ) (Matching.ofEquiv (d := d) (d' := d) (.refl ι) fun _ => rfl) using 1
  ext B A
  exact (congrArg ((1 : Matrix (Word δ d) (Word δ d) ℤ) B)
    (Word.ext (Matching.ofEquiv_word (.refl ι) (fun _ => rfl) A))).symm

omit [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] in
private theorem tensorWord_mul {ι₁ τ₁ : Type} {d₁ : ι₁ → ℕ} {d₁' : κ' → ℕ} {d₁'' : τ₁ → ℕ}
    (B : Matrix (Word δ d'') (Word δ d') ℤ) (A : Matrix (Word δ d') (Word δ d) ℤ)
    (B₁ : Matrix (Word δ d₁'') (Word δ d₁') ℤ) (A₁ : Matrix (Word δ d₁') (Word δ d₁) ℤ) :
    tensorWord (B * A) (B₁ * A₁) = tensorWord B B₁ * tensorWord A A₁ := by
  rw [tensorWord, tensorWord, tensorWord, submatrix_mul_equiv, mul_kronecker_mul]

private theorem IsComposite.tensor {d₁ : ι' → ℕ} {d₁' : κ' → ℕ} {B : Matrix (Word δ d₁') (Word δ d₁) ℤ}
    (h : IsComposite δ d d' A) (h' : IsComposite δ d₁ d₁' B) :
    IsComposite δ (Sum.elim d d₁) (Sum.elim d' d₁') (tensorWord A B) := by
  have e₁ : IsComposite δ (Sum.elim d d₁') (Sum.elim d' d₁') (tensorWord A 1) := by
    clear h'
    induction h with
    | layer h => exact .layer (h.tensor .one)
    | mul _ _ h h' => simpa only [← tensorWord_mul, Matrix.one_mul] using h.mul h'
  have e₂ : IsComposite δ (Sum.elim d d₁) (Sum.elim d d₁') (tensorWord 1 B) := by
    clear e₁
    induction h' with
    | layer h => exact .layer (IsLayer.one.tensor h)
    | mul _ _ h h' => simpa only [← tensorWord_mul, Matrix.one_mul] using h.mul h'
  simpa only [← tensorWord_mul, Matrix.one_mul, Matrix.mul_one] using e₁.mul e₂

private theorem IsLayer.transpose (h : IsLayer δ d d' A) : IsLayer δ d' d Aᵀ := by
  induction h with
  | comul a b => exact .wedge a b
  | wedge a b => exact .comul a b
  | perm σ => exact σ.mat_transpose ▸ .perm _
  | tensor _ _ h h' => exact h.tensor h'

private theorem IsComposite.transpose (h : IsComposite δ d d' A) : IsComposite δ d' d Aᵀ := by
  induction h with
  | layer h => exact .layer h.transpose
  | mul _ _ h h' => simpa only [transpose_mul] using h'.mul h

namespace IsElementary

theorem perm (σ : Matching d d') : IsElementary δ d d' (σ.mat δ) := .inl (.layer (.perm σ))

theorem one : IsElementary δ d d 1 := .inl (.layer .one)

theorem wedge (a b : ℕ) : IsElementary δ _ _ (wedgeWord δ a b) := .inl (.layer (.wedge a b))

theorem neg (h : IsElementary δ d d' A) : IsElementary δ d d' (-A) := h.symm.imp_right fun h => (neg_neg A).symm ▸ h

theorem mul {B : Matrix (Word δ d'') (Word δ d') ℤ} (h' : IsElementary δ d' d'' B) (h : IsElementary δ d d' A) :
    IsElementary δ d d'' (B * A) := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact .inl (h'.mul h)
  · exact .inr (by simpa using h'.mul h)
  · exact .inr (by simpa using h'.mul h)
  · exact .inl (by simpa using h'.mul h)

theorem tensor {d₁ : ι' → ℕ} {d₁' : κ' → ℕ} {B : Matrix (Word δ d₁') (Word δ d₁) ℤ} (h : IsElementary δ d d' A)
    (h' : IsElementary δ d₁ d₁' B) : IsElementary δ (Sum.elim d d₁) (Sum.elim d' d₁') (tensorWord A B) := by
  have left (A B) : tensorWord (δ := δ) (d₁ := d) (d₁' := d') (d₂ := d₁) (d₂' := d₁') (-A) B = -tensorWord A B :=
    Matrix.ext fun _ _ => neg_mul _ _
  have right (A B) : tensorWord (δ := δ) (d₁ := d) (d₁' := d') (d₂ := d₁) (d₂' := d₁') A (-B) = -tensorWord A B :=
    Matrix.ext fun _ _ => mul_neg _ _
  rcases h with h | h <;> rcases h' with h' | h'
  · exact .inl (h.tensor h')
  · exact .inr (right _ _ ▸ h.tensor h')
  · exact .inr (left _ _ ▸ h.tensor h')
  · exact .inl (by simpa only [left, right, neg_neg] using h.tensor h')

theorem transpose (h : IsElementary δ d d' A) : IsElementary δ d' d Aᵀ := h.imp (·.transpose) (·.transpose)

/-- An elementary natural map stays one when the factors of source and target are permuted. -/
theorem submatrix (h : IsElementary δ d d' A) {d₁ : ι' → ℕ} {d₁' : κ' → ℕ} (σ : Matching d₁ d) (σ' : Matching d₁' d') :
    IsElementary δ d₁ d₁' (A.submatrix (σ'.word δ) (σ.word δ)) := by
  convert (perm σ').transpose.mul (h.mul (perm σ)) using 1
  ext B D
  simp [Matching.mat, mul_apply, one_apply]

/-- The same, for bijections `f`, `f'` of the factors. -/
theorem of_bijective (h : IsElementary δ d d' A) {d₁ : ι' → ℕ} {d₁' : κ' → ℕ} {A₁ : Matrix (Word δ d₁') (Word δ d₁) ℤ}
    {f : ι → ι'} {f' : κ → κ'} (hf : f.Bijective) (hf' : f'.Bijective) (hd : ∀ i, d₁ (f i) = d i)
    (hd' : ∀ j, d₁' (f' j) = d' j) (hA : ∀ B D, A₁ B D =
      A (fun j => (B (f' j)).cast (hd' j)) fun i => (D (f i)).cast (hd i)) : IsElementary δ d₁ d₁' A₁ := by
  have e {ι ι' : Type} {d : ι → ℕ} {d₁ : ι' → ℕ} {f : ι → ι'} (hf : f.Bijective) (hd : ∀ i, d₁ (f i) = d i) :
      ∃ σ : Matching d₁ d, ∀ D : Word δ d₁, σ.word δ D = fun i => (D (f i)).cast (hd i) := by
    let g := Equiv.ofBijective f hf
    refine ⟨.ofEquiv g.symm fun j => by rw [← hd, show f (g.symm j) = j from g.apply_symm_apply j], fun D =>
      Word.ext fun i => ?_⟩
    conv_lhs => rw [← g.symm_apply_apply i]
    exact Matching.ofEquiv_word _ _ D (g i)
  obtain ⟨σ, hσ⟩ := e hf hd
  obtain ⟨σ', hσ'⟩ := e hf' hd'
  convert h.submatrix σ σ' using 1
  ext B D
  rw [hA, submatrix_apply, hσ, hσ']

/-- The identification of two products of factors `∧^0`. -/
theorem of_eq_zero (h : ∀ i, d i = 0) (h' : ∀ j, d' j = 0) : IsElementary δ d d' (of fun _ _ => 1) := by
  have : IsEmpty {i // d i ≠ 0} := ⟨fun i => i.2 (h i)⟩
  have : IsEmpty {j // d' j ≠ 0} := ⟨fun j => j.2 (h' j)⟩
  convert perm (δ := δ) ⟨Equiv.equivOfIsEmpty {i // d i ≠ 0} {j // d' j ≠ 0}, isEmptyElim⟩ using 1
  ext B A
  refine (ite_eq_left (Word.ext fun j => ?_)).symm
  rw [Finset.card_eq_zero.1 ((IndexSubset.card _).trans (h' j)),
    Finset.card_eq_zero.1 ((IndexSubset.card _).trans (h' j))]

end IsElementary

/-- An elementary natural map, with the bases of source and target indexed through `e` and `e'`. -/
@[expose] def ElemIn {α β : Type} (e : Word δ d ≃ α) (e' : Word δ d' ≃ β) (A : Matrix β α ℤ) : Prop :=
  IsElementary δ d d' (A.submatrix e' e)

variable {α β γ α' β' : Type} {e : Word δ d ≃ α} {e' : Word δ d' ≃ β} {e'' : Word δ d'' ≃ γ} {A : Matrix β α ℤ}

theorem ElemIn.isEquivariant [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {ρ : Rep δ α} {ρ' : Rep δ β}
    (h : ElemIn e e' A) (he : (wordRep δ d).Reindex ρ e) (he' : (wordRep δ d').Reindex ρ' e') (F : Type*) [Field F] :
    IsEquivariant ρ ρ' (A.map (Int.cast : ℤ → F)) := by
  simpa [← submatrix_map] using (IsElementary.isEquivariant h F).submatrix he.symm he'.symm

theorem ElemIn.mul [Fintype β] {B : Matrix γ β ℤ} (h' : ElemIn e' e'' B) (h : ElemIn e e' A) :
    ElemIn e e'' (B * A) := by
  rw [ElemIn, ← submatrix_mul_equiv B A e'' e' e]
  exact IsElementary.mul h' h

theorem ElemIn.kron {d₁ : ι' → ℕ} {d₁' : κ' → ℕ} {e₁ : Word δ d₁ ≃ α'} {e₁' : Word δ d₁' ≃ β'} {B : Matrix β' α' ℤ}
    (h : ElemIn e e' A) (h' : ElemIn e₁ e₁' B) : ElemIn ((Word.sumEquiv d d₁).trans (e.prodCongr e₁))
      ((Word.sumEquiv d' d₁').trans (e'.prodCongr e₁')) (A ⊗ₖ B) := IsElementary.tensor h h'

theorem ElemIn.one [DecidableEq α] (e : Word δ d ≃ α) : ElemIn e e 1 := by
  rw [ElemIn, submatrix_one_equiv]
  exact .one

theorem ElemIn.transpose (h : ElemIn e e' A) : ElemIn e' e Aᵀ := IsElementary.transpose h

/-- `∧^c` as a product with one factor. -/
@[expose] def Word.oneEquiv (δ c : ℕ) : Word δ (oneDeg c) ≃ IndexSubset δ c := Word.uniqueEquiv (oneDeg c)

theorem ElemIn.wedge {a b c : ℕ} (h : c = a + b) : ElemIn ((Word.sumEquiv _ _).trans
    ((Word.oneEquiv δ a).prodCongr (Word.oneEquiv δ b))) (Word.oneEquiv δ c) (wedgeMat δ a b c) :=
  h ▸ IsElementary.wedge a b

theorem ElemIn.perm (σ : Matching d d') : ElemIn (.refl _) (.refl _) (σ.mat δ) := IsElementary.perm σ

theorem ElemIn.smul (h : ElemIn e e' A) {z : ℤ} (hz : z = 1 ∨ z = -1) : ElemIn e e' (z • A) := by
  obtain rfl | rfl := hz
  · rwa [one_smul]
  · rw [neg_one_smul]
    exact IsElementary.neg h

theorem ElemIn.assoc [DecidableEq α] [DecidableEq β] [DecidableEq γ] (e : Word δ d ≃ α) (e' : Word δ d' ≃ β)
    (e'' : Word δ d'' ≃ γ) :
    ElemIn ((Word.sumEquiv _ _).trans (((Word.sumEquiv _ _).trans (e.prodCongr e')).prodCongr e''))
      ((Word.sumEquiv _ _).trans (e.prodCongr ((Word.sumEquiv _ _).trans (e'.prodCongr e''))))
      ((1 : Matrix _ _ ℤ).submatrix id (Equiv.prodAssoc α β γ)) :=
  IsElementary.of_bijective (ElemIn.one ((Word.sumEquiv _ _).trans (e.prodCongr ((Word.sumEquiv _ _).trans
    (e'.prodCongr e''))))) (Equiv.sumAssoc ι κ τ).symm.bijective Function.bijective_id
    (by rintro (_ | _ | _) <;> rfl) (fun _ => rfl) fun _ _ => rfl

/-- The tensor product of a family of elementary natural maps. -/
theorem IsElementary.pi {n : ℕ} {σ σ' : Fin n → Type} [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
    [∀ i, Fintype (σ' i)] [∀ i, DecidableEq (σ' i)] {c : ∀ i, σ i → ℕ} {c' : ∀ i, σ' i → ℕ}
    {A : ∀ i, Matrix (Word δ (c' i)) (Word δ (c i)) ℤ} (h : ∀ i, IsElementary δ (c i) (c' i) (A i)) :
    IsElementary δ (fun p : Σ i, σ i => c p.1 p.2) (fun p : Σ i, σ' i => c' p.1 p.2)
      (of fun B D => ∏ i, A i (fun j => B ⟨i, j⟩) fun j => D ⟨i, j⟩) := by
  induction n with
  | zero => exact .of_eq_zero (fun p => p.1.elim0) fun p => p.1.elim0
  | succ n ih =>
    have b {σ : Fin (n + 1) → Type} [∀ i, Fintype (σ i)] : Function.Bijective
        (Sum.elim (⟨0, ·⟩) fun p => ⟨p.1.succ, p.2⟩ : (σ 0 ⊕ Σ i : Fin n, σ i.succ) → Σ i, σ i) :=
      (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun ⟨i, j⟩ => by
        cases i using Fin.cases
        exacts [⟨.inl j, rfl⟩, ⟨.inr ⟨_, j⟩, rfl⟩], by simp [Fin.sum_univ_succ]⟩
    exact ((h 0).tensor (ih fun i => h i.succ)).of_bijective b b (Sum.rec (fun _ => rfl) fun _ => rfl)
      (Sum.rec (fun _ => rfl) fun _ => rfl) fun B D => Fin.prod_univ_succ _

theorem shuffleList_ne_zero_iff {L : List (Finset (Fin δ))} {W : Finset (Fin δ)} :
    shuffleList L W ≠ 0 ↔ L.Pairwise Disjoint ∧ ∀ a, (∃ S ∈ L, a ∈ S) ↔ a ∈ W := by
  induction L generalizing W with
  | nil => simp [shuffleList, Finset.eq_empty_iff_forall_notMem]
  | cons S L ih =>
    simp only [shuffleList, mul_ne_zero_iff, shuffle_ne_zero_iff, ih, List.pairwise_cons, Finset.disjoint_left,
      Finset.ext_iff, Finset.mem_union, Finset.mem_sdiff, List.mem_cons]
    grind

theorem shuffleList_mul_self {L : List (Finset (Fin δ))} {W : Finset (Fin δ)} (h : shuffleList L W ≠ 0) :
    shuffleList L W * shuffleList L W = 1 := by
  induction L generalizing W with
  | nil => simp_all [shuffleList]
  | cons S L ih =>
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
    obtain ⟨h₃, h₄⟩ := shuffle_ne_zero_iff.1 h₁
    rw [shuffleList, mul_mul_mul_comm, shuffle_mul_self h₃ h₄, ih h₂, mul_one]

theorem wedgeAll_ne_zero_iff {n c : ℕ} {s : Fin n → ℕ} {W : IndexSubset δ c} {D : Word δ s} : wedgeAll δ s c W D ≠ 0 ↔
    (Pairwise fun k k' => Disjoint (D k).1 (D k').1) ∧ Finset.univ.biUnion (fun k => (D k).1) = W.1 := by
  rw [wedgeAll, of_apply, shuffleList_ne_zero_iff, List.pairwise_ofFn]
  refine and_congr (pairwise_disjoint_on fun k => (D k).1).symm ?_
  simp only [List.mem_ofFn, exists_exists_eq_and, Finset.ext_iff (s₂ := W.1), Finset.mem_biUnion, Finset.mem_univ,
    true_and]

theorem wedgeAll_mul_self {n c : ℕ} {s : Fin n → ℕ} {W : IndexSubset δ c} {D : Word δ s} (h : wedgeAll δ s c W D ≠ 0) :
    wedgeAll δ s c W D * wedgeAll δ s c W D = 1 := shuffleList_mul_self h

private theorem cons_bijective (n : ℕ) :
    Function.Bijective (Sum.elim (fun _ => 0) Fin.succ : Unit ⊕ Fin n → Fin (n + 1)) :=
  (Fintype.bijective_iff_surjective_and_card _).2
    ⟨Fin.cases ⟨.inl (), rfl⟩ fun i => ⟨.inr i, rfl⟩, by simp [add_comm]⟩

theorem ElemIn.wedgeAll {n c : ℕ} (s : Fin n → ℕ) (hc : c = ∑ k, s k) :
    ElemIn (.refl _) (Word.oneEquiv δ c) (QL.wedgeAll δ s c) := by
  induction n generalizing c with
  | zero =>
    rw [ElemIn]
    convert IsElementary.of_eq_zero (δ := δ) (d := s) (d' := oneDeg c) isEmptyElim fun _ => hc using 1
    ext W D
    simp [QL.wedgeAll, shuffleList, Finset.card_eq_zero.1 ((IndexSubset.card (Word.oneEquiv δ c W)).trans hc)]
  | succ n ih =>
    rw [Fin.sum_univ_succ] at hc
    refine IsElementary.of_bijective ((ElemIn.wedge hc).mul ((ElemIn.one _).kron (ih (Fin.tail s) rfl)))
      (cons_bijective n)
      Function.bijective_id (Sum.rec (fun _ => rfl) fun _ => rfl) (fun _ => rfl) fun W D => ?_
    change QL.wedgeAll δ s c (W ()) D =
      (wedgeMat δ (s 0) (∑ k, Fin.tail s k) c * (1 : Matrix (IndexSubset δ (s 0)) _ ℤ) ⊗ₖ
      QL.wedgeAll δ (Fin.tail s) (∑ k, Fin.tail s k) : Matrix _ _ ℤ) (W ()) (D 0, fun k => D k.succ)
    generalize W () = W
    simp only [QL.wedgeAll, of_apply, List.ofFn_succ, shuffleList, mul_apply, Fintype.sum_prod_type,
      wedgeMat, kroneckerMap_apply, one_apply, ite_mul, mul_ite, one_mul, zero_mul, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have e {T : Finset (Fin δ)} (h : shuffle (D 0).1 T W.1 ≠ 0) : (D 0).1 ⊆ W.1 ∧ T = W.1 \ (D 0).1 := by
      obtain ⟨h₁, h₂⟩ := shuffle_ne_zero_iff.1 h
      exact h₂ ▸ ⟨Finset.subset_union_left, (Finset.union_sdiff_cancel_left h₁).symm⟩
    by_cases h : (D 0).1 ⊆ W.1
    · rw [Fintype.sum_eq_single (⟨W.1 \ (D 0).1, (Finset.card_sdiff_of_subset h).trans
        (by simp [hc, Fin.tail])⟩ : IndexSubset δ (∑ k, Fin.tail s k))]
      · rfl
      · exact fun T hT => mul_eq_zero_of_left (by_contra fun h0 => hT (Subtype.ext (e h0).2)) _
    · have e' (T : Finset (Fin δ)) : shuffle (D 0).1 T W.1 = 0 := by_contra fun h0 => h (e h0).1
      rw [e', zero_mul]
      exact (Finset.sum_eq_zero fun T _ => mul_eq_zero_of_left (e' _) _).symm

/-- The exterior products `∧^(a i) ⊗ ∧^(b i) → ∧^(c i)`, taken in all factors at once. -/
theorem ElemIn.wedge_pi {n : ℕ} (a b c : Fin n → ℕ) (hc : ∀ i, c i = a i + b i) :
    ElemIn (Word.sumEquiv a b) (.refl (Word δ c)) (of fun B p => ∏ i, shuffle (p.1 i).1 (p.2 i).1 (B i).1) := by
  induction n with
  | zero => exact IsElementary.of_eq_zero (δ := δ) (d := Sum.elim a b) (d' := c) isEmptyElim isEmptyElim
  | succ n ih =>
    refine IsElementary.of_bijective
      ((ElemIn.wedge (hc 0)).kron (ih (Fin.tail a) (Fin.tail b) (Fin.tail c) fun i => hc _))
      (f := Sum.elim (Sum.elim (fun _ => .inl 0) fun _ => .inr 0) (Sum.map Fin.succ Fin.succ))
      ((Fintype.bijective_iff_surjective_and_card _).2 ⟨?_, by simp; omega⟩) (cons_bijective n)
      (by rintro ((_ | _) | _ | _) <;> rfl) (Sum.rec (fun _ => rfl) fun _ => rfl) fun B D => Fin.prod_univ_succ _
    rintro (i | i) <;> cases i using Fin.cases
    exacts [⟨.inl (.inl ()), rfl⟩, ⟨.inr (.inl _), rfl⟩, ⟨.inl (.inr ()), rfl⟩, ⟨.inr (.inr _), rfl⟩]

end Elementary

/-! ## Weak Weyl filtrations and a criterion for them (Definition 20.5, Proposition 20.6) -/

section Decomp

variable {δ : ℕ} {ι 𝒜 : Type} [Fintype ι] [LinearOrder 𝒜] {lam : 𝒜 → Shape δ}
  {F : Type*} [Field F] [CharZero F]

omit [CharZero F] in
theorem mem_filLE {X : Submodule F (ι → F)} {R : ∀ α, Matrix (Tab (lam α)) ι ℚ} {α : 𝒜} {x : ι → F} :
    x ∈ filLE X R α ↔ x ∈ X ∧ ∀ α' > α, (R α').map Rat.cast *ᵥ x = 0 := by
  simp [filLE]

theorem extQ_filLE (X : Submodule ℚ (ι → ℚ)) (R : ∀ α, Matrix (Tab (lam α)) ι ℚ) (α : 𝒜) :
    extQ F (filLE X R α) = filLE (extQ F X) R α := by
  ext x
  simp only [mem_extQ_iff_dual, mem_filLE, map_ratCast_self, mulVec_eq_zero_iff_dual (x := x), forall_and]
  exact and_congr_right' ⟨fun h β hβ φ => h φ β hβ, fun h φ β hβ => h β hβ φ⟩

theorem extQ_filLT (X : Submodule ℚ (ι → ℚ)) (R : ∀ α, Matrix (Tab (lam α)) ι ℚ) (α : 𝒜) :
    extQ F (filLT X R α) = filLT (extQ F X) R α := by
  rw [filLT, filLT, extQ_inf, extQ_filLE, map_ratCast_self, extQ_ker]

section WeylFil

variable [DecidableEq ι] {τ : Type} [Fintype τ] [DecidableEq τ] {d : τ → ℕ}

namespace IsWeylFil

variable {ρ : Rep δ ι} {e : Word δ d ≃ ι} {X : Submodule ℚ (ι → ℚ)} {R : ∀ α, Matrix (Tab (lam α)) ι ℚ}
  {π : ∀ α, Matrix (Tab (lam α)) ι ℤ} (h : IsWeylFil ρ e X lam R π)
include h

theorem isEquivariant (F : Type*) [Field F] (α : 𝒜) :
    IsEquivariant ρ (tabRep (lam α)) ((π α).map (Int.cast : ℤ → F)) :=
  ElemIn.isEquivariant (e' := .refl _) (h.elementary α) h.reindex (.refl _) F

/-- (Integrality) after an extension of scalars. -/
theorem agree_ext (α : 𝒜) {x : ι → F} (hx : x ∈ filLE (extQ F X) R α) :
    (π α).map Int.cast *ᵥ x = (R α).map Rat.cast *ᵥ x := by
  rw [← extQ_filLE, mem_extQ_iff_dual] at hx
  have cast : (π α).map (Int.cast : ℤ → F) = ((π α).map (Int.cast : ℤ → ℚ)).map Rat.cast := by ext; simp
  simp only [eq_iff_dual (F := F), cast, comp_ratCast_mulVec, map_ratCast_self]
  exact fun φ => h.agree α _ (hx φ)

/-- (Decomposition) after an extension of scalars: no vector other than 0 is annihilated by all `R_α`. -/
theorem eq_zero {x : ι → F} (hx : x ∈ extQ F X) (h0 : ∀ α, (R α).map Rat.cast *ᵥ x = 0) : x = 0 :=
  eq_iff_dual.2 fun φ => ((h.existsUnique 0 fun _ => zero_mem _).unique
    ⟨mem_extQ_iff_dual.1 hx φ, fun α => mulVec_eq_zero_iff_dual.1 (h0 α) φ⟩ ⟨zero_mem _, fun _ => mulVec_zero _⟩).trans
    (funext fun _ => (map_zero φ).symm)

/-- `R_α` maps `X_(≤ α)` onto `V_λ(α)`. -/
theorem map_filLE (α : 𝒜) :
    (extQ F (filLE X R α)).map ((R α).map (Rat.cast : ℚ → F)).mulVecLin = V (lam α) F := by
  rw [← extQ_map, V, ← extQ_VW]
  refine congrArg _ (le_antisymm (Submodule.map_le_iff_le_comap.2 fun x _ => projOf_mul_eq_iff.1 (h.hom α).2.2 x)
    fun y hy => ?_)
  obtain ⟨x, ⟨hx, e⟩, -⟩ := h.existsUnique (Pi.single α y) fun β => by
    obtain rfl | hβ := eq_or_ne β α
    · simpa using hy
    · simp [hβ]
  exact ⟨x, mem_filLE.2 ⟨hx, fun β hβ => (e β).trans (Pi.single_eq_of_ne hβ.ne' _)⟩, (e α).trans (Pi.single_eq_same ..)⟩

end IsWeylFil

end WeylFil

variable {ν ν' : Shape δ}

theorem IsElementary.isEquivariant_pair {μ : Shape δ} {π : Matrix (Tab μ) (Tab ν × Tab ν') ℤ}
    (h : IsElementary δ (Sum.elim ν.len ν'.len) μ.len (π.submatrix id (Word.sumEquiv _ _))) :
    IsEquivariant (pairRep ν ν') (tabRep μ) (π.map (Int.cast : ℤ → ℚ)) :=
  ElemIn.isEquivariant (e' := .refl _) h reindex_sumEquiv (.refl _) ℚ

theorem IsElementary.restrictProj_mem {μ : Shape δ} {π : Matrix (Tab μ) (Tab ν × Tab ν') ℤ}
    (h : IsElementary δ (Sum.elim ν.len ν'.len) μ.len (π.submatrix id (Word.sumEquiv _ _))) :
    restrictProj ν ν' π ∈ HomTo (pairRep ν ν') (VV ν ν' ℚ) μ := by
  rw [restrictProj, ← projOf_VV]
  exact Hom.proj h.isEquivariant_pair invariant_VV invariant_VW

variable {R : ∀ α, Matrix (Tab (lam α)) (Tab ν × Tab ν') ℚ} {π : ∀ α, Matrix (Tab (lam α)) (Tab ν × Tab ν') ℤ}

namespace DecompHyp

variable (h : DecompHyp ν ν' lam R π)
include h

omit h in
/-- PAPER. Proposition 20.6: `Π_α` is the rational number with `R_α R_α* = Π_α`, by (Isotypic components). -/
theorem mul_transpose (h : DecompHyp ν ν' lam R π) (α : 𝒜) :
    R α * (R α)ᵀ = pieceNorm R α • pr (lam α) := HomTo.mul_transpose (h.hom α) (h.hom α)

/-- Proof of 20.6, Step 1: `|x|² = ⟨R_α R_α* y, y⟩ = Π_α |y|²` for `x = R_α* y`. -/
private theorem sq_transpose_mulVec {α : 𝒜} {y : Tab (lam α) → ℚ} (hy : y ∈ V (lam α) ℚ) :
    (R α)ᵀ *ᵥ y ⬝ᵥ (R α)ᵀ *ᵥ y = pieceNorm R α * (y ⬝ᵥ y) := by
  conv_lhs => lhs; rw [mulVec_transpose]
  rw [← dotProduct_mulVec, mulVec_mulVec, h.mul_transpose, smul_mulVec, pr, projOf_mulVec hy, dotProduct_smul,
    smul_eq_mul]

/-- Proposition 20.6 (c): `Π_α > 0`. -/
theorem pieceNorm_pos (α : 𝒜) : 0 < pieceNorm R α := by
  obtain ⟨y, adjoint_ne_zero⟩ : ∃ y, (R α)ᵀ *ᵥ y ≠ 0 := by_contra fun h0 => h.ne_zero α (transpose_eq_zero.1
    (ext_iff_mulVec.2 fun y => (not_not.1 (not_exists.1 h0 y)).trans (zero_mulVec y).symm))
  rw [← (Hom.transpose (h.hom α)).2.1, ← mulVec_mulVec] at adjoint_ne_zero
  have h0 {σ : Type} [Fintype σ] (x : σ → ℚ) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact pos_of_mul_pos_left (((h0 _).lt_of_ne' (mt dotProduct_self_eq_zero.1 adjoint_ne_zero)).trans_eq
    (h.sq_transpose_mulVec (projOf_mulVec_mem _ y))) (h0 _)

theorem proj_mul_transpose (α : 𝒜) : (pr ν ⊗ₖ pr ν') * (R α)ᵀ = (R α)ᵀ :=
  projOf_VV (ν := ν) ▸ (Hom.transpose (h.hom α)).2.2

/-- Proof of 20.6, Step 1: a vector that is orthogonal to all `I_α` is annihilated by all `R_α`, hence zero. -/
private theorem eq_zero_of_orthogonal {x : Tab ν × Tab ν' → ℚ} (hx : x ∈ VV ν ν' ℚ)
    (h0 : ∀ α, ∀ z ∈ piece ℚ R α, z ⬝ᵥ x = 0) : x = 0 :=
  h.eq_zero x hx fun α => dotProduct_self_eq_zero.1 <| by
    have := h0 α _ ⟨R α *ᵥ x, projOf_mul_eq_iff.1 (h.hom α).2.2 x, rfl⟩
    rwa [mulVecLin_apply, map_ratCast_self, mulVec_transpose, ← dotProduct_mulVec] at this

/-- Proof of 20.6, Step 1: the `I_α` span `X`. -/
private theorem le_iSup_piece : VV ν ν' ℚ ≤ ⨆ α, piece ℚ R α := fun x hx => by
  have hle : ⨆ α, piece ℚ R α ≤ VV ν ν' ℚ := iSup_le fun α => by
    rintro _ ⟨y, -, rfl⟩
    exact projOf_mul_eq_iff.1 (Hom.transpose (h.hom α)).2.2 y
  refine sub_eq_zero.1 (h.eq_zero_of_orthogonal (sub_mem hx (hle (projOf_mulVec_mem _ x))) fun α z hz => ?_) ▸
    projOf_mulVec_mem _ x
  rw [dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose, transpose_projOf,
    projOf_mulVec (Submodule.mem_iSup_of_mem α hz), sub_self]

/-- The orthogonal projections onto the `I_α` add up to the projection onto `V_ν ⊗ V_ν'`. -/
theorem sum_proj [Fintype 𝒜] : ∑ α, (pieceNorm R α)⁻¹ • ((R α)ᵀ * R α) = pr ν ⊗ₖ pr ν' := by
  have e : ∑ α, (pieceNorm R α)⁻¹ • ((R α)ᵀ * R α) =
      (∑ α, (pieceNorm R α)⁻¹ • ((R α)ᵀ * R α)) * projOf (VV ν ν' ℚ) := by
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_assoc, (h.hom _).2.1]
  rw [e, ← projOf_VV]
  refine .trans (mul_projOf_eq_iff.2 fun x hx => ?_) (Matrix.one_mul _)
  refine (iSup_le fun β => ?_ : _ ≤ LinearMap.eqLocus (mulVecLin _) (mulVecLin _)) (h.le_iSup_piece hx)
  rintro _ ⟨y, hy, rfl⟩
  change _ *ᵥ (R β)ᵀ *ᵥ y = 1 *ᵥ (R β)ᵀ *ᵥ y
  rw [one_mulVec, mulVec_mulVec, Matrix.sum_mul, Fintype.sum_eq_single β fun α hα => by
    rw [Matrix.smul_mul, Matrix.mul_assoc, h.orth _ _ hα, Matrix.mul_zero, smul_zero],
    Matrix.smul_mul, Matrix.mul_assoc, h.mul_transpose, Matrix.mul_smul, inv_smul_smul₀ (h.pieceNorm_pos β).ne',
    ← mulVec_mulVec, pr, projOf_mulVec hy]

/-- A vector of `V_ν ⊗ V_ν'` is the sum of its components in the `I_α`. -/
theorem sum_mulVec [Fintype 𝒜] {x : Tab ν × Tab ν' → F} (hx : x ∈ VV ν ν' F) :
    ∑ α, (pieceNorm R α : F)⁻¹ • (R α)ᵀ.map Rat.cast *ᵥ (R α).map Rat.cast *ᵥ x = x := by
  rw [← extQ_VV, mem_extQ_iff, projOf_VV, ← h.sum_proj] at hx
  refine Eq.trans ?_ hx
  simp only [mulVec_mulVec, ← Rat.coe_castHom, ← Matrix.map_mul, ← smul_mulVec, ← Matrix.sum_mulVec]
  congr 1
  ext
  simp [Matrix.sum_apply]

/-- Proof of 20.6, Step 2: `π_α = R_α` on `I_α'` for `α' ≤ α`. The maps `R_α''` with `α'' > α` vanish on `I_α'`, so that
`pr ∘ π_α = R_α` there by (iii); and `π_α(I_α') ⊆ V_λ(α)` by (20.1) and (ii). -/
theorem natural_mul_transpose {α α' : 𝒜} (hle : α' ≤ α) : (π α).map Int.cast * (R α')ᵀ = R α * (R α')ᵀ := by
  have projected : (restrictProj ν ν' (π α) - R α) * (R α')ᵀ = 0 := by
    refine (Submodule.span_le (p := LinearMap.ker (mulRightLinearMap _ ℚ (R α')ᵀ))).2 ?_ (h.triangular α)
    rintro _ ⟨β, hβ, e, rfl⟩
    exact congrArg (·.submatrix (Tab.cast e) id) (h.orth β α' (hle.trans_lt hβ).ne')
  rw [Matrix.sub_mul, sub_eq_zero, restrictProj, Matrix.mul_assoc, h.proj_mul_transpose, Matrix.mul_assoc] at projected
  refine (projOf_mul_eq_iff.2 fun y => ?_).symm.trans projected
  rw [← (Hom.transpose (h.hom α')).2.1, ← Matrix.mul_assoc, ← mulVec_mulVec]
  exact ((h.elementary α).isEquivariant_pair.mul (h.hom α').1.transpose).mulVec_mem_V
    (fun hlt => (h.lt_of_lt _ _ hlt).not_ge hle) (projOf_mulVec_mem _ y)

theorem mulVec_mem_V (α : 𝒜) (x : Tab ν × Tab ν' → F) : (R α).map Rat.cast *ᵥ x ∈ V (lam α) F :=
  extQ_VW.le (Hom.mulVec_mem (h.hom α) x)

theorem piece_le (α : 𝒜) : piece F R α ≤ VV ν ν' F := by
  rintro _ ⟨y, -, rfl⟩
  exact extQ_VV (F := F) ▸ Hom.mulVec_mem (Hom.transpose (h.hom α)) y

/-- Proposition 20.6 (b): `X` is the sum of the `I_α`. -/
theorem iSup_piece [Fintype 𝒜] : ⨆ α, piece F R α = VV ν ν' F :=
  le_antisymm (iSup_le h.piece_le) fun x hx => h.sum_mulVec hx ▸ sum_mem fun α _ =>
    Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem α ⟨_, h.mulVec_mem_V α x, rfl⟩)

/-- Proposition 20.6 (c): `R_α` vanishes on `I_α'` for `α' ≠ α`. -/
theorem mulVec_eq_zero {α α' : 𝒜} (hne : α ≠ α') {x : Tab ν × Tab ν' → F} (hx : x ∈ piece F R α') :
    (R α).map Rat.cast *ᵥ x = 0 := by
  obtain ⟨y, -, rfl⟩ := hx
  rw [mulVecLin_apply, mulVec_mulVec, ← Rat.coe_castHom, ← Matrix.map_mul, h.orth _ _ hne,
    Matrix.map_zero _ (map_zero _), zero_mulVec]

/-- Proposition 20.6 (b): `X_(≤ α)` is the sum of the `I_α'` with `α' ≤ α`. -/
theorem filLE_eq [Fintype 𝒜] (α : 𝒜) : filLE (VV ν ν' F) R α = ⨆ α' ≤ α, piece F R α' := by
  refine le_antisymm (fun x hx => ?_) (iSup₂_le fun β hβ x hx =>
    mem_filLE.2 ⟨h.piece_le β hx, fun β' hβ' => h.mulVec_eq_zero (hβ.trans_lt hβ').ne' hx⟩)
  obtain ⟨hx, h0⟩ := mem_filLE.1 hx
  refine h.sum_mulVec hx ▸ sum_mem fun β _ => Submodule.smul_mem _ _ ?_
  rcases le_or_gt β α with hle | hlt
  · exact Submodule.mem_iSup_of_mem β (Submodule.mem_iSup_of_mem hle ⟨_, h.mulVec_mem_V β x, rfl⟩)
  · rw [h0 β hlt, mulVec_zero]
    exact zero_mem _

omit h in
/-- PAPER. Proposition 20.6, item (a). (Integrality) follows from Step 2 with part (b). -/
theorem isWeylFil (h : DecompHyp ν ν' lam R π) [Fintype 𝒜] :
    IsWeylFil (pairRep ν ν') (Word.sumEquiv ν.len ν'.len) (VV ν ν' ℚ) lam R π := by
  refine ⟨reindex_sumEquiv, invariant_VV, h.hom, h.elementary, fun y hy => existsUnique_of_exists_of_unique
    ⟨∑ α, (pieceNorm R α)⁻¹ • (R α)ᵀ *ᵥ y α, sum_mem fun α _ => ?_, fun β => ?_⟩ fun x x' hx hx' => ?_,
      fun α x hx => ?_⟩
  · exact Submodule.smul_mem _ _ (projOf_mul_eq_iff.1 (Hom.transpose (h.hom α)).2.2 _)
  · rw [mulVec_sum, Fintype.sum_eq_single β fun α hα => by
      rw [mulVec_smul, mulVec_mulVec, h.orth _ _ hα.symm, zero_mulVec, smul_zero],
      mulVec_smul, mulVec_mulVec, h.mul_transpose, smul_mulVec, inv_smul_smul₀ (h.pieceNorm_pos β).ne']
    exact projOf_mulVec (hy β)
  · exact sub_eq_zero.1 (h.eq_zero _ (sub_mem hx.1 hx'.1) fun α => by rw [mulVec_sub, hx.2, hx'.2, sub_self])
  · refine (iSup₂_le fun β hle => ?_ : _ ≤ LinearMap.eqLocus (mulVecLin _) (mulVecLin _)) ((h.filLE_eq α).le hx)
    rintro _ ⟨y, -, rfl⟩
    change _ *ᵥ (R β)ᵀ *ᵥ y = R α *ᵥ (R β)ᵀ *ᵥ y
    rw [mulVec_mulVec, mulVec_mulVec, h.natural_mul_transpose hle]

/-- Proof of 20.6, Step 1: `R_α x = Π_α y` for `x = R_α* y`. -/
theorem mulVec_transpose_mulVec {α : 𝒜} {y : Tab (lam α) → F} (hy : y ∈ V (lam α) F) :
    (R α).map Rat.cast *ᵥ (R α)ᵀ.map Rat.cast *ᵥ y = (pieceNorm R α : F) • y := by
  conv_rhs => rw [← mem_V_iff.1 hy, ← smul_mulVec]
  rw [mulVec_mulVec, ← Rat.coe_castHom, ← Matrix.map_mul, h.mul_transpose]
  congr 1
  ext
  simp

/-- On `I_α` the map `R_α* R_α` is the scalar `Π_α`. -/
theorem transpose_mulVec_mulVec {α : 𝒜} {x : Tab ν × Tab ν' → F} (hx : x ∈ piece F R α) :
    (R α)ᵀ.map Rat.cast *ᵥ (R α).map Rat.cast *ᵥ x = (pieceNorm R α : F) • x := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [mulVecLin_apply, h.mulVec_transpose_mulVec hy, mulVec_smul]

/-- Proof of 20.6, Step 1: `R_α` maps `I_α` onto `V_λ(α)`. -/
theorem map_piece (α : 𝒜) : (piece F R α).map ((R α).map (Rat.cast : ℚ → F)).mulVecLin = V (lam α) F := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x _ => h.mulVec_mem_V α x) fun y hy => ?_
  have hy' := Submodule.smul_mem _ (pieceNorm R α : F)⁻¹ hy
  exact ⟨_, ⟨_, hy', rfl⟩, (h.mulVec_transpose_mulVec hy').trans
    (smul_inv_smul₀ (Rat.cast_ne_zero.2 (h.pieceNorm_pos α).ne') y)⟩

/-- Proposition 20.6 (b): the sum of the `I_α` is direct. -/
theorem iSupIndep_piece : iSupIndep (piece F R) := by
  refine iSupIndep_def.2 fun α => Submodule.disjoint_def.2 fun x hx hx' => ?_
  have h0 := (iSup₂_le fun β hβ y hy => h.mulVec_eq_zero (Ne.symm hβ) hy :
    _ ≤ LinearMap.ker ((R α).map (Rat.cast : ℚ → F)).mulVecLin) hx'
  have e := h.transpose_mulVec_mulVec hx
  rw [show _ *ᵥ x = 0 from h0, mulVec_zero, eq_comm, smul_eq_zero_iff_right] at e
  exacts [e, Rat.cast_ne_zero.2 (h.pieceNorm_pos α).ne']

theorem invariant_piece (α : 𝒜) : (pairRep ν ν').Invariant (piece F R α) :=
  (h.hom α).1.transpose.map_ratCast.invariant_map invariant_VW

/-- Proposition 20.6 (b): the `I_α` are orthogonal to one another. -/
theorem orthogonal {α α' : 𝒜} (hne : α ≠ α') {x y : Tab ν × Tab ν' → F}
    (hx : x ∈ piece F R α) (hy : y ∈ piece F R α') : x ⬝ᵥ y = 0 := by
  obtain ⟨y, -, rfl⟩ := hy
  rw [mulVecLin_apply, transpose_map, dotProduct_mulVec, vecMul_transpose, h.mulVec_eq_zero hne.symm hx,
    zero_dotProduct]

/-- Proposition 20.6 (c): on `I_α` the map `R_α` multiplies the inner products by `Π_α`. -/
theorem mulVec_dotProduct_mulVec {α : 𝒜} (x : Tab ν × Tab ν' → F) {y : Tab ν × Tab ν' → F} (hy : y ∈ piece F R α) :
    ((R α).map Rat.cast *ᵥ x) ⬝ᵥ (R α).map Rat.cast *ᵥ y = (pieceNorm R α : F) * (x ⬝ᵥ y) := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, ← transpose_map, h.transpose_mulVec_mulVec hy, dotProduct_smul,
    smul_eq_mul]

/-- The `R_α` with `λ(α) = μ` span the equivariant maps to `V_μ`. -/
theorem hom_eq_span [Fintype 𝒜] (μ : Shape δ) : HomTo (pairRep ν ν') (VV ν ν' ℚ) μ =
    Submodule.span ℚ {A | ∃ α, ∃ e : μ = lam α, A = (R α).submatrix (Tab.cast e) id} := by
  refine le_antisymm (fun A hA => ?_) (Submodule.span_le.2 ?_)
  · rw [← hA.2.1, projOf_VV, ← h.sum_proj, Matrix.mul_sum]
    refine sum_mem fun α _ => ?_
    rw [Matrix.mul_smul, ← Matrix.mul_assoc]
    refine Submodule.smul_mem _ _ ?_
    by_cases e : lam α = μ
    · subst e
      rw [HomTo.mul_transpose hA (h.hom α), Matrix.smul_mul, pr, (h.hom α).2.2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl, rfl⟩)
    · rw [HomTo.mul_transpose_of_ne hA (h.hom α) e, Matrix.zero_mul]
      exact zero_mem _
  · rintro _ ⟨α, rfl, rfl⟩
    exact h.hom α

theorem sum_dimV [Fintype 𝒜] : ∑ α, dimV (lam α) = dimV ν * dimV ν' := by
  have e := congrArg trace h.sum_proj
  simp only [trace_sum, trace_smul, trace_mul_comm (R _)ᵀ, h.mul_transpose, inv_smul_smul₀ (h.pieceNorm_pos _).ne',
    trace_kronecker, pr, trace_projOf] at e
  exact_mod_cast e

end DecompHyp

end Decomp

end QL
