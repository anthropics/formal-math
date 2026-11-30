/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Weyl.Word
import QL.LinAlg.Tensor.Exterior
import QL.P01.Shape.Dominance
public import QLStatement.P01.Lemmas.Three.Filtration

/-! # The spaces `𝒯_ν` and `V_ν`; tableaux (Sections 15.2, 20.1, 20.3) -/

public section

namespace QL

/-! ## The spaces `𝒯_ν` and `V_ν` of a shape (Definition 15.10, Section 20.1) -/

section Tab

open Matrix

open scoped Kronecker

variable {δ : ℕ} {R : Type*} [CommRing R] {F : Type*} [Field F]

theorem Shape.card_lt_len (ν : Shape δ) (a : Fin δ) : Finset.card {i | a.1 < ν.len i} = ν a :=
  (card_rev _ (a.1 < ν.colLen ·)).trans ((ν.card_lt_colLen le_rfl a).trans (ν.row_coe a))

theorem Shape.sum_len_eq_size (ν : Shape δ) : ∑ i, ν.len i = ν.size := by
  rw [ν.size_eq_sum_colLen le_rfl, ← Fin.sum_univ_eq_sum_range]
  exact Equiv.sum_comp Fin.revPerm fun i : Fin ν.cols => ν.colLen i

variable {ν ν' : Shape δ}

theorem Shape.rank_pos (h : ν ≠ 0) : 0 < δ :=
  δ.pos_of_ne_zero (by rintro rfl; exact h (DFunLike.ext _ _ isEmptyElim))

theorem wt_top (ν : Shape δ) : (top ν).wt = ν := by
  ext a
  rw [← ν.card_lt_len, Finset.card_filter]
  simp only [Word.wt, Finset.sum_apply, indicatorVector, top, headWord, mem_head]

/-- (20.1): all weights of `𝒯_ν` are at most `ν`. -/
theorem Tab.dom_wt (A : Tab ν) : Dom A.wt ν := wt_top ν ▸ Word.dom_wt ν.len_le A

/-- (20.1): `𝒯_ν[ν]` is spanned by `𝗉_ν`. -/
theorem Tab.eq_top {A : Tab ν} (h : A.wt = ν) : A = top ν := Word.eq_headWord ν.len_le (h.trans (wt_top ν).symm)

/-- (20.1): the vectors of weight `ν` in `𝒯_ν` are the multiples of `𝗉_ν`. -/
theorem eq_smul_hw {x : Tab ν → F} (hx : x ∈ (tabRep ν).weightSpace F ν) : x = x (top ν) • hw ν F := by
  ext A
  by_cases hA : A = top ν
  · simp [hw, hA]
  · simp [hw, hA, hx A fun h => hA (Tab.eq_top h)]

/-- PAPER. After Fact 20.2: `wordVal ν.len γ` is `γ 𝗉_ν`. -/
theorem wordVal_eq_mulVec_hw (γ : Matrix (Fin δ) (Fin δ) R) : wordVal ν.len γ = wordMat ν.len γ *ᵥ hw ν R := by
  ext A
  rw [wordVal_apply ν.len_le, hw, mulVec_single_one]
  rfl

theorem wordVal_one_eq_hw : wordVal ν.len (1 : Matrix (Fin δ) (Fin δ) R) = hw ν R := wordVal_one _

/-- Fact 20.2 (Irreducibility): `𝗉_ν` lies in `V_ν`. -/
theorem hw_mem_V : hw ν F ∈ V ν F :=
  Submodule.subset_span ⟨1, 1, isUnit_one, by rw [one_smul, wordVal_one_eq_hw]⟩

/-- Fact 20.2 (Irreducibility): `𝗉_ν` is a highest weight vector of weight `ν`. -/
theorem isHighest_hw : (tabRep ν).IsHighest ν (hw ν F) := by
  refine ⟨fun h => by simpa [hw] using congrFun h (top ν),
    fun A hA => Pi.single_eq_of_ne (fun e => hA (by rw [e]; exact wt_top ν)) _, fun n hn => ?_⟩
  rw [mat_wordRep, ← wordVal_eq_mulVec_hw, ← Matrix.one_mul n, wordVal_mul_upperUni _ hn, wordVal_one_eq_hw]

theorem pr_transpose (ν : Shape δ) : (pr ν)ᵀ = pr ν := transpose_projOf _

theorem pr_mul_self (ν : Shape δ) : pr ν * pr ν = pr ν := projOf_mul_self _

theorem isEquivariant_pr (ν : Shape δ) : IsEquivariant (tabRep ν) (tabRep ν) (pr ν) :=
  invariant_VW.isEquivariant_projOf

theorem mem_V_iff [CharZero F] {x : Tab ν → F} : x ∈ V ν F ↔ (pr ν).map Rat.cast *ᵥ x = x := by
  rw [V, ← extQ_VW, mem_extQ_iff, pr]

theorem comp_mem_V [CharZero F] {K : Type*} [Field K] [CharZero K] (φ : F →+* K) {x : Tab ν → F} (hx : x ∈ V ν F) :
    φ ∘ x ∈ V ν K :=
  mem_V_iff.2 (by rw [← comp_ratCast_mulVec, mem_V_iff.1 hx])

theorem pr_mulVec_hw : pr ν *ᵥ hw ν ℚ = hw ν ℚ := projOf_mulVec hw_mem_V

theorem pr_top_top : pr ν (top ν) (top ν) = 1 := by
  simpa [hw] using congrFun (pr_mulVec_hw (ν := ν)) (top ν)

/-- PAPER. Fact 20.2: the dimension of `V_ν(F)` does not depend on `F`. -/
theorem finrank_V [CharZero F] : Module.finrank F (V ν F) = dimV ν := by
  rw [V, ← extQ_VW, finrank_extQ, dimV]

/-- PAPER. With Fact 20.2: `V_ν ≠ 0`. -/
@[sign] theorem dimV_pos (ν : Shape δ) : 0 < dimV ν :=
  Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, hw_mem_V⟩, fun h => isHighest_hw.ne_zero (congrArg Subtype.val h)⟩

/-- PAPER. After Fact 20.2: the flag vectors of shape `ν` are the multiples of the vectors `γ 𝗉_ν`. -/
theorem isFlagTensor_iff {y : Tab ν → F} : IsFlagTensor ν.len y ↔
    ∃ (z : F) (γ : Matrix (Fin δ) (Fin δ) F), IsUnit γ ∧ y = z • (tabRep ν).mat γ *ᵥ hw ν F := by
  simp only [IsFlagTensor, wordVal_eq_mulVec_hw, mat_wordRep]

private theorem eq_top_smul_ω {m : ℕ} (A : Tab (m • Shape.ω δ δ)) : A = top _ := Word.ext fun i =>
  have h := Shape.len_smul_ω le_rfl i
  ((A i).cast h).coe_eq_univ.trans ((top _ i).cast h).coe_eq_univ.symm

/-- After Definition 15.10: `L_(m,δ) = (∧^δ U)^(⊗ m)`. -/
theorem V_smul_ω_top (m : ℕ) : V (m • Shape.ω δ δ) F = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  rw [eq_smul_hw (x := x) fun A hA => (hA (by rw [eq_top_smul_ω A]; exact wt_top _)).elim]
  exact Submodule.smul_mem _ _ hw_mem_V

/-- After Definition 15.10: `L_(m,δ)` has rank one, and so has `L_0`. -/
theorem dimV_smul_ω_top (m : ℕ) : dimV (m • Shape.ω δ δ) = 1 := by
  rw [dimV, V_smul_ω_top, finrank_top, Module.finrank_fintype_fun_eq_card]
  exact Fintype.card_eq_one_iff.2 ⟨_, eq_top_smul_ω⟩

/-- PAPER. In Definition 20.1: it is a polynomial representation of `GL_δ`, over every field that contains `ℚ`. -/
theorem IsTensorRep.polynomial {κ : Type} [Fintype κ] [DecidableEq κ] {σ : κ → Type} [∀ k, Fintype (σ k)]
    [∀ k, DecidableEq (σ k)] [CharZero F] {μ : ∀ k, σ k → Shape δ} {X} (h : IsTensorRep μ X) :
    (tensorRep μ).Invariant (extQ F X) ∧ ∀ p q, ∃ P : MvPolynomial (Fin δ × Fin δ) ℤ,
      ∀ γ : Matrix (Fin δ) (Fin δ) F, (tensorRep μ).mat γ p q = MvPolynomial.aeval (fun a => γ a.1 a.2) P :=
  ⟨Rep.Invariant.extQ h, fun p q => ⟨(tensorRep μ).coef p q, fun _ => rfl⟩⟩

theorem Tab.cast_rfl : Tab.cast (rfl : ν = ν) = Equiv.refl _ := rfl

theorem Tab.card_col (A : Tab ν) (k : ℕ) : (A.col k).card = ν.colLen k := by
  rw [Tab.col]
  split_ifs with h
  · rw [IndexSubset.card, Shape.len, Fin.rev_rev]
  · exact (Shape.colLen_eq_zero.2 (not_lt.1 h)).symm

theorem Tab.ext_col {A B : Tab ν} (h : ∀ k, A.col k = B.col k) : A = B := by
  refine Word.ext fun i => ?_
  obtain ⟨i, rfl⟩ := Fin.rev_surjective i
  simpa only [Tab.col, i.2, dite_true] using h i

theorem Tab.mem_col_top {k : ℕ} {a : Fin δ} : a ∈ (top ν).col k ↔ k < ν a := by
  rw [Tab.col]
  split_ifs with h
  · rw [top, headWord, mem_head, Shape.len, Fin.rev_rev, Shape.lt_colLen_iff, Shape.row_coe]
  · exact iff_of_false (Finset.notMem_empty a) fun h' => h (h'.trans_le (ν.le_cols a))

/-- The columns from left to right, with empty columns up to the number `n`. -/
@[expose]
def Shape.padMatching (ν : Shape δ) {n : ℕ} (hn : ν.cols ≤ n) : Matching ν.len fun k : Fin n => ν.colLen k where
  equiv :=
    { toFun i := ⟨i.1.rev.castLE hn, i.2⟩
      invFun k := ⟨Fin.rev ⟨k.1, Shape.colLen_pos.1 (Nat.pos_of_ne_zero k.2)⟩, (ν.len_pos _).ne'⟩
      left_inv i := Subtype.ext (Fin.rev_rev _)
      right_inv k := Subtype.ext (Fin.ext (by simp)) }
  len_eq _ := rfl

theorem Shape.padMatching_word (ν : Shape δ) {n : ℕ} (hn : ν.cols ≤ n) (A : Tab ν) (k : Fin n) :
    ((ν.padMatching hn).word δ A k).1 = A.col k := by
  have h := Shape.colLen_eq_zero (ν := ν) (k := k)
  rw [Tab.col]
  change Subtype.val (dite (ν.colLen k = 0) _ _) = _
  split_ifs <;> first | rfl | omega

theorem reindex_addEquiv (ν ν' : Shape δ) :
    (tabRep (ν + ν')).Reindex ((tabRep ν).kron (tabRep ν')) (Tab.addEquiv ν ν') :=
  (Matching.reindex _).symm.trans reindex_sumEquiv

/-- A flag vector of shape `ν + ν'` is the product of flag vectors that are formed from the same basis. -/
theorem wordVal_add (x : Matrix (Fin δ) (Fin δ) R) :
    wordVal (ν + ν').len x = tensorOfTwo (wordVal ν.len x) (wordVal ν'.len x) ∘ Tab.addEquiv ν ν' := by
  ext A
  obtain ⟨B, rfl⟩ := (((ν + ν').matching _ (ν.card_sum_len ν')).word δ).surjective A
  rw [Matching.wordVal_word, Function.comp_apply, Tab.addEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact Fintype.prod_sum_type _

theorem invariant_VV : (pairRep ν ν').Invariant (VV ν ν' F) := invariant_VW.tensorSpan invariant_VW

theorem projOf_VV : projOf (VV ν ν' ℚ) = pr ν ⊗ₖ pr ν' := projOf_tensorSpan _ _

theorem extQ_VV [CharZero F] : extQ F (VV ν ν' ℚ) = VV ν ν' F := by
  rw [VV, extQ_tensorSpan, extQ_VW, extQ_VW, VV]

theorem comp_addEquiv_symm_mem_VV {y : Tab (ν + ν') → F} (hy : y ∈ V (ν + ν') F) :
    y ∘ (Tab.addEquiv ν ν').symm ∈ VV ν ν' F := by
  refine (Submodule.span_le (p := (VV ν ν' F).comap (LinearMap.funLeft F F (Tab.addEquiv ν ν').symm))).2 ?_ hy
  rintro _ ⟨z, x, hx, rfl⟩
  refine Submodule.smul_mem _ z (Submodule.subset_span ⟨_, Submodule.subset_span ⟨1, x, hx, (one_smul _ _).symm⟩, _,
    Submodule.subset_span ⟨1, x, hx, (one_smul _ _).symm⟩, funext fun p => ?_⟩)
  rw [LinearMap.funLeft_apply, wordVal_add, Function.comp_apply, Equiv.apply_symm_apply]

/-- Proof of 20.16 (a): the weights of `𝒯_ν ⊗ 𝒯_ν' = 𝒯_(ν+ν')` are at most `ν + ν'`, by (20.1). -/
theorem dom_wt_pairRep (p : Tab ν × Tab ν') : Dom ((pairRep ν ν').wt p) ⇑(ν + ν') :=
  (reindex_addEquiv ν ν').symm.wt p ▸ Tab.dom_wt ((Tab.addEquiv ν ν').symm p)

end Tab

/-! ## Semistandard and `ν`-dominant tableaux; orders (Definition 20.7)

The definitions are made for any sequence `c` of column lengths, from right to left; a shape `ν` has `c = ν.len`. -/

section Tableau

open Finset

variable {δ l : ℕ} {c : Fin l → ℕ}

/-- The `k`-th element of `S` (from 0) is below `g` if and only if more than `k` elements of `S` are. -/
theorem orderEmbOfFin_lt_iff {S : Finset (Fin δ)} {n g : ℕ} (h : #S = n) (k : Fin n) :
    (S.orderEmbOfFin h k).1 < g ↔ k.1 < psum (indicatorVector S) g := by
  rw [← Fin.lt_card_filter_univ_iff_apply_of_imp (fun k => (S.orderEmbOfFin h k).1 < g)
    fun i j hij => (Fin.le_def.1 ((S.orderEmbOfFin h).monotone hij)).trans_lt, psum_eps]
  conv_rhs => rw [← S.map_orderEmbOfFin_univ h, filter_map, card_map]
  rfl

theorem colLE_iff_psum {A' A : Finset (Fin δ)} :
    ColLE A' A ↔ ∀ g, psum (indicatorVector A) g ≤ psum (indicatorVector A') g := by
  refine ⟨fun ⟨h, H⟩ g => le_of_forall_lt fun k hk => ?_, fun H => ⟨?_, fun k => ?_⟩⟩
  · have hk' : k < #A := hk.trans_le (by rw [psum_eps]; exact card_filter_le _ _)
    exact (orderEmbOfFin_lt_iff rfl (Fin.castLE h ⟨k, hk'⟩)).1
      ((Fin.le_def.1 (H _)).trans_lt ((orderEmbOfFin_lt_iff rfl ⟨k, hk'⟩).2 hk))
  · simpa [psum_eps] using H δ
  · exact Nat.le_of_lt_succ ((orderEmbOfFin_lt_iff _ _).2
      (((orderEmbOfFin_lt_iff rfl k).1 (Nat.lt_succ_self _)).trans_le (H _)))

theorem ColLE.refl (A : Finset (Fin δ)) : ColLE A A := ⟨le_rfl, fun _ => le_rfl⟩

theorem ColLE.trans {A B C : Finset (Fin δ)} (h : ColLE A B) (h' : ColLE B C) : ColLE A C :=
  colLE_iff_psum.2 fun g => (colLE_iff_psum.1 h' g).trans (colLE_iff_psum.1 h g)

/-- After Definition 20.7: the lexicographic order refines the dominance order. -/
theorem Dom.toLex_le {x y : Fin δ → ℕ} (h : Dom x y) : toLex x ≤ toLex y := by
  by_contra hlt
  obtain ⟨i, he, hi⟩ := not_le.1 hlt
  have dom := h.1 (i + 1)
  have e : psum y i = psum x i := sum_congr rfl fun j hj => he j (by simpa using hj)
  rw [psum_succ, psum_succ, e, extendByZero_fin, extendByZero_fin] at dom
  exact absurd hi (not_lt.2 (Nat.le_of_add_le_add_left dom))

theorem Dom.of_add_left {x y z : Fin δ → ℕ} (h : Dom (z + x) (z + y)) : Dom x y :=
  ⟨fun g => by simpa [psum_add] using h.1 g, by simpa [psum_add] using h.2⟩

namespace Word

theorem Semistandard.colLE {A : Word δ c} (h : A.Semistandard) (hc : Monotone c) {i j : Fin l} (hij : i ≤ j) :
    ColLE (A j).1 (A i).1 := by
  rw [semistandard_iff_colLE hc] at h
  obtain ⟨j, hj⟩ := j
  induction j, (show i.1 ≤ j from hij) using Nat.le_induction with
  | base => exact ColLE.refl _
  | succ j _ ih => exact (h ⟨j, by omega⟩ _ rfl).trans (ih (by omega) ‹_›)

@[simp] theorem pwt_zero (A : Word δ c) : A.pwt 0 = 0 := by simp [pwt]

theorem pwt_succ (A : Word δ c) (i : Fin l) : A.pwt (i + 1) = A.pwt i + indicatorVector (A i).1 := by
  rw [pwt, pwt, add_comm _ (indicatorVector _), ← sum_insert (f := fun j => indicatorVector (A j).1) (by simp)]
  congr 1
  ext j
  simp [Fin.ext_iff]
  omega

theorem pwt_succ_tail {c : Fin (l + 1) → ℕ} (A : Word δ c) (i : ℕ) :
    A.pwt (i + 1) = indicatorVector (A 0).1 + pwt (c := Fin.tail c) (fun j => A j.succ) i := by
  simp [pwt, sum_filter, Fin.sum_univ_succ]

/-- PAPER. Definition 20.7 (b): `A.key < B.key` is `A ⊏ B`; for the first `i` with `A_i ≠ B_i` the vector `ε_(A_i)` is
smaller than `ε_(B_i)` in the lexicographic order. -/
theorem key_lt_iff {A B : Word δ c} :
    A.key < B.key ↔ ∃ i, (∀ j < i, A j = B j) ∧ toLex (indicatorVector (A i).1) < toLex (indicatorVector (B i).1) :=
  exists_congr fun _ => and_congr_left' (forall₂_congr fun _ _ =>
    ⟨fun h => Subtype.ext (eps_injective (toLex.injective h)),
      fun h => congrArg (fun S => toLex (indicatorVector (Subtype.val S))) h⟩)

/-- After Definition 20.7: the order `⊑` refines `⪯`. -/
theorem Prec.key_le {A B : Word δ c} (h : A.Prec B) : A.key ≤ B.key := by
  by_contra hlt
  obtain ⟨i, he, hi⟩ := key_lt_iff.1 (not_le.1 hlt)
  have dom := h.2 (i + 1)
  have e : B.pwt i = A.pwt i := sum_congr rfl fun j hj => by rw [he j (by simpa using hj)]
  rw [pwt_succ, pwt_succ, e] at dom
  exact absurd hi (not_lt.2 dom.of_add_left.toLex_le)

theorem Prec.refl (A : Word δ c) : A.Prec A := ⟨rfl, fun _ => Dom.refl _⟩

theorem Prec.trans {A B C : Word δ c} (h : A.Prec B) (h' : B.Prec C) : A.Prec C :=
  ⟨h.1.trans h'.1, fun i => (h.2 i).trans (h'.2 i)⟩

end Word

theorem Shape.coe_addVec {μ : Shape δ} {x : Fin δ → ℕ} (h : Antitone (⇑μ + x)) : ⇑(μ.addVec x) = ⇑μ + x := by
  rw [addVec, dite_eq_left h]
  rfl

theorem Word.Dominant.tail {c : Fin (l + 1) → ℕ} {ν : Shape δ} {P : Word δ c} (h : P.Dominant ν) :
    Antitone (⇑ν + indicatorVector (P 0).1) ∧
      Word.Dominant (c := Fin.tail c) (ν.addVec (indicatorVector (P 0).1)) fun j => P j.succ := by
  have e (i) (hi : i ≤ l) := Word.pwt_succ_tail P i ▸ h.2 (i + 1) (by omega)
  have h0 : Antitone (⇑ν + indicatorVector (P 0).1) := by simpa [Word.pwt] using e 0 l.zero_le
  refine ⟨h0, fun i j hij => h.1 i.succ j.succ (by simpa using hij), fun i hi => ?_⟩
  rw [Shape.coe_addVec h0, add_assoc]
  exact e i hi

/-- The only `0`-dominant tableau is the one with the columns `[c_i]`. -/
theorem dominant_zero_iff {ν : Shape δ} {P : Tab ν} : Word.Dominant 0 P ↔ P = top ν := by
  constructor
  · intro h
    funext i
    induction i using WellFoundedLT.induction with | ind i ih =>
    have low (a b : Fin δ) (hab : b ≤ a) (ha : a ∈ (P i).1) : b ∈ (P i).1 := by
      by_contra hb
      have shape := h.2 (i + 1) i.2 hab
      have absent : P.pwt i b = 0 := by
        rw [Word.pwt, Finset.sum_apply]
        refine sum_eq_zero fun j hj => ite_eq_right fun hbj => hb ?_
        have hj : j < i := by simpa using hj
        have counts := colLE_iff_psum.1 (h.1.colLE ν.monotone_len hj.le) (b + 1)
        rw [psum_eps, psum_eps, ih j hj] at counts
        rw [ih j hj, top, headWord, mem_head] at hbj
        have := eq_of_subset_of_card_le (t := Iic b) (fun x hx => by simp at hx ⊢; omega)
          ((card_le_card fun x hx => by simp [top, headWord, mem_head] at hx ⊢; omega).trans counts)
        exact (mem_filter.1 (this ▸ mem_Iic.2 le_rfl)).1
      simp [Word.pwt_succ, absent, indicatorVector, ha, hb] at shape
    refine Subtype.ext (Finset.ext fun a => ?_)
    rw [top, headWord, mem_head, ← Fin.lt_card_filter_univ_iff_apply_of_imp (· ∈ (P i).1) low,
      filter_univ_mem, IndexSubset.card]
  · rintro rfl
    refine ⟨semistandard_top ν, fun i _ a b hab => ?_⟩
    simp only [Shape.coe_zero, zero_add, Word.pwt, Finset.sum_apply, indicatorVector, top, headWord, mem_head]
    exact sum_le_sum fun j _ => by have := Fin.le_def.1 hab; split_ifs <;> omega

end Tableau

end QL
