/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Weyl.Decomp
import QL.P01.Weyl.Standard
import QL.LinAlg.Tensor.Two
public import QL.P01.Weyl.Tab
import QL.LinAlg.Tensor.Shuffle

/-! # Pieri maps and their compositions (Sections 20.4, 20.5) -/

public section

namespace QL

/-! ## The maps `π_(μ,S)` and the Pieri maps `W_(μ,S)` (Definition 20.11, Lemma 20.12 (a)) -/

section Pieri

open Matrix Finset

open scoped Kronecker

variable {δ c : ℕ} {μ μ' : Shape δ} {S : IndexSubset δ c}

theorem projOf_VCol : projOf (VCol μ c ℚ) = pr μ ⊗ₖ 1 := by
  rw [VCol, projOf_tensorSpan, projOf_top, pr]

theorem invariant_VCol : (colPairRep μ c).Invariant (VCol μ c ℚ) := invariant_VW.tensorSpan Rep.invariant_top

/-- PAPER. After Fact 20.8: `μ' = μ + ε_S` for a set `S` of `k` elements means that `μ'` arises from `μ` by adding a
vertical strip, that is, `k` boxes, at most one in every row. -/
theorem exists_eq_add_eps_iff {k : ℕ} : (∃ S : IndexSubset δ k, ⇑μ' = ⇑μ + indicatorVector S.1) ↔
    (∀ a, μ a ≤ μ' a ∧ μ' a ≤ μ a + 1) ∧ μ'.size = μ.size + k := by
  have e (S : Finset (Fin δ)) (h : ⇑μ' = ⇑μ + indicatorVector S) : μ'.size = μ.size + S.card := by
    simp [Shape.size, h, Finset.sum_add_distrib, indicatorVector]
  refine ⟨fun ⟨S, h⟩ => ⟨fun a => ?_, (e _ h).trans (by rw [S.card])⟩, fun ⟨h, hs⟩ => ?_⟩
  · rw [h, Pi.add_apply, indicatorVector]
    split_ifs <;> omega
  · have h' : ⇑μ' = ⇑μ + indicatorVector {a | μ a < μ' a} := funext fun a => by
      have := h a
      simp only [Pi.add_apply, indicatorVector, Finset.mem_filter_univ]
      split_ifs <;> omega
    exact ⟨⟨_, add_left_cancel ((e _ h').symm.trans hs)⟩, h'⟩

/-- An entry is `±1` if the columns of `B` arise from those of `M` by a distribution `D` of `T`. -/
theorem pieriRaw_mul_self {T : IndexSubset δ c} {B : Tab μ'} {M : Tab μ} (D : Word δ (pieriLen μ S.1))
    (hd : ∀ k, Disjoint (M.col k.1) (D k).1) (hu : ∀ k, M.col k.1 ∪ (D k).1 = B.col k)
    (hw : wedgeAll δ (pieriLen μ S.1) c T D ≠ 0) : pieriRaw μ μ' S B (M, T) * pieriRaw μ μ' S B (M, T) = 1 := by
  rw [pieriRaw, of_apply, Fintype.sum_eq_single D fun D' hD => ?_, mul_mul_mul_comm, wedgeAll_mul_self hw, mul_one,
    ← prod_mul_distrib]
  · exact prod_eq_one fun k _ => shuffle_mul_self (hd k) (hu k)
  · refine mul_eq_zero_of_left (by_contra fun h0 => hD (Word.ext fun k => ?_)) _
    obtain ⟨h₁, h₂⟩ := shuffle_ne_zero_iff.1 (prod_ne_zero_iff.1 h0 k (mem_univ k))
    rw [← union_sdiff_cancel_left h₁, h₂, ← hu, union_sdiff_cancel_left (hd k)]

variable (h : ⇑μ' = ⇑μ + indicatorVector S.1)
include h

private theorem lt_iff (k : ℕ) (a : Fin δ) : k < μ' a ↔ k < μ a ∨ a ∈ S.1 ∧ μ a = k := by
  rw [h, Pi.add_apply, indicatorVector]
  split_ifs with ha <;> simp only [ha, true_and, false_and, or_false] <;> omega

/-- Definition 20.11: `μ'` has the column lengths `h_i + s_i`. -/
theorem colLen_eq_add_pieriLen (k : Fin (μ.cols + 1)) : μ'.colLen k = μ.colLen k + pieriLen μ S.1 k := by
  rw [Shape.colLen, Shape.colLen, pieriLen, ← card_union_of_disjoint (disjoint_left.2 fun a => by simp; omega)]
  congr 1
  ext a
  simp [lt_iff h]

/-- Definition 20.11: the `a ∈ S` with `μ_a = i - 1` are the first `s_i` of the indices `h_i + 1, …, h_(i-1)` (here from
0, and `j = i - 1`). -/
theorem mem_pieri_iff (j : Fin (μ.cols + 1)) :
    (∀ a, a ∈ S.1 ∧ μ a = j ↔ μ.colLen j ≤ a ∧ a.1 < μ.colLen j + pieriLen μ S.1 j) ∧
      μ.colLen j + pieriLen μ S.1 j ≤ if j.1 = 0 then δ else μ.colLen (j - 1) := by
  rw [← colLen_eq_add_pieriLen h]
  have e (a : Fin δ) : μ' a = μ a + if a ∈ S.1 then 1 else 0 := congrFun h a
  refine ⟨fun a => ?_, ?_⟩
  · rw [Shape.colLen_le_iff, Shape.lt_colLen_iff, Shape.row_coe, Shape.row_coe, e]
    split_ifs with ha <;> simp only [ha, true_and, false_and, false_iff] <;> omega
  · split_ifs with hj
    · exact μ'.colLen_le _
    · refine Finset.card_le_card fun a => ?_
      simp only [Finset.mem_filter_univ, e]
      split_ifs <;> omega

theorem cols_le_of_eq_add_eps : μ'.cols ≤ μ.cols + 1 := by
  refine Shape.colLen_eq_zero.1 (card_eq_zero.2 (filter_eq_empty_iff.2 fun a _ => ?_))
  have := μ.le_cols a
  rw [lt_iff h]
  omega

/-- Proof of Lemma 20.12 (a): the coefficient of `𝗉_μ'` is `±1`, as only the decomposition of `S` into the sets
`S_i = {h_i + 1, …, h_i + s_i}` (`mem_pieri_iff`) contributes to it. -/
theorem pieriRaw_top : pieriRaw μ μ' S (top μ') (top μ, S) = 1 ∨ pieriRaw μ μ' S (top μ') (top μ, S) = -1 := by
  let D : Word δ (pieriLen μ S.1) := fun k => ⟨{a ∈ S.1 | μ a = k}, rfl⟩
  have hd (k) : Disjoint ((top μ).col k.1) (D k).1 := disjoint_left.2 fun a => by
    simp only [Tab.mem_col_top, D, mem_filter]; omega
  have hu (k) : (top μ).col k.1 ∪ (D k).1 = (top μ').col k := by
    ext a
    simp only [mem_union, Tab.mem_col_top, D, mem_filter, lt_iff h]
  have hw : wedgeAll δ (pieriLen μ S.1) c S D ≠ 0 := wedgeAll_ne_zero_iff.2
    ⟨fun k k' hk => disjoint_filter.2 fun a _ e e' => hk (Fin.ext (e.symm.trans e')), by
      ext a
      simpa [D] using fun _ => ⟨⟨_, Nat.lt_succ_of_le (μ.le_cols a)⟩, rfl⟩⟩
  exact mul_self_eq_one_iff.1 (pieriRaw_mul_self D hd hu hw)

/-- Definition 20.11: the map `π_(μ,S) : 𝒯_μ ⊗ ∧^c → 𝒯_μ'` is an elementary natural map. -/
theorem elemIn_pieriMap :
    ElemIn ((Word.sumEquiv μ.len _).trans ((Equiv.refl _).prodCongr (Word.oneEquiv δ c))) (.refl _)
    (pieriMap μ μ' S) := by
  have hc : c = ∑ k, pieriLen μ S.1 k := by
    refine S.card.symm.trans ?_
    rw [card_eq_sum_card_fiberwise (t := univ)
      (f := fun a => (⟨μ a, Nat.lt_succ_of_le (μ.le_cols a)⟩ : Fin (μ.cols + 1))) fun _ _ => mem_univ _]
    simp only [pieriLen, Fin.ext_iff]
  have comul := (ElemIn.one (.refl (Word δ fun k : Fin (μ.cols + 1) => μ.colLen k))).kron
    (ElemIn.wedgeAll (δ := δ) _ hc).transpose
  have wedges := ElemIn.wedge_pi (δ := δ) _ _ _ (colLen_eq_add_pieriLen h)
  have source := (ElemIn.perm (δ := δ) (μ.padMatching (Nat.le_succ _))).kron (.one (Word.oneEquiv δ c))
  have target := (ElemIn.perm (δ := δ) (μ'.padMatching (cols_le_of_eq_add_eps h))).transpose
  refine ElemIn.smul ?_ (pieriRaw_top h)
  convert target.mul ((wedges.mul comul).mul source) using 1
  ext B p
  simp [pieriRaw, mul_apply, Fintype.sum_prod_type, one_apply, Matching.mat, Shape.padMatching_word]

theorem isEquivariant_pieriMap :
    IsEquivariant (colPairRep μ c) (tabRep μ') ((pieriMap μ μ' S).map (Int.cast : ℤ → ℚ)) :=
  (elemIn_pieriMap h).isEquivariant (reindex_sumEquiv.trans ((Rep.Reindex.refl _).kron reindex_uniqueEquiv)) (.refl _) ℚ

theorem wt_eq_of_pieriMap_ne_zero {B p} (h0 : pieriMap μ μ' S B p ≠ 0) : B.wt = (colPairRep μ c).wt p :=
  (isEquivariant_pieriMap h).wt_eq (Int.cast_ne_zero.2 h0)

/-- Lemma 20.12 (a): `π_(μ,S)(𝗉_μ ⊗ e_S) = 𝗉_μ'`. A tensor `e_B` that occurs has the weight `μ'`, so that it is `𝗉_μ'`
by (20.1). -/
theorem pieriMap_mulVec_hw : pieriMap μ μ' S *ᵥ tensorOfTwo (hw μ ℤ) (Pi.single S 1) = hw μ' ℤ := by
  ext B
  rw [hw, tensorOfTwo_single, mulVec_single_one, col_apply, hw, Pi.single_apply]
  split_ifs with hB
  · exact hB ▸ mul_self_eq_one_iff.2 (pieriRaw_top h)
  · refine by_contra fun h0 => hB (Tab.eq_top ((wt_eq_of_pieriMap_ne_zero h h0).trans ?_))
    rw [h, ← wt_top μ]
    rfl

/-- Lemma 20.12 (a) in coordinates. -/
theorem pieriMap_top (B : Tab μ') : pieriMap μ μ' S B (top μ, S) = if B = top μ' then 1 else 0 := by
  simpa only [hw, tensorOfTwo_single, mulVec_single_one, col_apply, Pi.single_apply] using
    congrFun (pieriMap_mulVec_hw h) B

/-- Definition 20.11: `W_(μ,S)` is an equivariant map from `V_μ ⊗ ∧^c` to `V_μ'`. -/
theorem pieriW_mem : pieriW μ μ' S ∈ HomTo (colPairRep μ c) (VCol μ c ℚ) μ' :=
  pieriW.eq_1 μ μ' S ▸ projOf_VCol ▸ Hom.proj (isEquivariant_pieriMap h) invariant_VCol invariant_VW

/-- Definition 20.11: `W_(μ,S)(𝗉_μ ⊗ e_S) = 𝗉_μ'`, by Lemma 20.12 (a). -/
theorem pieriW_mulVec_hw : pieriW μ μ' S *ᵥ tensorOfTwo (hw μ ℚ) (Pi.single S 1) = hw μ' ℚ := by
  have partA : (pieriMap μ μ' S).map Int.cast *ᵥ tensorOfTwo (hw μ ℚ) (Pi.single S 1) = hw μ' ℚ := by
    ext B
    simp [hw, tensorOfTwo_single, pieriMap_top h, Pi.single_apply]
  rw [pieriW, ← mulVec_mulVec, ← mulVec_mulVec, kronecker_mulVec_tensorOfTwo, pr_mulVec_hw, one_mulVec, partA,
    pr_mulVec_hw]

/-- The same in coordinates. -/
theorem pieriW_top (B : Tab μ') : pieriW μ μ' S B (top μ, S) = if B = top μ' then 1 else 0 := by
  simpa only [hw, tensorOfTwo_single, mulVec_single_one, col_apply, Pi.single_apply] using
    congrFun (pieriW_mulVec_hw h) B

end Pieri

/-! ## Maps associated with `ν`-dominant tableaux (Definition 20.14), and (20.4) -/

section PathMaps

open Matrix Finset

open scoped Kronecker

variable {δ l : ℕ}

section chain

variable {A : Type*} [CommRing A]
  {f : ∀ (μ μ' : Shape δ) (c : ℕ) (_ : IndexSubset δ c), Matrix (Tab μ') (Tab μ × IndexSubset δ c) A}
  {ν lam : Shape δ}

/-- `𝒯_ν ⊗ ⨂_i ∧^(c i) = (𝒯_ν ⊗ ∧^(c 0)) ⊗ ⨂_(i > 0) ∧^(c i)`. -/
@[expose] def splitEquiv (ν : Shape δ) (c : Fin (l + 1) → ℕ) :
    Tab ν × Word δ c ≃ (Tab ν × IndexSubset δ (c 0)) × Word δ (Fin.tail c) :=
  ((Equiv.refl _).prodCongr (Word.consEquiv c)).trans (Equiv.prodAssoc _ _ _).symm

theorem reindex_splitEquiv (ν : Shape δ) (c : Fin (l + 1) → ℕ) : ((tabRep ν).kron (wordRep δ c)).Reindex
    ((colPairRep ν (c 0)).kron (wordRep δ (Fin.tail c))) (splitEquiv ν c) :=
  ((Rep.Reindex.refl _).kron (reindex_consEquiv c)).trans (Rep.reindex_prodAssoc _ _ _).symm

theorem reindex_prodUnique (ν : Shape δ) (c : Fin 0 → ℕ) :
    ((tabRep ν).kron (wordRep δ c)).Reindex (tabRep ν) (Equiv.prodUnique _ _) :=
  ⟨fun _ _ => (mul_one _).symm, fun _ => (add_zero _).symm⟩

theorem chain_zero_self {c : Fin 0 → ℕ} (P : Word δ c) :
    chain f ν ν P = (1 : Matrix (Tab ν) (Tab ν) A).submatrix (Equiv.refl _) (Equiv.prodUnique _ _) := by
  ext B p
  simp only [chain, of_apply, dite_true]
  exact if_congr Iff.rfl rfl rfl

theorem chain_zero_of_ne {c : Fin 0 → ℕ} (P : Word δ c) (h : lam ≠ ν) : chain f lam ν P = 0 := by
  ext B p
  simp [chain, h]

theorem chain_succ {c : Fin (l + 1) → ℕ} (P : Word δ c) : chain f lam ν P =
    (chain f lam (c := Fin.tail c) (ν.addVec (indicatorVector (P 0).1)) (fun j => P j.succ) *
      (f ν _ _ (P 0) ⊗ₖ 1)).submatrix
      (Equiv.refl _) (splitEquiv ν c) := by
  ext B p
  simp only [chain, of_apply, submatrix_apply, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply, mul_ite,
    mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rfl

variable {c : Fin l → ℕ} {P : Word δ c}

theorem isEquivariant_chain {F : Type*} [Field F]
    {f : ∀ (μ μ' : Shape δ) (c : ℕ) (_ : IndexSubset δ c), Matrix (Tab μ') (Tab μ × IndexSubset δ c) F}
    (hf : ∀ (μ μ' : Shape δ) c S, ⇑μ' = ⇑μ + indicatorVector S.1 →
      IsEquivariant (colPairRep μ c) (tabRep μ') (f μ μ' c S)) (h : P.Dominant ν) :
      IsEquivariant ((tabRep ν).kron (wordRep δ c)) (tabRep lam) (chain f lam ν P) := by
  induction l generalizing ν with
  | zero =>
    obtain rfl | hne := eq_or_ne lam ν
    · rw [chain_zero_self]
      exact IsEquivariant.one.submatrix (reindex_prodUnique _ c) (.refl _)
    · rw [chain_zero_of_ne P hne]
      exact .zero
  | succ l ih =>
    rw [chain_succ]
    exact ((ih h.tail.2).mul ((hf _ _ _ _ (Shape.coe_addVec h.tail.1)).kronecker .one)).submatrix
      (reindex_splitEquiv ν c) (.refl _)

/-- Proof of (20.4): the composition maps `𝗉_ν ⊗ e_P` to `𝗉_λ`, in the coordinate at `𝗉_λ`, if its factors do. -/
theorem chain_top_self
    (hf : ∀ (μ μ' : Shape δ) c S, ⇑μ' = ⇑μ + indicatorVector S.1 → ∀ B, f μ μ' c S B (top μ, S) = if B = top μ' then
      1 else 0) (h : P.Dominant ν) (hl : ⇑lam = ⇑ν + P.wt) : chain f lam ν P (top lam) (top ν, P) = 1 := by
  induction l generalizing ν with
  | zero =>
    obtain rfl : lam = ν := DFunLike.coe_injective (hl.trans (add_zero _))
    exact chain_zero_self (f := f) P ▸ one_apply_eq _
  | succ l ih =>
    have e := Shape.coe_addVec h.tail.1
    simp only [chain, of_apply, hf _ _ _ _ e, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    exact ih h.tail.2 (by rw [hl, e, add_assoc, Word.wt, Fin.sum_univ_succ]; rfl)

/-- Proof of (20.4): after the `i`-th map the image of `𝗉_ν ⊗ e_A` has a factor in `𝒯_(ν^(i))`; by (20.1) it vanishes
unless the weight of this factor is at most `ν^(i)`. -/
theorem dom_of_chain_ne_zero
    (hf : ∀ (μ μ' : Shape δ) c S, ⇑μ' = ⇑μ + indicatorVector S.1 →
      ∀ B p, f μ μ' c S B p ≠ 0 → B.wt = p.1.wt + indicatorVector p.2.1) (h : P.Dominant ν) {B : Tab lam} {M : Tab ν}
      {Q : Word δ c} (h0 : chain f lam ν P B (M, Q) ≠ 0) :
    B.wt = M.wt + Q.wt ∧ ∀ i, Dom (M.wt + Q.pwt i) (⇑ν + P.pwt i) := by
  induction l generalizing ν with
  | zero =>
    obtain rfl | hne := eq_or_ne lam ν
    · obtain rfl : B = M := by_contra fun e => h0 (chain_zero_self (f := f) P ▸ one_apply_ne e)
      exact ⟨(add_zero _).symm, fun i => by simpa [Word.pwt] using Tab.dom_wt B⟩
    · exact (h0 (by rw [chain_zero_of_ne P hne]; rfl)).elim
  | succ l ih =>
    obtain ⟨M', -, h1⟩ := exists_ne_zero_of_sum_ne_zero h0
    have e := Shape.coe_addVec h.tail.1
    obtain ⟨e1, e2⟩ := ih h.tail.2 (left_ne_zero_of_mul h1)
    rw [hf _ _ _ _ e _ _ (right_ne_zero_of_mul h1)] at e1 e2
    refine ⟨by rw [e1, add_assoc, Word.wt, Word.wt, Fin.sum_univ_succ]; rfl, fun i => ?_⟩
    cases i with
    | zero => simpa using Tab.dom_wt M
    | succ i => simpa only [Word.pwt_succ_tail, e, add_assoc] using e2 i

/-- Proof of (20.4): thus the coefficient is zero unless `A ⪯ P`. -/
theorem prec_of_chain_ne_zero
    (hf : ∀ (μ μ' : Shape δ) c S, ⇑μ' = ⇑μ + indicatorVector S.1 →
      ∀ B p, f μ μ' c S B p ≠ 0 → B.wt = p.1.wt + indicatorVector p.2.1) (h : P.Dominant ν) (hl : ⇑lam = ⇑ν + P.wt)
      {Q : Word δ c} (h0 : chain f lam ν P (top lam) (top ν, Q) ≠ 0) :
    Q.Prec P := by
  obtain ⟨e1, e2⟩ := dom_of_chain_ne_zero hf h h0
  simp only [wt_top] at e1 e2
  exact ⟨add_left_cancel (e1.symm.trans hl), fun i => (e2 i).of_add_left⟩

end chain

variable {c : Fin l → ℕ} {ν ν' lam : Shape δ}

/-- Definition 20.14: `π_P` is an elementary natural map, for any column lengths. -/
theorem isElementary_pathMap {P : Word δ c} (h : P.Dominant ν)
    (hl : ⇑lam = ⇑ν + P.wt) :
    IsElementary δ (Sum.elim ν.len c) lam.len ((pathMap ν lam P).submatrix id (Word.sumEquiv ν.len c)) := by
  rw [pathMap]
  induction l generalizing ν with
  | zero =>
    obtain rfl : lam = ν := DFunLike.coe_injective (hl.trans (add_zero _))
    rw [chain_zero_self]
    exact IsElementary.one.of_bijective (f := Sum.inl) ⟨Sum.inl_injective, Sum.rec (⟨·, rfl⟩) isEmptyElim⟩
      Function.bijective_id (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  | succ l ih =>
    have e := Shape.coe_addVec h.tail.1
    rw [chain_succ]
    refine IsElementary.of_bijective (ElemIn.mul (e'' := .refl _) (ih h.tail.2 ?_)
      ((elemIn_pieriMap e).kron (.one (.refl _))))
      (f := Sum.elim (Sum.map id fun _ => 0) fun i => .inr i.succ)
      ((Fintype.bijective_iff_surjective_and_card _).2 ⟨?_, by simp; omega⟩) Function.bijective_id
      (by rintro ((_ | _) | _) <;> rfl) (fun _ => rfl) fun _ _ => rfl
    · rw [hl, e, add_assoc, Word.wt, Fin.sum_univ_succ]; rfl
    · rintro (i | i)
      · exact ⟨.inl (.inl i), rfl⟩
      · cases i using Fin.cases
        exacts [⟨.inl (.inr ()), rfl⟩, ⟨.inr _, rfl⟩]

/-- The composition `W̌` of the Pieri maps, on `V_ν ⊗ 𝒯_ν'` (proof of Lemma 20.15). -/
@[expose] noncomputable def pathW (ν lam : Shape δ) (P : Word δ c) : Matrix (Tab lam) (Tab ν × Word δ c) ℚ :=
  chain (fun μ μ' _ => pieriW μ μ') lam ν P * (pr ν ⊗ₖ 1)

private theorem pr_mul_pathW (P : Word δ c) : pr lam * pathW ν lam P = pathW ν lam P := by
  rw [pathW]
  induction l generalizing ν with
  | zero =>
    obtain rfl | hne := eq_or_ne lam ν
    · have e : pr lam ⊗ₖ (1 : Matrix (Word δ c) (Word δ c) ℚ) =
          (pr lam).submatrix (Equiv.prodUnique _ _) (Equiv.prodUnique _ _) :=
        Matrix.ext fun p q => by rw [kroneckerMap_apply, Subsingleton.elim p.2 q.2, one_apply_eq, mul_one]; rfl
      rw [chain_zero_self, e, submatrix_mul_equiv, Matrix.one_mul]
      exact congrArg (submatrix · id (Equiv.prodUnique _ _)) (pr_mul_self lam)
    · simp [chain_zero_of_ne P hne]
  | succ l ih =>
    let I : Matrix (Word δ (Fin.tail c)) (Word δ (Fin.tail c)) ℚ := 1
    have e : (pr _ ⊗ₖ I) * (pieriW ν (ν.addVec (indicatorVector (P 0).1)) (P 0) ⊗ₖ I) = pieriW ν _ (P 0) ⊗ₖ I := by
      rw [← mul_kronecker_mul, Matrix.one_mul, pieriW, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pr_mul_self]
    have e' := congrArg (· * (pieriW ν _ (P 0) ⊗ₖ I))
      (ih (c := Fin.tail c) (ν := ν.addVec (indicatorVector (P 0).1)) fun j => P j.succ)
    simp only [Matrix.mul_assoc, I, e] at e'
    rw [← Matrix.mul_assoc, chain_succ]
    exact congrArg (fun M => submatrix M id (splitEquiv ν c) * _) e'

theorem pathW_top {P Q : Word δ c} (B : Tab lam) :
    pathW ν lam P B (top ν, Q) = chain (fun μ μ' _ => pieriW μ μ') lam ν P B (top ν, Q) := by
  have e := congrFun (mulVec_mulVec (tensorOfTwo (hw ν ℚ) (Pi.single Q 1)) (chain (fun μ μ' _ => pieriW μ μ') lam ν P)
    (pr ν ⊗ₖ 1)) B
  rw [kronecker_mulVec_tensorOfTwo, pr_mulVec_hw, one_mulVec, hw, tensorOfTwo_single, mulVec_single_one,
    mulVec_single_one] at e
  exact e.symm

theorem pathW_mem {P : Word δ c} (h : P.Dominant ν) :
    pathW ν lam P ∈ HomTo ((tabRep ν).kron (wordRep δ c)) (tensorSpan (V ν ℚ) ⊤) lam := by
  refine ⟨(isEquivariant_chain (fun _ _ _ _ e => (pieriW_mem e).1) h).mul ((isEquivariant_pr ν).kronecker .one), ?_,
    pr_mul_pathW P⟩
  rw [projOf_tensorSpan, projOf_top, pathW, Matrix.mul_assoc, ← mul_kronecker_mul, ← pr, pr_mul_self, Matrix.one_mul]

theorem pathMap_top_self {P : Word δ c} (h : P.Dominant ν) (hl : ⇑lam = ⇑ν + P.wt) :
    pathMap ν lam P (top lam) (top ν, P) = 1 := chain_top_self (fun _ _ _ _ => pieriMap_top) h hl

theorem prec_of_pathMap_ne_zero {P A : Word δ c} (h : P.Dominant ν) (hl : ⇑lam = ⇑ν + P.wt)
    (h0 : pathMap ν lam P (top lam) (top ν, A) ≠ 0) : A.Prec P :=
  prec_of_chain_ne_zero (fun _ _ _ _ e _ _ => wt_eq_of_pieriMap_ne_zero e) h hl h0

theorem pathW_top_self {P : Word δ c} (h : P.Dominant ν) (hl : ⇑lam = ⇑ν + P.wt) :
    pathW ν lam P (top lam) (top ν, P) = 1 :=
  (pathW_top _).trans (chain_top_self (fun _ _ _ _ => pieriW_top) h hl)

theorem prec_of_pathW_ne_zero {P A : Word δ c} (h : P.Dominant ν) (hl : ⇑lam = ⇑ν + P.wt)
    (h0 : pathW ν lam P (top lam) (top ν, A) ≠ 0) : A.Prec P :=
  prec_of_chain_ne_zero (fun _ _ _ _ e _ _ => (pieriW_mem e).1.wt_eq) h hl (pathW_top _ ▸ h0)

theorem Path.coe_shape (α : Path ν ν') : ⇑α.shape = ⇑ν + α.tab.wt := rfl

/-- PAPER. Definition 20.14, first item: `α < α'` if `λ(α)` is larger than `λ(α')` in the lexicographic order, or if
`λ(α) = λ(α')` and `α ⊐ α'`. -/
theorem Path.lt_iff {α α' : Path ν ν'} : α < α' ↔
    toLex ⇑α'.shape < toLex ⇑α.shape ∨ α.shape = α'.shape ∧ α'.tab.key < α.tab.key :=
  Prod.Lex.toLex_lt_toLex.trans (or_congr_right (and_congr_left' (DFunLike.coe_fn_eq (f := α.shape))))

theorem tauTop_eq (A : Matrix (Tab lam) (Tab ν × Tab ν') ℚ) (x : Tab ν' → ℚ) :
    tauTop A x = ∑ B, A (top lam) (top ν, B) * x B := by
  simp [tauTop, hw, mulVec, dotProduct, tensorOfTwo, Fintype.sum_prod_type, Pi.single_apply]

/-- PAPER. Definition 20.14, last item: `R_P` is the component of `R̃_P` orthogonal to `𝓜_(⊏P)`. -/
theorem pathR_spec (ν lam : Shape δ) (P : Tab ν') : pathTilde ν lam P - pathR ν lam P ∈ homBelow ν lam P ∧
    ∀ B ∈ homBelow ν lam P, homInner (pathR ν lam P) B = 0 := by
  refine Classical.epsilon_spec (p := fun A => pathTilde ν lam P - A ∈ homBelow ν lam P ∧
    ∀ B ∈ homBelow ν lam P, homInner A B = 0) ?_
  let X := (homBelow ν lam P).map (LinearMap.proj (top lam) : Matrix (Tab lam) _ ℚ →ₗ[ℚ] _)
  obtain ⟨W : Matrix _ _ ℚ, hW, e⟩ := projOf_mulVec_mem X (pathTilde ν lam P (top lam))
  refine ⟨pathTilde ν lam P - W, by rwa [sub_sub_cancel], fun B hB => ?_⟩
  change (pathTilde ν lam P (top lam) - W (top lam)) ⬝ᵥ B (top lam) = 0
  rw [show W (top lam) = _ from e, sub_dotProduct, ← vecMul_transpose, ← dotProduct_mulVec, transpose_projOf,
    projOf_mulVec (W := X) (x := B (top lam)) ⟨B, hB, rfl⟩, sub_self]

/-- PAPER. Definition 20.14, second item: `π_P` is an elementary natural map. -/
theorem Path.isElementary_π (α : Path ν ν') :
    IsElementary δ (Sum.elim ν.len ν'.len) α.shape.len (α.π.submatrix id (Word.sumEquiv ν.len ν'.len)) :=
  isElementary_pathMap α.dominant rfl

variable {P : Tab ν'}

theorem pathTilde_mem (h : Word.Dominant ν P) (hl : ⇑lam = ⇑ν + P.wt) : pathTilde ν lam P ∈ PairHom ν ν' lam :=
  (isElementary_pathMap h hl).restrictProj_mem

theorem pathR_mem (h : Word.Dominant ν P) (hl : ⇑lam = ⇑ν + P.wt) : pathR ν lam P ∈ PairHom ν ν' lam := by
  simpa using (PairHom ν ν' lam).sub_mem (pathTilde_mem h hl) (pathR_spec ν lam P).1.1

theorem Path.R_mem (α : Path ν ν') : α.R ∈ PairHom ν ν' α.shape := pathR_mem α.dominant rfl

/-- (20.4), for any map whose coefficients at `𝗉_ν ⊗ e_A` are those of a composition along `P`. -/
theorem tauB_of_prec {A : Matrix (Tab lam) (Tab ν × Tab ν') ℚ} (h1 : A (top lam) (top ν, P) = 1)
    (h0 : ∀ B, A (top lam) (top ν, B) ≠ 0 → B.Prec P) {Q : Tab ν'} (hQ : Word.Semistandard Q) :
    (Q = P → tauB A Q = 1) ∧ (P.key < Q.key → tauB A Q = 0) := by
  have key (B : Tab ν') (h : A (top lam) (top ν, B) * bVec Q B ≠ 0) : Q.key ≤ B.key ∧ B.key ≤ P.key :=
    ⟨(prec_of_bVec_ne_zero hQ (Int.cast_ne_zero.1 (right_ne_zero_of_mul h))).key_le,
      (h0 B (left_ne_zero_of_mul h)).key_le⟩
  rw [tauB, tauTop_eq]
  refine ⟨?_, fun hlt => sum_eq_zero fun B _ => by_contra fun h => ((key B h).1.trans (key B h).2).not_gt hlt⟩
  rintro rfl
  rw [Fintype.sum_eq_single Q fun B hB => by_contra fun h => hB (Word.key_injective ((key B h).2.antisymm (key B h).1)),
    h1, bVec_self hQ, Int.cast_one, one_mul]

theorem tauB_restrictProj (π : Matrix (Tab lam) (Tab ν × Tab ν') ℤ) (Q : Tab ν') :
    tauB (restrictProj ν ν' π) Q = tauB (π.map Int.cast) Q := by
  rw [tauB, tauB, tauTop, tauTop, restrictProj, ← mulVec_mulVec, ← mulVec_mulVec, kronecker_mulVec_tensorOfTwo,
    pr_mulVec_hw,
    pr, pr, projOf_mulVec (bVec_mem_VW Q), ← vecMul_transpose, ← dotProduct_mulVec, transpose_projOf,
    projOf_mulVec hw_mem_V]

private theorem tauB_pathTilde (h : Word.Dominant ν P) (hl : ⇑lam = ⇑ν + P.wt) {Q : Tab ν'} (hQ : Word.Semistandard Q) :
    (Q = P → tauB (pathTilde ν lam P) Q = 1) ∧ (P.key < Q.key → tauB (pathTilde ν lam P) Q = 0) := by
  rw [pathTilde, tauB_restrictProj]
  exact tauB_of_prec (by rw [map_apply, pathMap_top_self h hl, Int.cast_one])
    (fun _ h0 => prec_of_pathMap_ne_zero h hl (Int.cast_ne_zero.1 h0)) hQ

/-- (20.4) for `R̃_P`. -/
theorem tauB_pathTilde_self (h : Word.Dominant ν P) (hl : ⇑lam = ⇑ν + P.wt) : tauB (pathTilde ν lam P) P = 1 :=
  (tauB_pathTilde h hl h.1).1 rfl

/-- (20.4) for `R̃_P`. -/
theorem tauB_pathTilde_of_lt (h : Word.Dominant ν P) (hl : ⇑lam = ⇑ν + P.wt) {Q : Tab ν'} (hQ : Word.Semistandard Q)
    (hlt : P.key < Q.key) : tauB (pathTilde ν lam P) Q = 0 := (tauB_pathTilde h hl hQ).2 hlt

end PathMaps

end QL
