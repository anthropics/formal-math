/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Weyl.Tab
import QL.P01.Weyl.Word
public import QLStatement.P01.Lemmas.Three.Filtration
import QL.LinAlg.Tensor.Shuffle

/-! # The coordinates `x_Q` (Section 20.3) -/

public section

namespace QL

/-! ## The straightening law (Fact 20.8 (Characters))

A vector of `V_ν` is determined by its coordinates `x_Q`. -/

section Straighten

open Matrix Finset Function

variable {δ a b k s t r N l : ℕ} {R : Type*} [CommRing R] {c : Fin l → ℕ} {F : Type*} [Field F]

/-- The Laplace expansion by complementary minors, along rows. -/
theorem sum_shuffle_mul_compound_row (x : Matrix (Fin δ) (Fin δ) R) (L : IndexSubset δ k) (S : IndexSubset δ s)
    (H : IndexSubset δ a) :
    ∑ W : IndexSubset δ a, (shuffle L.1 S.1 W.1 : R) * compound a x W H =
      ∑ L' : IndexSubset δ k, ∑ S' : IndexSubset δ s,
        (shuffle L'.1 S'.1 H.1 : R) * (compound k x L L' * compound s x S S') := by
  simpa only [compound_transpose, transpose_apply, mul_comm] using (sum_shuffle_mul_compound xᵀ L S H).symm

/-- The sign of the term `Z = S ∪ T`, `W = L ∪ S`, `W' = T ∪ M` of a Garnir relation. -/
@[expose] def garnirCoef (L Z M S T W W' : Finset (Fin δ)) : ℤ := shuffle S T Z * (shuffle L S W * shuffle T M W')

/-- The Garnir relation between products of two minors with columns `H ⊇ H'`: a set `Z` of more than `#H` rows is
distributed over the two minors in all ways. -/
theorem garnir_compound (x : Matrix (Fin δ) (Fin δ) R) {H : IndexSubset δ a} {H' : IndexSubset δ b} (hH : H'.1 ⊆ H.1)
    (hN : a < N) (L : IndexSubset δ k) (Z : IndexSubset δ N) (M : IndexSubset δ r) :
    ∑ p : IndexSubset δ s × IndexSubset δ t × IndexSubset δ a × IndexSubset δ b,
      (garnirCoef L.1 Z.1 M.1 p.1.1 p.2.1.1 p.2.2.1.1 p.2.2.2.1 : R) *
      (compound a x p.2.2.1 H * compound b x p.2.2.2 H') = 0 := by
  calc _ = ∑ S : IndexSubset δ s, ∑ T : IndexSubset δ t, (shuffle S.1 T.1 Z.1 : R) *
        ((∑ W : IndexSubset δ a, (shuffle L.1 S.1 W.1 : R) * compound a x W H) *
          ∑ W' : IndexSubset δ b, (shuffle T.1 M.1 W'.1 : R) * compound b x W' H') := by
        simp only [garnirCoef, Int.cast_mul, sum_mul_sum, Fintype.sum_prod_type]
        simp only [mul_sum, mul_assoc, mul_left_comm]
    _ = ∑ L' : IndexSubset δ k, ∑ S' : IndexSubset δ s, ∑ T' : IndexSubset δ t, ∑ M' : IndexSubset δ r,
        (shuffle L'.1 S'.1 H.1 : R) * (shuffle T'.1 M'.1 H'.1 : R) * (compound k x L L' * compound r x M M') *
          ∑ S : IndexSubset δ s, ∑ T : IndexSubset δ t,
            (shuffle S.1 T.1 Z.1 : R) * (compound s x S S' * compound t x T T') := by
        simp only [sum_shuffle_mul_compound_row, mul_sum, sum_mul, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun (S, T, (T', M'), L', S') => (L', S', T', M', S, T),
          fun (L', S', T', M', S, T) => (S, T, (T', M'), L', S'), fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => by
            dsimp only [Equiv.coe_fn_mk]; ring
    _ = 0 := by
      refine sum_eq_zero fun L' _ => sum_eq_zero fun S' _ => sum_eq_zero fun T' _ => sum_eq_zero fun M' _ => ?_
      by_cases h : shuffle L'.1 S'.1 H.1 = 0
      · simp [h]
      by_cases h' : shuffle T'.1 M'.1 H'.1 = 0
      · simp [h']
      refine mul_eq_zero_of_right _ ((sum_shuffle_mul_compound ..).trans (sum_eq_zero fun Z' _ => ?_))
      have h0 : shuffle S'.1 T'.1 Z'.1 = 0 := by_contra fun h0 => hN.not_ge <| by
        rw [← Z'.card, ← H.card, ← (shuffle_ne_zero_iff.1 h0).2]
        refine card_le_card (union_subset ?_ (.trans ?_ hH))
        exacts [(shuffle_ne_zero_iff.1 h).2 ▸ subset_union_right, (shuffle_ne_zero_iff.1 h').2 ▸ subset_union_left]
      simp [h0]

/-- The coordinates of `y` satisfy the Garnir relations, in all columns `i` and `j` of all words `A`. -/
@[expose] def Garnir (y : Word δ c → F) : Prop :=
  ∀ ⦃i j : Fin l⦄, i ≠ j → c i ≤ c j → ∀ ⦃k N r : ℕ⦄ (s t : ℕ),
    c j < N → ∀ (L : IndexSubset δ k) (Z : IndexSubset δ N) (M : IndexSubset δ r)
    (A : Word δ c), ∑ p : IndexSubset δ s × IndexSubset δ t × IndexSubset δ (c j) × IndexSubset δ (c i),
      (garnirCoef L.1 Z.1 M.1 p.1.1 p.2.1.1 p.2.2.1.1 p.2.2.2.1 : F) * y (update (update A j p.2.2.1) i p.2.2.2) = 0

theorem Garnir.sub {y y' : Word δ c → F} (h : Garnir y) (h' : Garnir y') : Garnir (y - y') :=
  fun _ _ hij hc _ _ _ s t hN L Z M A => by
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, h hij hc s t hN L Z M A, h' hij hc s t hN L Z M A, sub_zero]

theorem garnir_VW {y : Word δ c → F} (hy : y ∈ VW δ c F) : Garnir y := by
  intro i j hij hc k N r s t hN L Z M A
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨z, x, -, rfl⟩ := h
    have hd m := (A m).le
    have e (W : IndexSubset δ (c j)) (W' : IndexSubset δ (c i)) : wordVal c x (update (update A j W) i W') =
        compound _ x W (head (hd j)) * compound _ x W' (head (hd i)) *
          ∏ m ∈ (univ.erase i).erase j, compound _ x (A m) (head (hd m)) := by
      rw [wordVal_apply hd, wordMat, of_apply, ← mul_prod_erase _ _ (mem_univ i),
        ← mul_prod_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩), update_self, update_of_ne hij.symm, update_self,
        mul_left_comm, mul_assoc]
      refine congrArg _ (congrArg _ (prod_congr rfl fun m hm => ?_))
      rw [update_of_ne (ne_of_mem_erase (mem_of_mem_erase hm)), update_of_ne (ne_of_mem_erase hm), headWord]
    have h := garnir_compound (s := s) (t := t) x (H := head (hd j)) (H' := head (hd i))
      (fun a ha => mem_head.2 ((mem_head.1 ha).trans_le hc)) hN L Z M
    simp only [Pi.smul_apply, smul_eq_mul, e, mul_left_comm _ z, ← mul_sum, ← mul_assoc (Int.cast _) (_ * _), ← sum_mul,
      h, zero_mul, mul_zero]
  | zero => simp
  | add _ _ _ _ h h' => simp only [Pi.add_apply, mul_add, sum_add_distrib, h, h', add_zero]
  | smul z _ _ h => simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ z, ← mul_sum, h, mul_zero]

/-- If the members of `B` below `g` are some but not all of those of `A`, then `ε_B < ε_A`. -/
theorem toLex_eps_lt {A B : Finset (Fin δ)} {g : ℕ} (h : ∀ a ∈ B, a.1 < g → a ∈ A)
    (h' : ∃ a ∈ A, a.1 < g ∧ a ∉ B) : toLex (indicatorVector B) < toLex (indicatorVector A) := by
  obtain ⟨a, ha, hm⟩ := wellFounded_lt.has_min {a | a ∈ A ∧ a.1 < g ∧ a ∉ B} h'
  refine ⟨a, fun a' ha' => ?_, by simp [indicatorVector, ha.1, ha.2.2]⟩
  have hg := (Fin.lt_def.1 ha').trans ha.2.1
  exact if_congr ⟨fun hB => h _ hB hg, fun hA => by_contra fun hB => hm a' ⟨hA, hg, hB⟩ ha'⟩ rfl rfl

/-- The straightening step: the coordinate at a word `A` that is not semistandard vanishes if those at the words
`B ⊏ A` do. -/
theorem Garnir.apply_eq_zero (hc : Monotone c) {y : Word δ c → F} (hy : Garnir y) {A : Word δ c}
    (hA : ¬A.Semistandard) (h : ∀ B : Word δ c, B.key < A.key → y B = 0) : y A = 0 := by
  simp only [Word.semistandard_iff_colLE hc, colLE_iff_psum, psum_eps, not_forall, not_le] at hA
  obtain ⟨i, j, hij, g, hg⟩ := hA
  have hlt : i < j := Fin.lt_def.2 (by omega)
  set L : Finset (Fin δ) := {a ∈ (A j).1 | a.1 < g} with hL
  set T : Finset (Fin δ) := {a ∈ (A i).1 | a.1 < g} with hT
  set S : Finset (Fin δ) := {a ∈ (A j).1 | ¬a.1 < g} with hS
  set M : Finset (Fin δ) := {a ∈ (A i).1 | ¬a.1 < g} with hM
  have hST : Disjoint S T := by grind [disjoint_left]
  have hN : c j < #(S ∪ T) := by
    rw [card_union_of_disjoint hST, ← (A j).card, ← card_filter_add_card_filter_not (fun a => a.1 < g), add_comm]
    exact Nat.add_lt_add_left hg _
  have key := hy hlt.ne (hc hlt.le) #S #T hN ⟨L, rfl⟩ ⟨S ∪ T, rfl⟩ ⟨M, rfl⟩ A
  rw [Fintype.sum_eq_single (⟨S, rfl⟩, ⟨T, rfl⟩, A j, A i)] at key
  · have e : garnirCoef L (S ∪ T) M S T (A j).1 (A i).1 * garnirCoef L (S ∪ T) M S T (A j).1 (A i).1 = 1 := by
      rw [garnirCoef, mul_mul_mul_comm, mul_mul_mul_comm (shuffle L _ _), shuffle_mul_self hST rfl,
        shuffle_mul_self (disjoint_filter_filter_not ..) (filter_union_filter_not_eq ..),
        shuffle_mul_self (disjoint_filter_filter_not ..) (filter_union_filter_not_eq ..), one_mul, one_mul]
    rw [update_eq_self, update_eq_self] at key
    exact (mul_eq_zero.1 key).resolve_left ((IsUnit.of_mul_eq_one _ e).map (Int.castRingHom F)).ne_zero
  · rintro ⟨S', T', W, W'⟩ hp
    by_cases h0 : garnirCoef L (S ∪ T) M S'.1 T'.1 W.1 W'.1 = 0
    · simp [h0]
    simp only [garnirCoef, ← ne_eq, mul_ne_zero_iff, shuffle_ne_zero_iff, disjoint_left, Finset.ext_iff, mem_union]
      at h0
    refine mul_eq_zero_of_right _ (h _ (Word.key_lt_iff.2 ⟨i, fun m hm => ?_, ?_⟩))
    · rw [update_of_ne hm.ne, update_of_ne (hm.trans hlt).ne]
    rw [update_self]
    refine toLex_eps_lt (g := g) (by grind) (by_contra fun hn => hp ?_)
    have e : T = T'.1 := eq_of_subset_of_card_le (fun a => by grind) T'.card.le
    simp only [Prod.mk.injEq, Subtype.ext_iff, Finset.ext_iff]
    grind

/-- A vector that satisfies the Garnir relations and all of whose coordinates `x_Q` vanish is zero. -/
theorem Garnir.eq_zero (hc : Monotone c) {y : Word δ c → F} (hy : Garnir y)
    (h : ∀ Q : Word δ c, Q.Semistandard → y Q = 0) : y = 0 := funext fun A => by
  induction A using (Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) Word.key)).induction with
  | _ A ih => exact (em A.Semistandard).elim (h A) fun hA => hy.apply_eq_zero hc hA ih

end Straighten

/-! ## The vectors `b_Q` and the coordinates `x_Q` (Definition 20.9, Lemma 20.10, Fact 20.8) -/

section Standard

open Matrix Finset

variable {δ l : ℕ} {c : Fin l → ℕ} {F : Type*} [Field F] {ν : Shape δ}

/-- PAPER. In Definition 20.1: a tableau whose entries increase strictly from top to bottom in every column is
identified with the sequence of the sets of entries of its columns. -/
theorem Filling.columnIncreasing_iff {T : Filling δ ν.len} :
    (∀ i, StrictMono fun r => T ⟨i, r⟩) ↔ ∃! A : Tab ν, Word.filling A = T := by
  refine ⟨fun h => ⟨fun i => Set.powersetCard.ofFinEmbEquiv (.ofStrictMono _ (h i)), funext fun b => ?_, ?_⟩, ?_⟩
  · simp [Word.filling, IndexSubset.increasingList]
  · rintro A rfl
    exact funext fun i => (Equiv.symm_apply_eq _).1 rfl
  · rintro ⟨A, rfl, -⟩
    exact fun i => (A i).increasingList.strictMono

/-- PAPER. Definition 20.1, Definition 20.9: for a column-increasing tableau, `e_T` is the basis vector
`e_A = ⨂_i e_(A_i)`. -/
theorem Word.vec_filling_eq (A : Word δ c) : A.filling.vec = Pi.single A 1 := by
  ext B
  rw [Pi.single_apply, ← one_apply, ← wordMat_one]
  refine Finset.prod_congr rfl fun i _ => Eq.trans (congrArg (wedge · _) (funext fun r => ?_)) (wedge_col 1 _ _)
  ext
  simp [Word.filling, one_apply, Pi.single_apply]

/-- PAPER. In Definition 20.7 (a): a column-increasing tableau is semistandard if and only if its entries increase
weakly from left to right in every row (the columns are numbered from right to left). -/
theorem Word.semistandard_iff (A : Tab ν) : Word.Semistandard A ↔ ∀ b b' : Box ν.len, b.2.1 = b'.2.1 → b.1 ≤ b'.1 →
    Word.filling A b' ≤ Word.filling A b := by
  refine ⟨fun h ⟨i, r⟩ ⟨j, s⟩ e hij => ?_, fun h i j hij r s e => h ⟨i, r⟩ ⟨j, s⟩ e (show i.1 ≤ j.1 by omega)⟩
  obtain ⟨hl, H⟩ := colLE_iff_emb.1 (h.colLE ν.monotone_len hij)
  exact (congrArg (A j).increasingList (Fin.ext e.symm)).trans_le (H r)

/-- The expansion of an exterior product by multilinearity. -/
theorem wedge_eq_sum {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → Fin δ → R) (S : IndexSubset δ n) :
    wedge x S = ∑ t : Fin n → Fin δ, (∏ s, x s (t s)) * (wedge (R := ℤ) (fun s => Pi.single (t s) 1) S : ℤ) := by
  simp only [wedge_eq_sum_perm, Int.cast_sum, Int.cast_mul, Int.cast_prod, mul_sum, Int.cast_id]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  simp only [mul_left_comm _ ((Equiv.Perm.sign σ : ℤ) : R), ← mul_sum, ← prod_mul_distrib]
  rw [← Fintype.piFinset_univ,
    ← prod_univ_sum (f := fun s a => x s a * ((Pi.single a 1 : Fin δ → ℤ) (S.increasingList (σ s)) : ℤ))]
  simp [Pi.single_apply]

/-- Proof of 20.10 (a): the expansion `γ 𝗉 = ∑_T (∏ γ_(a k)) e_T`. -/
theorem wordVal_eq_sum {R : Type*} [CommRing R] (h : ∀ i, c i ≤ δ) (x : Matrix (Fin δ) (Fin δ) R) (A : Word δ c) :
    wordVal c x A = ∑ T : Filling δ c, (∏ b, x (T b) (b.2.castLE (h b.1))) * T.vec A := by
  rw [wordVal, prod_congr rfl fun i _ => wedge_eq_sum _ _, prod_univ_sum, Fintype.piFinset_univ]
  refine (Fintype.sum_equiv (Equiv.piCurry fun _ _ => Fin δ) _ _ fun T => ?_).symm
  rw [prod_mul_distrib, Fintype.prod_sigma, Filling.vec, Int.cast_prod]
  rfl

/-- Proof of 20.10 (a): two tableaux have the same monomial if and only if they have the same rows. -/
private theorem sum_single_eq_iff (h : ∀ i, c i ≤ δ) {T T' : Filling δ c} :
    ∑ b, Finsupp.single (T b, b.2.castLE (h b.1)) 1 = ∑ b, Finsupp.single (T' b, b.2.castLE (h b.1)) 1 ↔
      T.RowEquiv T' := by
  constructor
  · intro e
    have e' (p : Fin δ × Fin δ) : Fintype.card {b : Box c // (T b, b.2.castLE (h b.1)) = p} =
        Fintype.card {b : Box c // (T' b, b.2.castLE (h b.1)) = p} := by
      simpa only [Fintype.card_subtype, card_filter, Finsupp.finsetSum_apply, Finsupp.single_apply] using
        DFunLike.congr_fun e p
    have e'' := Equiv.ofFiberEquiv_map fun p => Fintype.equivOfCardEq (e' p)
    exact ⟨_, fun b => congrArg (·.2.1) (e'' b), funext fun b => (congrArg (·.1) (e'' b)).symm⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact Fintype.sum_equiv σ _ _ fun b => by rw [show (σ b).2.castLE (h _) = b.2.castLE (h _) from Fin.ext (hσ b)]; rfl

open Classical in
/-- Proof of 20.10 (a): the sum of the `e_T` over the tableaux with the rows of `T₀` is a coefficient of `γ 𝗉`. -/
theorem Filling.sum_rowEquiv_mem_VW [CharZero F] (h : ∀ i, c i ≤ δ) (T₀ : Filling δ c) :
    (fun A => ((∑ T : Filling δ c with T.RowEquiv T₀, T.vec) A : F)) ∈ VW δ c F := by
  convert coeff_wordVal_mem_VW (F := F) (d := c) (∑ b, Finsupp.single (T₀ b, b.2.castLE (h b.1)) 1) using 3 with A
  simp only [wordVal_eq_sum h, Finset.sum_apply, sum_filter, MvPolynomial.coeff_sum]
  refine sum_congr rfl fun T _ => ?_
  simp only [mvPolynomialX_apply, MvPolynomial.X, ← MvPolynomial.monomial_sum_one]
  rw [← eq_intCast MvPolynomial.C, mul_comm, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, mul_one]
  exact if_congr (sum_single_eq_iff h).symm rfl rfl

/-- Lemma 20.10 (a): `b_Q` lies in `V_ν`. -/
theorem bVec_mem_VW [CharZero F] (Q : Word δ c) : (fun A => (bVec Q A : F)) ∈ VW δ c F :=
  Q.filling.sum_rowEquiv_mem_VW fun i => (Q i).le

/-- If `e_A` occurs in `e_T`, then `T` arises from `A` by permutations within the columns. -/
private theorem Filling.exists_perm {T : Filling δ c} {A : Word δ c} (h : T.vec A ≠ 0) :
    ∃ τ : ∀ i, Equiv.Perm (Fin (c i)), ∀ b, T b = (A b.1).increasingList (τ b.1 b.2) := by
  have e (i) : ∃ τ : Equiv.Perm (Fin (c i)), ∀ s, T ⟨i, s⟩ = (A i).increasingList (τ s) := by
    have h' := prod_ne_zero_iff.1 h i (mem_univ i)
    rw [wedge_eq_sum_perm] at h'
    obtain ⟨τ, -, hτ⟩ := exists_ne_zero_of_sum_ne_zero h'
    exact ⟨τ, fun s => by_contra fun hs => prod_ne_zero_iff.1 (right_ne_zero_of_mul hτ) s (mem_univ s)
      (Pi.single_eq_of_ne' hs _)⟩
  choose τ hτ using e
  exact ⟨τ, fun b => hτ _ _⟩

private theorem Word.vec_filling (A : Word δ c) : A.filling.vec A = 1 := by simp [vec_filling_eq]

/-- The partial sums of the weight of the first `i` columns count the small entries in these columns. -/
private theorem Filling.psum_pwt {T : Filling δ c} {A : Word δ c} (h : T.vec A ≠ 0) (i g : ℕ) :
    psum (A.pwt i) g = #{b : Box c | b.1.1 < i ∧ (T b).1 < g} := by
  obtain ⟨τ, hτ⟩ := exists_perm h
  rw [Word.pwt, psum_sum, sum_filter, card_filter, Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · simp only [hj, true_and, hτ, psum_eps, ← card_filter]
    refine (card_bij (fun s _ => (A j).increasingList (τ j s)) (fun s hs => ?_) (fun s _ s' _ e => ?_) fun a ha =>
      ?_).symm
    · exact mem_filter.2 ⟨(A j).increasingList_mem _, (mem_filter.1 hs).2⟩
    · exact (τ j).injective ((A j).increasingList.injective e)
    · obtain ⟨r, rfl⟩ := (A j).exists_increasingList_eq (mem_filter.1 ha).1
      exact ⟨(τ j).symm r, by simpa using (mem_filter.1 ha).2, by simp⟩
  · simp [hj]

private theorem exists_of_bVec_ne_zero {Q A : Word δ c} (h : bVec Q A ≠ 0) :
    ∃ T : Filling δ c, T.RowEquiv Q.filling ∧ T.vec A ≠ 0 := by
  classical
  rw [bVec, Finset.sum_apply] at h
  obtain ⟨T, hT, h⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨T, (mem_filter.1 hT).2, h⟩

/-- Lemma 20.10 (a): `b_Q` has the weight `σ(Q)`. -/
theorem wt_eq_of_bVec_ne_zero {Q A : Word δ c} (h : bVec Q A ≠ 0) : A.wt = Q.wt := by
  obtain ⟨_, ⟨σ, -, rfl⟩, h⟩ := exists_of_bVec_ne_zero h
  have e (g) : psum A.wt g = psum Q.wt g := by
    rw [← A.pwt_of_le le_rfl, ← Q.pwt_of_le le_rfl, Filling.psum_pwt h, Filling.psum_pwt (Q.vec_filling ▸ one_ne_zero)]
    exact card_equiv σ (by simp)
  exact Dom.antisymm ⟨fun g => (e g).le, e δ⟩ ⟨fun g => (e g).ge, (e δ).symm⟩

/-- The number of entries below `g` in the boxes of row `k` that belong to the first `i` columns from the right. -/
private def Filling.rowCount (T : Filling δ c) (k i g : ℕ) : ℕ := #{b : Box c | b.2.1 = k ∧ b.1.1 < i ∧ (T b).1 < g}

/-- Proof of 20.10 (a): among all arrangements of a row, the arrangement in `Q` has the largest entries in the rightmost
boxes; that is, the sum of the `ε_a` over their entries is least in the dominance order. -/
private theorem Filling.rowCount_le (hc : Monotone c) {T : Filling δ c} {Q : Word δ c} (hQ : Q.Semistandard)
    (hT : T.RowEquiv Q.filling) (k i g : ℕ) : Q.filling.rowCount k i g ≤ T.rowCount k i g := by
  obtain ⟨σ, hσ, rfl⟩ := hT
  let first : Finset (Box c) := {b | b.1.1 < i ∧ b.2.1 = k}
  let small : Finset (Box c) := {b | (Q.filling b).1 < g ∧ b.2.1 = k}
  let small' : Finset (Box c) := {b | (Q.filling (σ b)).1 < g ∧ b.2.1 = k}
  have card_small : #small' = #small := card_equiv σ (by simp [small, small', hσ])
  suffices #(first ∩ small) ≤ #(first ∩ small') by
    unfold rowCount
    convert this using 2 <;> ext <;> simp [first, small, small'] <;> tauto
  rcases (first ∩ small).eq_empty_or_nonempty with e | ⟨b, hb⟩
  · simp [e]
  have hu : first ∪ small' ⊆ first ∪ small := fun b' hb' => by
    simp only [first, small, small', mem_union, mem_inter, mem_filter, mem_univ, true_and] at hb hb' ⊢
    rcases le_total b'.1 b.1 with hle | hle
    · exact .inl ⟨lt_of_le_of_lt hle hb.1.1, by tauto⟩
    · obtain ⟨hc, hk⟩ := colLE_iff_emb.1 (hQ.colLE hc hle)
      have e : b'.2 = b.2.castLE hc := Fin.ext (by simp only [Fin.val_castLE]; omega)
      exact .inr ⟨lt_of_le_of_lt (by simpa only [Word.filling, e, Fin.le_def] using hk b.2) hb.2.1, by tauto⟩
  have := card_le_card hu
  have := card_union_add_card_inter first small
  have := card_union_add_card_inter first small'
  omega

/-- Proof of 20.10 (a): summation over the rows. -/
private theorem Filling.psum_pwt_eq_sum {T : Filling δ c} {A : Word δ c} (h : T.vec A ≠ 0) (i g : ℕ) :
    psum (A.pwt i) g = ∑ k ∈ range δ, T.rowCount k i g := by
  rw [psum_pwt h, card_eq_sum_card_fiberwise (f := fun b : Box c => b.2.1) (t := range δ)
    fun b _ => mem_range.2 (b.2.2.trans_le (A b.1).le)]
  exact sum_congr rfl fun k _ => by simp only [rowCount, filter_filter, and_comm]

private theorem Filling.rowCount_succ (T : Filling δ c) (b : Box c) (g : ℕ) :
    T.rowCount b.2 (b.1 + 1) g = T.rowCount b.2 b.1 g + if (T b).1 < g then 1 else 0 := by
  have e (b' : Box c) : b' = b ↔ b'.2.1 = b.2.1 ∧ b'.1.1 = b.1.1 := by
    refine ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun h => ?_⟩
    obtain ⟨i, k⟩ := b
    obtain ⟨i', k'⟩ := b'
    obtain rfl : i' = i := Fin.ext h.2
    exact congrArg _ (Fin.ext h.1)
  rw [← sum_ite_eq_of_mem' univ b (fun b' => if (T b').1 < g then 1 else 0) (mem_univ b), rowCount, rowCount,
    card_filter, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun b' _ => ?_
  simp only [e]
  split_ifs <;> omega

/-- Proof of 20.10 (a), last sentence: if `A = Q`, equality holds in every row and for every `i`, and `T = Q`. -/
private theorem Filling.eq_filling (hc : Monotone c) {T : Filling δ c} {Q : Word δ c} (hQ : Q.Semistandard)
    (hT : T.RowEquiv Q.filling) (h : T.vec Q ≠ 0) : T = Q.filling := by
  refine funext fun b => Fin.ext (eq_of_forall_gt_iff fun g => ?_)
  have e (i) : Q.filling.rowCount b.2 i g = T.rowCount b.2 i g :=
    (sum_eq_sum_iff_of_le fun k _ => rowCount_le hc hQ hT k i g).1
      ((psum_pwt_eq_sum (Q.vec_filling ▸ one_ne_zero) i g).symm.trans (psum_pwt_eq_sum h i g)) _
      (mem_range.2 (b.2.2.trans_le (Q b.1).le))
  have := e (b.1 + 1)
  rw [rowCount_succ, rowCount_succ, e] at this
  split_ifs at this <;> omega

/-- Lemma 20.10 (a): the coefficient of `e_Q` in `b_Q` is 1. -/
theorem bVec_self {Q : Tab ν} (hQ : Word.Semistandard Q) : bVec Q Q = 1 := by
  classical
  rw [bVec, Finset.sum_apply, sum_eq_single_of_mem Q.filling (mem_filter.2 ⟨mem_univ _, 1, fun _ => rfl, rfl⟩)
    fun T hT hne => by_contra fun h => hne (Filling.eq_filling ν.monotone_len hQ (mem_filter.1 hT).2 h),
    Q.vec_filling]

/-- Lemma 20.10 (a): the tensors `e_A` in `b_Q` have `A ⪰ Q`, so those other than `e_Q` have `A ≻ Q`. -/
theorem prec_of_bVec_ne_zero {Q A : Tab ν} (hQ : Word.Semistandard Q) (h : bVec Q A ≠ 0) : Q.Prec A := by
  refine ⟨(wt_eq_of_bVec_ne_zero h).symm, fun i => ?_⟩
  obtain ⟨T, hT, h⟩ := exists_of_bVec_ne_zero h
  refine ⟨fun g => ?_, by simp only [Filling.psum_pwt h, Filling.psum_pwt (Q.vec_filling ▸ one_ne_zero), Fin.is_lt]⟩
  rw [Filling.psum_pwt_eq_sum h, Filling.psum_pwt_eq_sum (Q.vec_filling ▸ one_ne_zero)]
  exact sum_le_sum fun k _ => Filling.rowCount_le ν.monotone_len hQ hT k i g

theorem ssCoord_mulVec (x : Tab ν → F) (Q : SST ν) : ((ssCoord ν).map Int.cast *ᵥ x) Q = x Q.1 := by
  simp [mulVec, dotProduct, ssCoord]

theorem ssCoord_mul_bMat_apply (Q Q' : SST ν) : (ssCoord ν * bMat ν) Q Q' = bVec Q'.1 Q.1 := by
  simp [mul_apply, ssCoord, bMat]

/-- Proof of 20.10 (b): the coordinate of `b_Q` at `e_Q'` is `1` for `Q' = Q`, and `0` unless `Q' ⊒ Q`; so the matrix of
these coordinates has determinant 1. -/
theorem det_ssCoord_mul_bMat (ν : Shape δ) : (ssCoord ν * bMat ν).det = 1 := by
  let : LinearOrder (SST ν) := .lift' (·.1.key) (Word.key_injective.comp Subtype.val_injective)
  rw [← det_transpose, det_of_isUpperTriangular fun Q Q' h => ?_]
  · exact prod_eq_one fun Q _ => (ssCoord_mul_bMat_apply Q Q).trans (bVec_self Q.2)
  · rw [transpose_apply, ssCoord_mul_bMat_apply]
    exact by_contra fun h0 => (prec_of_bVec_ne_zero Q.2 h0).key_le.not_gt h

private theorem isUnit_det (ν : Shape δ) : IsUnit (ssCoord ν * bMat ν).det := det_ssCoord_mul_bMat ν ▸ isUnit_one

theorem bMat_mulVec_mem [CharZero F] (z : SST ν → F) : (bMat ν).map Int.cast *ᵥ z ∈ V ν F := by
  refine Matrix.mulVec_mem_of_col (fun Q => ?_) z
  convert bVec_mem_VW (F := F) Q.1 using 2 with A
  rw [col_apply, map_apply, bMat, of_apply]

/-- Lemma 20.10 (b): the `b_Q` are linearly independent. -/
theorem linearIndependent_bVec : LinearIndependent F fun (Q : SST ν) A => (bVec Q.1 A : F) := by
  refine (mulVec_injective_iff (M := (bMat ν).map (Int.castRingHom F))).1 (Function.LeftInverse.injective
    (g := (((ssCoord ν * bMat ν)⁻¹ * ssCoord ν).map (Int.castRingHom F)).mulVec) fun z => ?_)
  rw [mulVec_mulVec, ← Matrix.map_mul, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_det ν),
    Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]

/-- By the straightening law, for the proof of (Characters). The printed proof is in `SsCoord.eq_of_coord_eq`. -/
theorem eq_of_ssCoord_eq {x y : Tab ν → F} (hx : x ∈ V ν F) (hy : y ∈ V ν F) (h : ∀ Q : SST ν, x Q.1 = y Q.1) :
    x = y :=
  sub_eq_zero.1 ((garnir_VW (sub_mem hx hy)).eq_zero ν.monotone_len fun Q hQ => sub_eq_zero.2 (h ⟨Q, hQ⟩))

theorem ssCoord_mul_yMat (ν : Shape δ) : ssCoord ν * yMat ν = 1 := by
  rw [yMat, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_det ν)]

theorem yMat_mulVec_apply (z : SST ν → F) (Q : SST ν) : ((yMat ν).map Int.cast *ᵥ z) Q.1 = z Q := by
  rw [← ssCoord_mulVec (_ *ᵥ z), mulVec_mulVec]
  simp only [← Int.coe_castRingHom, ← Matrix.map_mul, ssCoord_mul_yMat, Matrix.map_one _ (map_zero _) (map_one _),
    one_mulVec]

theorem yMat_mulVec_mem [CharZero F] (z : SST ν → F) : (yMat ν).map Int.cast *ᵥ z ∈ V ν F := by
  simp only [yMat, ← Int.coe_castRingHom, Matrix.map_mul, ← mulVec_mulVec]
  exact bMat_mulVec_mem _

theorem yMat_mulVec_coord [CharZero F] {x : Tab ν → F} (hx : x ∈ V ν F) :
    (yMat ν).map Int.cast *ᵥ (fun Q => x Q.1) = x :=
  eq_of_ssCoord_eq (yMat_mulVec_mem _) hx (yMat_mulVec_apply _)

/-- The Garnir relations cut out `V_ν`. -/
theorem Garnir.mem_V [CharZero F] {x : Tab ν → F} (hx : Garnir x) : x ∈ V ν F :=
  sub_eq_zero.1 ((hx.sub (garnir_VW (yMat_mulVec_mem fun Q => x Q.1))).eq_zero ν.monotone_len
    fun Q hQ => sub_eq_zero.2 (yMat_mulVec_apply (fun Q => x Q.1) ⟨Q, hQ⟩).symm) ▸ yMat_mulVec_mem _

theorem yMat_injective : Function.Injective ((yMat ν).map (Int.cast : ℤ → F)).mulVec :=
  Function.LeftInverse.injective (g := fun x Q => x Q.1) fun z => funext (yMat_mulVec_apply z)

theorem range_yMat [CharZero F] : LinearMap.range ((yMat ν).map (Int.cast : ℤ → F)).mulVecLin = V ν F :=
  le_antisymm (by rintro _ ⟨z, rfl⟩; exact yMat_mulVec_mem z) fun _ hx => ⟨_, yMat_mulVec_coord hx⟩

/-- PAPER. P01 Definition C.7: the `y_Q` form the basis of `V_ν` that is dual to the coordinates `x_Q`. -/
theorem yMat_spec {δ : ℕ} (ν : Shape δ) : ssCoord ν * yMat ν = 1 ∧
    LinearIndependent ℚ ((yMat ν).map (Int.cast : ℤ → ℚ)).col ∧
      Submodule.span ℚ (Set.range ((yMat ν).map (Int.cast : ℤ → ℚ)).col) = V ν ℚ :=
  ⟨ssCoord_mul_yMat ν, mulVec_injective_iff.1 yMat_injective, (range_mulVecLin _).symm.trans range_yMat⟩

theorem wt_eq_of_yMat_ne_zero {A : Tab ν} {Q : SST ν} (h : yMat ν A Q ≠ 0) : A.wt = Q.1.wt := by
  have hy := yMat_mulVec_mem (ν := ν) (Pi.single Q (1 : ℚ))
  have e := eq_of_ssCoord_eq (invariant_VW.part_mem hy Q.1.wt) hy fun Q' => by
    rw [Rep.part, yMat_mulVec_apply, ite_eq_left_iff]
    exact fun hQ => by rw [Pi.single_eq_of_ne fun e : Q' = Q => hQ (congrArg (·.1.wt) e)]
  by_contra hA
  exact h (by simpa [Rep.part, wordRep, hA] using (congrFun e A).symm)

/-- PAPER. P01, proof of Lemma D.1, Step 1: by 20.10 (a), `b_Q - y_Q` is a linear combination of the `y_Q'` with
`Q' ⊐ Q`. -/
theorem bVec_sub_yMat {δ : ℕ} {ν : Shape δ} (Q : SST ν) :
    ∃ z : SST ν → ℤ, (∀ Q', z Q' ≠ 0 → Q.1.key < Q'.1.key) ∧ bVec Q.1 - (yMat ν).col Q = yMat ν *ᵥ z := by
  have coordinates : yMat ν *ᵥ (ssCoord ν * bMat ν).col Q = bVec Q.1 := by
    rw [← mulVec_single_one, mulVec_mulVec, yMat, nonsing_inv_mul_cancel_right _ _ (isUnit_det ν), mulVec_single_one]
    rfl
  refine ⟨(ssCoord ν * bMat ν).col Q - Pi.single Q 1, fun Q' ne => ?_,
    by rw [mulVec_sub, coordinates, mulVec_single_one]⟩
  have other : Q' ≠ Q := by
    rintro rfl
    simp [ssCoord_mul_bMat_apply, bVec_self Q'.2] at ne
  have triangular : Q.1.Prec Q'.1 := prec_of_bVec_ne_zero Q.2 (by simpa [other, ssCoord_mul_bMat_apply] using ne)
  exact triangular.key_le.lt_of_ne fun e => other (Subtype.ext (Word.key_injective e).symm)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Rep δ ι} {X : Submodule ℚ (ι → ℚ)} (hX : ρ.Invariant X)
include hX

/-- The dimension of a weight space is a partial trace of the projection onto `X`. -/
theorem Rep.Invariant.finrank_inf_weightSpace (σ : Fin δ → ℕ) :
    (Module.finrank ℚ (X ⊓ ρ.weightSpace ℚ σ :) : ℚ) = ∑ i with ρ.wt i = σ, projOf X i i := by
  have p (y : ι → ℚ) : diagonal (fun i => if ρ.wt i = σ then (1 : ℚ) else 0) *ᵥ y = ρ.part σ y := by
    ext i
    simp [mulVec_diagonal, Rep.part]
  rw [← Matrix.trace_eq_finrank (P := diagonal (fun i => if ρ.wt i = σ then (1 : ℚ) else 0) * projOf X)
    ⟨fun y => ?_, fun y hy => ?_⟩]
  · simp [trace, sum_filter]
  · rw [mulVecLin_apply, ← mulVec_mulVec, p]
    exact ⟨hX.part_mem (projOf_mulVec_mem X y) σ, fun _ hj => ite_eq_right hj⟩
  · rw [mulVecLin_apply, ← mulVec_mulVec, p, projOf_mulVec hy.1]
    exact funext fun i => ite_eq_left_iff.2 fun hi => (hy.2 i hi).symm

/-- The dimensions of the weight spaces add up to the dimension. -/
theorem Rep.Invariant.finrank_eq_sum :
    Module.finrank ℚ X = ∑ σ ∈ univ.image ρ.wt, Module.finrank ℚ (X ⊓ ρ.weightSpace ℚ σ :) := by
  refine Nat.cast_injective (R := ℚ) ?_
  simp only [Nat.cast_sum, hX.finrank_inf_weightSpace]
  rw [← trace_projOf, sum_fiberwise_of_maps_to fun i hi => mem_image_of_mem _ hi]
  rfl

end

/-- PAPER. Fact 20.8 (Characters): `dim V_ν[σ]` is the number of semistandard tableaux of shape `ν` and weight `σ`. -/
theorem finrank_V_inf_weightSpace [CharZero F] (σ : Fin δ → ℕ) :
    Module.finrank F (V ν F ⊓ (tabRep ν).weightSpace F σ :) = #{Q : SST ν | Q.1.wt = σ} := by
  have hl := (mulVec_injective_iff.1 (yMat_injective (F := F) (ν := ν))).comp
    (Subtype.val : {Q : SST ν // Q.1.wt = σ} → _) Subtype.val_injective
  rw [← Fintype.card_subtype, ← finrank_span_eq_card hl]
  refine congrArg (fun W : Submodule F (Tab ν → F) => Module.finrank F W)
    (le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_))
  · rw [← yMat_mulVec_coord hx.1, mulVec_eq_sum]
    refine sum_mem fun Q _ => ?_
    by_cases hQ : Q.1.wt = σ
    · rw [op_smul_eq_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨Q, hQ⟩, rfl⟩)
    · simp [hx.2 Q.1 hQ]
  · rintro _ ⟨Q, rfl⟩
    refine ⟨by simpa using yMat_mulVec_mem (Pi.single Q.1 (1 : F)), fun A hA => ?_⟩
    exact Int.cast_eq_zero.2 (by_contra fun h => hA ((wt_eq_of_yMat_ne_zero h).trans Q.2))

/-- By (Characters), summed over the weights. -/
theorem dimV_eq_card (ν : Shape δ) : dimV ν = Fintype.card (SST ν) := by
  rw [dimV, invariant_VW.finrank_eq_sum, ← card_univ, card_eq_sum_card_fiberwise (f := fun Q : SST ν => Q.1.wt)
    fun Q _ => mem_image_of_mem (tabRep ν).wt (mem_univ Q.1)]
  exact sum_congr rfl fun σ _ => finrank_V_inf_weightSpace σ

/-- `V_(ω_k) = 𝒯_(ω_k)`: every tableau with one column is semistandard. -/
theorem V_ω [CharZero F] (k : ℕ) : V (Shape.ω δ k) F = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq (finrank_V.trans ((dimV_eq_card _).trans ?_))
  rw [Module.finrank_fintype_fun_eq_card]
  exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun A i j hij => by have := Shape.cols_ω_le (δ := δ) k; omega)

/-- Lemma 20.10 (b): the `b_Q` span `V_ν`, by (Characters). -/
theorem span_bVec [CharZero F] : Submodule.span F (Set.range fun (Q : SST ν) A => (bVec Q.1 A : F)) = V ν F :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 fun Q => bVec_mem_VW Q.1))
    (by rw [finrank_span_eq_card linearIndependent_bVec, finrank_V, dimV_eq_card])

namespace SsCoord

open scoped Classical

/-- Proof of 20.10 (b): for `x = ∑ z_Q b_Q` the coordinate `x_Q` is the sum of `z_Q` and of integral multiples of
numbers `z_Q'` with `Q' ⊏ Q` of the same weight. -/
theorem coord_sum (z : SST ν → F) (Q : SST ν) : ((bMat ν).map Int.cast *ᵥ z) Q.1 =
    z Q + ∑ Q' : SST ν with Q'.1.key < Q.1.key ∧ Q'.1.wt = Q.1.wt, bVec Q'.1 Q.1 • z Q' := by
  rw [mulVec, dotProduct, ← add_sum_erase _ _ (mem_univ Q), map_apply, bMat, of_apply, bVec_self Q.2, Int.cast_one,
    one_mul]
  refine congrArg _ (sum_subset_zero_on_sdiff (fun Q' h => ?_) (fun Q' h => ?_) fun _ _ => ?_).symm
  · exact mem_erase.2 ⟨fun e => (mem_filter.1 h).2.1.ne (e ▸ rfl), mem_univ _⟩
  · by_contra h0
    have hp := prec_of_bVec_ne_zero (A := Q.1) Q'.2 fun e => h0 (by simp [e])
    exact (mem_sdiff.1 h).2 (mem_filter.2 ⟨mem_univ _, hp.key_le.lt_of_ne fun e =>
      (mem_erase.1 (mem_sdiff.1 h).1).1 (Subtype.ext (Word.key_injective e)), hp.1⟩)
  · exact zsmul_eq_mul ..

/-- Proof of 20.10 (b): for groups `I σ` that depend on the weight only, all `x_Q` lie in them if and only if all `z_Q`
do. -/
theorem forall_mem_iff (I : (Fin δ → ℕ) → AddSubgroup F) (z : SST ν → F) :
    (∀ Q : SST ν, ((bMat ν).map Int.cast *ᵥ z) Q.1 ∈ I Q.1.wt) ↔ ∀ Q : SST ν, z Q ∈ I Q.1.wt := by
  have low (Q : SST ν) (h : ∀ Q' : SST ν, Q'.1.key < Q.1.key → z Q' ∈ I Q'.1.wt) :
      ((bMat ν).map Int.cast *ᵥ z) Q.1 ∈ I Q.1.wt ↔ z Q ∈ I Q.1.wt := by
    rw [coord_sum]
    exact (I _).add_mem_cancel_right
      (sum_mem fun Q' h' => zsmul_mem ((mem_filter.1 h').2.2 ▸ h Q' (mem_filter.1 h').2.1) _)
  refine ⟨fun h Q => ?_, fun h Q => (low Q fun Q' _ => h Q').2 (h Q)⟩
  exact (Finite.wellFounded_of_trans_of_irrefl fun Q' Q : SST ν => Q'.1.key < Q.1.key).induction
    (C := fun Q => z Q ∈ I Q.1.wt) Q fun Q ih => (low Q ih).1 (h Q)

/-- Proof of 20.10 (b): every vector of `V_ν` is of the form `∑ z_Q b_Q`. -/
theorem exists_eq [CharZero F] {x : Tab ν → F} (hx : x ∈ V ν F) : ∃ z, (bMat ν).map Int.cast *ᵥ z = x := by
  obtain ⟨z, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (span_bVec.ge hx)
  exact ⟨z, by ext; simp [mulVec, dotProduct, bMat, mul_comm]⟩

/-- Lemma 20.10 (b): a vector of `V_ν` is determined by its coordinates `x_Q`. -/
theorem eq_of_coord_eq [CharZero F] {x y : Tab ν → F} (hx : x ∈ V ν F) (hy : y ∈ V ν F)
    (h : ∀ Q : SST ν, x Q.1 = y Q.1) : x = y := by
  obtain ⟨z, hz⟩ := exists_eq (sub_mem hx hy)
  have := (forall_mem_iff (fun _ => ⊥) z).1 fun Q => hz ▸ sub_eq_zero.2 (h Q)
  rw [← sub_eq_zero, ← hz, show z = 0 from funext this, mulVec_zero]

end SsCoord

end Standard

end QL
