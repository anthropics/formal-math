/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Height.Basic
public import Mathlib.LinearAlgebra.Matrix.Integer
public import QLStatement.Base.Tasks.Gram
import QL.LinAlg.Matrix.Denominator
import QL.LinAlg.Form.Gram

/-! # The height of a matrix: products, determinants, minors, inverses -/

public section

namespace QL

open Matrix

variable {R : Type} [CommRing R] [Enc R] [Height R] {d m m' n : ℕ} {κ μ μ' ν ν' ρ : Type}

/-- `B` is `A` with zeros and ones put in. -/
abbrev Patched {R : Type} [Zero R] [One R] (A B : Matrix μ ν R) : Prop := ∀ j k, B j k = A j k ∨ B j k = 1 ∨ B j k = 0

theorem Patched.refl {R : Type} [Zero R] [One R] (A : Matrix μ ν R) : Patched A A := fun _ _ => .inl rfl

theorem Patched.updateRow_single [DecidableEq μ] {R : Type} [Zero R] [One R] (A : Matrix μ μ R) (a b) :
    Patched A (A.updateRow a (Pi.single b 1)) := fun j k => by
  rw [updateRow_apply]
  split
  · exact .inr (by rw [Pi.single_apply]; split <;> simp)
  · exact .inl rfl

namespace Tame

theorem det [Fintype μ] [DecidableEq μ] {d e M N : μ → ℕ} {A : Matrix μ μ R}
    (h : ∀ j k, Tame (d j * e k) (M j * N k) (A j k)) :
    Tame ((∏ j, d j) * ∏ k, e k) (2 ^ (Fintype.card μ * Fintype.card μ) * ((∏ j, M j) * ∏ k, N k)) A.det := by
  rw [det_apply']
  refine (sum fun σ _ => ?_).mono dvd_rfl (Nat.mul_le_mul_right _ ?_)
  · have term := prod (s := .univ) fun k _ => h (σ k) k
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, σ.prod_comp .univ d (by simp),
      σ.prod_comp .univ M (by simp)] at term
    obtain e | e := Int.units_eq_one_or (Equiv.Perm.sign σ) <;> simp only [e] <;> push_cast
    exacts [by simpa, by simpa using term.neg]
  · rw [Finset.card_univ, Fintype.card_perm, pow_mul]
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

theorem det_two_pow [Fintype μ] [DecidableEq μ] {A : Matrix μ μ R} (h : ∀ j k, Tame d (2 ^ m) (A j k)) :
    Tame (d ^ Fintype.card μ) (2 ^ (Fintype.card μ * (m + Fintype.card μ))) A.det := by
  refine (det (d := fun _ => d) (e := 1) (M := fun _ => 2 ^ m) (N := 1) (by simpa using h)).mono (by simp) ?_
  simp [← pow_mul, ← pow_add, mul_add, mul_comm]

end Tame

/-- The entries of `A` have a common denominator and absolute values of at most `m` bits. -/
@[expose] def Ht (m : ℕ) (A : Matrix μ ν R) : Prop := HtOn m fun x => ∃ j k, x = A j k

theorem ht_iff {A : Matrix μ ν R} : Ht m A ↔ ∃ d, 0 < d ∧ d ≤ 2 ^ m ∧ ∀ j k, Tame d (2 ^ m) (A j k) :=
  exists_congr fun _ =>
    and_congr_right' (and_congr_right' ⟨fun h j k => h _ ⟨j, k, rfl⟩, fun h _ ⟨j, k, e⟩ => e ▸ h j k⟩)

theorem ht_int {A : Matrix μ ν ℤ} : Ht m A ↔ ∀ j k, |A j k| ≤ 2 ^ m := by
  simp only [ht_iff, tame_int, Nat.cast_pow, Nat.cast_ofNat]
  exact ⟨fun ⟨_, h⟩ => h.2.2, fun h => ⟨1, one_pos, Nat.one_le_two_pow, h⟩⟩

theorem ht_rat {A : Matrix μ ν ℚ} :
    Ht m A ↔ ∃ d : ℕ, 0 < d ∧ d ≤ 2 ^ m ∧ ∀ j k, (∃ z : ℤ, d * A j k = z) ∧ |A j k| ≤ 2 ^ m := by
  simp only [ht_iff, tame_rat, Nat.cast_pow, Nat.cast_ofNat]

theorem HtOn.ht {S : R → Prop} {A : Matrix μ ν R} (h : HtOn m S) (e : ∀ j k, S (A j k)) : Ht m A :=
  h.mono fun _ ⟨j, k, e'⟩ => e' ▸ e j k

namespace Ht

variable {A A' : Matrix μ ν R} {B : Matrix ν ρ R}

@[gcongr] theorem mono (h : Ht m A) (e : m ≤ m') : Ht m' A := h.of_le e

theorem abs_le {A : Matrix μ ν ℚ} (h : Ht m A) (j k) : |A j k| ≤ 2 ^ m :=
  have ⟨_, _, _, h⟩ := ht_rat.1 h
  (h j k).2

theorem den_le {A : Matrix μ ν ℚ} (h : Ht m A) (j k) : (A j k).den ≤ 2 ^ m :=
  have ⟨_, h₀, hd, h⟩ := ht_iff.1 h
  ((h j k).den.den_le h₀).trans hd

theorem of_int {A : Matrix μ ν ℚ} (h : ∀ j k, (∃ z : ℤ, A j k = z) ∧ |A j k| ≤ 2 ^ m) : Ht m A :=
  ht_rat.2 ⟨1, one_pos, Nat.one_le_two_pow, by simpa using h⟩

theorem intCast {B : Matrix μ ν ℤ} (h : ∀ j k, |B j k| ≤ 2 ^ m) : Ht m (B.map ((↑) : ℤ → R)) :=
  ht_iff.2 ⟨1, one_pos, Nat.one_le_two_pow, fun j k => (Tame.intCast _).mono dvd_rfl (by zify; exact h j k)⟩

theorem of_leafCount [Enumeration μ] [Enc μ] [Enumeration ν] [Enc ν] (A : Matrix μ ν R) : Ht (leafCount A) A :=
  ((HtOn.bind .values _).of_le (leafCount_values_le (δ := ν → R) A)).ht fun j k =>
    ⟨_, List.mem_map_of_mem (Enumeration.complete j), k, rfl⟩

theorem _root_.QL.HtOn.entries [Enumeration μ] [Enc μ] [Enumeration ν] [Enc ν] (l : List (Matrix μ ν R)) :
    HtOn (leafCount l) fun x => ∃ A ∈ l, ∃ j k, x = A j k := .bind of_leafCount l

theorem col [Enumeration μ] [Enc μ] (v : μ → R) : Ht (leafCount v) (of fun j (_ : ν) => v j) :=
  (HtOn.values v).ht fun j _ => ⟨j, rfl⟩

theorem const (x : R) : Ht (leafCount x) (of fun (_ : μ) (_ : ν) => x) := (HtOn.elem x).ht fun _ _ => rfl

/-- A matrix all of whose entries occur in `A`. -/
theorem sub {κ' : Type} {C : Matrix κ κ' R} (h : Ht m A) (e : ∀ j k, ∃ j' k', C j k = A j' k') : Ht m C := h.ht e

theorem patched (h : Ht m A) (e : Patched A A') : Ht m A' := h.or_one_or_zero.ht fun j k => ⟨_, ⟨j, k, rfl⟩, e j k⟩

theorem transpose (h : Ht m A) : Ht m Aᵀ := h.sub fun j k => ⟨k, j, rfl⟩

theorem neg (h : Ht m A) : Ht m (-A) := (HtOn.neg h).ht fun j k => ⟨_, ⟨j, k, rfl⟩, rfl⟩

theorem add (h : Ht m A) (h' : Ht m' A') : Ht (m + m' + 1) (A + A') :=
  (HtOn.add h h').ht fun j k => ⟨_, _, ⟨j, k, rfl⟩, ⟨j, k, rfl⟩, rfl⟩

theorem smul (x : R) (h : Ht m A) : Ht (leafCount x + m) (x • A) :=
  ((HtOn.elem x).mul h).ht fun j k => ⟨x, _, rfl, ⟨j, k, rfl⟩, rfl⟩

theorem kronecker {A' : Matrix μ' ν' R} (h : Ht m A) (h' : Ht m' A') : Ht (m + m') (kroneckerMap (· * ·) A A') :=
  (HtOn.mul h h').ht fun j k => ⟨_, _, ⟨j.1, k.1, rfl⟩, ⟨j.2, k.2, rfl⟩, rfl⟩

theorem min (h : Ht m A) (h' : Ht m' A) : Ht (min m m') A := HtOn.min h h'

/-- A product along at most `2 ^ n` indices. -/
theorem mul_of_le [Fintype ν] (h : Ht m A) (h' : Ht m' B) (hn : Fintype.card ν ≤ 2 ^ n) : Ht (m + m' + n) (A * B) :=
  (h.dot h' hn).ht fun j k => ⟨A j, (B · k), fun l => ⟨j, l, rfl⟩, fun l => ⟨l, k, rfl⟩, rfl⟩

theorem mulVec [Fintype ν] {v : ν → R} (h : Ht m A) (h' : HtOn m' fun x => ∃ k, x = v k) (hn : Fintype.card ν ≤ 2 ^ n) :
    HtOn (m + m' + n) fun x => ∃ j, x = (A *ᵥ v) j :=
  (h.dot h' hn).mono fun _ ⟨j, e⟩ => ⟨A j, v, (⟨j, ·, rfl⟩), (⟨·, rfl⟩), e⟩

theorem mul [Fintype ν] (h : Ht m A) (h' : Ht m' B) : Ht (m + m' + Fintype.card ν) (A * B) :=
  h.mul_of_le h' Nat.lt_two_pow_self.le

theorem mul' {r : ℕ} {A : Matrix μ (Fin r) R} {B : Matrix (Fin r) ρ R} (h : Ht m A) (h' : Ht m' B) :
    Ht (m + m' + r) (A * B) := by simpa using h.mul h'

theorem one [DecidableEq μ] : Ht 0 (1 : Matrix μ μ R) :=
  ht_iff.2 ⟨1, one_pos, le_rfl, fun j k => Tame.one.of_or one_pos (by rw [one_apply]; split <;> simp)⟩

/-- The determinants of `A` with zeros and ones put in. -/
theorem dets [Fintype μ] [DecidableEq μ] {A : Matrix μ μ R} (h : Ht m A) :
    HtOn (Fintype.card μ * (m + Fintype.card μ)) fun x => ∃ B, Patched A B ∧ x = B.det := by
  obtain ⟨d, h₀, hd, h⟩ := ht_iff.1 h
  refine ⟨d ^ Fintype.card μ, by positivity, ?_, fun _ ⟨_, hB, e⟩ =>
    e ▸ .det_two_pow fun j k => (h j k).of_or (by positivity) (hB j k)⟩
  grw [hd, ← pow_mul]
  exact Nat.pow_le_pow_right two_pos (by nlinarith)

theorem det [Fintype μ] [DecidableEq μ] {A : Matrix μ μ R} (h : Ht m A) :
    Ht (Fintype.card μ * (m + Fintype.card μ)) (of fun (_ _ : Unit) => A.det) :=
  h.dets.ht fun _ _ => ⟨A, .refl A, rfl⟩

theorem mul_transpose [Fintype ν] [Enumeration μ] [Enc μ] [Enumeration ν] [Enc ν] (C : Matrix μ ν R) :
    Ht (3 * leafCount C) (C * Cᵀ) := by
  rcases isEmpty_or_nonempty μ with _ | ⟨⟨j⟩⟩
  · exact ht_iff.2 ⟨1, one_pos, Nat.one_le_two_pow, fun j => isEmptyElim j⟩
  have row : leafCount (C j) ≤ leafCount C := leafCount_apply_le (δ := fun _ => ν → R) C j
  have card : Fintype.card ν ≤ 2 ^ leafCount C :=
    (card_le_two_pow_leafCount (C j)).trans (Nat.pow_le_pow_right two_pos row)
  exact ((of_leafCount C).mul_of_le (of_leafCount C).transpose card).mono (by omega)

end Ht

section
variable {R : Type} [CommRing R] [Enc R] [Height R] {ι κ ν : Type} [Enumeration ι] [Enc ι] [Enumeration κ] [Enc κ]
  [Enumeration ν] [Enc ν] [Fintype ν]

theorem HtOn.dotProduct (u v : ν → R) : HtOn (leafCount u + leafCount v + leafCount u) (· = u ⬝ᵥ v) :=
  ((values u).dot (values v) (card_le_two_pow_leafCount u)).mono fun _ e => ⟨u, v, (⟨·, rfl⟩), (⟨·, rfl⟩), e⟩

theorem HtOn.mulVec (A : Matrix ι ν R) (v : ν → R) :
    HtOn (leafCount A + leafCount v + leafCount v) fun x => ∃ j, x = (A *ᵥ v) j :=
  (Ht.of_leafCount A).mulVec (values v) (card_le_two_pow_leafCount v)

theorem leafCount_dotProduct_le (u v : ν → R) :
    leafCount (u ⬝ᵥ v) ≤ leafCount (1 : R) * (48 * leafCount u + 36) + leafCount (1 : R) * 24 * leafCount v :=
  ((HtOn.dotProduct u v).leafCount_le rfl).trans_eq (by ring)

theorem leafCount_mul_le (A : Matrix ι ν R) (B : Matrix ν κ R) : leafCount (A * B) ≤
    leafCount A * (leafCount (Enumeration.list : List κ) + 1) +
      leafCount (1 : R) * (leafCount A * (108 * leafCount (Enumeration.list : List κ) + 24 * leafCount B)) := by
  have card_rows : Enumeration.card ι ≤ leafCount A := (card_lt_leafCount (δ := fun _ => ν → R) A).le
  have card_cols : Enumeration.card κ ≤ leafCount (Enumeration.list : List κ) := (length_lt_leafCount _).le
  have indices_le : leafCount (Enumeration.list : List ι) ≤ leafCount A := leafCount_enum_le (δ := fun _ => ν → R) A
  have rows_le : (Enumeration.list.map fun j => leafCount (A j)).sum ≤ leafCount A := sum_leafCount_le A.row
  have cols_le : (Enumeration.list.map fun k => (Enumeration.list.map fun j => leafCount (B j k)).sum).sum ≤
      leafCount B := by
    rw [leafCount_matrix B]
    omega
  have entry_le j k : leafCount ((A * B) j k) ≤
      leafCount (1 : R) * (108 * leafCount (A j)) +
        leafCount (1 : R) * (24 * (Enumeration.list.map fun j => leafCount (B j k)).sum) := by
    have inner_le : leafCount (Enumeration.list : List ν) ≤ leafCount (A j) := leafCount_enum_le (A j)
    have row_pos : 0 < leafCount (A j) := BinaryTree.size_pos _
    refine (leafCount_dotProduct_le (A j) (B · k)).trans ?_
    rw [leafCount_fun (B · k), mul_assoc, ← mul_add, ← mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  refine (leafCount_matrix_le entry_le).trans ?_
  simp only [List.sum_map_mul_left]
  grw [rows_le, cols_le, card_rows, card_cols, indices_le]
  exact le_of_eq (by ring)

end

/-- All products of at most `n` matrices with entries in `S`. -/
theorem HtOn.matrix_prod [Fintype μ] [DecidableEq μ] {S : R → Prop} (h : HtOn m S) (n : ℕ) :
    HtOn (n * (m + Fintype.card μ)) fun x =>
      ∃ l : List (Matrix μ μ R), l.length ≤ n ∧ (∀ A ∈ l, ∀ j k, S (A j k)) ∧ ∃ j k, x = l.prod j k := by
  induction n with
  | zero =>
    refine (HtOn.mono (Ht.one (μ := μ)) ?_).of_le (Nat.zero_le _)
    rintro _ ⟨l, hl, -, e⟩
    simpa [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)] using e
  | succ n ih =>
    have step := (h.union (Ht.one (μ := μ))).dot (ν := μ) ih Nat.lt_two_pow_self.le
    refine (step.of_le (le_of_eq (by ring))).mono ?_
    rintro _ ⟨_ | ⟨A, l⟩, hl, hS, j, k, rfl⟩
    · refine ⟨(1 : Matrix μ μ R) j, ((1 : Matrix μ μ R) · k), fun a => .inr ⟨j, a, rfl⟩, fun a => ?_, ?_⟩
      · exact ⟨[], n.zero_le, by simp, a, k, rfl⟩
      · simp [_root_.dotProduct, one_apply]
    · refine ⟨A j, (l.prod · k), fun a => .inl (hS A (.head _) j a), fun a => ?_, rfl⟩
      exact ⟨l, by simpa using hl, fun B hB => hS B (.tail _ hB), a, k, rfl⟩

section
variable [Fintype μ] [DecidableEq μ]

theorem Ht.adjugate_le {A : Matrix μ μ R} (h : Ht m A) : Ht (Fintype.card μ * (m + Fintype.card μ)) A.adjugate :=
  h.dets.ht fun j k => ⟨_, Patched.updateRow_single A k j, adjugate_apply ..⟩

/-- A determinant whose rows come from different rows of `A`, with zeros and ones put in. -/
@[expose] def IsMinor {R : Type} [CommRing R] (A : Matrix μ μ R) (x : R) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (e : κ → μ) (B : Matrix κ κ R), e.Injective ∧
    (∀ j k, ∃ l, B j k = A (e j) l ∨ B j k = 1 ∨ B j k = 0) ∧ x = B.det

theorem IsMinor.of_patched {R : Type} [CommRing R] {A B : Matrix μ μ R} (h : Patched A B) :
    IsMinor A B.det := ⟨μ, _, _, id, B, Function.injective_id, fun j k => ⟨k, h j k⟩, rfl⟩

theorem Ht.minors {A : Matrix μ μ R} (h : Ht m A) : HtOn (Fintype.card μ * (m + Fintype.card μ)) (IsMinor A) := by
  obtain ⟨d, h₀, hd, h⟩ := ht_iff.1 h
  refine ⟨d ^ Fintype.card μ, by positivity, ?_, ?_⟩
  · grw [hd, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  rintro _ ⟨κ, _, _, e, B, he, hB, rfl⟩
  have card := Fintype.card_le_of_injective e he
  exact (Tame.det_two_pow fun j k => have ⟨l, hl⟩ := hB j k; (h (e j) l).of_or (by positivity) hl).mono
    (pow_dvd_pow _ card) (Nat.pow_le_pow_right two_pos (by gcongr))

variable [Enumeration μ] [Enc μ]

/-- The denominators and the absolute values of the rows multiply; so the height is linear in the size. -/
theorem HtOn.minors (A : Matrix μ μ R) : HtOn (2 * leafCount A) (IsMinor A) := by
  choose d h₀ hd row using fun j => HtOn.values (A j)
  have hD : ∏ j, d j ≤ 2 ^ leafCount A := prod_le_two_pow A.row hd
  refine ⟨∏ j, d j, Finset.prod_pos fun j _ => h₀ j, hD.trans (Nat.pow_le_pow_right two_pos (by omega)), ?_⟩
  rintro _ ⟨κ, _, _, e, B, he, hB, rfl⟩
  have sub {f : μ → ℕ} : ∏ j, f (e j) ∣ ∏ j, f j := by
    rw [← Finset.prod_image (f := f) he.injOn]
    exact Finset.prod_dvd_prod_of_subset _ _ f (Finset.subset_univ _)
  have card : Fintype.card κ * Fintype.card κ ≤ leafCount A :=
    (Nat.mul_self_le_mul_self (Fintype.card_le_of_injective e he)).trans (Enumeration.card_eq μ ▸ card_mul_card_le A)
  refine (Tame.det (d := fun j => d (e j)) (e := 1) (M := fun j => 2 ^ leafCount (A (e j))) (N := 1) fun j k => ?_).mono
    (by simpa using sub) ?_
  · obtain ⟨l, hl⟩ := hB j k
    simpa using (row (e j) _ ⟨l, rfl⟩).of_or (by positivity) hl
  · have rows := (Nat.le_of_dvd (by positivity) (sub (f := fun j => 2 ^ leafCount (A j)))).trans
      (prod_le_two_pow A.row fun _ => le_rfl)
    simp only [Pi.one_apply, Finset.prod_const_one, mul_one, two_mul, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos card) rows

theorem Ht.adjugate (A : Matrix μ μ R) : Ht (2 * leafCount A) A.adjugate :=
  (HtOn.minors A).ht fun j k => adjugate_apply A j k ▸ .of_patched (Patched.updateRow_single A k j)

variable [Fintype ν] [Enumeration ν] [Enc ν]

omit [Enumeration ν] [Enc μ] [Enc ν] in
/-- The determinants of a Gram matrix, with zeros and ones put in, if the heights `b j` of the rows add up to `β`. -/
theorem HtOn.gram_minors_of (C : Matrix μ ν R) {b : μ → ℕ} {β : ℕ}
    (rows : ∀ j, HtOn (b j) fun x => ∃ k, x = C j k) (length : ∀ j, Fintype.card ν ≤ 2 ^ b j) (total : ∑ j, b j ≤ β)
    (cells : Enumeration.card μ * Enumeration.card μ ≤ β) :
    HtOn (4 * β) fun x => ∃ B, Patched (C * Cᵀ) B ∧ x = B.det := by
  choose d h₀ hd row using rows
  have pos : 0 < ∏ j, d j := Finset.prod_pos fun j _ => h₀ j
  have hM : ∏ j, 2 ^ b j ≤ 2 ^ β := by
    rw [Finset.prod_pow_eq_pow_sum]
    exact Nat.pow_le_pow_right two_pos total
  have hD : ∏ j, d j ≤ 2 ^ β := (Finset.prod_le_prod fun j _ => hd j).trans hM
  have hn := Nat.pow_le_pow_right two_pos cells
  refine ⟨(∏ j, d j) * ∏ j, d j, mul_pos pos pos, ?_, ?_⟩
  · grw [hD, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  rintro _ ⟨B, hB, rfl⟩
  refine (Tame.det (d := d) (e := d) (M := fun j => 2 ^ b j * 2 ^ b j) (N := fun j => 2 ^ b j)
    fun j k => ?_).mono dvd_rfl ?_
  · refine Tame.of_or ((Tame.dotProduct (row j _ ⟨·, rfl⟩) (row k _ ⟨·,
      rfl⟩)).mono dvd_rfl ?_) (by positivity) (hB j k)
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ (length j)
  · rw [Finset.prod_mul_distrib, ← Enumeration.card_eq]
    grw [hn, hM]
    exact le_of_eq (by ring)

/-- The determinants of the Gram matrix of at most as many rows as columns, with zeros and ones put in. -/
theorem HtOn.gram_minors (C : Matrix μ ν R) (hr : Enumeration.card μ ≤ Enumeration.card ν) :
    HtOn (4 * leafCount C) fun x => ∃ B, Patched (C * Cᵀ) B ∧ x = B.det :=
  gram_minors_of C (fun j => .values (C j)) (fun j => card_le_two_pow_leafCount (C j))
    (finsetSum_leafCount_le C.row)
    ((Nat.mul_le_mul_left _ hr).trans (card_mul_card_le C))

/-- The determinants of the Gram matrix of at most as many columns as rows, with zeros and ones put in. -/
theorem HtOn.colGram_minors (C : Matrix ν μ R) (hr : Enumeration.card μ ≤ Enumeration.card ν) :
    HtOn (4 * (2 * leafCount C)) fun x => ∃ B, Patched (Cᵀ * C) B ∧ x = B.det := by
  have cells : Enumeration.card μ * Enumeration.card μ ≤ leafCount C :=
    (Nat.mul_le_mul_right _ hr).trans (card_mul_card_le C)
  refine gram_minors_of Cᵀ (b := fun j => leafCount (Enumeration.list.map fun k => C k j))
    (fun j => (list _).mono fun _ ⟨k, e⟩ => e ▸ List.mem_map_of_mem (Enumeration.complete k)) (fun j => ?_) ?_
      (by omega)
  · have length := length_lt_leafCount (Enumeration.list.map fun k => C k j)
    rw [List.length_map] at length
    exact Enumeration.card_eq ν ▸ (length.trans Nat.lt_two_pow_self).le
  · have columns : Enumeration.card μ ≤ leafCount C := (Nat.le_mul_self _).trans cells
    have entries := leafCount_matrix C
    simp only [leafCount_list, List.map_map, Function.comp_def, Finset.sum_add_distrib, ← Enumeration.sum_map_list]
    simp only [List.map_const', List.sum_replicate_nat, mul_one]
    exact (Nat.add_le_add (by omega) columns).trans_eq (two_mul _).symm

end

/-- `A⁻¹ = adj(A) / det A`, where `D` is a denominator of all minors. -/
theorem Ht.inv_of_minors [Fintype μ] [DecidableEq μ] {A : Matrix μ μ ℚ} {D a b : ℕ} (h₀ : 0 < D) (hD : D ≤ 2 ^ a)
    (det : Tame D (2 ^ b) A.det) (adjugate : ∀ j k, Tame D (2 ^ b) (A.adjugate j k)) : Ht (a + b) A⁻¹ :=
  (HtOn.div h₀ hD det).ht fun j k => ⟨_, adjugate j k, by
    rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, inv_mul_eq_div]⟩

theorem Ht.inv_of_leafCount [Fintype μ] [DecidableEq μ] [Enumeration μ] [Enc μ] (A : Matrix μ μ ℚ) :
    Ht (4 * leafCount A) A⁻¹ :=
  have ⟨_, pos, le, minors⟩ := HtOn.minors A
  (inv_of_minors pos le (minors _ (.of_patched (.refl A))) fun j k =>
    adjugate_apply A j k ▸ minors _ (.of_patched (Patched.updateRow_single A k j))).mono (by omega)

theorem Ht.inv [Fintype μ] [DecidableEq μ] {A : Matrix μ μ ℚ} (h : Ht m A) :
    Ht (Fintype.card μ * (2 * m + Fintype.card μ)) A⁻¹ := by
  obtain ⟨d, h₀, hd, h⟩ := ht_iff.1 h
  have hD : d ^ Fintype.card μ ≤ 2 ^ (Fintype.card μ * m) := by grw [hd, ← pow_mul, mul_comm]
  refine (inv_of_minors (by positivity) hD (.det_two_pow h) fun j k => adjugate_apply A j k ▸ .det_two_pow fun a b =>
    (h a b).of_or (by positivity) (Patched.updateRow_single A k j a b)).mono (le_of_eq (by ring))

/-- The powers `A ^ t`, `t ≤ n`, have a common denominator and bound. -/
theorem Ht.powers [Fintype μ] [DecidableEq μ] {A : Matrix μ μ R} (h : Ht m A) (n : ℕ) :
    HtOn (n * (m + Fintype.card μ)) fun x => ∃ t ≤ n, ∃ j k, x = (A ^ t) j k := by
  refine (HtOn.matrix_prod (μ := μ) h n).mono ?_
  rintro _ ⟨t, ht, j, k, rfl⟩
  refine ⟨.replicate t A, by simpa, fun B hB a b => ⟨a, b, ?_⟩, j, k, by simp⟩
  rw [List.eq_of_mem_replicate hB]

section
variable [Fintype μ] [Fintype ν]

theorem Ht.matrix_den_le {A : Matrix μ ν ℚ} (h : Ht m A) : A.den ≤ 2 ^ m :=
  have ⟨_, pos, le, entries⟩ := ht_rat.1 h
  (Nat.le_of_dvd pos (A.den_dvd_iff_int.2 fun j k => (entries j k).1)).trans le

/-- Clearing the denominators at most doubles the height. -/
theorem Ht.num {A : Matrix μ ν ℚ} (h : Ht m A) : Ht (m + m) A.num := by
  refine ht_int.2 fun j k => (Int.cast_le (R := ℚ)).1 ?_
  rw [Int.cast_abs, A.cast_num, abs_mul, Nat.abs_cast, Int.cast_pow, pow_add]
  exact mul_le_mul (mod_cast h.matrix_den_le) (h.abs_le j k) (abs_nonneg _) (by positivity)

end

theorem Ht.rowsGram {r g m h : ℕ} {G : Matrix (Fin r) (Fin r) ℚ} {B : Matrix (Fin g) (Fin r) ℤ} (hG : Ht m G)
    (hB : ∀ j k, |B j k| ≤ 2 ^ h) : Ht (h + m + r + h + r) (rowsGram G B) :=
  rowsGram_eq G B ▸ ((Ht.intCast hB).mul' hG).mul' (Ht.intCast hB).transpose

end QL
