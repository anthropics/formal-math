/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Matrix.Basic
import QL.LinAlg.Det.Bird

/-! # Polynomial time: determinants (by Bird's algorithm without divisions), adjugates, inverses -/

public section

namespace QL

open Matrix BirdDet.Spec

section
variable {R : Type} [CommRing R] [Enc R] [Height R]

private theorem tame_bird {n d M : ℕ} {A : Matrix (Fin n) (Fin n) R} (h : ∀ a b, Tame d M (A a b)) (t : ℕ)
    (a b : Fin n) :
    Tame (d ^ (t + 1)) ((2 * n) ^ t * M ^ (t + 1)) ((stepEntry A)^[t] A a b) := by
  induction t generalizing a b with
  | zero => simpa using h a b
  | succ t ih =>
    have card_le : (Finset.Ioi a).card ≤ n := by simp; omega
    have entry := ((Tame.sum fun k (_ : k ∈ Finset.Ioi a) => ih k k).neg.mul (h a b)).add
      (Tame.sum fun k (_ : k ∈ Finset.Ioi a) => (ih a k).mul (h k b))
    rw [Function.iterate_succ_apply', stepEntry_eq, of_apply]
    refine entry.mono (pow_succ d _).symm.dvd ?_
    grw [card_le]
    exact le_of_eq (by ring)

/-- The entries of the matrices of Bird's algorithm. -/
private theorem htOn_bird {n m N : ℕ} {A : Matrix (Fin n) (Fin n) R} (h : Ht m A) (hn : n ≤ N) :
    HtOn ((N + 1 + m) * N) fun x => ∃ t ≤ n - 1, ∃ a b, x = (stepEntry A)^[t] A a b := by
  obtain ⟨d, d_pos, d_le, tame⟩ := ht_iff.1 h
  refine ⟨d ^ N, by positivity, ?_, ?_⟩
  · grw [d_le, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  rintro _ ⟨t, ht, a, b, rfl⟩
  have steps_le : t + 1 ≤ N := by have := a.pos; omega
  have factor_le : 2 * n ≤ 2 ^ (N + 1) := by have := N.lt_two_pow_self; omega
  refine (tame_bird tame t a b).mono (pow_dvd_pow _ steps_le) ?_
  calc (2 * n) ^ t * (2 ^ m) ^ (t + 1) ≤ (2 ^ (N + 1)) ^ t * (2 ^ m) ^ (t + 1) := by gcongr
    _ ≤ (2 ^ (N + 1)) ^ N * (2 ^ m) ^ N := by
        gcongr
        all_goals first | exact Nat.one_le_two_pow | omega
    _ = 2 ^ ((N + 1 + m) * N) := by ring

private theorem leafCount_det_le {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι] (A : Matrix ι ι R)
    {B : Matrix ι ι R} (h : Patched A B) :
    leafCount B.det ≤ leafCount (1 : R) * (24 * (2 * leafCount A) + 36) :=
  (HtOn.minors A).leafCount_le (.of_patched h)

theorem den_le_two_pow {μ κ : Type} [Fintype μ] [Enumeration μ] [Enc μ] [Fintype κ] [Enumeration κ] [Enc κ]
    (Q : Matrix μ κ ℚ) :
    Q.den ≤ 2 ^ leafCount Q :=
  (Ht.of_leafCount Q).matrix_den_le

end

variable {Γ : Ctx} {ι κ : Γ.ι → Type}
  [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)]
  [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)]

open scoped PRing

section
variable {R : Γ.ι → Type} [∀ i, CommRing (R i)] [∀ i, Enc (R i)] [PRing R] {A : ∀ i, Matrix (ι i) (ι i) (R i)}

/-- The list of the indices below `n` is as long as a square of side `n`. -/
@[extract_inline]
theorem PolyEnum.fin_of_sq {n : Γ.ι → ℕ} (hn : PolyU Γ n) (cells : PBd Γ fun i => n i * n i) :
    PolyEnum Γ fun i => Fin (n i) :=
  have indices := PolyEnum.fin hn
  indices.resize ((indices.leafCount.min (((PBd.const 3).mul cells).add (.const 1))).of_le fun i =>
    le_min le_rfl (leafCount_finRange_le (n i)))

namespace Poly

private theorem bird_step {n : Γ.ι → ℕ} {A F : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (R i)} {S : ∀ i, R i → Prop}
    (h1 : Poly Γ fun i => (1 : R i)) (hn : PolyEnum Γ fun i => Fin (n i)) (hA : Poly Γ A) (hF : Poly Γ F)
    (hS : Small Γ R S) (eA : ∀ i a b, S i (A i a b)) (eF : ∀ i a b, S i (F i a b)) :
    Poly Γ fun i => stepEntry (A i) (F i) := by
  have later : Poly (Γ.all fun i => Fin (n i) × Fin (n i)) fun p => Finset.Ioi p.2.1.1 :=
    finset_Ioi hn.weaken var.fst (fin_le var.fst var.snd)
  have entry {Δ : Ctx} {φ : Δ.ι → Γ.ι} (o : Δ.Le Γ φ) {X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (R i)} (hX : Poly Γ X)
      (eX : ∀ i a b, S i (X i a b)) {a b : ∀ j, Fin (n (φ j))} (ha : Poly Δ a) (hb : Poly Δ b) :
      Poly Δ fun j => X (φ j) (a j) (b j) :=
    ((hX.le o).mapp ha hb).resize_small (hS.le o) fun _ => eX ..
  refine congr (matrix_ext hn hn (ring_add (ring_mul (ring_neg ?_ h1.weaken) ?_ h1.weaken) ?_ h1.weaken))
    fun i => (stepEntry_eq _ _).symm
  · exact finset_sum h1.weaken later (entry Ctx.Le.refl.ext⁺ hF eF var var)
  · exact entry Ctx.Le.refl.ext hA eA var.fst var.snd
  · exact finset_sum h1.weaken later (ring_mul (entry Ctx.Le.refl.ext⁺ hF eF var.weaken.fst var)
        (entry Ctx.Le.refl.ext⁺ hA eA var var.weaken.snd) h1.weaken.weaken)

/-- Bird's algorithm on a matrix `B`, with bounds for the sizes of its matrices and of their entries. -/
private theorem det_bird {n : Γ.ι → ℕ} {B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (R i)} (h1 : Poly Γ fun i => (1 : R i))
    (hn : PolyU Γ n) (indices : PolyEnum Γ fun i => Fin (n i)) (hB : Poly Γ B)
    (entries : Small Γ R fun i x => ∃ j ≤ n i - 1, ∃ a b, x = (stepEntry (B i))^[j] (B i) a b)
    (matrices : Small Γ (fun i => Matrix (Fin (n i)) (Fin (n i)) (R i)) fun i x =>
      ∃ j ≤ n i - 1, x = (stepEntry (B i))^[j] (B i)) :
    Poly Γ fun i => (B i).det := by
  have steps : PolyU Γ fun i => n i - 1 := un_sub hn (const (UnaryNumber.mk 1))
  have last : Poly Γ fun i => (stepEntry (B i))^[n i - 1] (B i) := by
    refine iterate steps hB (bird_step h1.weaken indices.weaken hB.weaken var entries.weaken ?_ ?_) matrices
    · exact fun _ a b => ⟨0, Nat.zero_le _, a, b, rfl⟩
    · rintro ⟨_, _, j, hj, rfl⟩ a b
      exact ⟨j, hj.le, a, b, rfl⟩
  refine congr (dite (nat_lt (const 0) hn.toPoly) ?_ h1.weakenSub) fun i => (Matrix.det_eq_bird (B i)).symm
  refine ring_mul ((h1.ring_neg h1).ring_pow steps h1).weakenSub ?_ h1.weakenSub
  exact (last.weakenSub.mapp (fin_mk (const 0)) (fin_mk (const 0))).resize_small entries.weakenSub fun _ =>
    ⟨_, le_rfl, _, _, rfl⟩

/-- The determinant, from the numbers of the rows and bounds for the height and for the number of entries. -/
private theorem det_of_cells [∀ i, Height (R i)] {m : Γ.ι → ℕ} (h1 : Poly Γ fun i => (1 : R i)) (hι : PolyEnum Γ ι)
    (hA : Poly Γ A) (hm : PBd Γ m) (h : ∀ i, Ht (m i) (A i))
    (cells : PBd Γ fun i => Enumeration.card (ι i) * Enumeration.card (ι i))
    (indices : PolyEnum Γ fun i => Fin (Enumeration.card (ι i))) : Poly Γ fun i => (A i).det := by
  let n i := Enumeration.card (ι i)
  have card : PolyU Γ n := hι.enumCard
  let C i := (A i).submatrix (Enumeration.equiv (ι i)) (Enumeration.equiv (ι i))
  have entries : Small Γ R fun i x => ∃ j ≤ n i - 1, ∃ a b, x = (stepEntry (C i))^[j] (C i) a b :=
    .htOn h1 (by poly) fun i => htOn_bird ((h i).sub fun _ _ => ⟨_, _, rfl⟩) le_rfl
  have matrices : Small Γ (fun i => Matrix (Fin (n i)) (Fin (n i)) (R i))
      fun i x => ∃ j ≤ n i - 1, x = (stepEntry (C i))^[j] (C i) := by
    obtain ⟨b, hb, le⟩ := entries
    refine .of_le (indices.leafCount.add ((card.bd.mul indices.leafCount).add (cells.mul hb))) ?_
    rintro i _ ⟨j, hj, rfl⟩
    simpa using! leafCount_matrix_le_of_le fun a c => le i _ ⟨j, hj, a, c, rfl⟩
  have hC : Poly Γ C := (submatrix indices indices hA (enumEquiv hι.weaken var) (enumEquiv hι.weaken var)).resize_small
    matrices fun _ => ⟨0, Nat.zero_le _, rfl⟩
  exact (hC.share fun hC => det_bird h1.weaken card.weaken indices.weaken hC entries.weaken matrices.weaken).congr
    fun i => det_submatrix_equiv_self (Enumeration.equiv _) (A i)

omit [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enc.Injective (ι i)] [PRing R] [∀ i, CommRing (R i)] in
/-- The number of entries, from the index set or from the size. -/
theorem card_sq_bd (hι : PolyEnum Γ ι) (hA : Poly Γ A) :
    PBd Γ fun i => Enumeration.card (ι i) * Enumeration.card (ι i) :=
  (hι.enumCard.bd.mul hι.enumCard.bd).better (.cells hA)

/-- The determinant, from a bound for the height. -/
@[extract_inline]
theorem det_of_ht [∀ i, Height (R i)] {m : Γ.ι → ℕ} (h1 : Poly Γ fun i => (1 : R i)) (hι : PolyEnum Γ ι)
    (hA : Poly Γ A) (hm : PBd Γ m) (h : ∀ i, Ht (m i) (A i)) : Poly Γ fun i => (A i).det :=
  have cells := card_sq_bd hι hA
  det_of_cells h1 hι hA hm h cells (.fin_of_sq hι.enumCard cells)

variable [∀ i, Height (R i)]

/-- The determinant of `A` with zeros and ones put in. -/
@[extract_inline]
private theorem det_like {B : ∀ i, Matrix (ι i) (ι i) (R i)} (h1 : Poly Γ fun i => (1 : R i)) (hι : PolyEnum Γ ι)
    (hA : Poly Γ A) (hB : Poly Γ B) (h : ∀ i, Patched (A i) (B i))
    (cells : PBd Γ fun i => Enumeration.card (ι i) * Enumeration.card (ι i)) (low : Low Γ A) :
    Poly Γ fun i => (B i).det :=
  have ⟨_, hm, height⟩ := low
  have value := det_of_cells h1 hι hB hm (fun i => (height i).patched (h i)) cells (.fin_of_sq hι.enumCard cells)
  value.resize (value.leafCount.better (PBd.of_le (by poly) fun i => leafCount_det_le _ (h i)))

@[extract_inline]
theorem det (h1 : Poly Γ fun i => (1 : R i)) (hA : Poly Γ A) (hι : Known hA.enum_of_matrix := by poly)
    (cells : Known (card_sq_bd hι hA) := by poly) (low : Known (Low.of_poly hA) := by poly) :
    Poly Γ fun i => (A i).det := det_like h1 hι hA hA (fun _ => .refl _) cells low

omit [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Height (R i)] in
/-- A matrix with an entry shows its ring. -/
theorem one_at (hA : Poly Γ A) : Poly (Γ.all fun i => ι i × ι i) fun p => (1 : R p.1) :=
  (hA.weaken.mapp var.fst var.snd).ring_one_of

@[extract_inline]
private theorem adjugate_at (hA : Poly Γ A) (h1 : Poly (Γ.all fun i => ι i × ι i) fun p => (1 : R p.1))
    (hι : PolyEnum Γ ι) (cells : PBd Γ fun i => Enumeration.card (ι i) * Enumeration.card (ι i)) (low : Low Γ A) :
    Poly (Γ.all fun i => ι i × ι i) fun p => (A p.1).adjugate p.2.1.1 p.2.1.2 :=
  (det_like h1 hι.weaken hA.weaken (hA.weaken.updateRow var.snd (pi_single hι.weaken var.fst h1 h1.ring_zero))
    (fun _ => .updateRow_single _ _ _) cells.weaken (low.le Ctx.Le.refl.ext)).congr fun _ => (adjugate_apply ..).symm

omit [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [PRing R] [∀ i, Height (R i)] [∀ i, CommRing (R i)]
  [∀ i, Enc.Injective (ι i)] in
/-- A matrix from its entries, of the shape of `A`. -/
private theorem ext_like {B : ∀ i, Matrix (ι i) (ι i) (R i)} (hA : Poly Γ A) (hι : PolyEnum Γ ι)
    (cells : PBd Γ fun i => Enumeration.card (ι i) * Enumeration.card (ι i))
    (h : Poly (Γ.all fun i => ι i × ι i) fun p => B p.1 p.2.1.1 p.2.1.2) : Poly Γ B :=
  have places : Small Γ (fun i => ι i × ι i) fun _ _ => True := (hι.small.prod hι.small).mono (by simp)
  resize_min (.like hA (places.image (f := fun i p => B i p.1 p.2) h) cells) (fun _ j k => ⟨(j, k), trivial, rfl⟩)
    (matrix_ext hι hι h)

theorem adjugate (hA : Poly Γ A) (h1 : Known hA.one_at := by poly) (hι : Known hA.enum_of_matrix := by poly)
    (cells : Known (card_sq_bd hι hA) := by poly) (low : Known (Low.of_poly hA) := by poly) :
    Poly Γ fun i => (A i).adjugate := ext_like hA hι cells (adjugate_at hA h1 hι cells low)

/-- The inverse over a ring, from the inverse of the determinant. -/
theorem matrix_inv_of (hA : Poly Γ A) (h : Poly Γ fun i => Ring.inverse (A i).det)
    (h1 : Known hA.one_at := by poly) (hι : Known hA.enum_of_matrix := by poly)
    (cells : Known (card_sq_bd hι hA) := by poly) (low : Known (Low.of_poly hA) := by poly) :
    Poly Γ fun i => (A i)⁻¹ :=
  ext_like hA hι cells ((h.weaken.ring_mul (adjugate_at hA h1 hι cells low) h1).congr fun _ => by rw [inv_def]; rfl)

/-- Inverses over a field. -/
theorem matrix_inv {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, Enc (K i)] [PField K] [∀ i, Height (K i)]
    {A : ∀ i, Matrix (ι i) (ι i) (K i)} (hA : Poly Γ A) (h1 : Known hA.one_at := by poly)
    (hι : Known hA.enum_of_matrix := by poly) (cells : Known (card_sq_bd hι hA) := by poly)
    (low : Known (Low.of_poly hA) := by poly) : Poly Γ fun i => (A i)⁻¹ :=
  ext_like hA hι cells ((((det h1 hA.weaken (Poly.weaken hι) (PBd.weaken cells)
    (Low.le low Ctx.Le.refl.ext)).field_inv h1).ring_mul (adjugate_at hA h1 hι cells low) h1).congr
      fun _ => by rw [inv_def, Ring.inverse_eq_inv']; rfl)

end Poly

end

namespace Poly

/-! ### Denominators -/

variable {κ : Γ.ι → Type} [∀ i, Fintype (κ i)] [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)] {Q : ∀ i, Matrix (ι i) (κ i) ℚ}

omit [∀ i, DecidableEq (ι i)] [∀ i, Enc.Injective (ι i)] in
theorem matrix_den (hQ : Poly Γ Q) (low : Known (Low.of_poly hQ) := by poly) : Poly Γ fun i => (Q i).den := by
  obtain ⟨m, hm, height⟩ := low
  have entries : Poly Γ fun i => (Enumeration.list.map (Q i).row).flatMap fun r => Enumeration.list.map r :=
    hQ.rows.values.list_flatMap var.values
  refine resize ?_ (PBd.of_le (by poly) fun i => leafCount_nat_le_of_le (height i).matrix_den_le)
  refine (entries.list_map (f := fun _ => Rat.den) var.rat_den).nat_list_lcm.congr fun i => eq_of_forall_dvd fun _ => ?_
  simp only [List.foldr_lcm_dvd, den_dvd_iff, List.forall_mem_map, List.forall_mem_flatMap, Enumeration.complete,
    true_imp_iff, row_apply]

omit [∀ i, DecidableEq (ι i)] [∀ i, Enc.Injective (ι i)] in
theorem matrix_num (hQ : Poly Γ Q) (cells : Known (PBd.cells hQ) := by poly)
    (low : Known (Low.of_poly hQ) := by poly) : Poly Γ fun i => (Q i).num :=
  (Low.num low).resize_like (.const 1) hQ (let_ (f := fun i (d : ℕ) => (Q i).map fun q => (d * q).num)
    (hQ.matrix_den low) (hQ.weaken.matrix_map (var.weaken.rat_natCast.rat_mul var).rat_num)) cells

attribute [poly] det adjugate matrix_inv matrix_den matrix_num
attribute [poly low] matrix_inv_of

end Poly

end QL
