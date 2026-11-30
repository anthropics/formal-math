/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.LS19.Order.Compute

/-! # Heights of the coordinates in a CM-order -/

public section

namespace QL.LS

open Module Matrix

section One

variable {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] {x y : K} {a b : ℕ}

theorem norm_map_le (ψ : K →+* ℂ) (x : K) : ‖ψ x‖ ≤ 2 ^ leafCount x :=
  (norm_le_house x ψ).trans (TableAlg.house_le_leafCount x)

/-- The coordinates of `x` have the height `a`. -/
@[expose] def CoHt (a : ℕ) (x : K) : Prop := HtOn a fun q => ∃ l, q = coordQ x l

theorem CoHt.mono (h : CoHt a x) (le : a ≤ b) : CoHt b x := HtOn.of_le h le

theorem leafCount_starMat_le (x : K) : leafCount (starMat K) ≤ leafCount x := by
  exact (Nat.le_add_left ..).trans (Described.leafCount_data_le x)

theorem coHt_leafCount (x : K) : CoHt (leafCount x) x := (HtOn.values (coordQ x)).of_le (TableAlg.leafCount_coord_le x)

theorem coHt_of_repr {t : order K} (h : ∀ j, |(basisZ K).repr t j| ≤ 2 ^ a) : CoHt a (t : K) := by
  refine ⟨1, one_pos, Nat.one_le_two_pow, ?_⟩
  rintro _ ⟨l, rfl⟩
  rw [coordQ_coe]
  exact tame_rat.2
    ⟨⟨_, by simp [ratV]; rfl⟩, by simpa [ratV] using (mod_cast h l : |((basisZ K).repr t l : ℚ)| ≤ 2 ^ a)⟩

theorem CoHt.leafCount_le (h : CoHt a x) (y : K) : leafCount x ≤ leafCount y + rank K * (6 * a + 8) :=
  TableAlg.leafCount_le_of_htOn h y

private theorem card_le : Fintype.card (Fin (rank K)) ≤ 2 ^ rank K :=
  (Fintype.card_fin _).trans_le Nat.lt_two_pow_self.le

theorem CoHt.leftMulMatrix (h : CoHt a x) :
    Ht (a + leafCount (table K) + rank K) (Algebra.leftMulMatrix (basisQ K) x) :=
  (HtOn.dot h (htOn_tab_rat (table K)) card_le).ht fun l j => ⟨coordQ x, fun k => table K k l j, fun k => ⟨k, rfl⟩,
    fun k => ⟨k, l, j, rfl⟩, by simp only [leftMulMatrix_eq_table, coordQ_basis_mul]⟩

theorem CoHt.mul (h : CoHt a x) (h' : CoHt b y) : CoHt (a + leafCount (table K) + rank K + b + rank K) (x * y) :=
  (h.leftMulMatrix.mulVec h' card_le).mono fun _ => .imp fun l e => e.trans (congrFun (QL.equivFun_mul _ x y) l)

theorem CoHt.pow (h : CoHt a x) (k : ℕ) :
    CoHt (k * (a + leafCount (table K) + rank K + rank K) + leafCount (1 : K)) (x ^ k) := by
  induction k with
  | zero => simpa using coHt_leafCount (1 : K)
  | succ k ih => exact pow_succ' x k ▸ (h.mul ih).mono (by rw [add_one_mul]; omega)

theorem CoHt.star (h : CoHt a x) : CoHt (leafCount (starMat K) + a + rank K) (star x) :=
  ((Ht.intCast (abs_entry_le_leafCount (starMat K))).mulVec h card_le).mono fun _ =>
    .imp fun l e => e.trans (congrFun (coordQ_star x) l)

theorem CoHt.abs_num_le (h : CoHt a x) (l) : |(coordQ x l).num| ≤ 2 ^ (a + a) := by
  obtain ⟨d, pos, le, tame⟩ := h
  obtain ⟨⟨z, hz⟩, abs_le⟩ := tame_rat.1 (tame _ ⟨l, rfl⟩)
  have den : ((coordQ x l).den : ℚ) ≤ 2 ^ a := mod_cast (Rat.den_le_of_mul_eq pos hz).trans le
  rw [← Int.cast_le (R := ℚ), Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
  push_cast at abs_le ⊢
  grw [abs_le, den, pow_add]

private theorem leafCount_one_le_of_coHt {n : ℕ} (cube : rank K * (rank K * rank K) ≤ n)
    (mul : ∀ k j, CoHt a (basisQ K k * basisQ K j)) (conj : ∀ k, CoHt a (star (basisQ K k))) :
    leafCount (1 : K) ≤ 2 ^ 13 * ((rank K + 1) * ((n + 1) * (2 * (rank K).size + 6 * a + 8 + rank K))) := by
  set X := 2 * (rank K).size + 6 * a + 8 with hX
  have indices : leafCount (Enumeration.list : List (Fin (rank K))) ≤ rank K * X + 1 := by
    refine (leafCount_le_mul (k := X) fun j _ => ?_).trans_eq (by rw [← Enumeration.card, Enumeration.card_fin])
    exact (leafCount_nat_le_of_lt (j.2.trans (rank K).lt_size_self)).trans (by omega)
  have family {δ : Type} [Enc δ] {f : Fin (rank K) → δ} {b : ℕ} (h : ∀ j, leafCount (f j) ≤ b) :
      leafCount f ≤ rank K * X + 1 + rank K * b := by grw [leafCount_fun_le f h, indices, Enumeration.card_fin]
  have entry {x : K} (h : CoHt a x) l : leafCount (coordQ x l).num ≤ X :=
    (leafCount_int_le_of_le (h.abs_num_le l)).trans (by omega)
  have tables := family (f := table K) fun k => family (f := (table K k).row) fun l => family fun j => entry (mul k j) l
  have matrix := family (f := (starMat K).row) fun l => family fun k => entry (conj k) l
  have heights : HtOn (a + a) fun x : ℚ => ∃ j k l, x = table K j l k := ⟨1, one_pos, Nat.one_le_two_pow, by
    rintro _ ⟨j, k, l, rfl⟩
    exact tame_rat.2 ⟨⟨_, by simp; rfl⟩, mod_cast (mul j k).abs_num_le l⟩⟩
  have inverse := Described.ht_traceInverse (b := basisQ K) (fun j k => funext (coordQ_basis_mul j k)) heights
  have dual := family (f := (Algebra.traceMatrix ℚ (basisQ K))⁻¹.row) fun j => family fun k =>
    leafCount_rat_le_of_le (inverse.den_le j k) (inverse.abs_le j k)
  have square : rank K * rank K ≤ n := (Nat.mul_le_mul_left _ (Nat.le_mul_self _)).trans cube
  have linear : rank K ≤ n := (Nat.le_mul_self _).trans square
  have pos : 1 ≤ X := by omega
  change leafCount (starMat K) ≤ _ at matrix
  change leafCount (Algebra.traceMatrix ℚ (basisQ K))⁻¹ ≤ _ at dual
  have data : leafCount (Described.data K) = leafCount (table K) + leafCount (starMat K) := rfl
  have bits : a ≤ X := by omega
  have sum : leafCount (Algebra.traceMatrix ℚ (basisQ K))⁻¹ + leafCount (Described.data K) + rank K + 1 ≤
      100 * ((n + 1) * (X + rank K)) := by
    grw [data, tables, matrix, dual, bits]
    linarith [Nat.mul_le_mul_right X cube, Nat.mul_le_mul_right X square, Nat.mul_le_mul_right X linear,
      Nat.mul_le_mul_left n pos, Nat.mul_le_mul_right (rank K) cube, Nat.zero_le (n * rank K)]
  grw [Described.leafCount_one_le_data, sum]
  linarith [Nat.zero_le ((rank K + 1) * ((n + 1) * (X + rank K)))]

end One

variable {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
  [∀ i, CMOrder (K i)] {a : Γ.ι → ℕ}

theorem small_coHt (h1 : Poly Γ fun i => (1 : K i)) (ha : PBd Γ a) : Small Γ K fun i => CoHt (a i) :=
  .of_le (m := fun i => leafCount (1 : K i) + LS.rank (K i) * (6 * a i + 8)) (by poly) fun _ _ h => h.leafCount_le 1

/-- Zero is not much longer than any other element. -/
theorem poly_zero_like {x : ∀ i, K i} (hx : Poly Γ x) : Poly Γ fun i => (0 : K i) := by
  refine hx.z_zero_of.resize
    (PBd.of_le (n := fun i => leafCount (x i) + LS.rank (K i) * (6 * 0 + 8)) (by poly)
        fun i => CoHt.leafCount_le ?_ (x i))
  refine ⟨1, one_pos, le_rfl, ?_⟩
  rintro _ ⟨l, rfl⟩
  simpa using Tame.zero

/-- The description of an order all of whose structure constants have the height `a`; `n` bounds the cube of the
rank. -/
theorem bd_one_of_coHt {n : Γ.ι → ℕ} (hn : PBd Γ n) (cube : ∀ i, rank (K i) * (rank (K i) * rank (K i)) ≤ n i)
    (ha : PBd Γ a) (mul : ∀ i k j, CoHt (a i) (basisQ (K i) k * basisQ (K i) j))
    (conj : ∀ i k, CoHt (a i) (star (basisQ (K i) k))) (dim : PBd Γ fun i => rank (K i)) :
    PBd Γ fun i => leafCount (1 : K i) := by
  have digits := dim.lg
  exact PBd.of_le (by poly) fun i => leafCount_one_le_of_coHt (cube i) (mul i) (conj i)

end QL.LS
