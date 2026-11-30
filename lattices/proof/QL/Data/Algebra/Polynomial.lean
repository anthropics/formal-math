/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.Polynomial
public import QL.Data.Matrix.Linear
public import QL.Data.ZModule.Coord
public import QL.Algebra.Polynomial.Companion
import QL.Num.Nat.Recurrence
public import QL.Algebra.Polynomial.Remainder
import QL.Algebra.Polynomial.Coeffs

/-! # Polynomial time: polynomials, as lists of coefficients -/

public section

namespace QL

open Polynomial Matrix

/-- All elements have encodings of about the same size. -/
class EvenSize (R : Type) [Enc R] : Prop where
  le : ∀ x y : R, leafCount x ≤ 4 * leafCount y

instance {q : ℕ} [NeZero q] : EvenSize (ZMod q) :=
  ⟨fun x y => by have := leafCount_zmod_le x; have := leafCount_lt_leafCount_zmod y; omega⟩

/-! ## Sizes and heights -/

section
variable {R : Type} [CommRing R] [Enc R] {m m' : ℕ} {p q : R[X]}

theorem leafCount_polynomial (p : R[X]) :
    leafCount p = ∑ k ∈ Finset.range (p.natDegree + 1), leafCount (p.coeff k) + 1 :=
  (leafCount_list ((List.range _).map p.coeff)).trans (by rw [List.map_map]; rfl)

/-- If all coefficients are about equally long, the size is linear in the degree. -/
theorem leafCount_le_of_flat [EvenSize R] {n : ℕ} (h : p.natDegree ≤ n) :
    leafCount p ≤ (n + 1) * (4 * leafCount (1 : R)) + 1 :=
  (leafCount_le_mul (u := (List.range (p.natDegree + 1)).map p.coeff) fun x _ => EvenSize.le x 1).trans (by
    simp only [List.length_map, List.length_range]; gcongr)

theorem natDegree_mul_le_of_flat [EvenSize R] (p : R[X]) : (p.natDegree + 1) * leafCount (1 : R) ≤ 4 * leafCount p := by
  have := leafCount_polynomial p
  have terms := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (p.natDegree + 1)) => EvenSize.le 1 (p.coeff k)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum] at terms
  omega

variable [Height R]

/-- The coefficients of `p` have a common denominator and absolute values of at most `m` bits. -/
@[expose] def HtPol (m : ℕ) (p : R[X]) : Prop := HtOn m fun x => ∃ k, x = p.coeff k

namespace HtPol

theorem of_leafCount (p : R[X]) : HtPol (leafCount p) p := by
  refine (HtOn.list ((List.range (p.natDegree + 1)).map p.coeff)).or_one_or_zero.mono ?_
  rintro _ ⟨k, rfl⟩
  rcases le_or_gt k p.natDegree with h | h
  · exact ⟨_, List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le h)), .inl rfl⟩
  · exact ⟨_, List.mem_map_of_mem (List.mem_range.2 (Nat.succ_pos _)), .inr (.inr (coeff_eq_zero_of_natDegree_lt h))⟩

theorem leafCount_le (h : HtPol m p) : leafCount p ≤ (p.natDegree + 1) * (leafCount (1 : R) * (24 * m + 36)) + 1 := by
  have coeffs x (hx : x ∈ (List.range (p.natDegree + 1)).map p.coeff) :
      leafCount x ≤ leafCount (1 : R) * (24 * m + 36) :=
    have ⟨k, _, e⟩ := List.mem_map.1 hx
    HtOn.leafCount_le h ⟨k, e.symm⟩
  exact (leafCount_le_mul coeffs).trans_eq (by simp)

theorem mul (h : HtPol m p) (h' : HtPol m' q) : HtPol (m + m' + (p.natDegree + 1)) (p * q) := by
  refine HtOn.combine h h' (Nat.le_add_right ..) ?_
  rintro d d' h h' _ ⟨k, rfl⟩
  have term j : Tame (d * d') (2 ^ m * 2 ^ m') ((C (p.coeff j) * X ^ j * q).coeff k) := by
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    exact (h _ ⟨j, rfl⟩).mul (by split; exacts [h' _ ⟨_, rfl⟩, .zero])
  conv => enter [3]; rw [p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
  refine (Tame.sum fun j _ => term j).mono dvd_rfl ?_
  rw [Finset.card_range, pow_add, pow_add, mul_comm]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le

end HtPol

end

variable {Γ : Ctx} {R : Γ.ι → Type} [∀ i, CommRing (R i)] [∀ i, Enc (R i)] {p q : ∀ i, (R i)[X]} {n k m : Γ.ι → ℕ}
  {a : ∀ i, R i}

open scoped PRing

/-- Polynomials of bounded degree and height are small. -/
theorem Small.htPol [∀ i, Height (R i)] (h1 : Poly Γ fun i => (1 : R i)) (hn : PBd Γ n) (hm : PBd Γ m) :
    Small Γ (fun i => (R i)[X]) fun i p => p.natDegree ≤ n i ∧ HtPol (m i) p :=
  .of_le (m := fun i => (n i + 1) * (leafCount (1 : R i) * (24 * m i + 36)) + 1) (by poly) fun i p h =>
    h.2.leafCount_le.trans (by gcongr; exact h.1)

/-- With `EvenSize`, a polynomial whose degree is at most that of `q` is about as long as `q`. -/
theorem Small.pol_of_le [∀ i, EvenSize (R i)] (hq : Poly Γ q) :
    Small Γ (fun i => (R i)[X]) fun i r => r.natDegree ≤ (q i).natDegree :=
  .of_le (m := fun i => 16 * leafCount (q i) + 1) (by poly) fun i _ h => by
    have := natDegree_mul_le_of_flat (q i)
    have := leafCount_le_of_flat h
    nlinarith

/-- A polynomial whose degree is at most that of `p * q` is about as long as `p` and `q` together. -/
theorem Small.pol_of_le_add [∀ i, EvenSize (R i)] (hp : Poly Γ p) (hq : Poly Γ q) :
    Small Γ (fun i => (R i)[X]) fun i r => r.natDegree ≤ (p i).natDegree + (q i).natDegree :=
  .of_le (m := fun i => 16 * (leafCount (p i) + leafCount (q i)) + 1) (by poly) fun i _ h => by
    have := natDegree_mul_le_of_flat (p i)
    have := natDegree_mul_le_of_flat (q i)
    have := leafCount_le_of_flat h
    nlinarith

namespace Poly

private theorem coeffs (hp : Poly Γ p) : Poly Γ fun i => (List.range ((p i).natDegree + 1)).map (p i).coeff := hp

@[poly] theorem un_natDegree (hp : Poly Γ p) : PolyU Γ fun i => (p i).natDegree :=
  hp.coeffs.un_length.un_pred.congr fun _ => by simp

@[poly] theorem pol_natDegree (hp : Poly Γ p) : Poly Γ fun i => (p i).natDegree := hp.un_natDegree.toPoly

variable [PRing R]

/-- A polynomial shows its ring. -/
@[poly_fwd] theorem pol_ring_one (hp : Poly Γ p) : Poly Γ fun i => (1 : R i) :=
  (hp.coeffs.list_head (h := by simp)).ring_one_of

@[poly] theorem pol_coeff (hp : Poly Γ p) (hk : Poly Γ k) : Poly Γ fun i => (p i).coeff (k i) := by
  exact (hp.coeffs.list_getD hk hp.pol_ring_one.ring_zero).congr fun _ => getD_coeffs ..

/-- A polynomial from a list of its coefficients that may end in zeros. -/
theorem pol_of_list {l : ∀ i, List (R i)} (hl : Poly Γ l) (lt : ∀ i, (p i).natDegree < (l i).length)
    (e : ∀ i k (h : k < (l i).length), (l i)[k] = (p i).coeff k) : Poly Γ p := by
  classical
  have := PRing.inj (R := R)
  have eq i : l i = (List.range (l i).length).map (p i).coeff := List.ext_getElem (by simp) fun k h _ => by simp [e]
  have zeros := hl.list_reverse.un_findIdx (q := fun _ x => x ≠ 0) (var.ne var.ring_one_of.ring_zero).decide
  refine (list_take_un (hl.un_length.un_pred.un_sub zeros).un_succ hl).of_enc fun x => congrArg enc ?_
  have := lt x
  rw [eq x, List.length_map, List.length_range, Nat.pred_eq_sub_one, findIdx_reverse this, ← List.map_take,
    List.take_range, min_eq_left this]

/-- A polynomial from a bound for its degree and its coefficients. -/
theorem pol_of_coeff (hn : PolyU Γ n) (le : ∀ i, (p i).natDegree ≤ n i)
    (h : Poly (Γ.ext (fun _ => ℕ) fun i j => j ≤ n i) fun x => (p x.1).coeff x.2.1) : Poly Γ p :=
  pol_of_list (list_map (f := fun i => (p i).coeff) (list_range hn.un_succ) (h.extMono
    fun _ _ h => Nat.le_of_lt_succ (List.mem_range.1 h))) (by simpa [Nat.lt_succ_iff] using le) (by simp)

@[poly] theorem pol_monomial (hn : PolyU Γ n) (ha : Poly Γ a) : Poly Γ fun i => monomial (n i) (a i) := by
  exact pol_of_list ((list_replicate hn ha.ring_one_of.ring_zero).list_append (ha.cons nil))
    (fun _ => by simpa [Nat.lt_succ_iff] using natDegree_monomial_le _) fun i k h => by
      rw [List.getElem_append, coeff_monomial]
      grind

@[poly] theorem pol_C (ha : Poly Γ a) : Poly Γ fun i => C (a i) := pol_monomial (un_const 0) ha

@[poly] theorem pol_zero (h1 : Poly Γ fun i => (1 : R i)) : Poly Γ fun i => (0 : (R i)[X]) :=
  (pol_C h1.ring_zero).congr fun _ => C_0

@[poly] theorem pol_one (h1 : Poly Γ fun i => (1 : R i)) : Poly Γ fun i => (1 : (R i)[X]) := pol_C h1

@[poly] theorem pol_X (h1 : Poly Γ fun i => (1 : R i)) : Poly Γ fun i => (X : (R i)[X]) := pol_monomial (un_const 1) h1

@[poly] theorem pol_X_pow (h1 : Poly Γ fun i => (1 : R i)) (hn : PolyU Γ n) : Poly Γ fun i => (X : (R i)[X]) ^ n i :=
  (pol_monomial hn h1).congr fun _ => monomial_one_right_eq_X_pow _

@[poly] theorem pol_add (hp : Poly Γ p) (hq : Poly Γ q) : Poly Γ fun i => p i + q i := by
  exact pol_of_coeff (hp.un_natDegree.un_max hq.un_natDegree) (fun _ => natDegree_add_le ..)
    (((hp.weaken.pol_coeff var).ring_add (hq.weaken.pol_coeff var)).congr fun _ => (coeff_add ..).symm)

@[poly] theorem pol_neg (hp : Poly Γ p) : Poly Γ fun i => -p i := by
  refine (hp.coeffs.list_map (f := fun _ x => -x) var.ring_neg).of_enc fun i => congrArg enc ?_
  rw [natDegree_neg, List.map_map]
  exact List.map_congr_left fun _ _ => (coeff_neg ..).symm

@[poly] theorem pol_sub (hp : Poly Γ p) (hq : Poly Γ q) : Poly Γ fun i => p i - q i := by poly [pol_neg, pol_add]

@[poly] theorem pol_mul (hp : Poly Γ p) (hq : Poly Γ q) : Poly Γ fun i => p i * q i := by
  have h1 : Poly Γ fun i => (1 : R i) := resize_min hq.pol_ring_one.small (fun _ => rfl) hp.pol_ring_one
  have degree := hp.un_natDegree.bd
  have bits : PBd Γ fun i => QL.leafCount (p i) + QL.leafCount (q i) + ((p i).natDegree + 1) := by poly
  have height i := (HtPol.of_leafCount (p i)).mul (.of_leafCount (q i))
  refine resize_min (.htPol h1 (degree.add hq.un_natDegree.bd) bits) (fun i => ⟨natDegree_mul_le, height i⟩) ?_
  refine pol_of_coeff (hp.un_natDegree.un_add hq.un_natDegree) (fun _ => natDegree_mul_le)
    (resize_htOn h1.weaken bits.weaken (fun x => (height x.1).mono fun _ e => ⟨_, e⟩) ?_)
  refine (sum_antidiagonal (Γ := Γ.ext _ _) (f := fun x j => (p x.1).coeff j.1 * (q x.1).coeff j.2)
    hp.pol_ring_one.weaken
    (.of_le var (hp.un_natDegree.un_add hq.un_natDegree).weaken fun x => x.2.2)
    ((hp.weaken.weaken.pol_coeff var.fst).ring_mul (hq.weaken.weaken.pol_coeff var.snd))).congr fun _ =>
      (coeff_mul ..).symm

@[poly 110] theorem pol_C_mul (ha : Poly Γ a) (hp : Poly Γ p) : Poly Γ fun i => C (a i) * p i :=
  pol_of_list (list_map (f := fun i y => a i * y) hp.coeffs
    (ha.weaken.ring_mul var)) (fun _ => by simpa [Nat.lt_succ_iff] using natDegree_C_mul_le ..) (by simp)

@[poly] theorem pol_aeval_matrix {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)]
    [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] {M : ∀ i, Matrix (ι i) (ι i) (R i)} (hM : Poly Γ M) (hp : Poly Γ p)
    (hι : Known hM.enum_of_matrix := by poly) (h1 : Known hp.pol_ring_one := by poly)
    (degree : Known hp.un_natDegree.bd := by poly) : Poly Γ fun i => aeval (M i) (p i) := by
  have hd : PolyU Γ fun i => (p i).natDegree := hp.un_natDegree.resize (PBd.leafCount_un degree)
  have hc : Poly (Γ.ext (fun _ => ℕ) fun i j => j ∈ Finset.range ((p i).natDegree + 1)) fun x => (p x.1).coeff x.2.1 :=
    hp.weaken.pol_coeff var
  exact (matrix_sum (f := fun i j => (p i).coeff j • M i ^ j) h1 hι hι (finset_range hd.un_succ)
    (hc.smul_matrix (matrix_pow (weaken h1) hM.weaken (.of_le var hd.weaken
      fun x => Nat.le_of_lt_succ (Finset.mem_range.1 x.2.2)) (weaken hι)) (weaken h1))).congr
    fun _ => (aeval_eq_sum_range _).symm

@[poly] theorem companion (hp : Poly Γ p) (degree : Known hp.un_natDegree.bd := by poly) :
    Poly Γ fun i => companion (p i) := by
  have hn := PolyEnum.fin (hp.un_natDegree.resize (PBd.leafCount_un degree))
  exact matrix_ext hn hn (ite' (var.snd.fin_val.nat_succ.eq hp.pol_natDegree.weaken)
    (hp.weaken.pol_coeff var.fst.fin_val).ring_neg (ite' (var.fst.fin_val.eq var.snd.fin_val.nat_succ)
      hp.pol_ring_one.weaken hp.pol_ring_one.ring_zero.weaken))

/-- A monic polynomial divides the polynomials that vanish at its companion matrix. -/
theorem pol_dvd_monic (hq : Poly Γ q) (hp : Poly Γ p) (h : ∀ i, (q i).Monic) : Poly Γ fun i => q i ∣ p i := by
  have := PRing.inj (R := R)
  have values := hq.companion.pol_aeval_matrix hp
  exact (values.eq (by poly)).congr fun i => propext (aeval_companion_eq_zero (h i))

/-! ## Coefficients of even size

The size of a polynomial is linear in its degree, so sums and products are about as long as their arguments. -/

section Even
variable [∀ i, EvenSize (R i)] (hp : Poly Γ p) (hq : Poly Γ q)
include hp hq

@[poly 105] theorem pol_add_even : Poly Γ fun i => p i + q i :=
  resize_min (.pol_of_le_add hp hq) (fun _ => (natDegree_add_le ..).trans (by omega)) (hp.pol_add hq)

@[poly 105] theorem pol_mul_even : Poly Γ fun i => p i * q i :=
  resize_min (.pol_of_le_add hp hq) (fun _ => natDegree_mul_le) (hp.pol_mul hq)

/-- Division with remainder: the coefficients of `p` are brought down one by one, the highest first. -/
@[poly] theorem pol_modByMonic (h : ∀ i, (q i).Monic) : Poly Γ fun i => p i %ₘ q i := by
  let S i j := divX^[(p i).natDegree + 1 - j] (p i) %ₘ q i
  have start i : S i 0 = 0 := by
    refine (congrArg (· %ₘ q i) (Polynomial.ext fun k => ?_)).trans (zero_modByMonic _)
    exact (coeff_iterate_divX ..).trans (coeff_eq_zero_of_natDegree_lt (by omega))
  have step i j (hj : j < (p i).natDegree + 1) :
      S i (j + 1) = divStep (q i) (S i j) ((p i).coeff ((p i).natDegree - j)) := by
    have down := divX_mul_X_add (divX^[(p i).natDegree - j] (p i))
    rw [coeff_iterate_divX, zero_add, ← Function.iterate_succ_apply' divX] at down
    simp only [S, Nat.add_sub_add_right, Nat.succ_sub (Nat.le_of_lt_succ hj), divStep_modByMonic (h i), down]
  have one := hq.pol_ring_one
  let Δ := Γ.ext (fun i => UnaryNumber × (R i)[X]) fun i x => x.1.n < (p i).natDegree + 1 ∧ x.2 = S i x.1.n
  have down : Poly Δ fun x => x.2.1.2 * X + C ((p x.1).coeff ((p x.1).natDegree - x.2.1.1.n)) :=
    (var.snd.pol_mul_even (pol_X one.weaken)).pol_add_even
      (hp.weaken.pol_coeff (hp.pol_natDegree.weaken.nat_sub (PolyU.toPoly var.fst))).pol_C
  have round : Poly Δ fun x => divStep (q x.1) x.2.1.2 ((p x.1).coeff ((p x.1).natDegree - x.2.1.1.n)) :=
    down.pol_sub ((down.pol_coeff hq.pol_natDegree.weaken).pol_C_mul hq.weaken)
  have small : Small Γ (fun i => (R i)[X]) fun i r => ∃ j ≤ (p i).natDegree + 1, r = S i j := by
    refine (Small.pol_of_le hq).mono ?_
    rintro i _ ⟨j, -, rfl⟩
    exact natDegree_modByMonic_le _ (h i)
  have last := seq S (fun i j r => divStep (q i) r ((p i).coeff ((p i).natDegree - j))) hp.un_natDegree.un_succ
    ((pol_zero one).congr fun i => (start i).symm) step round small
  exact last.congr fun i => by simp [S]

omit hq in
/-- Powers modulo a monic polynomial, the exponent in binary. -/
theorem pol_pow_mod (hn : Poly Γ n) (hq : Poly Γ q) (h : ∀ i, (q i).Monic) : Poly Γ fun i => p i ^ n i %ₘ q i := by
  have h1 := hq.pol_ring_one
  refine nat_halve (fun i m => p i ^ m %ₘ q i) (fun i m z => (z * z * if Even m then 1 else p i) %ₘ q i) hn
    (((pol_one h1).pol_modByMonic hq h).congr (by simp))
    (fun i m _ _ => modByMonic_eq_of_dvd_sub (h i) (AdjoinRoot.mk_eq_mk.1 ?_))
    ((Small.pol_of_le hq).mono ?_) (pol_modByMonic ((var.snd.pol_mul_even var.snd).pol_mul_even
      (var.fst.nat_even.ite' (pol_one h1.weaken) hp.weaken)) hq.weaken fun x => h x.1)
  · rw [pow_eq_mul_self_of_half _ m]
    by_cases e : m % 2 = 1 <;> simp [AdjoinRoot.mk_modByMonic, Nat.even_iff, Nat.mod_two_ne_one.1, e]
  · rintro i _ ⟨m, -, rfl⟩; exact natDegree_modByMonic_le _ (h i)

end Even

end Poly

end QL
