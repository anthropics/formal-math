/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.LS19.Lattice.Spectrum
public import QL.Run.Texts.Euclid
import QL.Algebra.Ring.Integers
import QL.Algebra.Ring.Index
import QL.NumberField.Order.Embeddings
import QL.LinAlg.Integer.Content

/-! # The exponent of `(A / 𝔞)ˣ` (LS19, Definition 17.1 and Lemma 17.2); the extended Euclidean algorithm on a list -/

public section

namespace QL.LS

open Module Submodule

variable {A : Type} [CommRing A] {𝔭 𝔞 𝔠 : Ideal A} {S : List (Ideal A)} {x y : A} {p k t : ℕ}

theorem foldr_lcm_dvd_prod (l : List ℕ) : l.foldr Nat.lcm 1 ∣ l.prod := List.foldr_lcm_dvd.2 fun _ => List.dvd_prod

private theorem pow_sub_one_mem_of_dvd (h : x ^ k - 1 ∈ 𝔞) {m : ℕ} (dvd : k ∣ m) : x ^ m - 1 ∈ 𝔞 := by
  obtain ⟨c, rfl⟩ := dvd
  exact Ideal.mem_of_dvd _ (by simpa [pow_mul] using sub_dvd_pow_sub_pow (x ^ k) 1 c) h

/-- The quotients `U_i / U_(i+1)` have exponent `p`. -/
private theorem pow_pow_sub_one_mem (mem : (p : A) ∈ 𝔭) (h : x - 1 ∈ 𝔭) (j : ℕ) : x ^ p ^ j - 1 ∈ 𝔭 ^ (j + 1) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have sum_mem : ∑ i ∈ Finset.range p, (x ^ p ^ j) ^ i ∈ 𝔭 := by
      have each (i : ℕ) : (x ^ p ^ j) ^ i - 1 ∈ 𝔭 :=
        pow_mul x _ i ▸ pow_sub_one_mem_of_dvd (k := 1) (by simpa using h) (one_dvd _)
      simpa using 𝔭.add_mem (𝔭.sum_mem fun i (_ : i ∈ Finset.range p) => each i) mem
    rw [pow_succ p, pow_mul, ← mul_geom_sum, pow_succ 𝔭]
    exact Ideal.mul_mem_mul ih sum_mem

/-- The group `U_0 / U_1 = (A / 𝔭)ˣ` has order `N(𝔭) - 1`. -/
private theorem pow_cardQuot_sub_one (maximal : 𝔭.IsMaximal) [Finite (A ⧸ 𝔭)] (unit : x * y - 1 ∈ 𝔭) :
    x ^ (cardQuot 𝔭 - 1) - 1 ∈ 𝔭 := by
  let := Ideal.Quotient.field 𝔭
  let := Fintype.ofFinite (A ⧸ 𝔭)
  rw [← Ideal.Quotient.eq, map_mul, map_one] at unit
  rw [← Ideal.Quotient.eq, map_pow, map_one, cardQuot_apply, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card_sub_one_eq_one _ (left_ne_zero_of_mul_eq_one unit)

private theorem isCoprime_list_prod (h : ∀ 𝔮 ∈ S, IsCoprime 𝔭 𝔮) : IsCoprime 𝔭 S.prod :=
  List.prod_induction _ (fun _ _ => .mul_right) isCoprime_one_right h

private theorem pairwise_isCoprime (nodup : S.Nodup) (maximal : ∀ 𝔭 ∈ S, 𝔭.IsMaximal) : S.Pairwise IsCoprime :=
  nodup.imp_of_mem fun h h' ne => Ideal.isCoprime_iff_sup_eq.2 ((maximal _ h).coprime_of_ne (maximal _ h') ne)

/-- The Chinese remainder theorem. -/
private theorem mem_prod_pow (coprime : S.Pairwise IsCoprime) (h : ∀ 𝔭 ∈ S, x ∈ 𝔭 ^ t) : x ∈ (S.map (· ^ t)).prod := by
  induction coprime with
  | nil => simp
  | cons head _ ih =>
    rw [List.map_cons, List.prod_cons,
      Ideal.mul_eq_inf_of_isCoprime (isCoprime_list_prod (List.forall_mem_map.2 fun 𝔮 h => (head 𝔮 h).pow))]
    exact ⟨h _ (.head _), ih fun 𝔮 mem => h 𝔮 (.tail _ mem)⟩

private theorem cardQuot_prod (coprime : S.Pairwise IsCoprime) : cardQuot S.prod = (S.map cardQuot).prod := by
  induction coprime with
  | nil => simp
  | cons head _ ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, cardQuot_mul_of_coprime (isCoprime_list_prod head), ih]

/-- LS19, Lemma 17.2, last part: the exponent of `(A / 𝔞)ˣ` divides `k(𝔞)`, for `𝔞 = ∏ 𝔭 ^ t`. -/
theorem pow_lcm_sub_one_mem (nodup : S.Nodup) (maximal : ∀ 𝔭 ∈ S, 𝔭.IsMaximal) (finite : ∀ 𝔭 ∈ S, Finite (A ⧸ 𝔭))
    (pos : 0 < t) (unit : x * y - 1 ∈ (S.map (· ^ t)).prod) :
    x ^ (S.map fun 𝔭 => (cardQuot 𝔭 - 1) * residueChar 𝔭 ^ (t - 1)).foldr Nat.lcm 1 - 1 ∈ (S.map (· ^ t)).prod := by
  refine mem_prod_pow (pairwise_isCoprime nodup maximal) fun 𝔭 mem => ?_
  have := finite 𝔭 mem
  have le : (S.map (· ^ t)).prod ≤ 𝔭 :=
    (Ideal.le_of_dvd (List.dvd_prod (List.mem_map_of_mem mem))).trans (Ideal.pow_le_self pos.ne')
  have char_mem : (residueChar 𝔭 : A) ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact ringChar.Nat.cast_ringChar
  have local_exponent := pow_pow_sub_one_mem char_mem (pow_cardQuot_sub_one (maximal 𝔭 mem) (le unit)) (t - 1)
  rw [← pow_mul, Nat.sub_add_cancel pos] at local_exponent
  exact pow_sub_one_mem_of_dvd local_exponent (List.foldr_lcm_dvd.1 dvd_rfl _ (List.mem_map_of_mem mem))

/-- The group `1 + 𝔠 / 𝔞` has as many elements as `𝔠 / 𝔞`. -/
private theorem pow_index_sub_one_mem [Finite (A ⧸ 𝔞)] (le : 𝔞 ≤ 𝔠) (nil : 𝔠 ≤ 𝔞.radical) (h : x - 1 ∈ 𝔠) :
    cardQuot 𝔠 ∣ cardQuot 𝔞 ∧ x ^ (cardQuot 𝔞 / cardQuot 𝔠) - 1 ∈ 𝔞 := by
  set φ := Ideal.Quotient.mk 𝔞
  have unit (z : 𝔠.map φ) : IsUnit (z.1 + 1) := by
    obtain ⟨w, hw, eq⟩ := (Ideal.mem_map_iff_of_surjective φ Ideal.Quotient.mk_surjective).1 z.2
    obtain ⟨m, hm⟩ := nil hw
    exact IsNilpotent.isUnit_add_one ⟨m, by rw [← eq, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hm⟩
  let U := (Units.map (Ideal.Quotient.mk (𝔠.map φ)).toMonoidHom).ker
  have mem_U {u : (A ⧸ 𝔞)ˣ} : u ∈ U ↔ (u : A ⧸ 𝔞) - 1 ∈ 𝔠.map φ := by
    rw [MonoidHom.mem_ker, Units.ext_iff, ← Ideal.Quotient.eq]
    rfl
  have card_U : Nat.card U = Nat.card (𝔠.map φ) := Nat.card_congr
    { toFun u := ⟨u.1 - 1, mem_U.1 u.2⟩
      invFun z := ⟨(unit z).unit, mem_U.2 (by simp)⟩
      left_inv u := by ext; simp
      right_inv z := by ext; simp }
  have card_eq : cardQuot 𝔞 = Nat.card U * cardQuot 𝔠 := by
    rw [card_U, cardQuot_apply, cardQuot_apply, card_eq_card_quotient_mul_card (𝔠.map φ),
      Nat.card_congr (DoubleQuot.quotQuotEquivQuotOfLE le).toEquiv]
  have pos : 0 < cardQuot 𝔠 := Nat.pos_of_mul_pos_left (card_eq ▸ cardQuot_apply 𝔞 ▸ Nat.card_pos)
  refine ⟨card_eq ▸ Nat.dvd_mul_left .., ?_⟩
  let z : 𝔠.map φ := ⟨_, Ideal.mem_map_of_mem φ h⟩
  have order := pow_card_eq_one' (G := U) (x := ⟨(unit z).unit, mem_U.2 (by simp)⟩)
  rw [card_eq, Nat.mul_div_cancel _ pos, ← Ideal.Quotient.eq, map_pow, map_one]
  simpa [-pow_card_eq_one', z, Subtype.ext_iff, Units.ext_iff] using order

theorem one_lt_cardQuot [Module.Finite ℤ A] (maximal : 𝔭.IsMaximal) (pos : 0 < p) (mem : (p : A) ∈ 𝔭) :
    1 < cardQuot 𝔭 := by
  have := finite_quotient_of_natCast_mem pos mem
  have := Ideal.Quotient.nontrivial_iff.2 maximal.ne_top
  exact cardQuot_apply 𝔭 ▸ Finite.one_lt_card

section Two

variable [Module.Free ℤ A] [Module.Finite ℤ A] (nodup : S.Nodup) (hS : ∀ 𝔭, 𝔭 ∈ S ↔ 𝔭.IsMaximal ∧ (2 : A) ∈ 𝔭)
include nodup hS

private theorem two_exponent : (S.map cardQuot).prod ∣ 2 ^ finrank ℤ A ∧ ∀ x : A, (∀ 𝔭 ∈ S, x - 1 ∈ 𝔭) →
    x ^ (2 ^ finrank ℤ A / (S.map cardQuot).prod) - 1 ∈ Ideal.span {(2 : A)} := by
  have coprime := pairwise_isCoprime nodup fun 𝔭 h => ((hS 𝔭).1 h).1
  have mem_prod {x : A} (h : ∀ 𝔭 ∈ S, x ∈ 𝔭) : x ∈ S.prod := by
    simpa using mem_prod_pow coprime (t := 1) (by simpa using h)
  have : Finite (A ⧸ Ideal.span {(2 : A)}) := finite_quotient_of_natCast_mem two_pos (by simp)
  have le : Ideal.span {(2 : A)} ≤ S.prod :=
    (Ideal.span_singleton_le_iff_mem _).2 (mem_prod fun 𝔭 h => ((hS 𝔭).1 h).2)
  have nil : S.prod ≤ (Ideal.span {(2 : A)}).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨two_le, prime⟩ => ?_
    have mem := two_le (Ideal.mem_span_singleton_self _)
    exact Ideal.le_of_dvd (List.dvd_prod ((hS P).2 ⟨isMaximal_of_natCast_mem two_pos (by simpa using mem), mem⟩))
  have index := fun x h => pow_index_sub_one_mem (x := x) le nil h
  rw [cardQuot_prod coprime, ← Nat.cast_ofNat, cardQuot_span_natCast] at index
  exact ⟨(index 1 (by simp)).1, fun x h => by simpa using (index x (mem_prod h)).2⟩

/-- The number `k(2 ^ (n + 1) A)` of LS19, Definition 17.1, as a product. -/
theorem two_pow_mul_div (m : ℕ) : 2 ^ (2 * finrank ℤ A) * m / (S.map cardQuot).prod =
    m * (2 ^ finrank ℤ A / (S.map cardQuot).prod) * 2 ^ finrank ℤ A := by
  obtain ⟨c, hc⟩ := (two_exponent nodup hS).1
  have pos : 0 < (S.map cardQuot).prod := Nat.pos_of_mul_pos_right (hc ▸ Nat.two_pow_pos _)
  rw [two_mul, pow_add]
  nth_rw 1 3 [hc]
  rw [Nat.mul_div_cancel_left _ pos, mul_assoc, mul_assoc, Nat.mul_div_cancel_left _ pos]
  ring

theorem prod_cardQuot_dvd : (S.map cardQuot).prod ∣ 2 ^ finrank ℤ A := (two_exponent nodup hS).1

/-- LS19, Lemma 17.2, first part: the exponent of `(A / 2 ^ (n + 1) A)ˣ` divides `k(2 ^ (n + 1) A)`. -/
theorem pow_twoExponent_sub_one_mem (unit : x * y - 1 ∈ Ideal.span {(2 : A) ^ (finrank ℤ A + 1)}) :
    x ^ (2 ^ (2 * finrank ℤ A) * (S.map (cardQuot · - 1)).foldr Nat.lcm 1 / (S.map cardQuot).prod) - 1 ∈
      Ideal.span {(2 : A) ^ (finrank ℤ A + 1)} := by
  have in_U₀ (𝔭) (h : 𝔭 ∈ S) : x ^ (S.map (cardQuot · - 1)).foldr Nat.lcm 1 - 1 ∈ 𝔭 := by
    obtain ⟨maximal, two_mem⟩ := (hS 𝔭).1 h
    have := finite_quotient_of_natCast_mem (𝔞 := 𝔭) two_pos (by simpa using two_mem)
    have le : Ideal.span {(2 : A) ^ (finrank ℤ A + 1)} ≤ 𝔭 :=
      (Ideal.span_singleton_le_iff_mem _).2 (𝔭.pow_mem_of_mem two_mem _ (Nat.succ_pos _))
    exact pow_sub_one_mem_of_dvd (pow_cardQuot_sub_one maximal (le unit))
      (List.foldr_lcm_dvd.1 dvd_rfl _ (List.mem_map_of_mem h))
  have in_U₁ := (two_exponent nodup hS).2 _ in_U₀
  have in_last := pow_pow_sub_one_mem (p := 2) (by simp) in_U₁ (finrank ℤ A)
  rwa [Ideal.span_singleton_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← two_pow_mul_div nodup hS] at in_last

/-- LS19, proof of Proposition 17.4, last line: `k(2 ^ (n + 1) A)` is positive and at most `2 ^ (2 n)`. -/
theorem twoExponent_mem_Ioc :
    2 ^ (2 * finrank ℤ A) * (S.map (cardQuot · - 1)).foldr Nat.lcm 1 / (S.map cardQuot).prod ∈
      Set.Ioc 0 (2 ^ (2 * finrank ℤ A)) := by
  have dvd := prod_cardQuot_dvd nodup hS
  have factors_pos : 0 < (S.map (cardQuot · - 1)).prod := List.prod_pos (List.forall_mem_map.2 fun 𝔭 h =>
    Nat.sub_pos_of_lt (one_lt_cardQuot ((hS 𝔭).1 h).1 two_pos (by simpa using ((hS 𝔭).1 h).2)))
  have lcm_le : (S.map (cardQuot · - 1)).foldr Nat.lcm 1 ≤ (S.map cardQuot).prod :=
    (Nat.le_of_dvd factors_pos (foldr_lcm_dvd_prod _)).trans (List.prod_le_prod fun _ _ => Nat.sub_le ..)
  refine ⟨?_, Nat.div_le_of_le_mul ((Nat.mul_le_mul_left _ lcm_le).trans_eq (mul_comm ..))⟩
  have lcm_pos := Nat.pos_of_dvd_of_pos (foldr_lcm_dvd_prod _) factors_pos
  have quotient_pos :=
    Nat.div_pos (Nat.le_of_dvd (Nat.two_pow_pos _) dvd) (Nat.pos_of_dvd_of_pos dvd (Nat.two_pow_pos _))
  rw [two_pow_mul_div nodup hS]
  positivity

end Two

/-! ## The extended Euclidean algorithm on a list -/

theorem foldr_gcd_dvd {l : List ℕ} {a : ℕ} (h : a ∈ l) : l.foldr Nat.gcd 0 ∣ a :=
  have dvd_iff (d : ℕ) : d ∣ l.foldr Nat.gcd 0 ↔ ∀ x ∈ l, d ∣ x := by
    clear h
    induction l <;> simp_all [Nat.dvd_gcd_iff]
  (dvd_iff _).1 dvd_rfl a h

/-- What the extended Euclidean algorithm finds for the list `l`. -/
structure Bezout (l : List ℕ) (r : ℕ × List ℤ) : Prop where
  gcd : r.1 = l.foldr Nat.gcd 0
  length : r.2.length = l.length
  sum : (List.zipWith (fun (f : ℤ) (k : ℕ) => f * k) r.2 l).sum = l.foldr Nat.gcd 0

theorem sure_bezout {S : Interface} {ans : AllowedAnswers S} (line l : List ℕ) :
    (bezout line l).Sure ans (Bezout l) := by
  have combination : gcdCoef (fun i => (l.get i : ℤ)) ⬝ᵥ (fun i => (l.get i : ℤ)) = l.foldr Nat.gcd 0 := by
    simp [gcdCoef_dotProduct, content_eq_foldr]
  refine (Alg.abides_euclid (ok := ⊤)).sure.bind ?_
  rintro _ rfl
  refine .step ⟨by rw [combination, Int.toNat_natCast], List.length_ofFn, ?_⟩
  rw [← combination, dotProduct, ← List.sum_ofFn]
  exact congrArg _ (List.ext_getElem (by simp) (by simp))

@[poly] theorem feas_bezout {Γ : Ctx} {pace : Pace} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {line : List ℕ} {l : Γ.ι → List ℕ} (hl : Poly Γ l) :
    Feas Γ ans fun i => bezout line (l i) := by
  have numbers : Poly Γ fun i j => ((l i).get j : ℤ) := hl.list_get.fun_map Poly.var.int_natCast
  have euclid := (course_euclid (ans := ans) (ok := ⊤) (w := 0) (line := line ++ [1]) numbers).brisk
  exact euclid.anyPace.bind (.step _ (by poly))

end QL.LS
