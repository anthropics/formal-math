/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Sym.Card
import QL.Num.Logs.Basic

/-! # Introspective numbers (Agrawal, Kayal and Saxena, Section 4)

The field `F` has characteristic `p` and a primitive `r`-th root of unity `ζ`, so that a congruence modulo
`(X ^ r - 1, p)` is an equation at every `r`-th root of unity of `F`. -/

namespace QL.AKS

open Polynomial Finset

variable {F : Type} [Field F] {r m m' : ℕ} {f : F[X]}

/-- AKS04 Definition 4.4: `f(X) ^ m = f(X ^ m)` modulo `X ^ r - 1`. -/
def Introspective (r m : ℕ) (f : F[X]) : Prop := ∀ x : F, x ^ r = 1 → f.eval x ^ m = f.eval (x ^ m)

/-- AKS04 Lemma 4.5. -/
theorem Introspective.mul (h : Introspective r m f) (h' : Introspective r m' f) : Introspective r (m * m') f :=
  fun x hx => by rw [pow_mul, h x hx, h' _ (by rw [pow_right_comm, hx, one_pow]), pow_mul]

theorem Introspective.pow (h : Introspective r m f) (i : ℕ) : Introspective r (m ^ i) f := by
  induction i with
  | zero => exact fun _ _ => by simp
  | succ i ih => exact pow_succ m i ▸ ih.mul h

/-- AKS04 Lemma 4.6. -/
theorem Introspective.prod {ι : Type} {S : Multiset ι} {f : ι → F[X]} (h : ∀ a ∈ S, Introspective r m (f a)) :
    Introspective r m (S.map f).prod := by
  intro x hx
  simp only [eval_multiset_prod, Multiset.map_map, ← Multiset.prod_map_pow]
  exact congrArg _ (Multiset.map_congr rfl fun a ha => h a ha x hx)

variable {p q l t : ℕ} {ζ : F}

/-! ## The group `G` -/

open Classical in
/-- The group `G` of the residues of `q ^ i * p ^ j` modulo `r`, as a set of powers of `ζ`. -/
noncomputable def residues (r p q : ℕ) (ζ : F) : Finset F := {x ∈ primitiveRoots r F | ∃ i j, x = ζ ^ (q ^ i * p ^ j)}

theorem mem_residues {x : F} :
    x ∈ residues r p q ζ ↔ x ∈ primitiveRoots r F ∧ ∃ i j, x = ζ ^ (q ^ i * p ^ j) := by
  simp only [residues, mem_filter]

theorem card_residues_le (hζ : IsPrimitiveRoot ζ r) : #(residues r p q ζ) ≤ r.totient :=
  (card_le_card fun _ hx => (mem_residues.1 hx).1).trans_eq hζ.card_primitiveRoots

theorem pow_mem_residues (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r) (cop : (q * p).Coprime r) (i j : ℕ) :
    ζ ^ (q ^ i * p ^ j) ∈ residues r p q ζ := by
  have exp_cop : (q ^ i * p ^ j).Coprime r :=
    (cop.coprime_mul_right.pow_left i).mul_left (cop.coprime_mul_left.pow_left j)
  exact mem_residues.2 ⟨(mem_primitiveRoots hr).2 (hζ.pow_of_coprime _ exp_cop), i, j, rfl⟩

/-- `G` contains the powers of `n = q p`, so it is larger than any `t` below the order of `n`. -/
theorem lt_card_residues (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r) (cop : (q * p).Coprime r)
    (ord : ∀ k < t, ¬(q * p) ^ (k + 1) ≡ 1 [MOD r]) : t < #(residues r p q ζ) := by
  have distinct {i j : ℕ} (lt : i < j) (le : j ≤ t) : ζ ^ (q * p) ^ i ≠ ζ ^ (q * p) ^ j := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
    intro same_power
    have modEq : (q * p) ^ i * 1 ≡ (q * p) ^ i * (q * p) ^ (d + 1) [MOD r] := by
      rw [mul_one, ← pow_add, ← add_assoc, hζ.eq_orderOf]
      exact (hζ.isOfFinOrder hr.ne').pow_eq_pow_iff_modEq.1 same_power
    exact ord d (by omega) (modEq.cancel_left_of_coprime (cop.pow_left i).symm).symm
  have inj : Set.InjOn (fun k => ζ ^ (q * p) ^ k) (range (t + 1)) :=
    Set.injOn_iff_injective.2 (.of_lt_imp_ne fun _ j lt => distinct lt (mem_range_succ_iff.1 j.2))
  have maps : Set.MapsTo (fun k => ζ ^ (q * p) ^ k) (range (t + 1)) (residues r p q ζ) := fun k _ => by
    simpa only [mul_pow, mem_coe] using pow_mem_residues hζ hr cop k k
  exact (card_range _).ge.trans (card_le_card_of_injOn _ maps inj)

/-! ## The set `P` -/

/-- The product of the `X + a`, `a ∈ S`. The set `P` consists of these products for the multisets `S` of numbers `a ≤
l`. -/
noncomputable def linearProd (F : Type) [Field F] (S : Multiset ℕ) : F[X] := (S.map fun a : ℕ => X + C (a : F)).prod

theorem roots_linearProd (S : Multiset ℕ) : (linearProd F S).roots = S.map fun a : ℕ => -(a : F) := by
  simpa [linearProd] using roots_multiset_prod_X_sub_C (S.map fun a : ℕ => -(a : F))

theorem natDegree_linearProd (S : Multiset ℕ) : (linearProd F S).natDegree = S.card := by
  simpa [linearProd] using natDegree_multiset_prod_X_sub_C_eq_card (S.map fun a : ℕ => -(a : F))

/-- The elements `X, X + 1, …, X + l` are distinct, so that distinct multisets give distinct products. -/
theorem linearProd_injOn [CharP F p] (hl : l < p) : Set.InjOn (linearProd F) {S | ∀ a ∈ S, a ≤ l} := by
  intro S hS T hT same
  have roots : S.map (fun a : ℕ => -(a : F)) = T.map fun a : ℕ => -(a : F) := by
    rw [← roots_linearProd, same, roots_linearProd]
  have back (U : Multiset ℕ) (hU : ∀ a ∈ U, a ≤ l) :
      (U.map fun a : ℕ => -(a : F)).map (Function.invFunOn (fun a : ℕ => -(a : F)) (Set.Iio p)) = U := by
    rw [Multiset.map_map]
    refine (Multiset.map_congr rfl fun a ha => ?_).trans U.map_id
    exact (neg_injective.comp_injOn (CharP.natCast_injOn_Iio F p)).leftInvOn_invFunOn ((hU a ha).trans_lt hl)
  rw [← back S hS, roots, back T hT]

/-- There are `(t + l choose t - 1)` multisets of fewer than `t` numbers `a ≤ l`. -/
theorem exists_multisets (ht : 0 < t) (l : ℕ) :
    ∃ M : Finset (Multiset ℕ), #M = (t + l).choose (t - 1) ∧ ∀ S ∈ M, S.card < t ∧ ∀ a ∈ S, a ≤ l := by
  let drop (s : Sym (Fin (l + 2)) (t - 1)) : Multiset ℕ := (s.1.filter (· ≠ .last _)).map Fin.val
  have split (s : Sym (Fin (l + 2)) (t - 1)) :
      s.1 = s.1.filter (· ≠ .last _) + .replicate (t - 1 - (s.1.filter (· ≠ .last _)).card) (.last _) := by
    have parts := s.1.filter_add_not (· ≠ .last _)
    have card := congrArg Multiset.card parts
    rw [Multiset.card_add, s.2] at card
    refine parts.symm.trans (congrArg _ (Multiset.eq_replicate.2 ⟨by omega, by simp⟩))
  have injective : Function.Injective drop := fun s s' same =>
    Subtype.ext (by rw [split s, split s', Multiset.map_injective Fin.val_injective same])
  refine ⟨univ.image drop, ?_, forall_mem_image.2 fun s _ => ⟨?_, fun a ha => ?_⟩⟩
  · rw [card_image_of_injective _ injective, card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
    congr 1
    omega
  · have card_le := Multiset.card_le_card (s.1.filter_le (· ≠ .last _))
    rw [s.2] at card_le
    rw [Multiset.card_map]
    omega
  · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 ha
    exact Nat.le_of_lt_succ (Fin.val_lt_last (Multiset.mem_filter.1 hi).2)

variable [hp : Fact p.Prime]

/-! ## The bounds for the number of values at `ζ` -/

theorem introspective_char [CharP F p] (a : ℕ) : Introspective r p (X + C (a : F)) := by
  intro x _
  have fixed : (a : F) ^ p = a := map_natCast (frobenius F p) a
  simp only [eval_add, eval_X, eval_C, add_pow_char, fixed]

/-- `n / p` is introspective with `n` and `p`. -/
theorem Introspective.of_mul_char [CharP F p] (hn : Introspective r (q * p) f) (hchar : Introspective r p f) :
    Introspective r q f := by
  intro x hx
  refine frobenius_inj F p ?_
  rw [frobenius_def, frobenius_def, ← pow_mul, hn x hx, hchar _ (by rw [pow_right_comm, hx, one_pow]), pow_mul]

/-- Every number of `I` is introspective for every polynomial of `P`. -/
theorem introspective_linearProd [CharP F p] (hn : ∀ a ≤ l, Introspective r (q * p) (X + C (a : F)))
    {S : Multiset ℕ} (hS : ∀ a ∈ S, a ≤ l) (i j : ℕ) : Introspective r (q ^ i * p ^ j) (linearProd F S) :=
  .prod fun a ha => (((hn a (hS a ha)).of_mul_char (introspective_char _)).pow i).mul ((introspective_char _).pow j)

/-- Proof of AKS04 Lemma 4.7: distinct polynomials of `P` of degree less than `t` have distinct values at `ζ`. -/
theorem eval_linearProd_injOn [CharP F p] (hζ : IsPrimitiveRoot ζ r) (hl : l < p)
    (hn : ∀ a ≤ l, Introspective r (q * p) (X + C (a : F))) :
    Set.InjOn (fun S => (linearProd F S).eval ζ) {S | S.card < #(residues r p q ζ) ∧ ∀ a ∈ S, a ≤ l} := by
  intro S hS T hT (same_value : (linearProd F S).eval ζ = (linearProd F T).eval ζ)
  have at_power {U : Multiset ℕ} (hU : ∀ a ∈ U, a ≤ l) (i j : ℕ) :
      (linearProd F U).eval (ζ ^ (q ^ i * p ^ j)) = (linearProd F U).eval ζ ^ (q ^ i * p ^ j) :=
    (introspective_linearProd hn hU i j ζ hζ.pow_eq_one).symm
  refine linearProd_injOn hl hS.2 hT.2 (eq_of_natDegree_lt_card_of_eval_eq' _ _ (residues r p q ζ) (fun x hx => ?_) ?_)
  · obtain ⟨-, i, j, rfl⟩ := mem_residues.1 hx
    rw [at_power hS.2, at_power hT.2, same_value]
  · simpa only [natDegree_linearProd] using max_lt hS.1 hT.1

/-- AKS04 Lemma 4.7: the polynomials of `P` have at least `(t + l choose t - 1)` values at `ζ`. -/
theorem exists_values [CharP F p] (hζ : IsPrimitiveRoot ζ r) (hl : l < p) (ht : 0 < #(residues r p q ζ))
    (hn : ∀ a ≤ l, Introspective r (q * p) (X + C (a : F))) :
    ∃ Y : Finset F, #Y = (#(residues r p q ζ) + l).choose (#(residues r p q ζ) - 1) ∧
      ∀ y ∈ Y, ∃ S, (∀ a ∈ S, a ≤ l) ∧ y = (linearProd F S).eval ζ := by
  classical
  obtain ⟨M, card, members⟩ := exists_multisets ht l
  refine ⟨M.image fun S => (linearProd F S).eval ζ, ?_, forall_mem_image.2 fun S hS => ⟨S, (members S hS).2, rfl⟩⟩
  rw [card_image_of_injOn ((eval_linearProd_injOn hζ hl hn).mono members), card]

/-- The numbers `q ^ i * p ^ j` are distinct unless `q` is a power of `p`. -/
theorem injective_pow_mul_pow (hq : 0 < q) (not_pow : ∀ k, q ≠ p ^ k) :
    Function.Injective fun e : ℕ × ℕ => q ^ e.1 * p ^ e.2 := by
  have ne_of_lt {i j i' j' : ℕ} (lt : i < i') : q ^ i * p ^ j ≠ q ^ i' * p ^ j' := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
    intro same
    have dvd : q ∣ p ^ j := by
      rw [add_assoc, pow_add, mul_assoc, Nat.mul_right_inj (by positivity), pow_succ', mul_assoc] at same
      exact ⟨_, same⟩
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).1 dvd
    exact not_pow k hk
  rintro ⟨i, j⟩ ⟨i', j'⟩ (same : q ^ i * p ^ j = q ^ i' * p ^ j')
  obtain lt | rfl | lt := lt_trichotomy i i'
  · exact absurd same (ne_of_lt lt)
  · rw [Nat.pow_right_injective hp.out.two_le ((Nat.mul_right_inj (by positivity)).1 same)]
  · exact absurd same.symm (ne_of_lt lt)

/-- AKS04 Lemma 4.8: at most `n ^ √t` elements `y` have `y ^ m = y ^ m'` whenever `ζ ^ m = ζ ^ m'`, `m, m' ∈ I`. -/
theorem card_le_of_pow_eq (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r) (cop : (q * p).Coprime r) (hq : 0 < q)
    (not_pow : ∀ k, q ≠ p ^ k) {Y : Finset F} (hY : ∀ y ∈ Y, ∀ i j i' j',
      ζ ^ (q ^ i * p ^ j) = ζ ^ (q ^ i' * p ^ j') → y ^ (q ^ i * p ^ j) = y ^ (q ^ i' * p ^ j')) :
    #Y ≤ (q * p) ^ (#(residues r p q ζ)).sqrt := by
  set u := (#(residues r p q ζ)).sqrt
  have card_lt : #(residues r p q ζ) < #(range (u + 1) ×ˢ range (u + 1)) := by simpa using Nat.lt_succ_sqrt _
  obtain ⟨⟨i, j⟩, hij, ⟨i', j'⟩, hij', ne, same_power⟩ := exists_ne_map_eq_of_card_lt_of_maps_to card_lt
    (f := fun e => ζ ^ (q ^ e.1 * p ^ e.2)) fun e _ => pow_mem_residues hζ hr cop e.1 e.2
  have exp_le {i j : ℕ} (h : (i, j) ∈ range (u + 1) ×ˢ range (u + 1)) : q ^ i * p ^ j ≤ (q * p) ^ u := by
    simp only [mem_product, mem_range_succ_iff] at h
    rw [mul_pow]
    gcongr
    exacts [h.1, h.2]
  set Q : F[X] := X ^ (q ^ i * p ^ j) - X ^ (q ^ i' * p ^ j')
  have Q_ne : Q ≠ 0 := sub_ne_zero.2 fun same =>
    ne (injective_pow_mul_pow hq not_pow (by simpa using congrArg natDegree same))
  have roots : Y.val ⊆ Q.roots := fun y hy => by simp [Q_ne, Q, hY y hy i j i' j' same_power]
  calc #Y ≤ Q.natDegree := card_le_degree_of_subset_roots roots
    _ ≤ max (q ^ i * p ^ j) (q ^ i' * p ^ j') := (natDegree_sub_le ..).trans_eq (by simp)
    _ ≤ (q * p) ^ u := max_le (exp_le hij) (exp_le hij')

/-- Proof of AKS04 Lemma 4.9: `(2u + 1 choose u) > 2 ^ (u + 1)`. -/
theorem two_pow_lt_choose {u : ℕ} (hu : 2 ≤ u) : 2 ^ (u + 1) < (2 * u + 1).choose u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ u _ ih =>
    have pascal : (2 * (u + 1)).choose (u + 1) = (2 * u + 1).choose u + (2 * u + 1).choose (u + 1) := rfl
    have grow : (2 * (u + 1)).choose (u + 1) ≤ (2 * (u + 1) + 1).choose (u + 1) := Nat.choose_le_succ ..
    rw [Nat.choose_symm_half] at pascal
    omega

/-- Proof of AKS04 Lemma 4.9: the first steps of the chain of inequalities. -/
theorem choose_le_choose_of_lt {u : ℕ} (ht : u < t) (hl : u ≤ l) : (2 * u + 1).choose u ≤ (t + l).choose (t - 1) :=
  calc (2 * u + 1).choose u ≤ (l + 1 + u).choose u := Nat.choose_le_choose _ (by omega)
    _ = (l + 1 + u).choose (l + 1) := Nat.choose_symm_add.symm
    _ ≤ (t + l).choose (l + 1) := Nat.choose_le_choose _ (by omega)
    _ = (t + l).choose (t - 1) := Nat.choose_symm_of_eq_add (by omega)

/-- AKS04 Lemma 4.9, for `L ≥ log n` in place of `log n`: if `n = q p` has order more than `L ^ 2` modulo `r < p` and is
introspective for `X + a`, `a ≤ √φ(r) L`, then `n` is a power of `p`. -/
public theorem eq_pow_of_introspective {p q : ℕ} {L : ℝ} [hp : Fact p.Prime] [CharP F p] {ζ : F}
    (hζ : IsPrimitiveRoot ζ r) (hr₀ : 0 < r) (hr : r < p) (hq : 0 < q) (cop : (q * p).Coprime r)
    (hL : (q * p : ℕ) ≤ (2 : ℝ) ^ L) (ord : ∀ k < ⌊L ^ 2⌋₊, ¬(q * p) ^ (k + 1) ≡ 1 [MOD r])
    (cong : ∀ a ≤ ⌊r.totient * L ^ 2⌋₊.sqrt, ∀ x : F, x ^ r = 1 → (x + a) ^ (q * p) = x ^ (q * p) + a) :
    ∃ k, q = p ^ k := by
  by_contra! not_pow
  set t := #(residues r p q ζ)
  set l := ⌊r.totient * L ^ 2⌋₊.sqrt
  set u := ⌊t * L ^ 2⌋₊.sqrt
  have t_le : t ≤ r.totient := card_residues_le hζ
  have sq_lt : L ^ 2 < t := (Nat.lt_floor_add_one _).trans_le (mod_cast lt_card_residues hζ hr₀ cop ord)
  have two_le : 2 ≤ L := by logs [Nat.mul_le_mul (Nat.lt_of_le_of_ne hq (not_pow 0).symm) hp.out.two_le]
  have below {s : ℕ} (hs : t ≤ s) : ⌊s * L ^ 2⌋₊.sqrt < s := by
    have lt : L ^ 2 < s := sq_lt.trans_le (mod_cast hs)
    rw [Nat.sqrt_lt, Nat.floor_lt (by positivity), Nat.cast_mul]
    exact mul_lt_mul_of_pos_left lt ((sq_nonneg L).trans_lt lt)
  have four_le : 2 ^ 2 ≤ L ^ 2 := by gcongr
  have two_le_u : 2 ≤ u := Nat.le_sqrt.2 (Nat.le_floor (by push_cast; nlinarith))
  have u_le : u ≤ l := Nat.sqrt_le_sqrt (Nat.floor_mono (by gcongr))
  have exponent_le : L * t.sqrt ≤ (u + 1 : ℕ) := by
    logs [t.sqrt_le', (Nat.floor_lt (by positivity)).1 (Nat.lt_succ_sqrt' ⌊t * L ^ 2⌋₊), u]
  have hn : ∀ a ≤ l, Introspective r (q * p) (X + C (a : F)) := fun a ha x hx => by
    simpa only [eval_add, eval_X, eval_C] using cong a ha x hx
  obtain ⟨Y, card, values⟩ := exists_values hζ ((below t_le).trans (r.totient_le.trans_lt hr))
    ((Nat.zero_le u).trans_lt (below le_rfl)) hn
  have upper : #Y ≤ (q * p) ^ t.sqrt := by
    refine card_le_of_pow_eq hζ hr₀ cop hq not_pow fun y hy i j i' j' same_power => ?_
    obtain ⟨S, hS, rfl⟩ := values y hy
    have intro := introspective_linearProd hn hS
    rw [intro i j ζ hζ.pow_eq_one, intro i' j' ζ hζ.pow_eq_one, same_power]
  have lower : (q * p) ^ t.sqrt ≤ 2 ^ (u + 1) := by logs
  refine lt_irrefl #Y ?_
  calc #Y ≤ (q * p) ^ t.sqrt := upper
    _ ≤ 2 ^ (u + 1) := lower
    _ < (2 * u + 1).choose u := two_pow_lt_choose two_le_u
    _ ≤ (t + l).choose (t - 1) := choose_le_choose_of_lt (below le_rfl) u_le
    _ = #Y := card.symm

end QL.AKS
