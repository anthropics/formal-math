/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Algebra.Ring.Integers
import QL.Algebra.Ring.Index
import QL.Cited.LS19.Lattice.Exponent
public import QL.Cited.LS19.Lattice.Vigilant
public import QL.Cited.LS19.Main.Coprime
public import QL.Cited.LS19.Main.PowerPoly
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.NumberField.Order.Embeddings

/-! # Usable sets of maximal ideals and the auxiliary ideals (LS19, Sections 16 and 17) -/

public section

namespace QL.LS

open Module Submodule

variable {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K]

/-! ## Usable sets of maximal ideals (LS19, Definition 16.2 and Proposition 16.4) and their exponents (17.4) -/

/-- LS19, Definition 16.2, for the sets `S₀` and `sets`. In (i) the bound is `c(n)`, which is what 17.4 uses. -/
structure Usable (S₀ : List (Ideal (order K))) (sets : List (List (Ideal (order K)))) : Prop where
  nodup_two : S₀.Nodup
  mem_two : ∀ 𝔭, 𝔭 ∈ S₀ ↔ 𝔭.IsMaximal ∧ (2 : order K) ∈ 𝔭
  nodup : ∀ P ∈ sets, P.Nodup
  vigilant : ∀ P ∈ sets, Vigilant P
  char_le : ∀ P ∈ sets, ∀ 𝔭 ∈ P, ∃ p : ℕ, p.Prime ∧ p ≤ smallBound (rank K) ∧ (p : order K) ∈ 𝔭
  avoids : ∀ l, l.Prime → smallBound (rank K) < l → ∃ P ∈ S₀ :: sets, ∀ 𝔭 ∈ P, ¬l ∣ cardQuot 𝔭 - 1
  few : sets.length ≤ rank K
  short : ∀ P ∈ sets, P.length ≤ rank K

/-- What steps (i) to (iii) of LS19, Algorithm 16.3, find. -/
structure Spectra (minimal : List (Ideal (order K))) (β : ℕ) (M : List (Ideal (order K))) : Prop where
  mem_minimal : ∀ 𝔯, 𝔯 ∈ minimal ↔ 𝔯 ∈ minimalPrimes (order K)
  near : |β - ((minimal.map fun 𝔯 => finrank ℤ (order K ⧸ 𝔯)).map logBound).foldr max 0| < 1
  nodup : M.Nodup
  mem : ∀ 𝔭, 𝔭 ∈ M ↔ 𝔭.IsMaximal ∧ ∃ p : ℕ, p.Prime ∧ p ≤ β ∧ (p : order K) ∈ 𝔭

/-- The minimal primes are kernels of the `n` embeddings, since these kernels have the intersection `0`. -/
private theorem length_dedup_map_le {α : Type} [DecidableEq α] {l : List (Ideal (order K))}
    (h : ∀ 𝔯 ∈ l, 𝔯 ∈ minimalPrimes (order K)) (g : Ideal (order K) → α) : (l.map g).dedup.length ≤ rank K := by
  let ker (ψ : K →+* ℂ) := RingHom.ker (ψ.comp (order K).subtype)
  rw [← List.card_toFinset, ← card_hom]
  refine (Finset.card_le_card fun x hx => ?_).trans (Finset.card_image_le (s := .univ) (f := g ∘ ker))
  obtain ⟨𝔯, mem, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
  obtain ⟨ψ, -, le⟩ := (h 𝔯 mem).1.1.inf_le'.1 (show Finset.univ.inf ker ≤ 𝔯 from fun x hx => by
    obtain rfl : x = 0 := Subtype.ext (ext_hom fun ψ => by
      simpa [ker] using (Finset.inf_le (Finset.mem_univ ψ) : _ ≤ ker ψ) hx)
    exact zero_mem _)
  exact Finset.mem_image.2 ⟨ψ, Finset.mem_univ _,
    congrArg g (le.antisymm ((h 𝔯 mem).2 ⟨RingHom.ker_isPrime _, bot_le⟩ le))⟩

/-- Coprime numbers that divide some `N(𝔭) - 1`, `𝔭 ∋ 2`, have a product of at most `2 ^ n`. -/
private theorem length_le_of_dvd {S₀ : List (Ideal (order K))} (nodup : S₀.Nodup)
    (mem : ∀ 𝔭, 𝔭 ∈ S₀ ↔ 𝔭.IsMaximal ∧ (2 : order K) ∈ 𝔭) {T : List ℕ} (coprime : T.Pairwise Nat.Coprime)
    (h : ∀ t ∈ T, 1 < t ∧ ∃ 𝔭 ∈ S₀, t ∣ cardQuot 𝔭 - 1) : T.length ≤ rank K := by
  have pos (𝔭) (h𝔭 : 𝔭 ∈ S₀) : 0 < cardQuot 𝔭 - 1 :=
    Nat.sub_pos_of_lt (one_lt_cardQuot ((mem 𝔭).1 h𝔭).1 two_pos (by simpa using ((mem 𝔭).1 h𝔭).2))
  have dvd : T.prod ∣ (S₀.map fun 𝔭 => cardQuot 𝔭 - 1).prod := by
    induction T with
    | nil => simp
    | cons t T ih =>
      obtain ⟨-, 𝔭, h𝔭, dvd⟩ := h t List.mem_cons_self
      exact (Nat.coprime_list_prod_right_iff.2 (List.pairwise_cons.1 coprime).1).mul_dvd_of_dvd_of_dvd
        (dvd.trans (List.dvd_prod (List.mem_map_of_mem h𝔭)))
        (ih (List.pairwise_cons.1 coprime).2 fun s hs => h s (List.mem_cons_of_mem _ hs))
  refine (Nat.pow_le_pow_iff_right one_lt_two).1 ((List.pow_length_le_prod T 2 fun t ht => (h t ht).1).trans
    ((Nat.le_of_dvd (List.prod_pos (List.forall_mem_map.2 pos)) dvd).trans ?_))
  exact (List.prod_le_prod fun _ _ => Nat.sub_le ..).trans
    (Nat.le_of_dvd (by positivity) (finrank_order (K := K) ▸ prod_cardQuot_dvd nodup mem))

/-- The maximal ideals above the primes up to `β`, without repetition. -/
theorem nodup_flatMap_and_mem {over : ℕ → List (Ideal (order K))}
    (h : ∀ p : ℕ, p.Prime → (over p).Nodup ∧ ∀ 𝔭, 𝔭 ∈ over p ↔ 𝔭.IsMaximal ∧ (p : order K) ∈ 𝔭) (β : ℕ) :
    (((List.range (β + 1)).filter Nat.Prime).flatMap over).Nodup ∧
      ∀ 𝔭, 𝔭 ∈ ((List.range (β + 1)).filter Nat.Prime).flatMap over ↔
        𝔭.IsMaximal ∧ ∃ p : ℕ, p.Prime ∧ p ≤ β ∧ (p : order K) ∈ 𝔭 := by
  have mem_primes {p : ℕ} : p ∈ (List.range (β + 1)).filter Nat.Prime ↔ p.Prime ∧ p ≤ β := by
    simp [and_comm]
  refine ⟨List.nodup_flatMap.2 ⟨fun p hp => (h p (mem_primes.1 hp).1).1, ?_⟩, fun 𝔭 => ?_⟩
  · refine (List.nodup_range.filter _).imp_of_mem fun {p q} hp hq ne 𝔭 over_p over_q => ne ?_
    obtain ⟨maximal, p_mem⟩ := ((h p (mem_primes.1 hp).1).2 𝔭).1 over_p
    obtain ⟨-, q_mem⟩ := ((h q (mem_primes.1 hq).1).2 𝔭).1 over_q
    rw [← residueChar_eq maximal (mem_primes.1 hp).1 p_mem, residueChar_eq maximal (mem_primes.1 hq).1 q_mem]
  · simp only [List.mem_flatMap, mem_primes]
    exact ⟨fun ⟨p, ⟨hp, le⟩, mem⟩ => ⟨((h p hp).2 𝔭 |>.1 mem).1, p, hp, le, ((h p hp).2 𝔭 |>.1 mem).2⟩,
      fun ⟨maximal, p, hp, le, mem⟩ => ⟨p, ⟨hp, le⟩, ((h p hp).2 𝔭).2 ⟨maximal, mem⟩⟩⟩

namespace Spectra

variable {minimal M : List (Ideal (order K))} {β : ℕ} (h : Spectra minimal β M) {𝔯 𝔭 : Ideal (order K)} {l : ℕ}
include h

private theorem le_of_le_logBound (h𝔯 : 𝔯 ∈ minimalPrimes (order K)) {p : ℕ} (le : (p : ℝ) ≤ logBound (quotRank 𝔯)) :
    p ≤ β := by
  have le_max : logBound (quotRank 𝔯) ≤ ((minimal.map fun 𝔯 => finrank ℤ (order K ⧸ 𝔯)).map logBound).foldr max 0 :=
    (Crypto.foldr_max_le_iff.1 le_rfl).2 _ (List.mem_map_of_mem (List.mem_map_of_mem ((h.mem_minimal 𝔯).2 h𝔯)))
  have lt : (p : ℝ) < β + 1 := by linarith [(abs_lt.1 h.near).1]
  exact Nat.lt_succ_iff.1 (mod_cast lt)

private theorem le_smallBound [Nontrivial K] : β ≤ smallBound (rank K) := by
  have max_le : ((minimal.map fun 𝔯 => finrank ℤ (order K ⧸ 𝔯)).map logBound).foldr max 0 ≤ smallBound (rank K) := by
    refine Crypto.foldr_max_le_iff.2 ⟨by positivity, List.forall_mem_map.2 (List.forall_mem_map.2 fun 𝔯 mem => ?_)⟩
    exact (logBound_mono (quotRank_pos ((h.mem_minimal 𝔯).1 mem)) (quotRank_le 𝔯)).trans (logBound_le rank_pos)
  have lt : (β : ℝ) < smallBound (rank K) + 1 := by linarith [(abs_lt.1 h.near).2]
  exact Nat.lt_succ_iff.1 (mod_cast lt)

private theorem two_le [Nontrivial K] : 2 ≤ β := by
  obtain ⟨𝔪, maximal⟩ := Ideal.exists_maximal (order K)
  obtain ⟨𝔯, h𝔯, -⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := 𝔪) bot_le
  exact h.le_of_le_logBound h𝔯 (by simpa [logBound] using logBound_mono le_rfl (quotRank_pos h𝔯))

theorem cardQuot_sub_one_pos (mem : 𝔭 ∈ M) : 0 < cardQuot 𝔭 - 1 := by
  obtain ⟨maximal, p, hp, -, p_mem⟩ := (h.mem 𝔭).1 mem
  exact Nat.sub_pos_of_lt (one_lt_cardQuot maximal hp.pos p_mem)

/-- LS19, Proposition 15.6, for `A / 𝔯`. -/
private theorem exists_not_dvd (h𝔯 : 𝔯 ∈ minimalPrimes (order K)) (hl : l.Prime) (lt : smallBound (rank K) < l) :
    ∃ 𝔭 ∈ M, 𝔯 ≤ 𝔭 ∧ ¬l ∣ cardQuot 𝔭 - 1 := by
  have := free_quotient h𝔯
  obtain ⟨𝔮, p, maximal, hp, p_mem, le, not_one⟩ := exists_maximal_not_modEq (A := order K ⧸ 𝔯) (quotRank_pos h𝔯) hl
    ((smallBound_mono (quotRank_pos h𝔯) (quotRank_le 𝔯)).trans_lt lt)
  set π := Ideal.Quotient.mk 𝔯
  have le_comap : 𝔯 ≤ 𝔮.comap π := Ideal.mk_ker.ge.trans (Ideal.ker_le_comap π)
  have mem : 𝔮.comap π ∈ M := (h.mem _).2 ⟨Ideal.comap_isMaximal_of_surjective π Ideal.Quotient.mk_surjective, p, hp,
    h.le_of_le_logBound h𝔯 le, by simpa [Ideal.mem_comap] using p_mem⟩
  have same : cardQuot (𝔮.comap π) = cardQuot 𝔮 :=
    AddSubgroup.index_comap_of_surjective 𝔮.toAddSubgroup (f := π.toAddMonoidHom) Ideal.Quotient.mk_surjective
  refine ⟨_, mem, le_comap, fun dvd => not_one ?_⟩
  have pos := h.cardQuot_sub_one_pos mem
  rw [same] at dvd pos
  exact ((Nat.modEq_iff_dvd' (by omega)).2 dvd).symm

open Classical in
/-- LS19, Proposition 16.4: the sets of steps (v) and (vi) are usable. -/
theorem usable [Nontrivial K] {small T T'' : List ℕ} {S₀ : List (Ideal (order K))}
    (hsmall : small = (List.range (smallBound (rank K) + 1)).filter Nat.Prime)
    (hT : IsCoprimeBase (small ++ M.map fun 𝔭 => cardQuot 𝔭 - 1) T) (hS₀ : S₀ = M.filter fun 𝔭 => 2 ∈ 𝔭)
    (hT'' : T'' = T.filter fun t => t ∉ small ∧ ∃ 𝔭 ∈ S₀, 0 < padicValNat t (cardQuot 𝔭 - 1)) :
    Usable S₀ (T''.map fun t => (minimal.map fun 𝔯 =>
      (M.find? fun 𝔭 => padicValNat t (cardQuot 𝔭 - 1) = 0 ∧ 𝔯 ≤ 𝔭).getD ⊤).dedup) := by
  have mem_small {p : ℕ} : p ∈ small ↔ p.Prime ∧ p ≤ smallBound (rank K) := by
    simp [hsmall, and_comm]
  have mem_T'' {t : ℕ} : t ∈ T'' ↔ t ∈ T ∧ t ∉ small ∧ ∃ 𝔭 ∈ S₀, 0 < padicValNat t (cardQuot 𝔭 - 1) := by simp [hT'']
  have listed {𝔭} (mem : 𝔭 ∈ M) : cardQuot 𝔭 - 1 ∈ small ++ M.map fun 𝔭 => cardQuot 𝔭 - 1 :=
    List.mem_append_right _ (List.mem_map_of_mem mem)
  have found {t 𝔯} (ht : t ∈ T'') (h𝔯 : 𝔯 ∈ minimal) : ∃ 𝔭 ∈ M, padicValNat t (cardQuot 𝔭 - 1) = 0 ∧ 𝔯 ≤ 𝔭 ∧
      (M.find? fun 𝔭 => padicValNat t (cardQuot 𝔭 - 1) = 0 ∧ 𝔯 ≤ 𝔭).getD ⊤ = 𝔭 := by
    obtain ⟨in_T, not_small, -⟩ := mem_T''.1 ht
    obtain ⟨l, hl, dvd⟩ := Nat.exists_prime_and_dvd (hT.one_lt t in_T).ne'
    have large : smallBound (rank K) < l := not_le.1 fun le =>
      have small_l := mem_small.2 ⟨hl, le⟩
      hl.ne_one ((hT.coprime_of_ne (hT.prime_mem hl (List.mem_append_left _ small_l)) in_T
        fun same => not_small (same ▸ small_l)).eq_one_of_dvd dvd)
    obtain ⟨𝔭, mem, le, not_dvd⟩ := h.exists_not_dvd ((h.mem_minimal 𝔯).1 h𝔯) hl large
    obtain ⟨𝔮, h𝔮⟩ := Option.isSome_iff_exists.1 (List.find?_isSome
      (p := fun 𝔭 => padicValNat t (cardQuot 𝔭 - 1) = 0 ∧ 𝔯 ≤ 𝔭).2
        ⟨𝔭, mem, decide_eq_true ⟨padicValNat.eq_zero_of_not_dvd fun d => not_dvd (dvd.trans d), le⟩⟩)
    obtain ⟨zero, le⟩ : padicValNat t (cardQuot 𝔮 - 1) = 0 ∧ 𝔯 ≤ 𝔮 := by
      simpa only [decide_eq_true_eq] using List.find?_some h𝔮
    exact ⟨𝔮, List.mem_of_find?_eq_some h𝔮, zero, le, by rw [h𝔮, Option.getD_some]⟩
  have member {t 𝔭} (ht : t ∈ T'') (mem : 𝔭 ∈ (minimal.map fun 𝔯 =>
      (M.find? fun 𝔭 => padicValNat t (cardQuot 𝔭 - 1) = 0 ∧ 𝔯 ≤ 𝔭).getD ⊤).dedup) :
      𝔭 ∈ M ∧ padicValNat t (cardQuot 𝔭 - 1) = 0 := by
    obtain ⟨𝔯, h𝔯, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 mem)
    obtain ⟨𝔭, mem, zero, -, same⟩ := found ht h𝔯
    exact same ▸ ⟨mem, zero⟩
  have nodup : S₀.Nodup := hS₀ ▸ h.nodup.filter _
  have two (𝔭) : 𝔭 ∈ S₀ ↔ 𝔭.IsMaximal ∧ (2 : order K) ∈ 𝔭 := by
    simpa [hS₀, h.mem] using fun two_mem _ => ⟨2, Nat.prime_two, h.two_le, by simpa using two_mem⟩
  have few : T''.length ≤ rank K := length_le_of_dvd nodup two (hT'' ▸ hT.coprime.filter _) fun t ht =>
    have ⟨in_T, _, 𝔭, mem, pos⟩ := mem_T''.1 ht
    ⟨hT.one_lt t in_T, 𝔭, mem, (dvd_pow_self t pos.ne').trans pow_padicValNat_dvd⟩
  refine ⟨nodup, two, List.forall_mem_map.2 fun _ _ => List.nodup_dedup _,
    List.forall_mem_map.2 fun t ht => ⟨fun 𝔭 mem => ((h.mem 𝔭).1 (member ht mem).1).1, fun 𝔯 h𝔯 => ?_⟩,
    List.forall_mem_map.2 fun t ht 𝔭 mem => ?_, fun l hl large => ?_, by simpa using few,
    List.forall_mem_map.2 fun _ _ => length_dedup_map_le (fun 𝔯 => (h.mem_minimal 𝔯).1) _⟩
  · obtain ⟨𝔭, -, -, le, same⟩ := found ht ((h.mem_minimal 𝔯).2 h𝔯)
    exact ⟨𝔭, List.mem_dedup.2 (List.mem_map.2 ⟨𝔯, (h.mem_minimal 𝔯).2 h𝔯, same⟩), le⟩
  · obtain ⟨-, p, hp, le, p_mem⟩ := (h.mem 𝔭).1 (member ht mem).1
    exact ⟨p, hp, le.trans h.le_smallBound, p_mem⟩
  by_cases divides : ∃ t ∈ T'', l ∣ t
  · obtain ⟨t, ht, dvd⟩ := divides
    refine ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem ht), fun 𝔭 mem dvd' => hl.ne_one ?_⟩
    obtain ⟨in_M, zero⟩ := member ht mem
    exact Nat.eq_one_of_dvd_coprimes (hT.coprime_of_eq_zero (listed in_M) (mem_T''.1 ht).1 zero) dvd' dvd
  · refine ⟨S₀, List.mem_cons_self, fun 𝔭 mem dvd => divides ?_⟩
    obtain ⟨t, in_T, dvd', pos⟩ := hT.exists_dvd hl (listed (List.mem_of_mem_filter (hS₀ ▸ mem))) dvd
    refine ⟨t, mem_T''.2 ⟨in_T, fun small_t => ?_, 𝔭, mem, pos⟩, dvd'⟩
    obtain ⟨prime, le⟩ := mem_small.1 small_t
    exact large.not_ge ((Nat.le_of_dvd prime.pos dvd').trans le)

end Spectra

/-! ## The auxiliary ideals (LS19, Algorithms 16.3 and 17.3, Propositions 16.4 and 17.4) -/

open Routines Alg

/-- What LS19, Algorithm 17.3, returns: the triples `(𝔞, k(𝔞), f(𝔞))` for `𝔞 ≠ 2 ^ (n + 1) A`, the number
`k₂ = k(2 ^ (n + 1) A)`, and `k`, with Lemma 17.2 and the properties (a) to (d). -/
structure Auxiliary (U : List (Ideal (order K) × ℕ × ℤ)) (k₂ k : ℕ) : Prop where
  good : ∀ u ∈ U, Good u.1
  long : ∀ u ∈ U, ∀ L : IdealLattice K, L.Invertible → L.Long u.1
  pos : ∀ u ∈ U, 0 < u.2.1
  exponent : ∀ u ∈ U, ∀ x y, x * y - 1 ∈ u.1 → x ^ u.2.1 - 1 ∈ u.1
  two_pos : 0 < k₂
  two_exponent : ∀ x y, x * y - 1 ∈ twoIdeal K → x ^ k₂ - 1 ∈ twoIdeal K
  bezout : (k₂ : ℤ) ∣ k - (U.map fun u => u.2.2 * (u.2.1 : ℤ)).sum
  gcd_pos : 0 < k
  prime_le : ∀ p, p.Prime → p ∣ k → p ≤ smallBound (rank K)
  gcd_le : k ≤ 2 ^ (2 * rank K)
  two_le : k₂ ≤ 2 ^ (2 * rank K)
  few : U.length ≤ rank K
  small : ∀ u ∈ U, Contains (6 * gauge K) u.1 ∧ u.2.1 ≤ 2 ^ (6 * gauge K)

theorem Auxiliary.finite {U : List (Ideal (order K) × ℕ × ℤ)} {k₂ k : ℕ} (h : Auxiliary U k₂ k) :
    ∀ u ∈ U, u.1.cardQuot ≠ 0 := fun u hu =>
  have := (h.good u hu).finite
  (cardQuot_apply u.1).trans_ne Nat.card_pos.ne'

private theorem exists_mem_of_dvd_lcm {α : Type} {l : List α} {g : α → ℕ} {p : ℕ} (hp : p.Prime)
    (h : p ∣ (l.map g).foldr Nat.lcm 1) : ∃ a ∈ l, p ∣ g a := by
  simpa using hp.prime.dvd_prod_iff.1 (h.trans (foldr_lcm_dvd_prod _))

private theorem cardQuot_pow_ne_zero {𝔞 : Ideal (order K)} (h : cardQuot 𝔞 ≠ 0) (t : ℕ) : cardQuot (𝔞 ^ t) ≠ 0 :=
  cardQuot_ne_zero (pow_pos h.pos t) (Nat.cast_pow (α := order K) .. ▸ Ideal.pow_mem_pow (natCast_cardQuot_mem 𝔞) t)

private theorem smallBound_le {n : ℕ} : smallBound n ≤ 2 ^ (n + 1) := by
  have square : n ^ 2 ≤ 2 ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ n =>
      rw [add_sq, pow_succ 2 (n + 1), pow_succ 2 n] at *
      have := n.lt_two_pow_self
      omega
  unfold smallBound
  split
  exacts [Nat.le_self_pow n.succ_ne_zero 2, square]

namespace Usable

variable {S₀ P : List (Ideal (order K))} {sets : List (List (Ideal (order K)))} (h : Usable S₀ sets) {l t : ℕ}
include h

private theorem cardQuot_ne_zero (hP : P ∈ sets) {𝔭 : Ideal (order K)} (mem : 𝔭 ∈ P) : cardQuot 𝔭 ≠ 0 := by
  obtain ⟨p, hp, -, p_mem⟩ := h.char_le P hP 𝔭 mem
  exact QL.cardQuot_ne_zero hp.pos p_mem

private theorem exponent_pos (hP : P ∈ sets) : 0 < exponent P t := by
  refine Nat.pos_of_dvd_of_pos (foldr_lcm_dvd_prod _) (List.prod_pos (List.forall_mem_map.2 fun 𝔭 mem => ?_))
  obtain ⟨p, hp, -, p_mem⟩ := h.char_le P hP 𝔭 mem
  have maximal := (h.vigilant P hP).isMaximal 𝔭 mem
  exact Nat.mul_pos (Nat.sub_pos_of_lt (one_lt_cardQuot maximal hp.pos p_mem))
    (Nat.pow_pos ((residueChar_eq maximal hp p_mem).ge.trans' hp.pos))

private theorem not_dvd_exponent (hP : P ∈ sets) (hl : l.Prime) (large : smallBound (rank K) < l)
    (avoids : ∀ 𝔭 ∈ P, ¬l ∣ cardQuot 𝔭 - 1) : ¬l ∣ exponent P t := fun dvd => by
  obtain ⟨𝔭, mem, dvd⟩ := exists_mem_of_dvd_lcm hl dvd
  obtain ⟨p, hp, le, p_mem⟩ := h.char_le P hP 𝔭 mem
  have dvd_char : l ∣ residueChar 𝔭 := hl.dvd_of_dvd_pow ((hl.dvd_mul.1 dvd).resolve_left (avoids 𝔭 mem))
  rw [residueChar_eq ((h.vigilant P hP).isMaximal 𝔭 mem) hp p_mem] at dvd_char
  exact large.not_ge ((Nat.le_of_dvd hp.pos dvd_char).trans le)

/-- The ideal `∏ 𝔭 ^ t` contains `∏ p ^ t`, and `k(𝔞) ≤ ∏ p ^ (n + t)`; here `p ≤ 2 ^ (n + 1)`, `t = n (n + 1)`. -/
private theorem small [Nontrivial K] (hP : P ∈ sets) :
    Contains (6 * gauge K) (P.map (· ^ (rank K * (rank K + 1)))).prod ∧
      exponent P (rank K * (rank K + 1)) ≤ 2 ^ (6 * gauge K) := by
  have pos : 0 < rank K := rank_pos
  have char (𝔭) (mem : 𝔭 ∈ P) :
      0 < residueChar 𝔭 ∧ residueChar 𝔭 ≤ 2 ^ (rank K + 1) ∧ (residueChar 𝔭 : order K) ∈ 𝔭 := by
    obtain ⟨p, hp, le, p_mem⟩ := h.char_le P hP 𝔭 mem
    rw [residueChar_eq ((h.vigilant P hP).isMaximal 𝔭 mem) hp p_mem]
    exact ⟨hp.pos, le.trans smallBound_le, p_mem⟩
  have product {g : Ideal (order K) → ℕ} (le : ∀ 𝔭 ∈ P, g 𝔭 ≤ residueChar 𝔭 ^ (rank K + rank K * (rank K + 1))) :
      (P.map g).prod ≤ 2 ^ (6 * gauge K) := by
    refine (List.prod_le_pow_length _ _ (List.forall_mem_map.2 fun 𝔭 mem =>
      (le 𝔭 mem).trans (Nat.pow_le_pow_left (char 𝔭 mem).2.1 _))).trans ?_
    rw [← pow_mul, ← pow_mul, List.length_map]
    refine Nat.pow_le_pow_right two_pos ?_
    grw [h.short P hP, gauge, ← rank_pow_three_le]
    nlinarith [Nat.zero_le (rank K ^ 2), Nat.mul_le_mul_right (rank K ^ 2) pos, Nat.mul_le_mul_right (rank K ^ 3) pos]
  refine ⟨⟨(P.map fun 𝔭 => residueChar 𝔭 ^ (rank K * (rank K + 1))).prod,
    ⟨List.prod_pos (List.forall_mem_map.2 fun 𝔭 mem => Nat.pow_pos (char 𝔭 mem).1),
      product fun 𝔭 mem => Nat.pow_le_pow_right (char 𝔭 mem).1 le_add_self⟩, natCast_prod_mem fun 𝔭 mem => ?_⟩,
    (Nat.le_of_dvd ?_ (foldr_lcm_dvd_prod _)).trans (product fun 𝔭 mem => ?_)⟩
  · exact Nat.cast_pow (α := order K) .. ▸ Ideal.pow_mem_pow (char 𝔭 mem).2.2 _
  · exact List.prod_pos (List.forall_mem_map.2 fun 𝔭 mem => Nat.mul_pos (Nat.sub_pos_of_lt (one_lt_cardQuot
      ((h.vigilant P hP).isMaximal 𝔭 mem) (char 𝔭 mem).1 (char 𝔭 mem).2.2)) (Nat.pow_pos (char 𝔭 mem).1))
  · rw [pow_add]
    refine Nat.mul_le_mul ((Nat.sub_le ..).trans (Nat.le_of_dvd (Nat.pow_pos (char 𝔭 mem).1) ?_))
      (Nat.pow_le_pow_right (char 𝔭 mem).1 (Nat.sub_le ..))
    rw [← finrank_order, ← cardQuot_span_natCast]
    exact AddSubgroup.index_dvd_of_le ((Ideal.span_singleton_le_iff_mem _).2 (char 𝔭 mem).2.2)

private theorem length_two : S₀.length ≤ rank K := by
  have each := List.pow_length_le_prod (S₀.map cardQuot) 2 (List.forall_mem_map.2 fun 𝔭 mem =>
    one_lt_cardQuot ((h.mem_two 𝔭).1 mem).1 two_pos (by simpa using ((h.mem_two 𝔭).1 mem).2))
  rw [List.length_map] at each
  exact (Nat.pow_le_pow_iff_right one_lt_two).1 (each.trans
    (Nat.le_of_dvd (by positivity) (finrank_order (K := K) ▸ prod_cardQuot_dvd h.nodup_two h.mem_two)))

private theorem contains (hP : P ∈ S₀ :: sets) {𝔭 : Ideal (order K)} (mem : 𝔭 ∈ P) : Contains (rank K + 1) 𝔭 := by
  rcases List.mem_cons.1 hP with rfl | hP
  · exact ⟨2, ⟨two_pos, Nat.le_self_pow (Nat.succ_ne_zero _) 2⟩, by simpa using ((h.mem_two 𝔭).1 mem).2⟩
  · obtain ⟨p, hp, le, p_mem⟩ := h.char_le P hP 𝔭 mem
    exact ⟨p, ⟨hp.pos, le.trans smallBound_le⟩, p_mem⟩

private theorem twoExponent_mem_Ioc : twoExponent S₀ ∈ Set.Ioc 0 (2 ^ (2 * rank K)) := by
  rw [twoExponent, ← finrank_order]
  exact LS.twoExponent_mem_Ioc h.nodup_two h.mem_two

private theorem not_dvd_twoExponent [Nontrivial K] (hl : l.Prime) (large : smallBound (rank K) < l)
    (avoids : ∀ 𝔭 ∈ S₀, ¬l ∣ cardQuot 𝔭 - 1) : ¬l ∣ twoExponent S₀ := fun dvd => by
  have two_le : 2 ≤ smallBound (rank K) := smallBound_mono le_rfl rank_pos
  have dvd_numerator : l ∣ 2 ^ (2 * rank K) * (S₀.map (cardQuot · - 1)).foldr Nat.lcm 1 := by
    refine dvd.trans (Nat.div_dvd_of_dvd (Dvd.dvd.mul_right ?_ _))
    exact (prod_cardQuot_dvd h.nodup_two h.mem_two).trans (pow_dvd_pow _ (by rw [finrank_order]; omega))
  rcases hl.dvd_mul.1 dvd_numerator with two | rest
  · exact absurd (Nat.le_of_dvd two_pos (hl.dvd_of_dvd_pow two)) (by omega)
  · obtain ⟨𝔭, mem, dvd⟩ := exists_mem_of_dvd_lcm hl rest
    exact avoids 𝔭 mem dvd

/-- LS19, Proposition 17.4, for the values that Algorithm 17.3 computes from usable sets. -/
private theorem auxiliary [Nontrivial K] {U : List (Ideal (order K) × ℕ)} {f : List ℤ}
    (hU : U = sets.map fun P => ((P.map (· ^ (rank K * (rank K + 1)))).prod, exponent P (rank K * (rank K + 1))))
    (length : f.length = (twoExponent S₀ :: U.map (·.2)).length)
    (sum : (List.zipWith (fun (f : ℤ) (k : ℕ) => f * k) f (twoExponent S₀ :: U.map (·.2))).sum =
      (twoExponent S₀ :: U.map (·.2)).foldr Nat.gcd 0) :
    Auxiliary (List.zipWith (fun u f => (u.1, u.2, f)) U f.tail) (twoExponent S₀)
      ((twoExponent S₀ :: U.map (·.2)).foldr Nat.gcd 0) := by
  have t_pos : 0 < rank K * (rank K + 1) := Nat.mul_pos rank_pos (Nat.succ_pos _)
  have from_set {u} (hu : u ∈ List.zipWith (fun u (f : ℤ) => (u.1, u.2, f)) U f.tail) : ∃ P ∈ sets,
      u.1 = (P.map (· ^ (rank K * (rank K + 1)))).prod ∧ u.2.1 = exponent P (rank K * (rank K + 1)) := by
    obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.1 hu
    have lt_length : i < U.length := lt.trans_le (by simp)
    obtain ⟨P, hP, eq⟩ := List.mem_map.1 ((congrArg (U[i] ∈ ·) hU).mp (List.getElem_mem lt_length))
    exact ⟨P, hP, by simp [← eq], by simp [← eq]⟩
  have gcd_dvd := foldr_gcd_dvd (List.mem_cons_self (a := twoExponent S₀) (l := U.map (·.2)))
  obtain ⟨two_pos, two_le⟩ := h.twoExponent_mem_Ioc
  refine {
    good u hu := ?good, long u hu L hL := ?long, pos u hu := ?pos, exponent u hu x y := ?exponent, two_pos
    two_exponent x y := ?two_exponent, bezout := ?bezout, gcd_pos := Nat.pos_of_dvd_of_pos gcd_dvd two_pos
    prime_le l hl dvd := not_lt.1 fun large => ?prime_le, gcd_le := (Nat.le_of_dvd two_pos gcd_dvd).trans two_le
    two_le, few := ?few, small u hu := ?small }
  case good =>
    obtain ⟨P, hP, ideal, -⟩ := from_set hu
    exact ideal ▸ (h.vigilant P hP).good_prod_pow t_pos.ne'
  case long =>
    obtain ⟨P, hP, ideal, -⟩ := from_set hu
    exact ideal ▸ (h.vigilant P hP).long_prod_pow hL
  case pos =>
    obtain ⟨P, hP, -, number⟩ := from_set hu
    exact number ▸ h.exponent_pos hP
  case exponent =>
    obtain ⟨P, hP, ideal, number⟩ := from_set hu
    rw [ideal, number]
    refine pow_lcm_sub_one_mem (h.nodup P hP) (h.vigilant P hP).isMaximal (fun 𝔭 mem => ?_) t_pos
    obtain ⟨p, hp, -, p_mem⟩ := h.char_le P hP 𝔭 mem
    exact finite_quotient_of_natCast_mem hp.pos p_mem
  case two_exponent =>
    rw [twoIdeal, twoExponent, ← finrank_order]
    exact pow_twoExponent_sub_one_mem h.nodup_two h.mem_two
  case bezout =>
    obtain _ | ⟨f₂, f⟩ := f
    · simp at length
    have others : (List.zipWith (fun u (f : ℤ) => (u.1, u.2, f)) U f).map (fun u => u.2.2 * (u.2.1 : ℤ)) =
        List.zipWith (fun (f : ℤ) (k : ℕ) => f * k) f (U.map (·.2)) := by
      rw [List.map_zipWith, List.zipWith_map_right, List.zipWith_comm]
    rw [List.tail_cons, others, ← sum, List.zipWith_cons_cons, List.sum_cons, add_sub_cancel_right]
    exact dvd_mul_left ..
  case prime_le =>
    obtain ⟨P, hP, avoids⟩ := h.avoids l hl large
    rcases List.mem_cons.1 hP with rfl | hP
    · exact h.not_dvd_twoExponent hl large avoids (dvd.trans gcd_dvd)
    · have listed : exponent P (rank K * (rank K + 1)) ∈ U.map (·.2) := by
        rw [hU, List.map_map]
        exact List.mem_map_of_mem hP
      exact h.not_dvd_exponent hP hl large avoids (dvd.trans (foldr_gcd_dvd (List.mem_cons_of_mem _ listed)))
  case few =>
    exact List.length_zipWith.trans_le ((min_le_left ..).trans (by simpa [hU] using h.few))
  case small =>
    obtain ⟨P, hP, ideal, number⟩ := from_set hu
    exact ideal ▸ number ▸ h.small hP

theorem dedup [DecidableEq (List (Ideal (order K)))] : Usable S₀ sets.dedup :=
  ⟨h.nodup_two, h.mem_two, by simpa using h.nodup, by simpa using h.vigilant, by simpa using h.char_le,
    by simpa using h.avoids, (List.dedup_sublist _).length_le.trans h.few, by simpa using h.short⟩

end Usable

variable [Routines] {S : Interface} {ans : AllowedAnswers S}

private theorem spectra [Nontrivial K] {β : ℕ} (hβ : β = nearBound ((minSpec K).map fun 𝔯 => finrank ℤ (order K ⧸ 𝔯))) :
    Spectra (minSpec K) β (((List.range (β + 1)).filter Nat.Prime).flatMap (maximalOver K)) := by
  obtain ⟨nodup, mem⟩ := nodup_flatMap_and_mem (fun _ => maximalOver_spec K) β
  refine ⟨mem_minSpec K, hβ ▸ nearBound_spec ?_ ?_, nodup, mem⟩
  · obtain ⟨𝔪, maximal⟩ := Ideal.exists_maximal (order K)
    obtain ⟨𝔯, h𝔯, -⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := 𝔪) bot_le
    exact List.ne_nil_of_mem (List.mem_map_of_mem ((mem_minSpec K 𝔯).2 h𝔯))
  · exact List.forall_mem_map.2 fun 𝔯 h => quotRank_pos ((mem_minSpec K 𝔯).1 h)

private theorem sure_maximalOver (l : List ℕ) :
    Sure ans (mapA l fun p => .step [1919, 16, 3, 3, 1] (maximalOver K p)) (· = l.map (maximalOver K)) :=
  (Sure.mapA (P := fun p M => maximalOver K p = M) fun _ _ => .step rfl).mono fun _ h =>
    (List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 h :).symm

omit [Routines] in
open Classical in
/-- Step (v) reads the exponents of step (iv). -/
private theorem filter_exponents {M S₀ : List (Ideal (order K))} (sub : S₀ ⊆ M) (small T : List ℕ) :
    ((T.map fun t => (t, (M.map fun 𝔭 => 𝔭.cardQuot - 1).map (padicValNat t))).filter fun t =>
      t.1 ∉ small ∧ ∃ x ∈ M.zip t.2, x.1 ∈ S₀ ∧ 0 < x.2) =
    (T.filter fun t => t ∉ small ∧ ∃ 𝔭 ∈ S₀, 0 < padicValNat t (cardQuot 𝔭 - 1)).map
      fun t => (t, (M.map fun 𝔭 => 𝔭.cardQuot - 1).map (padicValNat t)) := by
  rw [List.filter_map]
  refine congrArg _ (List.filter_congr fun t _ => decide_eq_decide.2 (and_congr_right fun _ => ?_))
  simp only [List.map_map, ← List.map_prod_left_eq_zip, List.mem_map, exists_exists_and_eq_and]
  exact ⟨fun ⟨𝔭, _, h⟩ => ⟨𝔭, h⟩, fun ⟨𝔭, h⟩ => ⟨𝔭, sub h.1, h⟩⟩

omit [Routines] in
open Classical in
/-- Step (vi) reads the marks of step (iii) and the exponents of step (iv). -/
private theorem map_find_marked (minimal M : List (Ideal (order K))) (t : ℕ) :
    (minimal.map fun 𝔯 => (((M.map fun 𝔭 => (𝔭, minimal.filter fun 𝔯 => 𝔯 ≤ 𝔭)).zip
      ((M.map fun 𝔭 => 𝔭.cardQuot - 1).map (padicValNat t))).find? fun m => m.2 = 0 ∧ 𝔯 ∈ m.1.2).elim ⊤ (·.1.1)) =
    minimal.map fun 𝔯 => (M.find? fun 𝔭 => padicValNat t (𝔭.cardQuot - 1) = 0 ∧ 𝔯 ≤ 𝔭).getD ⊤ :=
  List.map_congr_left fun 𝔯 mem => by
    simp only [List.map_map, List.zip_map', List.find?_map, Function.comp_def, List.mem_filter, mem, true_and,
      decide_eq_true_eq]
    cases List.find? _ M <;> rfl

/-- LS19, Proposition 16.4: Algorithm 16.3 is correct. -/
theorem sure_usable [Nontrivial K] : Sure ans (usable K) fun r => Usable r.1 r.2 := by
  have found := spectra (K := K) rfl
  obtain ⟨one_lt, coprime, eq_prod⟩ := coprimeBase_spec (List.forall_mem_append.2
    ⟨fun p hp => (of_decide_eq_true (List.mem_filter.1 hp).2 : p.Prime).pos,
      List.forall_mem_map.2 fun _ => found.cardQuot_sub_one_pos⟩ :
    ∀ s ∈ (List.range (smallBound (rank K) + 1)).filter Nat.Prime ++ _, 0 < s)
  have result := found.usable rfl ⟨one_lt, coprime, eq_prod⟩ rfl rfl
  walk [usable, sure_maximalOver]
  all_goals subst hover
  all_goals rw [filter_exponents List.filter_sublist.subset] at *
  · next empty => rwa [List.flatMap_def, List.map_eq_nil_iff.1 empty] at result
  · rw [List.map_map]
    simpa only [Function.comp_def, map_find_marked, List.flatMap_def] using result.dedup

/-- LS19, Proposition 17.4: Algorithm 17.3 is correct. -/
theorem sure_auxiliary [Nontrivial K] : Sure ans (auxiliary K) fun r => Auxiliary r.1 r.2.1 r.2.2 := by
  walk [auxiliary, sure_usable, sure_bezout]
  exact hfound.gcd ▸ hsets.auxiliary rfl hfound.length hfound.sum

section Time

variable [Routines.Fast] {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
  [∀ i, CMOrder (K i)] [∀ i, Nontrivial (K i)] {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
  {ans : ∀ i, AllowedAnswers (S i)} {pace : Pace}

section Values

variable {minimal M S₀ : ∀ i, List (Ideal (order (K i)))} {N T : Γ.ι → List ℕ} {h : Γ.ι → List (ℕ × List ℕ)}
omit [Routines] [Routines.Fast] [∀ i, Nontrivial (K i)]
open Classical

private theorem poly_marks (hm : Poly Γ minimal) (hM : Poly Γ M) :
    Poly Γ fun i => (M i).map fun 𝔭 => (𝔭, (minimal i).filter fun 𝔯 => 𝔯 ≤ 𝔭) := by
  poly

private theorem poly_norms (hM : Poly Γ M) : Poly Γ fun i => (M i).map fun 𝔭 => 𝔭.cardQuot - 1 := by poly

private theorem poly_primes (h1 : Poly Γ fun i => (1 : K i)) :
    Poly Γ fun i => (List.range (smallBound (rank (K i)) + 1)).filter Nat.Prime := by
  poly

private theorem poly_exponents (hN : Poly Γ N) (hT : Poly Γ T) :
    Poly Γ fun i => (T i).map fun t => (t, (N i).map (padicValNat t)) := by
  poly

private theorem poly_aboveTwo (h1 : Poly Γ fun i => (1 : K i)) (hM : Poly Γ M) :
    Poly Γ fun i => (M i).filter fun 𝔭 => 2 ∈ 𝔭 := by
  have two : Poly Γ fun i => (2 : order (K i)) := by poly
  poly

private theorem poly_relevant (hN : Poly Γ N) (hh : Poly Γ h) (hM : Poly Γ M) (hS : Poly Γ S₀) :
    Poly Γ fun i => (h i).filter fun t => t.1 ∉ N i ∧ ∃ x ∈ (M i).zip t.2, x.1 ∈ S₀ i ∧ 0 < x.2 := by
  poly

private theorem poly_sets {marked : ∀ i, List (Ideal (order (K i)) × List (Ideal (order (K i))))}
    (h1 : Poly Γ fun i => (1 : K i)) (hh : Poly Γ h) (hm : Poly Γ minimal) (hM : Poly Γ marked) :
    Poly Γ fun i => (h i).map fun t => ((minimal i).map fun 𝔯 =>
      (((marked i).zip t.2).find? fun m => m.2 = 0 ∧ 𝔯 ∈ m.1.2).elim ⊤ (·.1.1)).dedup := by
  have whole := poly_ideal_top h1
  poly

private theorem poly_twoExponent (h1 : Poly Γ fun i => (1 : K i)) (hS : Poly Γ S₀) :
    Poly Γ fun i => twoExponent (S₀ i) := by
  have reads i : twoExponent (S₀ i) = 2 ^ (2 * rank (K i)) *
      (((S₀ i).map Submodule.cardQuot).map (· - 1)).foldr Nat.lcm 1 / ((S₀ i).map Submodule.cardQuot).prod := by
    rw [List.map_map]
    rfl
  have norms : Poly Γ fun i => (S₀ i).map Submodule.cardQuot := by poly
  simp only [reads]
  poly [Poly.nat_list_lcm]

end Values

omit [Routines] [Routines.Fast] [∀ i, Nontrivial (K i)] in
/-- A marked step, and then the rest, which reads the record of the step. -/
private theorem feas_let {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {k : ∀ i, α i → Alg (S i) (β i)}
    {l : List ℕ} {a : ∀ i, α i} (ha : Poly Γ a)
    (hk : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι} (_ : Δ.Le Γ φ) {x : ∀ j, α (φ j)}, Poly Δ x → (∀ j, x j = a (φ j)) →
      Feas Δ (pace := pace) (fun j => ans (φ j)) fun j => k (φ j) (x j)) :
    Feas Γ (pace := pace) ans fun i => .step l (a i) >>= k i :=
  Feas.step_sure (fun i x => x = a i) ha (fun _ => rfl) (hk Ctx.Le.refl.ext .var fun p => p.2.2)

omit [∀ i, Nontrivial (K i)] in
private theorem feas_maximalOver {β : Γ.ι → ℕ} (h1 : Poly Γ fun i => (1 : K i)) (hβ : PolyU Γ β) :
    Feas Γ (pace := pace) ans fun i =>
      mapA ((List.range (β i + 1)).filter Nat.Prime) fun p => .step [1919, 16, 3, 3, 1] (maximalOver (K i) p) := by
  refine .mapA (by poly) (.step _ (Fast.maximalOver h1.weaken (.of_le .var hβ.weaken fun p => ?_) fun p => ?_))
  · exact Nat.lt_succ_iff.1 (List.mem_range.1 (List.mem_of_mem_filter p.2.2))
  · exact of_decide_eq_true (List.mem_filter.1 p.2.2).2

/-- LS19, Proposition 16.4: Algorithm 16.3 runs in polynomial time. As in `sure_usable`, which bounds the size of the
result, `A ≠ 0`. -/
@[poly] theorem feas_usable (h1 : Poly Γ fun i => (1 : K i)) : Feas Γ ans fun i => usable (K i) := by
  have minimal : Poly Γ fun i => minSpec (K i) := Fast.minSpec h1
  have ideals := small_ideal h1 ((bd_rank h1).add (.const 1))
  refine .resize_sure ?_ ((ideals.list (bd_rank h1)).prod ((ideals.list (bd_rank h1)).list (bd_rank h1))) fun i =>
    sure_usable.mono fun r h => ⟨⟨h.length_two, fun _ => h.contains List.mem_cons_self⟩, h.few, fun P hP =>
      ⟨h.short P hP, fun _ => h.contains (List.mem_cons_of_mem _ hP)⟩⟩
  unfold usable
  refine feas_let minimal fun o₁ R hR R_eq => ?_
  have known := h1.le o₁
  have bound : PolyU _ fun j => nearBound ((R j).map fun 𝔯 => finrank ℤ (order _ ⧸ 𝔯)) :=
    Fast.nearBound (m := fun j => rank (K _)) (by poly) (by poly) fun j => List.forall_mem_map.2 fun 𝔯 h =>
      ⟨quotRank_pos ((mem_minSpec _ 𝔯).1 (R_eq j ▸ h)), quotRank_le 𝔯⟩
  refine feas_let bound.toPoly fun o₂ β hβ β_eq => ?_
  have unary := PolyU.of_le hβ (bound.le o₂) fun j => (β_eq j).le
  refine (feas_maximalOver (h1.le (o₂.trans o₁)) unary).bind (feas_let Poly.var.list_flatten fun o₃ M hM _ => ?_)
  replace o₃ := o₃.trans Ctx.Le.refl.ext
  refine feas_let (poly_marks (hR.le (o₃.trans o₂)) hM) fun o₄ marked hmarked _ => ?_
  have o := o₄.trans (o₃.trans (o₂.trans o₁))
  refine feas_let (poly_primes (h1.le o)) fun toSmall small hsmall _ => ?_
  refine feas_let (poly_norms (hM.le (toSmall.trans o₄))) fun toN N hN _ => ?_
  refine feas_let (Fast.coprimeBase ((hsmall.le toN).list_append hN)) fun toT T hT _ => ?_
  refine feas_let (poly_exponents (hN.le toT) hT) fun o₅ h hh _ => ?_
  replace hsmall := hsmall.le (o₅.trans (toT.trans toN))
  replace o₅ := o₅.trans (toT.trans (toN.trans toSmall))
  refine feas_let (poly_aboveTwo (h1.le (o₅.trans o)) (hM.le (o₅.trans o₄))) fun o₆ S₀ hS₀ _ => ?_
  refine feas_let (poly_relevant (hsmall.le o₆) (hh.le o₆) (hM.le (o₆.trans (o₅.trans o₄))) hS₀)
    fun o₇ T' hT' _ => ?_
  have o' := o₇.trans (o₆.trans (o₅.trans o₄))
  have sets := poly_sets (h1.le (o'.trans (o₃.trans (o₂.trans o₁)))) hT' (hR.le (o'.trans (o₃.trans o₂)))
    (hmarked.le (o₇.trans (o₆.trans o₅)))
  have zero := hS₀.le o₇
  poly

/-- LS19, Proposition 17.4: Algorithm 17.3 runs in polynomial time. -/
@[poly] theorem feas_auxiliary (h1 : Poly Γ fun i => (1 : K i)) : Feas Γ ans fun i => auxiliary (K i) := by
  have bits := (PBd.const 6).mul (bd_gauge_one h1)
  have members := ((small_ideal h1 bits).prod (.nat_le_two_pow bits)).list (bd_rank h1)
  refine Feas.bind_sure (fun _ r => Usable r.1 r.2) (feas_usable h1) (fun _ => sure_usable) ?_
  refine Feas.step_sure (fun _ _ => True) (.resize_small ?_ members.weaken fun p =>
    ⟨by simpa using p.2.2.few, List.forall_mem_map.2 fun _ => p.2.2.small⟩) (fun _ => trivial) ?_
  · poly [exponent, Poly.nat_list_lcm]
    · exact fun p => p.1.1.2.2.cardQuot_ne_zero p.1.2.2 p.2.2
    · exact fun p => List.forall_mem_map.2 fun 𝔭 mem => cardQuot_pow_ne_zero (p.1.2.2.cardQuot_ne_zero p.2.2 mem) _
  refine Feas.step_sure (fun _ _ => True) (.resize_small (poly_twoExponent h1.weaken⁺ (by poly))
    (Small.nat_le_two_pow ((PBd.const 2).mul (bd_rank h1))).weaken⁺ fun p => p.1.2.2.twoExponent_mem_Ioc.2)
    (fun _ => trivial) ?_
  poly

end Time

end QL.LS
