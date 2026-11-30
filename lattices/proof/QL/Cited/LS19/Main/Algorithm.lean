/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Algebra.Ring.Index
import QL.Cited.LS19.Main.Auxiliary
import QL.Cited.LS19.Main.Descent
public import QL.Cited.LS19.Main.PowerPoly
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Text.Alg.Semantics.Walk
import QL.Poly.Tactic.Reuse.Keep
import QL.Cited.LS19.Lattice.Cyclic
import QL.NumberField.Order.Embeddings

/-! # The main algorithm for a connected order (LS19, Algorithms 17.5 and 18.1) -/

public section

namespace QL.LS

open Alg Routines IdealLattice

variable {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] {L : IdealLattice K} {𝔞 : Ideal (order K)}
  {z e : K} {k : ℕ}

local notation "𝔟" => twoIdeal K

/-! ## Cosets in a lattice with a short vector -/

section
variable (hL : L.Invertible) (hz : L.Short z)
include hL hz

private theorem mul_mem_iff {a : order K} : a * z ∈ 𝔞 • L.ideal ↔ a ∈ 𝔞 := by
  rw [hz.ideal_eq_span hL, Submodule.mem_smul_span_singleton]
  refine ⟨fun ⟨a', mem, e⟩ => ?_, fun mem => ⟨a, mem, rfl⟩⟩
  rwa [← show a' = a from Subtype.ext ((hz.isUnit hL).mul_right_cancel e)]

/-- A generator of `L / 𝔞 L` is `c z` for a unit `c` of `A / 𝔞`. -/
private theorem exists_unit (he : Generates 𝔞 L.ideal e) : ∃ c c' : order K, e = c * z ∧ c * c' - 1 ∈ 𝔞 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hz.ideal_eq_span hL ▸ he.mem)
  obtain ⟨c', hc'⟩ := he.exists_sub_mem hz.mem
  refine ⟨c, c', rfl, (mul_mem_iff hL hz).1 ?_⟩
  convert neg_mem hc' using 1
  simp only [Subring.smul_def, smul_eq_mul]
  push_cast
  ring

/-- `s (c z) ^ k ≡ z ^ k` modulo `𝔞 L ^ k` if and only if `s c ^ k ≡ 1` modulo `𝔞`. -/
private theorem sub_pow_mem_iff {s c : order K} :
    s * (c * z) ^ k - z ^ k ∈ 𝔞 • (L ^ k).ideal ↔ s * c ^ k - 1 ∈ 𝔞 := by
  rw [← mul_mem_iff (hL.pow k) (hz.pow k)]
  congr! 1
  push_cast
  ring

/-- LS19, (17.6.1): the coset `e ^ k + 𝔞 L ^ k` contains `z ^ k` if the exponent of `(A / 𝔞)ˣ` divides `k`. -/
private theorem pow_sub_pow_mem (he : Generates 𝔞 L.ideal e) (exponent : ∀ x y, x * y - 1 ∈ 𝔞 → x ^ k - 1 ∈ 𝔞) :
    z ^ k - e ^ k ∈ 𝔞 • (L ^ k).ideal := by
  obtain ⟨c, c', rfl, unit⟩ := exists_unit hL hz he
  simpa using neg_mem ((sub_pow_mem_iff hL hz (s := 1)).2 (by simpa using exponent c c' unit))

end

private theorem pow_sub_pow_mem_smul {I : Submodule (order K) K} {x y : K} (hx : x ∈ I) (hy : y ∈ I) (h : x - y ∈ 𝔞 • I)
    (k : ℕ) : x ^ k - y ^ k ∈ 𝔞 • I ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have left : (x ^ k - y ^ k) * x ∈ 𝔞 • I ^ (k + 1) := by
      rw [pow_succ, ← smul_mul_assoc]
      exact Submodule.mul_mem_mul ih hx
    have right : y ^ k * (x - y) ∈ 𝔞 • I ^ (k + 1) := by
      rw [pow_succ, ← mul_smul_comm]
      exact Submodule.mul_mem_mul (Submodule.pow_mem_pow I hy k) h
    convert add_mem left right using 1
    ring

/-- Powers of a unit of `A / 𝔞` depend only on the exponent modulo a multiple `k` of its order. -/
private theorem pow_sub_pow_mem_of_dvd {c : order K} (hc : c ^ k - 1 ∈ 𝔞) {l m : ℕ} (h : (k : ℤ) ∣ l - m) :
    c ^ l - c ^ m ∈ 𝔞 := by
  rw [← Ideal.Quotient.eq, map_pow, map_one] at hc
  rw [← Ideal.Quotient.eq, map_pow, map_pow]
  exact pow_eq_pow_of_modEq (Nat.modEq_iff_dvd.2 h).symm hc

private theorem prime_of_split {u v : List ℕ} (split : k.primeFactorsList = u ++ v) : ∀ l ∈ v, l.Prime :=
  fun _ hl => Nat.prime_of_mem_primeFactorsList (split ▸ List.mem_append_right u hl)

private theorem cardQuot_two : (Ideal.span {(2 : order K)}).cardQuot = 2 ^ rank K :=
  (cardQuot_span_natCast 2).trans (by rw [finrank_order])

variable [Routines] {S : Interface} {ans : AllowedAnswers S}

/-- The element `e₂` generates `L / 𝔟 L`, by Nakayama's lemma. -/
private theorem generates_two (hL : L.Invertible) :
    Generates 𝔟 L.ideal ((generator (.span {(2 : order K)}) L.ideal).getD 0) := by
  rw [twoIdeal, ← Ideal.span_singleton_pow]
  exact (generates_generator hL cardQuot_span_two_ne_zero).pow_ideal _

namespace IsPowerBy

variable {m : ℕ} {𝔞 : Fin m → Ideal (order K)} {d : Fin m → K} {u : K} {P : Pointed K m} (h : IsPowerBy 𝔞 L d k u P)
include h

omit [Routines] in
private theorem short (hz : L.Short z) : P.lattice.Short (u * z ^ k) := h.lattice ▸ (hz.pow k).scale _

variable (i : Fin m)

omit [Routines] in
private theorem mul_sub_mem_iff {y : K} (s : order K) :
    u * y - s * P.point i ∈ 𝔞 i • P.lattice.ideal ↔ y - s * d i ^ k ∈ 𝔞 i • (L ^ k).ideal := by
  rw [← (Submodule.add_mem_iff_left _ (Submodule.smul_mem _ s (h.point i))), h.lattice, ideal_scale, ideal_smul_smul,
    ← mul_mem_smul_iff (x := y - _) h.isUnit]
  congr! 1
  simp only [Subring.smul_def, smul_eq_mul]
  ring

omit [Routines] in
private theorem shortMod_iff (s : order K) :
    P.lattice.ShortMod (𝔞 i) (s * P.point i) ↔ (L ^ k).ShortMod (𝔞 i) (s * d i ^ k) := by
  have close : s * P.point i - u * (s * d i ^ k) ∈ 𝔞 i • P.lattice.ideal := by
    convert Submodule.smul_mem _ s (h.point i) using 1
    simp only [Subring.smul_def, smul_eq_mul]
    ring
  rw [← shortMod_scale_iff (L := L ^ k) h.isUnit, ← h.lattice]
  exact ⟨fun short => short.congr close, fun short => short.congr (by simpa using neg_mem close)⟩

omit [Routines] in
private theorem sub_point_mem {y : K} (hy : y - d i ^ k ∈ 𝔞 i • (L ^ k).ideal) :
    u * y - P.point i ∈ 𝔞 i • P.lattice.ideal := by
  simpa using (h.mul_sub_mem_iff i 1).2 (by simpa using hy)

end IsPowerBy

/-! ## Algorithm 17.5 -/

/-- What Algorithm 17.5 finds. The bound `log₂ k ≤ 2 n` serves the time only and is `Auxiliary.gcd_le`. -/
structure TopCoset (L : IdealLattice K) (k : ℕ) (e₂ : K) (s : order K) : Prop where
  pos : 0 < k
  prime_le : ∀ p, p.Prime → p ∣ k → p ≤ smallBound (rank K)
  generates : Generates 𝔟 L.ideal e₂
  short : (L ^ k).ShortMod 𝔟 (s * e₂ ^ k)

/-- The pairs `(s_𝔞, g(𝔞))` found for the ideals in `U` satisfy `∏ s_𝔞 ^ g(𝔞) e₂ ^ m ≡ z ^ m`, where `e₂ = c z` and
`m ≡ ∑ f(𝔞) k(𝔞)` modulo `k(𝔟)`. -/
private def Found (c : order K) (k₂ : ℕ) (U : List (Ideal (order K) × ℕ × ℤ)) (found : List (order K × ℕ)) : Prop :=
  ∃ m : ℕ, (k₂ : ℤ) ∣ m - (U.map fun u => u.2.2 * (u.2.1 : ℤ)).sum ∧ (found.map fun p => p.1 ^ p.2).prod * c ^ m - 1 ∈ 𝔟

omit [Routines] in
private theorem Found.append {c s : order K} {k₂ : ℕ} {U found} (h : Found c k₂ U found) (pos : 0 < k₂) {f : ℤ}
    (hs : s * c ^ k - 1 ∈ 𝔟) : Found c k₂ (U ++ [(𝔞, k, f)]) (found ++ [(s, ((f - 1) % k₂).toNat + 1)]) := by
  obtain ⟨m, dvd, mem⟩ := h
  set g := ((f - 1) % k₂).toNat + 1 with hg
  have g_mod : (k₂ : ℤ) ∣ g - f := by
    rw [hg, Nat.cast_add, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    convert Int.dvd_emod_sub_self (x := f - 1) (m := k₂) using 1
    push_cast
    ring
  refine ⟨m + k * g, ?_, ?_⟩
  · convert dvd.add (g_mod.mul_right k) using 1
    simp
    ring
  · rw [← Ideal.Quotient.eq] at mem hs ⊢
    simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, map_mul, map_pow,
      map_one] at mem hs ⊢
    rw [pow_add _ m, mul_mul_mul_comm, mem, pow_mul, ← mul_pow, hs, one_pow, one_mul]

/-- Step (iii): if the short vector of `e_𝔞 ^ k + 𝔞 L ^ k` is `z ^ k`, then `s_𝔞 e₂ ^ k ≡ z ^ k` modulo `𝔟 L ^ k`. -/
private theorem divide_mul_pow (hL : L.Invertible) (hz : L.Short z) {c : order K} (he : Generates 𝔟 L.ideal (c * z))
    {P} (hP : IsPower ![𝔞, 𝔟] L ![e, c * z] k P) :
    divide (𝔟 • P.lattice.ideal) (P.point 1) (powerScale L k * z ^ k) * c ^ k - 1 ∈ 𝔟 := by
  obtain ⟨a, ha⟩ := (hP.generates 1 he).exists_sub_mem (hP.short hz).mem
  have spec := divide_spec (fg_smul _ (hP.invertible hL).fg) ⟨a, neg_sub _ (a * P.point 1) ▸ neg_mem ha⟩
  rw [← neg_mem_iff, neg_sub, hP.mul_sub_mem_iff, ← neg_mem_iff, neg_sub] at spec
  exact (sub_pow_mem_iff hL hz).1 spec

/-- Steps (iv) to (vi): `z ^ k` lies in the coset `s e₂ ^ k + 𝔟 L ^ k`. -/
private theorem Found.sub_mem (hL : L.Invertible) (hz : L.Short z) {c c' : order K} (unit : c * c' - 1 ∈ 𝔟) {U k₂ found}
    (hU : Auxiliary U k₂ k) (h : Found c k₂ U found) :
    z ^ k - prodPow 𝔟 found * (c * z) ^ k ∈ 𝔟 • (L ^ k).ideal := by
  obtain ⟨m, dvd, mem⟩ := h
  have same_power : c ^ k - c ^ m ∈ 𝔟 :=
    pow_sub_pow_mem_of_dvd (hU.two_exponent c c' unit) (by simpa using hU.bezout.sub dvd)
  rw [← neg_mem_iff, neg_sub, sub_pow_mem_iff hL hz]
  convert add_mem (add_mem (Ideal.mul_mem_right (c ^ k) _ (prodPow_spec 𝔟 found))
    (Ideal.mul_mem_left _ (found.map fun p => p.1 ^ p.2).prod same_power)) mem using 1
  ring

/-- Step (iii): by (17.6.1), Algorithm 6.2 finds `z ^ k(𝔞)` in the coset `e_𝔞 ^ k(𝔞) + 𝔞 L ^ k(𝔞)`. -/
private theorem sure_residue (hL : L.Invertible) (hz : L.Short z) {c : order K} (he₂ : Generates 𝔟 L.ideal (c * z))
    {U k₂ k' f} (hU : Auxiliary U k₂ k') (mem : (𝔞, k, f) ∈ U) :
    Sure ans (residue 𝔟 L (reducedBasis L) (c * z) k₂ 𝔞 k f) fun o =>
      ∃ s, o = some (s, ((f - 1) % k₂).toNat + 1) ∧ s * c ^ k - 1 ∈ 𝔟 := by
  have he := generates_generator hL (hU.finite _ mem)
  walk [residue, sure_power hL (Fin.forall_fin_two.2 ⟨he.mem, he₂.mem⟩) (hU.pos _ mem)]
  all_goals
    obtain ⟨⟩ := (sure_shortIn (hP.invertible hL) (hU.finite _ mem) _ _ ‹_›).2 (hU.long _ mem _ (hP.invertible hL)) _
      (hP.sub_point_mem 0 (pow_sub_pow_mem hL hz he (hU.exponent _ mem))) ((hP.short hz).inner_self (hP.invertible hL))
  exact ⟨_, rfl, divide_mul_pow hL hz he₂ hP⟩

private theorem sure_residues (hL : L.Invertible) (hz : L.Short z) {c : order K} (he : Generates 𝔟 L.ideal (c * z))
    {U k₂} (hU : Auxiliary U k₂ k) :
    Sure ans (residues 𝔟 L (reducedBasis L) (c * z) k₂ U) (Sum.elim (Found c k₂ U) fun _ => False) := by
  refine .forEachUntil (Found c k₂) ⟨0, by simp, by simp⟩ fun u ⟨𝔞, k', f⟩ v found split hfound => ?_
  refine .step_bind ((sure_residue hL hz he hU (by simp [split])).bind ?_)
  rintro _ ⟨s, rfl, hs⟩
  exact .pure (hfound.append hU.two_pos hs)

/-- Steps (v) and (vi) decide whether the coset contains a short vector. -/
private theorem sure_hasShort (hL : L.Invertible) (he : e ∈ L.ideal) (pos : 0 < k) (s : order K) :
    Sure ans (hasShort 𝔟 L (reducedBasis L) e k s) fun answer => answer ↔ (L ^ k).ShortMod 𝔟 (s * e ^ k) := by
  walk [hasShort, sure_power hL (Fin.forall_fin_one.2 he) pos]
  obtain ⟨sound, complete⟩ := sure_shortIn (hP.invertible hL) cardQuot_twoIdeal_ne_zero _ w hw
  refine .trans ?_ (hP.shortMod_iff 0 s)
  refine ⟨fun yes => ?_, fun ⟨y, short, close⟩ => ?_⟩
  · rcases w with _ | y
    · cases yes
    · exact ⟨y, by simpa using yes, (sound y rfl).1⟩
  · simpa [complete (hP.invertible hL).long_twoIdeal y close (short.inner_self (hP.invertible hL))] using short

/-- LS19, Proposition 17.6: Algorithm 17.5 is correct. -/
theorem sure_topCoset [Nontrivial K] (hL : L.Invertible) : Sure ans (topCoset 𝔟 L (reducedBasis L)) fun o =>
    (∀ r ∈ o, TopCoset L r.1 r.2.1 r.2.2) ∧ ((∃ z, L.Short z) → o.isSome) := by
  have he := generates_two hL
  unfold topCoset
  refine sure_auxiliary.bind ?_
  rintro ⟨U, k₂, k⟩ (hU : Auxiliary U k₂ k)
  walk [sure_hasShort hL he.mem hU.gcd_pos]
  · next out =>
    refine ⟨nofun, fun ⟨z, hz⟩ => ?_⟩
    obtain ⟨c, -, e, -⟩ := exists_unit hL hz he
    rw [e] at he out
    exact (sure_residues hL hz he hU _ out).elim
  · next answer iff yes =>
    refine ⟨?_, fun _ => rfl⟩
    rintro _ ⟨⟩
    exact ⟨hU.gcd_pos, hU.prime_le, he, iff.1 yes⟩
  · next found out answer iff no =>
    refine ⟨nofun, fun ⟨z, hz⟩ => absurd (iff.2 ⟨_, hz.pow k, ?_⟩) no⟩
    obtain ⟨c, c', e, unit⟩ := exists_unit hL hz he
    rw [e] at he out ⊢
    exact Found.sub_mem hL hz unit hU (sure_residues hL hz he hU (.inl found) out)

/-! ## Algorithm 18.1 -/

/-- In step (ii), `q` is the product of the primes `v` that are left, and `t e₂ ^ q + 𝔟 L ^ q` has a short vector. -/
private structure Descended (L : IdealLattice K) (e₂ : K) (v : List ℕ) (q : ℕ) (t : order K) : Prop where
  prod : q = v.prod
  short : (L ^ q).ShortMod 𝔟 (t * e₂ ^ q)

/-- In each round the coset `t ε ^ p + 𝔟 (L ^ q) ^ p` that Algorithm 14.5 is given contains a short vector. -/
private theorem Descended.shortMod {e₂ : K} {p q : ℕ} {v t} (h : Descended L e₂ (p :: v) q t) {P}
    (hP : IsPower ![𝔟] L ![e₂] (q / p) P) (he : Generates 𝔟 L.ideal e₂) :
    (P.lattice ^ p).ShortMod 𝔟 (t * P.point 0 ^ p) := by
  have q_eq : q / p * p = q := Nat.div_mul_cancel ⟨_, h.prod.trans List.prod_cons⟩
  have mem : powerScale L (q / p) * e₂ ^ (q / p) ∈ P.lattice.ideal := hP.lattice ▸ (generates_scale (he.pow _) _).mem
  have close := Submodule.smul_mem _ t
    (pow_sub_pow_mem_smul (𝔞 := 𝔟) mem (hP.generates 0 he).mem (by simpa using neg_mem (hP.point 0)) p)
  have short := h.short.scale (powerScale L (q / p) ^ p)
  nth_rw 1 [← q_eq] at short
  rw [pow_mul, ← scale_pow, ← hP.lattice] at short
  refine short.congr ?_
  rw [ideal_pow]
  convert close using 1
  rw [Subring.smul_def, smul_eq_mul, mul_pow, ← pow_mul, q_eq]
  ring

omit [Routines] in
private theorem Descended.quot {e₂ : K} {p q : ℕ} {v t} (h : Descended L e₂ (p :: v) q t) (hp : p.Prime) :
    q / p = v.prod := by
  rw [h.prod, List.prod_cons, Nat.mul_div_cancel_left _ hp.pos]

omit [Routines] in
private theorem Descended.quot_pos {e₂ : K} {p q : ℕ} {v t} (h : Descended L e₂ (p :: v) q t)
    (prime : ∀ l ∈ p :: v, l.Prime) : 0 < q / p :=
  h.quot (prime p List.mem_cons_self) ▸ List.prod_pos fun l hl => (prime l (List.mem_cons_of_mem p hl)).pos

/-- The hypotheses of Algorithm 14.5 hold in each round of step (ii). -/
private theorem Descended.descends (hK : Connected K) (hL : L.Invertible) {e₂ : K} (he : Generates 𝔟 L.ideal e₂)
    {p q : ℕ} {v t} (h : Descended L e₂ (p :: v) q t) (hp : p.Prime) {P} (hP : IsPower ![𝔟] L ![e₂] (q / p) P) :
    Descends P.lattice p (P.point 0) t :=
  ⟨hK, hP.invertible hL, hp.two_le, hP.generates 0 he, h.shortMod hP he⟩

/-- A round of step (ii): Algorithm 14.5 passes from `q` to `q / p`. -/
private theorem Descended.sure_lower (hK : Connected K) (hL : L.Invertible) {e₂ : K} (he : Generates 𝔟 L.ideal e₂)
    {p q : ℕ} {v t} (h : Descended L e₂ (p :: v) q t) (prime : ∀ l ∈ p :: v, l.Prime) :
    Sure ans (lower 𝔟 L (reducedBasis L) e₂ p q t)
      (Sum.elim (fun r => Descended L e₂ v r.1 r.2) fun _ => ¬∃ z, L.Short z) := by
  have hp := prime p List.mem_cons_self
  walk [lower, sure_power hL (Fin.forall_fin_one.2 he.mem) (h.quot_pos prime)]
  all_goals obtain ⟨sound, complete⟩ := sure_descend (h.descends hK hL he hp hP) _ ‹_›
  · exact fun ⟨_, hz⟩ => by simpa using complete ⟨_, hP.short hz⟩
  · exact ⟨h.quot hp, (hP.shortMod_iff 0 _).1 (sound _ rfl)⟩

/-- The invariant of step (ii), after the rounds for the primes `u`. -/
private def After (L : IdealLattice K) (e₂ : K) (k : ℕ) (u : List ℕ) (r : ℕ × order K) : Prop :=
  ∀ v, k.primeFactorsList = u ++ v → Descended L e₂ v r.1 r.2

section
variable {e₂ : K} {s : order K} (h : TopCoset L k e₂ s)
include h

omit [Routines] in
private theorem TopCoset.after_nil : After L e₂ k [] (k, s) := by
  rintro _ rfl
  exact ⟨(Nat.prod_primeFactorsList h.pos.ne').symm, h.short⟩

private theorem TopCoset.sure_round (hK : Connected K) (hL : L.Invertible) {u v : List ℕ} {p : ℕ} {r : ℕ × order K}
    (split : k.primeFactorsList = u ++ p :: v) (hr : After L e₂ k u r) :
    Sure ans (lower 𝔟 L (reducedBasis L) e₂ p r.1 r.2)
      (Sum.elim (After L e₂ k (u ++ [p])) fun _ => ¬∃ z, L.Short z) := by
  refine ((hr _ split).sure_lower hK hL h.generates (prime_of_split split)).mono ?_
  rintro (r' | _) hr'
  · intro v' split'
    obtain rfl : v = v' := by simpa [split] using split'
    exact hr'
  · exact hr'

private theorem TopCoset.sure_lowerAll (hK : Connected K) (hL : L.Invertible) :
    Sure ans (lowerAll 𝔟 L (reducedBasis L) e₂ k s)
      (Sum.elim (fun r => L.ShortMod 𝔟 (r.2 * e₂)) fun _ => ¬∃ z, L.Short z) := by
  refine .step_bind (.mono (.forEachUntil (P := fun _ => ¬∃ z, L.Short z) (After L e₂ k) h.after_nil
    fun u p v r split hr => .step_bind (h.sure_round hK hL split hr)) ?_)
  rintro (⟨q, t⟩ | _) last
  · obtain ⟨rfl, short⟩ : Descended L e₂ [] q t := last [] (by simp)
    simpa using short
  · exact last

end

/-- LS19, Proposition 18.4: Algorithm 18.1 is correct. -/
theorem sure_shortConnected (hK : Connected K) (hL : L.Invertible) : Sure ans (shortConnected L) fun o =>
    (∀ z ∈ o, L.Short z) ∧ ((∃ z, L.Short z) → o.isSome) := by
  have := hK.1
  refine (sure_reduced (hL.posDef_gram hL.full)).bind ?_
  rintro _ rfl
  refine .step_bind ((sure_topCoset hL).bind fun o ⟨sound, complete⟩ => ?_)
  rcases o with _ | ⟨k, e₂, s⟩
  · exact .pure ⟨nofun, complete⟩
  refine ((sound _ rfl).sure_lowerAll hK hL).bind ?_
  rintro (⟨q, t⟩ | _) last
  · obtain ⟨z, hz, close⟩ := last
    refine (sure_shortIn hL cardQuot_twoIdeal_ne_zero _).mono fun o ⟨_, unique⟩ => ?_
    obtain rfl := unique hL.long_twoIdeal z close (hz.inner_self hL)
    exact ⟨by simpa using hz, fun _ => rfl⟩
  · exact .pure ⟨nofun, fun h => absurd h last⟩

/-! ## Polynomial time -/

/-- The coordinates of `a` are reduced modulo `2 ^ (n + 1)`. -/
private def Reduced (a : order K) : Prop := ∀ j, |(basisZ K).repr a j| < (2 ^ (rank K + 1) : ℕ)

section
variable [Routines.Fast]

private theorem residue_reduced (hL : L.Invertible) (he : e ∈ L.ideal) (finite : 𝔞.cardQuot ≠ 0) (pos : 0 < k) {k₂ : ℕ}
    (two_pos : 0 < k₂) (f : ℤ) :
    Sure ans (residue 𝔟 L (reducedBasis L) e k₂ 𝔞 k f) fun o => ∀ p ∈ o, Reduced p.1 ∧ p.2 ≤ k₂ := by
  walk [residue]
  rintro _ ⟨⟩
  have mem : ∀ i, ![(generator 𝔞 L.ideal).getD 0, e] i ∈ L.ideal :=
    Fin.forall_fin_two.2 ⟨(generates_generator hL finite).mem, he⟩
  have valid := (sure_power hL mem pos P hP).valid hL mem
  have residue_lt := Int.emod_lt_of_pos (f - 1) (show (0 : ℤ) < k₂ by omega)
  refine ⟨Fast.divide_lt _ (fg_smul _ valid.invertible.fg) (Nat.two_pow_pos _) ?_, by omega⟩
  rw [← Nat.cast_smul_eq_nsmul (order K)]
  exact Submodule.smul_mem_smul (Ideal.subset_span (by simp)) (valid.mem 1)

private theorem prodPow_reduced (l : List (order K × ℕ)) : Reduced (prodPow 𝔟 l) :=
  Fast.prodPow_lt l (Nat.two_pow_pos _) (Ideal.subset_span (by simp))

private theorem topCoset_reduced [Nontrivial K] {b} : Sure ans (topCoset 𝔟 L b) fun o => ∀ r ∈ o,
    r.1 ≤ 2 ^ (2 * rank K) ∧ r.2.1 = (generator (.span {(2 : order K)}) L.ideal).getD 0 ∧ Reduced r.2.2 := by
  refine sure_auxiliary.bind fun ⟨U, k₂, k⟩ aux => ?_
  walk
  exact fun _ hr => Option.mem_some_iff.1 hr ▸ ⟨aux.gcd_le, rfl, prodPow_reduced _⟩

private theorem lower_reduced (hK : Connected K) (hL : L.Invertible) (he : Generates 𝔟 L.ideal e) {p q : ℕ} {v t}
    (h : Descended L e (p :: v) q t) (prime : ∀ l ∈ p :: v, l.Prime) :
    Sure ans (lower 𝔟 L (reducedBasis L) e p q t) (Sum.elim (fun r => r.1 ≤ q ∧ Reduced r.2) fun _ => True) := by
  walk [lower, sure_power hL (Fin.forall_fin_one.2 he.mem) (h.quot_pos prime)]
  exact ⟨Nat.div_le_self .., sure_descend_lt (h.descends hK hL he (prime p List.mem_cons_self) hP) _ ‹_› _ rfl⟩

end

section Time

variable [Routines.Fast] {Γ : Ctx} {pace : Pace} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
  {ans : ∀ i, AllowedAnswers (S i)} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
  [∀ i, CMOrder (K i)] {L : ∀ i, IdealLattice (K i)} {e₂ : ∀ i, K i} {k k₂ : Γ.ι → ℕ} {s : ∀ i, order (K i)}

attribute [local poly_side] cardQuot_span_two_ne_zero cardQuot_twoIdeal_ne_zero Invertible.fg

omit [Routines] [Routines.Fast] in
private theorem small_reduced (h1 : Poly Γ fun i => (1 : K i)) : Small Γ (fun i => order (K i)) fun _ => Reduced :=
  (small_order h1 (N := fun i => 2 ^ (rank (K i) + 1)) (by poly)).mono fun _ _ h j => (h j).le

variable (h1 : Poly Γ fun i => (1 : K i)) (two : Poly Γ fun i => Ideal.span {(2 : order (K i))})
  (h𝔟 : Poly Γ fun i => twoIdeal (K i)) (hL : Poly Γ L) (hb : Poly Γ fun i => reducedBasis (L i)) (he : Poly Γ e₂)
  (inv : ∀ i, (L i).Invertible) (mem : ∀ i, e₂ i ∈ (L i).ideal)
include h1 two h𝔟 hL hb he inv

section
include mem

@[poly] private theorem feas_power_two (hk : Poly Γ k) :
    Feas Γ (pace := pace) ans fun i => power ![twoIdeal (K i)] (L i) (reducedBasis (L i)) ![e₂ i] (k i) :=
  feas_power h1 two (h𝔟.vecCons .vecEmpty) ((bd_rank h1).add (.const 1))
    (fun _ => Fin.forall_fin_one.2 contains_twoIdeal) hL hb (he.vecCons .vecEmpty) hk inv
    fun i => Fin.forall_fin_one.2 (mem i)

private theorem feas_residue {𝔞 : ∀ i, Ideal (order (K i))} {f : Γ.ι → ℤ} (hk₂ : Poly Γ k₂) (h𝔞 : Poly Γ 𝔞)
    (hk : Poly Γ k) (hf : Poly Γ f) (finite : ∀ i, (𝔞 i).cardQuot ≠ 0) (pos : ∀ i, 0 < k i)
    (contains : ∀ i, Contains (6 * gauge (K i)) (𝔞 i)) :
    Feas Γ (pace := pace) ans fun i =>
      residue (twoIdeal (K i)) (L i) (reducedBasis (L i)) (e₂ i) (k₂ i) (𝔞 i) (k i) (f i) := by
  have bits := ((PBd.const 6).mul (bd_gauge_one h1)).add ((bd_rank h1).add (.const 1))
  have sub := poly_ideal_smul (V := K) (.self h1.weaken) h𝔞 (poly_ideal hL) (inv · |>.fg)
  have generator := (Fast.generator h𝔞 (poly_ideal hL) sub (inv · |>.fg) finite).option_getD h1.ring_zero
  refine Feas.step_sure (fun i e => ∀ j, ![e, e₂ i] j ∈ (L i).ideal) generator
    (fun i => Fin.forall_fin_two.2 ⟨(generates_generator (inv i) (finite i)).mem, mem i⟩) ?_
  refine Feas.bind_sure (fun _ P => P.lattice.Invertible) (feas_power h1.weaken two.weaken (by poly) bits.weaken
    (fun p => Fin.forall_fin_two.2 ⟨(contains p.1).mono le_self_add, contains_twoIdeal.mono le_add_self⟩) hL.weaken
    hb.weaken (by poly) hk.weaken (fun p => inv p.1) fun p => p.2.2)
    (fun p => (sure_power (inv p.1) p.2.2 (pos p.1)).mono fun _ h => h.invertible (inv p.1)) ?_
  poly [Fast.divide]

private theorem feas_residues {U : ∀ i, List (Ideal (order (K i)) × ℕ × ℤ)} (hk₂ : Poly Γ k₂) (hU : Poly Γ U)
    (aux : ∀ i, Auxiliary (U i) (k₂ i) (k i)) :
    Feas Γ (pace := pace) ans fun i => residues (twoIdeal (K i)) (L i) (reducedBasis (L i)) (e₂ i) (k₂ i) (U i) := by
  have small := small_reduced h1
  refine .forEachUntil (fun i u found => found.length ≤ u.length ∧ ∀ x ∈ found, Reduced x.1 ∧ x.2 ≤ k₂ i) (by simp)
    (fun i u x v found found' split ⟨length, each⟩ out => ?_) (by size) hU (by poly) ?_
  · obtain ⟨_, same, o, ho, out⟩ := out
    obtain rfl := out_step.1 same
    rcases o with _ | p <;> cases out
    have new := residue_reduced (inv i) (mem i) ((aux i).finite x (by simp [split])) ((aux i).pos x (by simp [split]))
      (aux i).two_pos _ _ ho p rfl
    exact ⟨by simpa using length, List.forall_mem_append.2 ⟨each, by simpa using new⟩⟩
  · refine Feas.step_sure (Γ := Γ.ext _ _) (fun _ _ => True) (by poly) (fun _ => trivial) (.bind_do ?_ (by poly))
    have bits := (PBd.const 6).mul (bd_gauge_one h1)
    refine feas_residue h1.weaken⁺ two.weaken⁺ h𝔟.weaken⁺ hL.weaken⁺ hb.weaken⁺ he.weaken⁺ (fun _ => inv _)
      (fun _ => mem _) hk₂.weaken⁺ (.resize_small (by poly) (small_ideal h1 bits).weaken⁺ ?contains)
      (.resize_small (by poly) (Small.nat_le_two_pow bits).weaken⁺ ?_) (by poly) ?_ ?_ ?contains
    all_goals rintro ⟨⟨i, x, u, v, split, _⟩, _⟩
    exacts [((aux i).small x.1 (by simp [split])).1, ((aux i).small x.1 (by simp [split])).2,
      (aux i).finite x.1 (by simp [split]), (aux i).pos x.1 (by simp [split])]

private theorem feas_hasShort (hk : Poly Γ k) (hs : Poly Γ s) (pos : ∀ i, 0 < k i) :
    Feas Γ (pace := pace) ans fun i => hasShort (twoIdeal (K i)) (L i) (reducedBasis (L i)) (e₂ i) (k i) (s i) := by
  refine Feas.bind_sure (fun _ P => P.lattice.Invertible) (feas_power_two h1 two h𝔟 hL hb he inv mem hk)
    (fun i => (sure_power (inv i) (Fin.forall_fin_one.2 (mem i)) (pos i)).mono fun _ h => h.invertible (inv i)) ?_
  poly

end

variable (hn : PBd Γ fun i => rank (K i) ^ 3)
include hn

private theorem feas_lower {p q : Γ.ι → ℕ} (hp : PolyU Γ p) (hq : Poly Γ q) (hs : Poly Γ s)
    (conn : ∀ i, Connected (K i)) (gen : ∀ i, Generates (twoIdeal (K i)) (L i).ideal (e₂ i))
    (round : ∀ i, ∃ v, Descended (L i) (e₂ i) (p i :: v) (q i) (s i) ∧ ∀ l ∈ p i :: v, l.Prime)
    (found : ∀ i, e₂ i = (generator (.span {(2 : order (K i))}) (L i).ideal).getD 0) :
    Feas Γ (pace := pace) ans fun i => lower (twoIdeal (K i)) (L i) (reducedBasis (L i)) (e₂ i) (p i) (q i) (s i) := by
  refine Feas.step_sure (fun i q' => q' = q i / p i) (by poly) (fun _ => rfl) ?_
  refine Feas.bind_sure (Γ := Γ.ext _ _) (fun x P => Descends P.lattice (p x.1) (P.point 0) (s x.1) ∧
    Pointed.Arises ![twoIdeal _] ⟨L x.1, reducedBasis (L x.1), ![e₂ x.1]⟩ P) (by poly [feas_power_two]) ?_ ?_
  · rintro ⟨i, _, rfl⟩ P out
    obtain ⟨v, h, prime⟩ := round i
    have mem : ∀ j, ![e₂ i] j ∈ (L i).ideal := Fin.forall_fin_one.2 (gen i).mem
    exact ⟨h.descends (conn i) (inv i) (gen i) (prime _ List.mem_cons_self)
      (sure_power (inv i) mem (h.quot_pos prime) P out), sure_power_arises (inv i) mem _ P out⟩
  refine .bind ?_ (by poly)
  have dim := bd_rank_of_cube hn
  have values := dim.add (dim.add hL.leafCount)
  have bits := (PBd.const 2).mul hL.leafCount
  have length := (dim.add ((values.add values).add ((bits.add bits).add (dim.mul ((bits.add bits).add bits))))).add
    (((PBd.const 43).mul (dim.mul h1.leafCount)).add ((PBd.const 2).mul (dim.add (.const 1))))
  refine feas_descend h1.weaken⁺ hn.weaken⁺ h𝔟.weaken⁺ (And.left ?parts) hp.weaken⁺ (And.right ?parts)
    hs.weaken⁺ (fun x => x.2.2.1) length.weaken⁺ fun x => x.2.2.2.inner_le 0 contains_twoIdeal
      (fun ψ => found _ ▸ norm_map_generator_le (inv _) cardQuot_span_two_ne_zero cardQuot_two.le ψ) (inv _)
      (inv _).bounded
  exact poly_lattice_point h1.weaken⁺ ((bd_rank h1).add (.const 1)).weaken⁺ 0 (fun _ => contains_twoIdeal)
    hL.weaken⁺ he.weaken⁺ .var fun x => x.2.2.2

private theorem feas_lowerAll (hk : Poly Γ k) (hs : Poly Γ s) (conn : ∀ i, Connected (K i))
    (top : ∀ i, TopCoset (L i) (k i) (e₂ i) (s i)) (reduced : ∀ i, Reduced (s i))
    (found : ∀ i, e₂ i = (generator (.span {(2 : order (K i))}) (L i).ideal).getD 0) :
    Feas Γ (pace := pace) ans fun i => lowerAll (twoIdeal (K i)) (L i) (reducedBasis (L i)) (e₂ i) (k i) (s i) := by
  have small := small_reduced h1
  have bound : PolyU Γ fun i => smallBound (rank (K i)) :=
    .resize_small (by poly [smallBound]) (.un (bd_smallBound hn)) fun _ => le_rfl
  simp only [lowerAll, Alg.bind_eq]
  keep primes := hk.primeFactorsList bound fun i => (top i).prime_le
  refine .forEachUntil (fun i u r => After (L i) (e₂ i) (k i) u r ∧ r.1 ≤ k i ∧ Reduced r.2)
    (fun i => ⟨(top i).after_nil, le_rfl, reduced i⟩) (fun i u p v r r' split ⟨after, le, _⟩ out => ?_)
    (by size) primes (hk.mk hs) ?_
  · replace out := out_step_bind.1 out
    exact ⟨(top i).sure_round (conn i) (inv i) split after _ out, (lower_reduced (conn i) (inv i) (top i).generates
      (after _ split) (prime_of_split split) _ out).imp_left (·.trans le)⟩
  enter x hx round
  have split i : ∃ v, Descended (L i) (e₂ i) ((x i).1 :: v) (x i).2.1 (x i).2.2 ∧ ∀ l ∈ (x i).1 :: v, l.Prime :=
    have ⟨_, v, split, after, _⟩ := round i
    ⟨v, after _ split, prime_of_split split⟩
  have prime : PolyU Γ fun i => (x i).1 := .of_le hx.fst bound fun i =>
    have ⟨_, _, split, _⟩ := round i
    have mem : (x i).1 ∈ (k i).primeFactorsList := by simp [split]
    (top i).prime_le _ (Nat.prime_of_mem_primeFactorsList mem) (Nat.dvd_of_mem_primeFactorsList mem)
  keep state := hx.snd
  exact feas_lower h1 two h𝔟 hL hb he inv hn prime state.fst state.snd conn (top · |>.generates) split found

attribute [local poly] feas_hasShort feas_lowerAll

omit he

include hn

/-- LS19, Proposition 17.6: Algorithm 17.5 runs in polynomial time. Here and below `h1` and `hn` follow from `hL`; they
are handed down to keep the degree of the time bound low. -/
theorem feas_topCoset [∀ i, Nontrivial (K i)] :
    Feas Γ (pace := pace) ans fun i => topCoset (twoIdeal (K i)) (L i) (reducedBasis (L i)) := by
  have generator := poly_generator_getD (𝔞 := fun i => .span {(2 : order (K i))}) h1 hn two hL inv
    (fun _ => cardQuot_span_two_ne_zero) (bd_rank_of_cube hn) fun _ => cardQuot_two.le
  refine .resize_sure ?_ ((Small.nat_le_two_pow ((PBd.const 2).mul (bd_rank h1))).prod
    (generator.small.prod (small_reduced h1))).option fun _ => topCoset_reduced
  refine Feas.bind_sure (fun _ r => Auxiliary r.1 r.2.1 r.2.2) (feas_auxiliary h1) (fun _ => sure_auxiliary) ?_
  refine Feas.step_sure (Γ := Γ.ext _ _) (fun p e => e ∈ (L p.1).ideal) generator.weaken
    (fun p => (generates_two (inv p.1)).mem) ?_
  refine .bind_do ?_ ?_
  · poly [feas_residues]
  poly [Fast.prodPow]

omit two h𝔟 hb in
/-- LS19, Proposition 18.4: Algorithm 18.1 runs in polynomial time. -/
theorem feas_shortConnected (conn : ∀ i, Connected (K i)) :
    Feas Γ (pace := pace) ans fun i => shortConnected (L i) := by
  have nontrivial i := (conn i).1
  refine .resize_sure ?_ (small_shortVector hL inv).option fun i =>
    (sure_shortConnected (conn i) (inv i)).mono fun _ h => h.1
  unfold shortConnected
  keep hb := feas_reduced_given h1 hL inv, fun i => sure_reduced ((inv i).posDef_gram (inv i).full)
  keep h𝔟 := poly_twoIdeal h1
  have two : Poly Γ fun i => Ideal.span {(2 : order (K i))} := by poly
  have top i : Sure (ans i) (topCoset (twoIdeal (K i)) (L i) (reducedBasis (L i))) fun o => ∀ r ∈ o,
      TopCoset (L i) r.1 r.2.1 r.2.2 ∧ r.2.1 = (generator (.span {(2 : order (K i))}) (L i).ideal).getD 0 ∧
        Reduced r.2.2 :=
    fun o out r hr => ⟨(sure_topCoset (inv i) o out).1 r hr, (topCoset_reduced o out r hr).2⟩
  refine Feas.bind_sure _ (feas_topCoset h1 two h𝔟 hL hb inv hn) top ?_
  poly
  exacts [fun p => (p.1.2.2 _ p.2.2).1, fun p => (p.1.2.2 _ p.2.2).2.2, fun p => (p.1.2.2 _ p.2.2).2.1]

end Time

end QL.LS
