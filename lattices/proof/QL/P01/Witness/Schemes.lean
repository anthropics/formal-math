/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import Crypto.Words.Memory
import QL.P01.KEM.InRange
import QL.P01.Witness.ModuleLWE
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.RingTheory.ZMod.Torsion
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime
public import QL.P01.KEM.Key
import QL.P01.Main.Dictionary
import QL.Prob.Measure.Kernel
import QL.Num.Logs.Basic
import QL.Prob.Measure.Pi

/-! # The statements on ML-KEM and ML-DSA, Theorem C and Section 12.5 of paper 1 are not vacuous -/

public section

open scoped QL.P01.ModuleLWE

/-! ## ML-KEM -/

namespace QL.Consistency.KEM

open QL.KEM Crypto

/-- Every number is given by a list of words. -/
theorem exists_words (v : ℕ) : ∃ x, wordsNum x = v :=
  ⟨_, (wordsNum_toWords (.ofNat (64 * v) v)).trans
    (Nat.mod_eq_of_lt (v.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))))⟩

/-- The hypotheses of `Recovers` can be met. -/
theorem exists_input {q : ℕ} [NeZero q] (ζ : ZMod q) (l : List Bool) :
    ∃ κ x, 1 ≤ κ ∧ modulus κ x = q ∧ root κ x = ζ ∧ Holds κ x l := by
  have hq : q < 2 ^ (64 * q) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have hζ : ζ.val < 2 ^ (64 * q) := ζ.val_lt.trans hq
  obtain ⟨x, hx⟩ := exists_words (2 ^ (64 * q) * (2 ^ (64 * q) * Nat.ofBits (fun i : Fin l.length => l[i]) + ζ.val) + q)
  refine ⟨q, x, NeZero.one_le, ?_, ?_, fun i => ?_⟩
  · simp [modulus, hx, Nat.mod_eq_of_lt hq]
  · simp [root, hx, Nat.mul_add_div, Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hζ]
  · rw [hx, Nat.testBit_two_pow_mul_add _ hq, ite_eq_right (by omega), Nat.testBit_two_pow_mul_add _ hζ,
      ite_eq_right (by omega), show 128 * q + i - 64 * q - 64 * q = i by omega, Nat.testBit_ofBits_lt _ _ i.2]

/-- The word `0` («failed») writes no string. -/
theorem not_writes_zero (m : ℕ) (l : List Bool) : ¬Writes (0 : BitVec m) l := fun h => by
  have : true ∈ List.ofFn (fun i : Fin m => (0 : BitVec m).getLsbD i) := by
    rw [h]; simp
  simp at this

/-- A program that always says «failed» recovers nothing. -/
theorem not_recovers {q : ℕ} [NeZero q] {P N n} {ζ : ZMod q} {l l' : List Bool}
    (h : ∀ κ T x m, ∀ r ∈ QL.runs P [n, κ] T x m, r.out = 0) : ¬Recovers P N n ζ l l' := by
  intro H
  obtain ⟨κ, x, h₁, h₂, h₃, h₄⟩ := exists_input ζ l
  exact not_always_zero (H κ _ x h₁ le_rfl h₂ h₃ h₄).succeeds (not_writes_zero _ _) (h _ _ _ _)

theorem prime_modulus : (49 * 2 ^ 30 + 1).Prime := by
  refine lucas_primality 52613349377 3 (by reduce_mod_char) fun p hp hd => ?_
  rw [show 52613349377 - 1 = 7 ^ 2 * 2 ^ 30 by norm_num] at hd
  obtain h | h := hp.dvd_mul.1 hd <;>
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 (hp.dvd_of_dvd_pow h) <;>
    · norm_num
      reduce_mod_char
      decide

theorem isPrimitiveRoot : IsPrimitiveRoot (916522016 : ZMod (49 * 2 ^ 30 + 1)) (2 ^ 30) :=
  isPrimitiveRoot_two_pow (x := (916522016 : ZMod 52613349377)) 29 (by norm_num; reduce_mod_char; decide)
    (by norm_num; reduce_mod_char)

/-- The hypotheses of `most_of_large_degree` on `n`, `q` and `ζ` can be met. -/
theorem exists_large_degree : ∃ (a q : ℕ) (ζ : ZMod q), 2 ^ 30 ≤ 2 ^ a ∧ q.Prime ∧ 13 * 2 ^ a ≤ q ∧ q.log2 ≤ 2 ^ a ∧
    IsPrimitiveRoot ζ (2 ^ a) :=
  ⟨30, _, _, le_rfl, prime_modulus, by norm_num, by decide +kernel, isPrimitiveRoot⟩

/-- The rounding errors vanish at `N` points. -/
theorem sum_sq_le {q N : ℕ} {f : ℕ → ℤ} (hf : ∀ x, |f x| ≤ 1) {g : ℕ → ℕ} (hg : StrictMono g)
    (h : ∀ y < N, g y < q ∧ f (g y) = 0) : ∑ x ∈ Finset.range q, f x ^ 2 ≤ q - N := by
  have hs : (Finset.range N).image g ⊆ Finset.range q := by
    simpa [Finset.image_subset_iff] using fun y hy => (h y hy).1
  have h0 : ∑ x ∈ (Finset.range N).image g, f x ^ 2 = 0 :=
    Finset.sum_eq_zero (by simpa using fun y hy => (h y hy).2)
  rw [← Finset.sum_sdiff hs, h0, add_zero]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun x _ => (sq_le_one_iff_abs_le_one _).2 (hf x)).trans_eq ?_
  rw [nsmul_one, Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs),
    Finset.card_image_of_injective _ hg.injective, Finset.card_range, Finset.card_range]

/-- For the modulus of `exists_large_degree` the number `d_u = 35` meets the hypotheses of all three families. -/
theorem exists_du {q : ℕ} (hq : q = 49 * 2 ^ 30 + 1) : 35 < q.size ∧ (∀ x : ZMod q, |roundErr 35 x| ≤ 1) ∧
    ∑ x ∈ Finset.range q, roundErr 35 (x : ZMod q) ^ 2 ≤ (1281 / 3329 : ℚ) * q := by
  have : NeZero q := ⟨by omega⟩
  have h1 (x : ZMod q) : |roundErr 35 x| ≤ 1 := by
    have := abs_roundErr_le (d := 35) x
    omega
  refine ⟨Nat.lt_size.2 (by omega), h1, ?_⟩
  have h2 := sum_sq_le (q := q) (N := 2 ^ 35) (f := fun x => roundErr 35 (x : ZMod q)) (fun _ => h1 _)
    (g := fun y => (2 * q * y + 2 ^ 35) / 2 ^ 36) (strictMono_nat_of_lt_succ fun y => by subst hq; omega) fun y hy => by
      have h3 : (2 * q * y + 2 ^ 35) / 2 ^ 36 < q := by subst hq; omega
      refine ⟨h3, ?_⟩
      have : compress 35 (decompress q 35 y) = y := by
        rw [compress, decompress, ZMod.val_cast_of_lt h3, Nat.div_eq_of_lt_le (k := y), Nat.mod_eq_of_lt hy] <;>
          subst hq <;> omega
      change roundErr 35 (decompress q 35 y) = 0
      rw [roundErr, this, sub_self, ZMod.valMinAbs_zero]
  refine le_trans (b := ((q - (2 ^ 35 : ℕ) : ℤ) : ℚ)) (by exact_mod_cast h2) ?_
  subst hq
  norm_num

/-- For every modulus the number `d_u = q.size` rounds nothing, so it meets the bounds on the rounding errors. -/
theorem roundErr_size {q : ℕ} [NeZero q] (x : ZMod q) : roundErr q.size x = 0 := by
  have le := abs_roundErr_le (d := q.size) x
  have lt : (q : ℤ) < 2 ^ q.size := mod_cast q.lt_size_self
  refine abs_nonpos_iff.1 (Int.le_of_lt_add_one (lt_of_mul_lt_mul_left (a := 2 ^ (q.size + 1)) ?_ (by positivity)))
  linarith [pow_succ (2 : ℤ) q.size]

end QL.Consistency.KEM

/-! ## ML-DSA -/

namespace QL.Consistency.DSA

open QL.DSA

/-- For `q ≡ 1 mod 2^13` the width of `t₁` is that of the standard, `(q - 1).size - d`. -/
theorem highLen_eq {m : ℕ} (hm : m ≠ 0) : highLen (m * 2 ^ 13 + 1) = (m * 2 ^ 13).size - 13 := by
  rw [highLen, show (m * 2 ^ 13 + 1 + 2 ^ 12 - 2) / 2 ^ 13 = m by omega, ← Nat.shiftLeft_eq, Nat.size_shiftLeft hm]
  rfl

/-- A prime `q ≡ 1 mod 2^(a + 15)` is large enough for `n = 2^a` and has roots for ML-DSA (`ζ`), ML-KEM (`ζ²`). -/
theorem exists_root {a q : ℕ} (hq : q.Prime) (dvd : 2 ^ (a + 15) ∣ q - 1) :
    32736 * 2 ^ a ≤ q ∧ ∃ ζ : ZMod q, IsPrimitiveRoot ζ (2 * 2 ^ a) ∧ IsPrimitiveRoot (ζ ^ 2) (2 ^ a) := by
  have := Fact.mk hq
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) dvd
  obtain ⟨g, generator⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (ZMod q) (q - 1)
  obtain ⟨c, hc⟩ : 2 * 2 ^ a ∣ q - 1 := .trans ⟨2 ^ 14, by ring⟩ dvd
  have root := generator.pow (Nat.sub_pos_of_lt hq.one_lt) (hc.trans (mul_comm ..))
  exact ⟨by rw [pow_add] at le; omega, _, root, root.pow (by positivity) rfl⟩

/-- `a ^ 2 ^ k` modulo `q`, by `k` squarings. -/
private def squarings (q a k : ℕ) : ℕ := k.rec a fun _ x => x * x % q

private theorem squarings_modEq_one {q a k : ℕ} : squarings q a k ≡ 1 [MOD q] ↔ (a : ZMod q) ^ 2 ^ k = 1 := by
  have cast : (squarings q a k : ZMod q) = a ^ 2 ^ k := by
    induction k with
    | zero => simp [squarings]
    | succ k ih => rw [pow_succ, pow_mul, ← ih, sq, ← Nat.cast_mul]; exact ZMod.natCast_mod ..
  rw [← cast, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one]

/-- The test of Lucas for `c · 2^(k+1) + 1` with `c` prime. -/
private theorem prime_of_squarings {q : ℕ} (a c k : ℕ) (hc : c.Prime) (hq : q = c * 2 ^ (k + 1) + 1)
    (whole : squarings q (a ^ c) (k + 1) ≡ 1 [MOD q]) (half : ¬squarings q (a ^ c) k ≡ 1 [MOD q])
    (even : ¬squarings q a (k + 1) ≡ 1 [MOD q]) : q.Prime := by
  have pred : q - 1 = c * 2 ^ (k + 1) := hq ▸ Nat.add_sub_cancel ..
  simp only [squarings_modEq_one, Nat.cast_pow, ← pow_mul] at whole half even
  refine lucas_primality q a (pred ▸ whole) fun p hp hd => ?_
  rw [pred] at hd ⊢
  obtain h | h := hp.dvd_mul.1 hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hc).1 h
    rwa [Nat.mul_div_cancel_left _ hp.pos]
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h)
    rwa [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ two_pos]

/-- The number `11 · 2^3225 + 1` is prime. -/
theorem prime_modulus : (11 * (2 ^ 215) ^ 15 + 1).Prime :=
  prime_of_squarings 3 11 3224 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The hypotheses of `most_of_large_degree` can be met in all degrees from `2^12` to `2^3210`, by a modulus for which
`(q - 1) / 88` is an integer. -/
theorem exists_large_degree {a : ℕ} (low : 12 ≤ a) (high : a ≤ 3210) : ∃ (q : ℕ) (ζ : ZMod q), q.Prime ∧
    32736 * 2 ^ a ≤ q ∧ q.log2 ≤ 2 ^ a ∧ IsPrimitiveRoot ζ (2 * 2 ^ a) ∧ IsPrimitiveRoot (ζ ^ 2) (2 ^ a) ∧
      88 ∣ q - 1 := by
  have dvd : 2 ^ (a + 15) ∣ (2 ^ 215) ^ 15 := by
    rw [← pow_mul]
    exact pow_dvd_pow 2 (by omega)
  obtain ⟨le, ζ, root, root_sq⟩ := exists_root prime_modulus (dvd.mul_left 11)
  exact ⟨_, ζ, prime_modulus, le, le_trans (by decide +kernel) (Nat.pow_le_pow_right two_pos low), root, root_sq,
    by decide +kernel⟩

/-- A program that always says «failed» forges nothing. -/
theorem not_forges {n q k l η : ℕ} [NeZero n] [NeZero q] {P N} {ζ : ZMod q} {c : DSA.Coins n q k l η}
    (h : ∀ κ T x m, ∀ r ∈ QL.runs P [n, κ] T x m, r.out = 0) : ¬Forges ζ P N c := by
  intro H
  obtain ⟨κ, x, h₁, h₂, h₃, h₄⟩ := KEM.exists_input ζ (c.pk ζ)
  exact not_always_zero (H κ _ x h₁ le_rfl h₂ h₃ h₄).succeeds (fun ⟨_, _, h⟩ => KEM.not_writes_zero _ _ h)
    (h _ _ _ _)

/-- A program that always says «failed» does not meet `KeyRecoveryInFamily`. -/
theorem not_keyRecovery {k l η k' K d c : ℕ} {P N} (h : ∀ ps T x m, ∀ r ∈ QL.runs P ps T x m, r.out = 0) :
    ¬KeyRecoveryInFamily k l η P N (2 ^ 30) k' K d c := fun H => by
  obtain ⟨a, from30, upto⟩ : ∃ a, 30 ≤ a ∧ a ≤ 3210 := ⟨30, by omega⟩
  obtain ⟨q, ζ, prime, low, high, root, -⟩ := exists_large_degree (by omega) upto
  have : NeZero q := ⟨prime.ne_zero⟩
  obtain ⟨-, _, forges⟩ := exists_good (by positivity)
    (H.most_of_large_degree a q ζ (Nat.pow_le_pow_right two_pos from30) prime low high root)
  exact not_forges (fun _ => h _) forges

end QL.Consistency.DSA

/-! ## The hypotheses of `Family.Solved` can be met -/

namespace QL.Consistency.KEM

open QL.KEM QL.ModuleLattices MeasureTheory ProbabilityTheory

/-- Every family has random instances, with reduced samples, for all ranks, degrees and moduli. -/
theorem exists_drawn (F : Family) [IsProbabilityMeasure F.lawS] [IsProbabilityMeasure F.lawE] (d m n q : ℕ) [NeZero n]
    [NeZero q] : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A : Ω → Fin (m * d) → Fin n → Fin q) (s : Ω → Rows d n) (e v : Ω → Rows m n),
      F.Drawn μ A s e v ∧ ∀ ω i j, 0 ≤ v ω i j ∧ v ω i j < q := by
  let law (p : (Fin d ⊕ Fin m) × Fin n) : Measure ℤ := Sum.elim (fun _ => F.lawS) (fun _ => F.lawE) p.1
  have prob (p) : IsProbabilityMeasure (law p) := by obtain ⟨_ | _, _⟩ := p <;> assumption
  let μ := (uniformOn (Set.univ : Set (Fin (m * d) → Fin n → Fin q))).prod (Measure.pi law)
  have hc : HasLaw Prod.snd (Measure.pi law) μ := measurePreserving_snd.hasLaw
  have hp (p) : HasLaw (fun ω => ω.2 p) (law p) μ := (measurePreserving_eval law p).hasLaw.comp hc
  have all (c : (Fin d ⊕ Fin m) × Fin n → ℤ) :
      allCoeffs (.of fun i t => c (.inl i, t)) (.of fun i t => c (.inr i, t)) = c :=
    funext fun | ⟨.inl _, _⟩ | ⟨.inr _, _⟩ => rfl
  choose v sample reduced using fun ω : _ × ((Fin d ⊕ Fin m) × Fin n → ℤ) => exists_isModuleSample (NeZero.pos q)
    (lift ω.1) (.of fun i t => ω.2 (.inl i, t)) (.of fun i t => ω.2 (.inr i, t))
  refine ⟨_, _, μ, inferInstance, Prod.fst, fun ω => .of fun i t => ω.2 (.inl i, t),
    fun ω => .of fun i t => ω.2 (.inr i, t), v,
    ⟨measurePreserving_fst.hasLaw, fun i t => hp (.inl i, t), fun i t => hp (.inr i, t), ?_, ?_, sample⟩, reduced⟩
  · simp only [Independent, all]
    exact ⟨fun p => (hp p).aemeasurable, (iIndepFun_iff_hasLaw_pi_pi hp).2 hc⟩
  · simp only [all]
    exact indepFun_prod measurable_id measurable_id

/-- For ML-DSA-87, as an example: numbers that meet all the hypotheses of `PublicKeysSolved`, in every degree. -/
theorem exists_numbers (a : ℕ) (ha : 30 ≤ a) : ∃ x : Numbers, x.a = a ∧
    (x.d, x.m, x.γ₀, x.η, x.ωsq) = (7, 8, 26 / 25, 1 / 100, 5620369 / 2) ∧ x.q.Prime ∧ 32736 * x.n ≤ x.q ∧
      2 ^ 30 ≤ x.n ∧ x.q.log2 ≤ x.n := by
  obtain ⟨q, h, hl⟩ := exists_member (dsaKey 8 7 2) (by simp [families]) a (by omega)
  exact ⟨⟨a, 7, 8, q, 26 / 25, 1 / 100, 5620369 / 2, by norm_num, by norm_num, h.prime.two_le, by norm_num, by norm_num,
    by norm_num, by norm_num⟩, rfl, rfl, h.prime, h.ratio, Nat.pow_le_pow_right two_pos ha, hl⟩

open MLWE Euclid Real

variable {a : ℕ}

/-! ## Theorem C -/

/-- Parts (a) and (c), and `Family.Identified`: the family of the keys of ML-KEM-768 meets the hypotheses on the numbers
and on the coefficients together, in every degree `n ≥ 2^30`; there the bounds are below `2^(-n/512)`
(`FamiliesFrom30.key768`). -/
theorem exists_rate (ha : 30 ≤ a) : let ⟨σs, σe, B₀⟩ := (errKey768.σs, errKey768.σe, errKey768.B₀)
    ∃ (x : Numbers) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A : Ω → Fin (x.m * x.d) → Fin x.n → Fin x.q) (s : Ω → Rows x.d x.n) (e v : Ω → Rows x.m x.n),
      (x.a, x.d, x.m, x.γ₀, x.η, x.ωsq) = (a, 3, 3, 137 / 100, 1 / 10, 1) ∧ x.q.log2 ≤ x.n ∧
      (kemKey 3 2).Member x.a (0 : ZMod x.q → ℤ) ∧ x.Rate σs σe B₀ ∧ (kemKey 3 2).Drawn μ A s e v ∧
      ModuleLattices.Small μ s e σs σe ∧ Rounded μ A s e 0 σs σe B₀ := by
  obtain ⟨q, mem, short⟩ := exists_member (kemKey 3 2) (by simp [families]) a (by omega)
  have := NeZero.mk mem.prime.ne_zero
  have : IsProbabilityMeasure (kemKey 3 2).lawS := inferInstanceAs (IsProbabilityMeasure (Measure.map ..))
  have : IsProbabilityMeasure (kemKey 3 2).lawE := this
  obtain ⟨Ω, _, μ, _, A, s, e, v, drawn, -⟩ := exists_drawn (kemKey 3 2) 3 3 (2 ^ a) q
  let x : Numbers := ⟨a, 3, 3, q, 137 / 100, 1 / 10, 1, by norm_num, by norm_num, mem.prime.two_le, by norm_num,
    by norm_num, by norm_num, le_rfl⟩
  have scaling : errKey768.ω = x.ω := by
    rw [Numbers.ω, ← meets_key768.ω]
    exact (sqrt_sq (zero_le_one.trans errKey768.scaling.one_le)).symm
  obtain ⟨rounded, small, -⟩ := meets_key768.rounded mem
    (draws_rows drawn.uniform drawn.lawS drawn.lawE drawn.independent drawn.independent_A)
  exact ⟨x, Ω, _, μ, ‹_›, A, s, e, v, rfl, short, mem,
    .of_params scaling (meets_key768.large mem (Nat.le_of_succ_le ha)) (meets_key768.smallRate mem), drawn,
    small_iff_indepCoef.2 small, .of_roundedHyp rounded⟩

/-- Part (b): for all numbers, every secret `s₀` and all fixed `s`, `e` with small coefficients there are uniform
independent `A`, `A₁` with their samples, and the event `A₁ = B` has positive probability for an invertible `B`. -/
theorem exists_secret (x : Numbers) {σs σe : ℝ} (s₀ : Fin x.d → Fin x.n → Fin x.q) {s : Rows x.d x.n} {e : Rows x.m x.n}
    (hs : ∀ i t, (s i t : ℝ) ^ 2 ≤ σs ^ 2) (he : ∀ i t, (e i t : ℝ) ^ 2 ≤ σe ^ 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A : Ω → Fin (x.m * x.d) → Fin x.n → Fin x.q) (A₁ : Ω → Fin (x.d * x.d) → Fin x.n → Fin x.q)
      (u₁ : Ω → Rows x.d x.n) (u : Ω → Rows x.m x.n) (B : _),
      HasLaw A (uniformOn Set.univ) μ ∧ ModuleLattices.Small μ (fun _ => s) (fun _ => e) σs σe ∧
      HasLaw A₁ (uniformOn Set.univ) μ ∧ IndepFun A₁ (fun ω => (A ω, allCoeffs s e)) μ ∧
      (∀ ω, IsModuleSample x.q (lift (A₁ ω)) (lift s₀) s (u₁ ω)) ∧
      (∀ ω, IsModuleSample x.q (lift (A ω)) (lift s₀) e (u ω)) ∧ IsUnit (matOfRows x.q (lift B)) ∧
      μ (A₁ ⁻¹' {B}) ≠ 0 := by
  have := NeZero.mk (two_pos.trans_le x.two_le).ne'
  choose u₁ hu₁ _ using fun M => exists_isModuleSample (NeZero.pos x.q) (lift M) (lift s₀) s
  choose u hu _ using fun M => exists_isModuleSample (NeZero.pos x.q) (lift M) (lift s₀) e
  obtain ⟨B, invertible⟩ := tables.surjective (1 : Matrix (Fin x.d) (Fin x.d) (NegacyclicMod x.n x.q))
  let μ := (uniformOn (Set.univ : Set (Fin (x.d * x.d) → Fin x.n → Fin x.q))).prod
    (uniformOn (Set.univ : Set (Fin (x.m * x.d) → Fin x.n → Fin x.q)))
  have first : HasLaw Prod.fst (uniformOn Set.univ) μ := measurePreserving_fst.hasLaw
  refine ⟨_, _, μ, inferInstance, Prod.snd, Prod.fst, fun ω => u₁ ω.1, fun ω => u ω.2, B,
    measurePreserving_snd.hasLaw, ⟨⟨fun _ => aemeasurable_const, ?_⟩, fun i t => ⟨integrable_const _, ?_⟩,
      fun i t => ⟨integrable_const _, ?_⟩⟩, first, indepFun_prod measurable_id (.of_discrete (f := (·, _))),
    fun _ => hu₁ _, fun _ => hu _, invertible.symm.subst (motive := IsUnit) isUnit_one, ?_⟩
  · exact (iIndepFun_iff_map_fun_eq_pi_map fun _ => aemeasurable_const).2 (by simp [Measure.pi_dirac])
  · simpa using hs i t
  · simpa using he i t
  · rw [← Measure.map_apply measurable_fst (measurableSet_singleton B), first.map_eq]
    simp [uniformOn_univ]

end QL.Consistency.KEM
