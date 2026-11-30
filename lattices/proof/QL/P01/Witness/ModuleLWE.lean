/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Abstract
import QL.P01.MLWE.EndNumbers
import QL.Prob.Measure.Kernel
import QL.Num.Special.Exp
import QL.Analysis.Growth.Tactic
import Mathlib.NumberTheory.Bertrand
import QL.Quantum.Long.Closings.Words
import QL.Num.Logs.Basic
import QL.Prob.Measure.Pi
public import QL.Algebra.Negacyclic.Mod

/-! # The end statements on Module-LWE are not empty

An output word spells one key or one set of
keys, and «failed» spells none; the range of moduli holds a `q` polynomial in `n` with keys all of whose coefficients
are `1`; a program that satisfies a statement finds such a key, so `k = 0`, `ℓ = 0` and a program that always fails are
refuted; the hypotheses of Theorem 9.1 can be met where its bound is small. -/

public section

namespace QL

open Crypto MLWE Filter

variable {D m n κ ℓ : ℕ} {P : Prog Empty Empty} {qubits time : ℕ → ℕ → ℕ} {n₀ L M k K d c a q : ℕ}
  {ps : List ℕ} {T j : ℕ} {inp : List Word} {g g' : BitVec j → Prop}
  {s s' : Matrix (Fin D) (Fin n) ℤ} {e e' : Matrix (Fin m) (Fin n) ℤ}

/-! ## Outputs -/

/-- An output of positive probability is the output of a branch. -/
private theorem exists_branch (h : 1 / 2 ≤ outputWeight P ps T inp g) :
    ∃ r ∈ runs P ps T inp j, r.weight ≠ 0 ∧ g r.out := by
  by_contra none
  linarith [outputWeight_le_zero_iff.2 fun r hr occurs good => none ⟨r, hr, occurs, good⟩]

/-- Two sets of outputs that exclude each other, the first without `0`, are not both found. -/
theorem Finds.not_both (h : Finds P ps T inp g) (h' : Finds P ps T inp g') (h0 : ¬g 0)
    (hd : ∀ y, g y → g' y → False) : False := by
  obtain ⟨r, hr, occurs, hg⟩ := exists_branch h.succeeds
  exact (h'.never_wrong r hr occurs).elim (fun e => h0 (e ▸ hg)) (hd _ hg)

/-- A run that always outputs `0` has no other output of positive probability. -/
theorem not_always_zero (h : 1 / 2 ≤ outputWeight P ps T inp g) (h0 : ¬g 0)
    (hf : ∀ r ∈ runs P ps T inp j, r.out = 0) : False :=
  let ⟨r, hr, _, hg⟩ := exists_branch h
  h0 (hf r hr ▸ hg)

private theorem pairRows_ne_zero (hn : 0 < n) (p : Pair D m n) : pairRows p ≠ 0 := fun h => by
  simpa [pairRows] using congrFun (congrFun h (Fin.castAdd (D + m) 0)) ⟨0, hn⟩

private theorem pairRows_injective : Function.Injective (pairRows : Pair D m n → _) := fun p p' h => by
  have rows (i) : Fin.append p.1 p.2 i = Fin.append p'.1 p'.2 i := by simpa [pairRows] using congrFun h (Fin.natAdd 1 i)
  refine Prod.ext (funext fun j => ?_) (funext fun i => ?_)
  · exact (Fin.append_left ..).symm.trans ((rows _).trans (Fin.append_left ..))
  · exact (Fin.append_right ..).symm.trans ((rows _).trans (Fin.append_right ..))

/-- The word `0` («failed») spells no key: so the key `(0, 0)` is told apart from it. -/
theorem not_isKeyWord_zero (hn : 0 < n) (s : Matrix (Fin D) (Fin n) ℤ) (e : Matrix (Fin m) (Fin n) ℤ) :
    ¬IsKeyWord (κ := κ) (0 : MatrixInMemory κ (1 + (D + m)) n) s e := fun h =>
  pairRows_ne_zero hn (s, e) (h.symm.trans Machine.mat_zero)

/-- A word spells one key. -/
theorem IsKeyWord.inj {y : MatrixInMemory κ (1 + (D + m)) n} (h : IsKeyWord y s e) (h' : IsKeyWord y s' e') :
    s = s' ∧ e = e' :=
  Prod.ext_iff.1 (pairRows_injective (a₁ := (s, e)) (a₂ := (s', e')) (h.symm.trans h'))

/-- The word `0` («failed») spells no set: so the empty list is told apart from it. -/
theorem ListWord.not_spells_zero (hn : 0 < n) (S : Set (Pair D m n)) : ¬(0 : ListWord κ ℓ D m n).Spells S :=
  fun h => zero_ne_one ((congrFun₂ Machine.mat_zero _ _).symm.trans (congrFun h.head ⟨0, hn⟩))

/-- A word spells one set. -/
theorem ListWord.Spells.inj (hn : 0 < n) {y : ListWord κ ℓ D m n} {S S' : Set (Pair D m n)} (h : y.Spells S)
    (h' : y.Spells S') : S = S' := by
  have subset {S S' : Set (Pair D m n)} (h : y.Spells S) (h' : y.Spells S') : S ⊆ S' := fun p hp => by
    obtain ⟨j, hj⟩ := h.complete p hp
    obtain zero | ⟨p', hp', same⟩ := h'.sound j
    · exact absurd (hj.symm.trans zero) (pairRows_ne_zero hn p)
    · exact pairRows_injective (same.symm.trans hj) ▸ hp'
  exact (subset h h').antisymm (subset h' h)

/-- A word spells at most `ℓ` pairs. -/
theorem ListWord.Spells.encard_le {y : ListWord κ ℓ D m n} {S : Set (Pair D m n)} (h : y.Spells S) :
    S.encard ≤ ℓ := by
  choose j hj using fun p : S => h.complete p p.2
  simpa using ENat.card_le_card_of_injective (f := j) fun p p' e =>
    Subtype.ext (pairRows_injective ((hj p).symm.trans (e ▸ hj p')))

/-! ## Inputs and keys -/

/-- **At an `A` where every key is returned, an input has at most one key.** -/
theorem ReturnsAllKeys.unique {C : ℕ} {A : Fin (m * D) → Fin n → Fin q} (h : ReturnsAllKeys P time C A)
    (hn : 0 < n) (hκ : 1 ≤ κ) (x : InstanceWord κ D m n) (hq : x.1.mat 0 0 = q)
    (hA : ∀ i t, x.2.1.mat i t = (A i t : ℕ)) (key : IsKey C q x.2.1.mat x.2.2.mat s e)
    (key' : IsKey C q x.2.1.mat x.2.2.mat s' e') : s = s' ∧ e = e' := by
  by_contra hne
  exact (h κ _ x s e hκ le_rfl hq hA key).not_both (h κ _ x s' e' hκ le_rfl hq hA key')
    (not_isKeyWord_zero hn s e) fun y a b => hne (a.inj b)

/-- **At an `A` where the keys are listed, an input has at most `ℓ` keys.** -/
theorem ListsAllKeys.encard_le {C : ℚ} {A : Fin (m * D) → Fin n → Fin q} (h : ListsAllKeys P time C ℓ A)
    (hκ : 1 ≤ κ) (x : InstanceWord κ D m n) (hq : x.1.mat 0 0 = q) (hA : ∀ i t, x.2.1.mat i t = (A i t : ℕ)) :
    (keys C q x.2.1.mat x.2.2.mat).encard ≤ ℓ :=
  let ⟨_, _, _, hg⟩ := exists_branch (h κ _ x hκ le_rfl hq hA).succeeds
  hg.encard_le

/-- `(0, 0)` is a key of `b = 0`, at every `A`, `C`, `q ≠ 0`. -/
theorem isKey_zero (C : ℕ) {q : ℤ} (hq : q ≠ 0) (hD : 1 ≤ D) (A : Matrix (Fin (m * D)) (Fin n) ℤ) :
    IsKey (D := D) (m := m) C q A 0 0 0 := by
  refine ⟨fun i => by simp [Negacyclic.ofCoefficients_eq_sum], ?_⟩
  rw [show keyNormSq _ _ = 0 by simp [keyNormSq, normSq], zero_pow (by omega), mul_zero, pow_mul]
  positivity

private theorem exists_matWord {r : ℕ} (hκ : 1 ≤ κ) (hq : q < 2 ^ (64 * κ - 1)) {B : Fin r → Fin c → ℤ}
    (h : ∀ i j, 0 ≤ B i j ∧ B i j ≤ q) : ∃ y : MatrixInMemory κ r c, y.mat = B :=
  ⟨_, Long.mat_written hκ fun i j => (abs_of_nonneg (h i j).1).trans_lt ((h i j).2.trans_lt (mod_cast hq))⟩

/-- All `A`, `s`, `e` have a sample `b ≡ A s + e` that is reduced modulo `q`. -/
theorem exists_isModuleSample [NeZero n] (h0 : 0 < q) (A : Matrix (Fin (m * D)) (Fin n) ℤ)
    (s : Matrix (Fin D) (Fin n) ℤ) (e : Matrix (Fin m) (Fin n) ℤ) :
    ∃ b, IsModuleSample q A s e b ∧ ∀ i t, 0 ≤ b i t ∧ b i t < q := by
  have q_pos : (0 : ℤ) < q := mod_cast h0
  let b (i : Fin m) : Negacyclic ℤ n :=
    ∑ j, ofCoefficients (A (finProdFinEquiv (i, j))) * ofCoefficients (s j) + ofCoefficients (e i)
  refine ⟨fun i t => (b i).coefficients t % q, fun i => ?_,
    fun i t => ⟨Int.emod_nonneg _ q_pos.ne', Int.emod_lt_of_pos _ q_pos⟩⟩
  rw [Int.cast_natCast, ← Negacyclic.ker_reduce, RingHom.mem_ker, Negacyclic.reduce_eq_zero_iff]
  intro t
  rw [map_sub, Negacyclic.coefficients_ofCoefficients]
  exact Int.dvd_emod_sub_self

/-- All `q`, `A` mod `q`, `s`, `e` have an input word `(q, A, b)`, `b ≡ A s + e`, at every width that holds `q`. -/
theorem exists_input [NeZero n] (h0 : 0 < q) (hκ : 1 ≤ κ) (hq : q < 2 ^ (64 * κ - 1))
    (A : Fin (m * D) → Fin n → Fin q) (s : Matrix (Fin D) (Fin n) ℤ) (e : Matrix (Fin m) (Fin n) ℤ) :
    ∃ x : InstanceWord κ D m n, x.1.mat 0 0 = q ∧ (∀ i t, x.2.1.mat i t = (A i t : ℕ)) ∧
      IsModuleSample q x.2.1.mat s e x.2.2.mat := by
  obtain ⟨x, hx⟩ := exists_matWord hκ hq (r := 1) (c := 1) (B := fun _ _ => q) fun _ _ => ⟨by omega, le_rfl⟩
  obtain ⟨y, hy⟩ := exists_matWord hκ hq (B := fun i t => ((A i t : ℕ) : ℤ)) fun i t => by omega
  obtain ⟨b, sample, reduced⟩ := exists_isModuleSample h0 y.mat s e
  obtain ⟨z, rfl⟩ := exists_matWord hκ hq (B := b) fun i t => (reduced i t).imp_right le_of_lt
  exact ⟨(x, y, z), by rw [hx], fun i t => by rw [hy], sample⟩

/-! ## The range of moduli -/

/-- The range of `returns_most` and `lists_most` at `n = 2^a`. -/
structure InRange (n₀ L M a q : ℕ) : Prop where
  degree : n₀ ≤ 2 ^ a
  two_le : 2 ≤ q
  large : (7 * a + 20) ^ M ≤ q
  small : q.log2 ^ L ≤ 2 ^ a

/-- Ring elements all of whose coefficients are `1`. -/
@[expose] def allOnes : Matrix (Fin m) (Fin n) ℤ := .of fun _ _ => 1

/-- **The range is not empty and holds hard keys**: for all large `n = 2^a` it holds `q = 2 n^(D + m + 1)`, where every
`A` has an input with the key of all ones. -/
theorem eventually_hard_key (C : ℚ) (n₀ L M : ℕ) (hm : 1 ≤ m) : ∀ᶠ a in atTop, ∀ κ q, κ = (D + m + 1) * a + 1 →
    q = 2 ^ κ → InRange n₀ L M a q ∧ ∀ A : Fin (m * D) → Fin (2 ^ a) → Fin q, ∃ x : InstanceWord κ D m (2 ^ a),
      x.1.mat 0 0 = q ∧ (∀ i t, x.2.1.mat i t = (A i t : ℕ)) ∧ (allOnes, allOnes) ∈ keys C q x.2.1.mat x.2.2.mat := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, |C| ≤ c := exists_nat_ge _
  have power (N b L : ℕ) : ∀ᶠ a : ℕ in atTop, (N * a + b : ℝ) ^ L ≤ 2 ^ a := by growth
  filter_upwards [power 7 20 M, power (D + m + 1) 1 L, eventually_ge_atTop n₀,
    eventually_ge_atTop (c ^ 2 * (D + m) ^ (D + m))] with a large small degree const κ q hκ hq
  have lt_κ : a < κ := by nlinarith
  have κ_pos : 0 < κ := by omega
  have range : InRange n₀ L M a q :=
    { degree := degree.trans Nat.lt_two_pow_self.le
      two_le := hq ▸ Nat.le_self_pow κ_pos.ne' 2
      large := hq ▸ le_trans (mod_cast large) (Nat.pow_le_pow_right two_pos lt_κ.le)
      small := by rw [hq, Nat.log2_two_pow, hκ]; exact_mod_cast small }
  have q_pos : 0 < q := two_pos.trans_le range.two_le
  have short : c ^ 2 * ((D + m) * 2 ^ a) ^ (D + m) < q ^ (2 * m) :=
    calc _ = c ^ 2 * (D + m) ^ (D + m) * (2 ^ a) ^ (D + m) := by rw [mul_pow, mul_assoc]
      _ ≤ 2 ^ a * (2 ^ a) ^ (D + m) := by gcongr; exact const.trans Nat.lt_two_pow_self.le
      _ < _ := by logs
  refine ⟨range, fun A => ?_⟩
  obtain ⟨x, modulus, matrix, sample⟩ := exists_input q_pos κ_pos
    (hq.trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))) A allOnes allOnes
  refine ⟨x, modulus, matrix, sample, ?_⟩
  calc C ^ 2 * (keyNormSq allOnes allOnes : ℚ) ^ (D + m) = |C| ^ 2 * (((D + m) * 2 ^ a : ℕ) : ℚ) ^ (D + m) := by
        simp [allOnes, keyNormSq, normSq, add_mul]
    _ ≤ c ^ 2 * (((D + m) * 2 ^ a : ℕ) : ℚ) ^ (D + m) := by gcongr
    _ < _ := mod_cast short

/-- If all objects but a fraction `2^(-n/k)` are good, then `k > 0` and some object is good. -/
theorem exists_good {Ω : Type} [Finite Ω] [Nonempty Ω] {good : Ω → Prop} (hn : 0 < n)
    (h : 2 ^ n * Nat.card {A // ¬good A} ^ k ≤ Nat.card Ω ^ k) : 0 < k ∧ ∃ A, good A := by
  refine ⟨Nat.pos_of_ne_zero fun zero => by simp [zero, hn.ne'] at h, not_forall_not.1 fun all_bad => ?_⟩
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv all_bad)] at h
  exact h.not_gt (lt_mul_of_one_lt_left (pow_pos Nat.card_pos k) (Nat.one_lt_two_pow hn.ne'))

/-! ## The constants cannot be chosen so that a statement is empty -/

/-- In the range, `k > 0` and at some `A` every key is returned. -/
theorem ModuleLWE.exists_returnsAllKeys {C : ℕ} (h : ModuleLWE D m P qubits time C n₀ L M k K d c)
    (hq : InRange n₀ L M a q) : 0 < k ∧ ∃ A : Fin (m * D) → Fin (2 ^ a) → Fin q, ReturnsAllKeys P time C A :=
  have : NeZero q := ⟨(two_pos.trans_le hq.two_le).ne'⟩
  exists_good (n := 2 ^ a) (by positivity) (by
    simpa [← pow_mul, mul_comm] using h.returns_most a _ q rfl hq.degree hq.two_le hq.large hq.small)

/-- `k = 0` is refuted: the exponent `1/k` of the probability is positive. -/
theorem ModuleLWE.k_pos {C : ℕ} (h : ModuleLWE D m P qubits time C n₀ L M k K d c) (hm : 1 ≤ m) : 0 < k :=
  have ⟨_, hard⟩ := (eventually_hard_key (D := D) C n₀ L M hm).exists
  (h.exists_returnsAllKeys (hard _ _ rfl rfl).1).1

/-- **For all large `n` the program finds the key of all ones on some input** with `q = 2 n^(D + m + 1)`. -/
theorem ModuleLWE.finds_hard_key {C : ℕ} (h : ModuleLWE D m P qubits time C n₀ L M k K d c) (hm : 1 ≤ m) :
    ∀ᶠ a in atTop, ∀ κ, κ = (D + m + 1) * a + 1 → ∃ x : InstanceWord κ D m (2 ^ a), x.1.mat 0 0 = (2 ^ κ : ℕ) ∧
      Finds P [2 ^ a, κ] (time (2 ^ a) κ) x.words
        fun y : MatrixInMemory κ (1 + (D + m)) (2 ^ a) => IsKeyWord y allOnes allOnes := by
  filter_upwards [eventually_hard_key (D := D) C n₀ L M hm] with a hard κ hκ
  obtain ⟨range, inputs⟩ := hard κ _ hκ rfl
  obtain ⟨-, A, returns⟩ := h.exists_returnsAllKeys range
  obtain ⟨x, modulus, matrix, key⟩ := inputs A
  exact ⟨x, modulus, returns _ _ x _ _ (by omega) le_rfl modulus matrix ((isKey_iff_mem_keys ..).2 key)⟩

/-- **No program that always outputs `0` («failed») satisfies `ModuleLWE`.** -/
theorem ModuleLWE.not_always_failed {C : ℕ} (h : ModuleLWE D m P qubits time C n₀ L M k K d c) (hm : 1 ≤ m)
    (hf : ∀ (n κ T : ℕ) (x : InstanceWord κ D m n),
      ∀ r ∈ runs P [n, κ] T x.words (matrixBits κ (1 + (D + m)) n), r.out = 0) : False := by
  obtain ⟨a, finds⟩ := (h.finds_hard_key hm).exists
  obtain ⟨x, -, hx⟩ := finds _ rfl
  exact not_always_zero hx.succeeds (not_isKeyWord_zero (by positivity) _ _) (hf _ _ _ x)

/-- In the range, `k > 0` and at some `A` the keys are listed. -/
theorem ModuleLWEList.exists_listsAllKeys {C : ℚ} (h : ModuleLWEList D m P qubits time C ℓ n₀ L M k K d c)
    (hq : InRange n₀ L M a q) : 0 < k ∧ ∃ A : Fin (m * D) → Fin (2 ^ a) → Fin q, ListsAllKeys P time C ℓ A :=
  have : NeZero q := ⟨(two_pos.trans_le hq.two_le).ne'⟩
  exists_good (n := 2 ^ a) (by positivity) (by
    simpa [← pow_mul, mul_comm] using h.lists_most a _ q rfl hq.degree hq.two_le hq.large hq.small)

@[inherit_doc ModuleLWE.k_pos]
theorem ModuleLWEList.k_pos {C : ℚ} (h : ModuleLWEList D m P qubits time C ℓ n₀ L M k K d c) (hm : 1 ≤ m) :
    0 < k :=
  have ⟨_, hard⟩ := (eventually_hard_key (D := D) C n₀ L M hm).exists
  (h.exists_listsAllKeys (hard _ _ rfl rfl).1).1

/-- **For all large `n` the program finds, on some input with `q = 2 n^(D + m + 1)`, a list with the key of all
ones.** -/
theorem ModuleLWEList.finds_hard_key {C : ℚ} (h : ModuleLWEList D m P qubits time C ℓ n₀ L M k K d c)
    (hm : 1 ≤ m) : ∀ᶠ a in atTop, ∀ κ, κ = (D + m + 1) * a + 1 → ∃ x : InstanceWord κ D m (2 ^ a), ∃ S,
      x.1.mat 0 0 = (2 ^ κ : ℕ) ∧ (allOnes, allOnes) ∈ S ∧
      Finds P [2 ^ a, κ] (time (2 ^ a) κ) x.words fun y : ListWord κ ℓ D m (2 ^ a) => y.Spells S := by
  filter_upwards [eventually_hard_key (D := D) C n₀ L M hm] with a hard κ hκ
  obtain ⟨range, inputs⟩ := hard κ _ hκ rfl
  obtain ⟨-, A, lists⟩ := h.exists_listsAllKeys range
  obtain ⟨x, modulus, matrix, key⟩ := inputs A
  exact ⟨x, _, modulus, key, lists _ _ x (by omega) le_rfl modulus matrix⟩

/-- **No program that always outputs `0` («failed») satisfies `ModuleLWEList`.** -/
theorem ModuleLWEList.not_always_failed {C : ℚ} (h : ModuleLWEList D m P qubits time C ℓ n₀ L M k K d c)
    (hm : 1 ≤ m) (hf : ∀ (n κ T : ℕ) (x : InstanceWord κ D m n),
      ∀ r ∈ runs P [n, κ] T x.words (matrixBits κ (1 + ℓ * (1 + (D + m))) n), r.out = 0) : False := by
  obtain ⟨a, finds⟩ := (h.finds_hard_key hm).exists
  obtain ⟨x, S, -, -, hx⟩ := finds _ rfl
  exact not_always_zero hx.succeeds (ListWord.not_spells_zero (by positivity) _) (hf _ _ _ x)

/-- `ℓ = 0` is refuted: a list has room for a key. -/
theorem ModuleLWEList.length_pos {C : ℚ} (h : ModuleLWEList D m P qubits time C ℓ n₀ L M k K d c)
    (hm : 1 ≤ m) : 0 < ℓ := by
  obtain ⟨a, finds⟩ := (h.finds_hard_key hm).exists
  obtain ⟨x, S, -, mem, hx⟩ := finds _ rfl
  obtain ⟨r, -, -, spells⟩ := exists_branch hx.succeeds
  exact (spells.complete _ mem).choose.pos

/-! ## Theorem 9.1 -/

open MeasureTheory ProbabilityTheory Real

/-- **No program that always outputs `0` («failure») satisfies `SearchMLWE`.** -/
theorem SearchMLWE.not_always_failed {N : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ} (h : SearchMLWE P N C)
    (hf : ∀ (n κ D m T : ℕ) (x : InstanceWord κ D m n),
      ∀ r ∈ runs P [n, κ, D, m] T x.words (matrixBits κ (1 + (D + m)) n), r.out = 0) : False := by
  obtain ⟨x, hx, -⟩ := exists_input (D := 1) (m := 1) (n := 2 ^ 0) (κ := 1) two_pos le_rfl (by norm_num) 0 0 0
  exact not_always_zero (h.answers 0 1 1 1 _ le_rfl le_rfl le_rfl le_rfl x hx.ge) (· rfl) (hf _ _ _ _ _ x)

/-- Every fixed `(s, e)` with coefficients at most `σ`, with a uniform `A`, meets the hypotheses at `B = 1`. -/
theorem isNormalForm_const [NeZero q] {σ : ℝ} (hq : q.Prime)
    (large : 2 * (10 * (log n + 2)) ^ (D + m) ≤ (q : ℝ) ^ ((D * m : ℝ) / (D + m)))
    (small : 3 * σ * √((D + m) * n) ≤ (q : ℝ) ^ ((m : ℝ) / (D + m))) (hσ : ∀ p, |(allCoeffs s e p : ℝ)| ≤ σ) :
    IsNormalForm (uniformOn Set.univ) q σ 1 id (fun _ => s) fun _ => e where
  small := small
  large := ⟨_, .inl rfl, large⟩
  prime := hq
  uniform := .id
  measurable _ := aemeasurable_const
  independent := (iIndepFun_iff_map_fun_eq_pi_map fun _ => aemeasurable_const).2 (by simp [Measure.pi_dirac])
  bounded p := .of_forall fun _ => by simpa using hσ p
  moment p := by simpa using sq_le_sq' (abs_le.1 (hσ p)).1 (abs_le.1 (hσ p)).2

/-- The hypotheses can be met where the bound is small: `n = 1024`, `D = m = 1`, a prime `q ≤ 2^29`, `σ = 100`. -/
private theorem exists_isNormalForm {s e : Matrix (Fin 1) (Fin (2 ^ 10)) ℤ} (hσ : ∀ p, |(allCoeffs s e p : ℝ)| ≤ 100) :
    ∃ (q : ℕ) (_ : NeZero q), q ≤ 2 ^ 29 ∧ IsNormalForm (uniformOn Set.univ) q 100 1 id (fun _ => s) (fun _ => e) ∧
      13 * (3 / 2) ^ (1 + 1) * log (2 * q) * exp (-(2 ^ 10 : ℕ) / (10 * 1 ^ 4)) < 1 / 2 ^ 100 := by
  obtain ⟨q, prime, lt_q, q_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ 28) (by norm_num)
  have : NeZero q := ⟨prime.ne_zero⟩
  have le_root : (2 : ℝ) ^ 14 ≤ q ^ (2⁻¹ : ℝ) := by logs
  have large : 2 * (10 * (log (2 ^ 10 : ℕ) + 2)) ^ (1 + 1) ≤ 2 ^ 14 := by interval
  have small : 3 * 100 * √(((1 : ℕ) + (1 : ℕ)) * (2 ^ 10 : ℕ)) ≤ 2 ^ 14 := by interval
  exact ⟨q, this, by omega, isNormalForm_const prime (large.trans (le_root.trans_eq (by norm_num)))
    (small.trans (le_root.trans_eq (by norm_num))) hσ, by logs⟩

/-- **Theorem 9.1 binds**: at `n = 1024`, `D = m = 1` and a prime `q ≤ 2^29`, every `(s, e)` with coefficients at most
`100` is the only answer for all `A` but a fraction `2^(-100)`. -/
theorem ModuleLattices.SolvesNormalForm.correct_example {C : ℕ} (h : ModuleLattices.SolvesNormalForm P C)
    {s e : Matrix (Fin 1) (Fin (2 ^ 10)) ℤ} (hσ : ∀ p, |(allCoeffs s e p : ℝ)| ≤ 100) :
    ∃ (q : ℕ) (_ : NeZero q) (b : (Fin (1 * 1) → Fin (2 ^ 10) → Fin q) → ModuleLattices.Rows 1 (2 ^ 10)),
      (∀ A, IsModuleSample q (ModuleLattices.lift A) s e (b A)) ∧ (uniformOn Set.univ).real {A | ¬∀ κ, 1 ≤ κ →
        SolvesWithin P κ (2 ^ 10, 1, 1, q, ModuleLattices.lift A, b A)
          (ModuleLattices.searchSteps C (2 ^ 10) (1 + 1) κ)
          (· = (s, e))} < 1 / 2 ^ 100 := by
  obtain ⟨q, _, -, normal, bound⟩ := exists_isNormalForm hσ
  choose b sample _ using fun A : Fin (1 * 1) → Fin (2 ^ 10) → Fin q =>
    exists_isModuleSample normal.prime.pos (ModuleLattices.lift A) s e
  exact ⟨q, ‹_›, b, sample,
    (h.correct 10 1 1 q le_rfl le_rfl _ _ 100 1 (by norm_num) le_rfl _ _ _ b normal sample).trans_lt bound⟩

/-- **The same on tables.** -/
theorem SearchMLWE.correct_example {N : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ} (h : SearchMLWE P N C)
    {s e : Matrix (Fin 1) (Fin (2 ^ 10)) ℤ} (hσ : ∀ p, |(allCoeffs s e p : ℝ)| ≤ 100) :
    ∃ (q : ℕ) (_ : NeZero q) (x : _ → InstanceWord 1 1 1 (2 ^ 10)),
      IsRandomInstance (uniformOn Set.univ) q 100 1 x id (fun _ => s) (fun _ => e) ∧
      (uniformOn Set.univ).real {A | ∃ r ∈ runs P [2 ^ 10, 1, 1, 1] (N (2 ^ 10) 1 1 1) (x A).words
        (matrixBits 1 (1 + (1 + 1)) (2 ^ 10)),
          r.weight ≠ 0 ∧ r.out ≠ 0 ∧ ¬IsKeyWord (κ := 1) r.out s e} < 1 / 2 ^ 100 := by
  obtain ⟨q, _, q_le, normal, bound⟩ := exists_isNormalForm hσ
  choose x spells using fun A => exists_input (κ := 1) normal.prime.pos le_rfl (by omega) A s e
  exact ⟨q, ‹_›, x, ⟨normal, spells⟩, (h.correct 10 1 1 1 _ le_rfl le_rfl le_rfl le_rfl _ _ q 100 1 (by norm_num) le_rfl
    x _ _ _ ⟨normal, spells⟩).trans_lt bound⟩

/-- Every fixed `(s, e)` with coefficients at most `1`, with a uniform `A`, is a plain instance. -/
theorem exists_isPlainInstance [NeZero n] [NeZero q] {c d : ℕ} {s e : Matrix (Fin d) (Fin n) ℤ} (prime : q.Prime)
    (large : c * d * n ≤ q) (small : q ≤ 2 ^ n) (hσ : ∀ p, |(allCoeffs s e p : ℝ)| ≤ 1) :
    ∃ u, IsPlainInstance (uniformOn Set.univ) c q 1 id (fun _ => s) (fun _ => e) u := by
  choose u sample _ using fun A : Fin (d * d) → Fin n → Fin q =>
    exists_isModuleSample prime.pos (ModuleLattices.lift A) s e
  exact ⟨u,
    { prime, small, sample
      one_le := le_rfl
      large := mod_cast (by simpa using large : c * d * 1 ^ 2 * n ≤ q)
      uniform := .id
      measurable _ := aemeasurable_const
      independent := (iIndepFun_iff_map_fun_eq_pi_map fun _ => aemeasurable_const).2 (by simp [Measure.pi_dirac])
      bounded p := .of_forall fun _ => hσ p }⟩

/-- **The sentence of the abstract binds at small degrees**: at `n = 256`, `d = 1` and a prime `q ≤ 2^30`, every
`(s, e)` with coefficients in `[-1, 1]` is the only answer for all `A` but a fraction `2^(-20)`. -/
theorem SolvesPlain.correct_example {C b : ℕ} (h : SolvesPlain P C b)
    {s e : Matrix (Fin 1) (Fin (2 ^ 8)) ℤ} (hσ : ∀ p, |(allCoeffs s e p : ℝ)| ≤ 1) :
    ∃ (q : ℕ) (_ : NeZero q) (u : _), IsPlainInstance (uniformOn Set.univ) 1400000 q 1 id (fun _ => s) (fun _ => e) u ∧
      (uniformOn Set.univ).real {A | ¬∀ κ, 1 ≤ κ → SolvesWithin P κ (2 ^ 8, 1, 1, q, ModuleLattices.lift A, u A)
        (2 ^ (400 * C * 8 ^ (8 * b + 2)) * (64 * κ) ^ C) (· = (s, e))} < 1 / 2 ^ 20 := by
  obtain ⟨q, prime, lt_q, q_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ 29) (by norm_num)
  have : NeZero q := ⟨prime.ne_zero⟩
  obtain ⟨u, plain⟩ := exists_isPlainInstance (c := 1400000) prime (by omega) (q_le.trans (by norm_num)) hσ
  have solves := h.all 8 (by norm_num) 1 le_rfl (Nat.one_le_pow _ _ (by norm_num))
  refine ⟨q, this, u, plain, ?_⟩
  calc _ ≤ 13 * (9 / 4) ^ 1 * log (2 * q) * exp (-(2 ^ 8 : ℕ) / 10) := (solves _ _ q 1 _ _ _ u plain).2
    _ < 1 / 2 ^ 20 := by logs

end QL
