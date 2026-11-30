/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.KEM.NTT
public import QL.Algo.Lattice.Data.Words
import Batteries.Data.BitVec.Lemmas
import QL.Num.Bits.Basic
import QL.Data.Index.Strings
public import QLStatement.P01.Text.Two.Keys
import QL.Comb.List.Blocks

/-! Encoding and decoding in ML-KEM and ML-DSA; rounding; how the input is read and the output is written. -/

public section

namespace QL.KEM

open Machine

/-! ### Strings of bits and their blocks -/

section

variable {l : List Bool}

theorem natOfBits_map_testBit {w v : ℕ} (h : v < 2 ^ w) : natOfBits ((List.range w).map v.testBit) = v :=
  (List.foldr_bit_map_testBit w v).trans (Nat.mod_eq_of_lt h)

theorem map_testBit_natOfBits : (List.range l.length).map (natOfBits l).testBit = l :=
  (lowBits_natOfBits _ l).trans (List.takeD_of_length_eq rfl)

/-- Blocks that are read by `f` and written back by `g`. -/
theorem flatMap_blocks {α β : Type} {m w : ℕ} {f : List β → α} {g : α → List β}
    (h : ∀ b, w ≤ b.length → g (f b) = b.take w) {b : List β} (hb : m * w ≤ b.length) :
    (List.ofFn fun i : Fin m => f (b.drop (i * w))).flatMap g = b.take (m * w) := by
  induction m generalizing b with
  | zero => simp
  | succ m ih =>
    rw [add_mul, one_mul, add_comm (m * _)] at hb ⊢
    rw [List.ofFn_succ, List.flatMap_cons, List.take_add, ← ih (by simp; omega), h _ (by simp; omega)]
    simp [add_mul, add_comm]

end

/-! ### ByteEncode and ByteDecode -/

section

variable {n q k l d : ℕ}

private theorem sum_getD_eq (d : ℕ) (b : List Bool) :
    ∑ j ∈ Finset.range d, (b.getD j false).toNat * 2 ^ j = natOfBits (b.take d) := by
  induction d generalizing b with
  | zero => rfl
  | succ d ih =>
    cases b with
    | nil => simp [natOfBits]
    | cons a b =>
      simp only [Finset.sum_range_succ', List.getD_cons_succ, pow_succ, ← mul_assoc, ← Finset.sum_mul, ih]
      simp [natOfBits, Nat.bit_val, mul_comm]

theorem byteDecode_eq (d : ℕ) (b : List Bool) (i : Fin n) :
    byteDecode d b i = natOfBits ((b.drop (i * d)).take d) := by
  simpa [byteDecode, List.getD_eq_getElem?_getD] using sum_getD_eq d (b.drop (i * d))

@[simp] theorem length_byteEncode (F : Fin n → ℕ) : (byteEncode d F).length = n * d :=
  List.length_flatMap_ofFn (by simp) F

@[simp] theorem length_encodeVec (t : Fin k → Arr n q) : (encodeVec t).length = k * (n * q.size) :=
  List.length_flatMap_ofFn (by simp) t

theorem length_rows (A : Fin k → Fin l → Arr n q) :
    ((List.ofFn A).flatMap encodeVec).length = k * (l * (n * q.size)) := List.length_flatMap_ofFn length_encodeVec A

theorem byteDecode_byteEncode {F : Fin n → ℕ} (h : ∀ i, F i < 2 ^ d) (r : List Bool) :
    byteDecode d (byteEncode d F ++ r) = F := by
  funext i
  obtain ⟨r', hr⟩ :=
    List.exists_drop_flatMap_ofFn (f := fun x : ℕ => (List.range d).map x.testBit) (k := d) F (by simp) r i
  rw [byteDecode_eq, byteEncode, hr, List.take_left' (by simp), natOfBits_map_testBit (h i)]

theorem byteEncode_byteDecode {b : List Bool} (h : n * d ≤ b.length) :
    byteEncode d (byteDecode (n := n) d b) = b.take (n * d) := by
  rw [funext (byteDecode_eq d b)]
  refine flatMap_blocks (f := fun b => natOfBits (b.take d)) (fun b hb => ?_) h
  simpa only [List.length_take_of_le hb] using map_testBit_natOfBits (l := b.take d)

theorem firstPart_flatMap {α : Type} {t : Fin k → α} {F : α → Fin n → ℕ} (h : ∀ i j, F (t i) j < 2 ^ d)
    (r : List Bool) :
    firstPart d (((List.ofFn t).flatMap fun f => byteEncode d (F f)) ++ r) = fun i => F (t i) := by
  funext i
  obtain ⟨r', hr⟩ :=
    List.exists_drop_flatMap_ofFn (f := fun f => byteEncode d (F f)) t (fun _ => length_byteEncode _) r i
  rw [firstPart, hr, byteDecode_byteEncode (h i)]

theorem decodeVec_encodeVec [NeZero q] (t : Fin k → Arr n q) (r : List Bool) : decodeVec (encodeVec t ++ r) = t := by
  have numbers : firstPart q.size (encodeVec t ++ r) = fun i j => (t i j).val :=
    firstPart_flatMap (t := t) (F := fun f j => (f j).val) (fun _ _ => (ZMod.val_lt _).trans (Nat.lt_size_self q)) r
  funext i j
  exact (congrArg Nat.cast (congrFun₂ numbers i j)).trans (ZMod.natCast_zmod_val _)

theorem decodeMat_rows [NeZero q] {o : ℕ} {p : List Bool} (hp : p.length = o * (l * (n * q.size)))
    (A : Fin k → Fin l → Arr n q) (r : List Bool) : decodeMat o (p ++ ((List.ofFn A).flatMap encodeVec ++ r)) = A := by
  funext i
  obtain ⟨r', hr⟩ := List.exists_drop_flatMap_ofFn A (fun _ => length_encodeVec _) r i
  rw [decodeMat, add_mul, add_comm, ← List.drop_drop, List.drop_left' hp, hr, decodeVec_encodeVec]

/-! ### Rounding -/

theorem compress_lt (x : ZMod q) : compress d x < 2 ^ d := Nat.mod_lt _ (by positivity)

theorem decompress_compress (x : ZMod q) : decompress q d (compress d x) = x - roundErr d x := by
  simp [roundErr]

/-- Decompression does not see the reduction modulo `2^d`. -/
private theorem decompress_mod (c : ℕ) : decompress q d (c % 2 ^ d) = decompress q d c := by
  have split : 2 * q * c + 2 ^ d = 2 * q * (c % 2 ^ d) + 2 ^ d + 2 ^ (d + 1) * (q * (c / 2 ^ d)) := by
    conv_lhs => rw [← Nat.mod_add_div c (2 ^ d)]
    ring
  simp [decompress, split, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (d + 1))]

/-- The quotient `(a + b) / (2 b)` rounds `a / (2 b)` to a nearest integer. -/
private theorem abs_sub_mul_div_le (a : ℕ) {b : ℕ} (hb : 0 < b) :
    |(a : ℤ) - 2 * b * ((a + b) / (2 * b) : ℕ)| ≤ b := by
  have le := Nat.mul_div_le (a + b) (2 * b)
  have lt := Nat.lt_mul_div_succ (a + b) (show 0 < 2 * b by omega)
  generalize (a + b) / (2 * b) = c at *
  zify at le lt
  rw [abs_le]
  constructor <;> linarith

theorem abs_roundErr_le [NeZero q] (x : ZMod q) : 2 ^ (d + 1) * |roundErr d x| ≤ q + 2 ^ d := by
  set c := (2 ^ (d + 1) * x.val + q) / (2 * q)
  set y := (2 * q * c + 2 ^ d) / 2 ^ (d + 1)
  have value : decompress q d (compress d x) = (y : ℕ) := decompress_mod c
  have least : |roundErr d x| ≤ |(x.val : ℤ) - y| := by
    have := ZMod.natAbs_min_of_le_div_two q (roundErr d x) (x.val - y) (by simp [roundErr, value])
      (ZMod.natAbs_valMinAbs_le _)
    zify at this
    exact this
  have compress_err : |(2 ^ (d + 1) * x.val - 2 * q * c : ℤ)| ≤ q := by
    exact_mod_cast abs_sub_mul_div_le (2 ^ (d + 1) * x.val) (NeZero.pos q)
  have decompress_err : |(2 * q * c - 2 ^ (d + 1) * y : ℤ)| ≤ 2 ^ d := by
    simpa [y, pow_succ'] using abs_sub_mul_div_le (2 * q * c) (Nat.two_pow_pos d)
  calc 2 ^ (d + 1) * |roundErr d x| ≤ 2 ^ (d + 1) * |(x.val : ℤ) - y| := by gcongr
    _ = |(2 ^ (d + 1) * x.val - 2 ^ (d + 1) * y : ℤ)| := by rw [← mul_sub, abs_mul, abs_pow, abs_two]
    _ ≤ q + 2 ^ d := (abs_sub_le ..).trans (add_le_add compress_err decompress_err)

/-- `Compress₁` is determined by the quarter of `[0, q)` in which the number lies. -/
private theorem compress_one_eq {x : ZMod q} (m : ℕ) (le : 2 * q * m ≤ 4 * x.val + q)
    (lt : 4 * x.val + q < 2 * q * (m + 1)) : compress 1 x = m % 2 := by
  change (4 * x.val + q) / (2 * q) % 2 = m % 2
  rw [Nat.div_eq_of_lt_le (k := m) (by linarith) (by linarith)]

/-- A bit is read back through an error below about `q / 4`. -/
theorem compress_one [NeZero q] (b : Bool) {z : ℤ} (h : 4 * |z| + 4 ≤ q) :
    compress 1 (decompress q 1 b.toNat + (z : ZMod q)) = b.toNat := by
  have val_eq : ((decompress q 1 b.toNat + (z : ZMod q)).val : ℤ) = (((2 * q * b.toNat + 2) / 4 : ℕ) + z) % q := by
    rw [← ZMod.val_intCast, Int.cast_add, Int.cast_natCast]
    rfl
  have range : -|z| ≤ z ∧ z ≤ |z| := ⟨neg_abs_le z, le_abs_self z⟩
  cases b
  · simp only [Bool.toNat_false] at *
    rcases le_or_gt 0 z with nonneg | neg
    · rw [Int.emod_eq_of_lt (by omega) (by omega)] at val_eq
      exact compress_one_eq 0 (by omega) (by omega)
    · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)] at val_eq
      exact compress_one_eq 2 (by omega) (by omega)
  · simp only [Bool.toNat_true] at *
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at val_eq
    exact compress_one_eq 1 (by omega) (by omega)

/-- `t_l` is the residue modulo `2^13` in `(-2^12, 2^12]`. -/
theorem lowPart_spec (t : ZMod q) :
    -2 ^ 12 < lowPart t ∧ lowPart t ≤ 2 ^ 12 ∧ (2 ^ 13 : ℤ) ∣ t.val - lowPart t := by
  have range : lowPart t * 2 ∈ Set.Ioc (-(2 ^ 13 : ℕ) : ℤ) (2 ^ 13 : ℕ) := ZMod.valMinAbs_mem_Ioc _
  rw [Set.mem_Ioc] at range
  refine ⟨by omega, by omega, ?_⟩
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (t.val - lowPart t) (2 ^ 13)).1 (by simp [lowPart])

theorem abs_lowPart_le (t : ZMod q) : |lowPart t| ≤ 2 ^ 12 :=
  abs_le.2 ⟨(lowPart_spec t).1.le, (lowPart_spec t).2.1⟩

theorem mul_highPart (t : ZMod q) : 2 ^ 13 * highPart t = t.val - lowPart t :=
  Int.mul_ediv_cancel' (lowPart_spec t).2.2

/-! ### Keys of ML-KEM -/

variable [NeZero n] {η : ℕ} (ζ : ZMod q)

@[simp] theorem Coins.length_ek (c : Coins n q k η) : (c.ek ζ).length = (k + 1) * (k * (n * q.size)) := by
  rw [Coins.ek, List.length_append, length_encodeVec, length_rows]; ring

@[simp] theorem Coins.length_dk (c : Coins n q k η) : (c.dk ζ).length = k * (n * q.size) := length_encodeVec _

theorem decodeMat_ek [NeZero q] (c : Coins n q k η) : decodeMat 1 (c.ek ζ) = c.1 := by
  simpa [Coins.ek] using decodeMat_rows (o := 1) (by simp) c.1 []

theorem decodeVec_dk [NeZero q] (c : Coins n q k η) : decodeVec (c.dk ζ) = nttVec ζ c.s := by
  simpa [Coins.dk] using decodeVec_encodeVec _ []

end

/-! ### Input and output -/

variable {κ L : ℕ} {x : List Crypto.Word} {l : List Bool}

theorem numAt_zero (h : κ ≤ L) : numAt κ 0 (inputBits L x) = modulus κ x := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [numAt, testBit_natOfBits, modulus, Nat.testBit_mod_two_pow]
  by_cases hi : i < 64 * κ <;>
    simp [inputBits, hi, List.getElem?_take, show i < 64 * κ → i < 64 * L by omega]

theorem numAt_one (h : 2 * κ ≤ L) : numAt κ 1 (inputBits L x) = root κ x := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [numAt, testBit_natOfBits, root, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < 64 * κ <;>
    simp [inputBits, hi, Nat.add_comm i, show i < 64 * κ → 64 * κ + i < 64 * L by omega]

theorem holds_iff_prefix (h : 128 * κ + l.length ≤ 64 * L) : Holds κ x l ↔ l <+: (inputBits L x).drop (128 * κ) := by
  rw [List.prefix_iff_getElem]
  simp only [Holds, inputBits, List.length_drop, List.length_ofFn, List.getElem_drop, List.getElem_ofFn]
  exact ⟨fun H => ⟨by omega, fun i hi => H ⟨i, hi⟩⟩, fun ⟨_, H⟩ i => H i i.2⟩

theorem size_modulus_le : (modulus κ x).size ≤ 64 * κ := Nat.size_le.2 (Nat.mod_lt _ (by positivity))

theorem writes_word {m : ℕ} (h : m = l.length + 1) : Writes (word m (l ++ [true])) l :=
  bitList_word_of_length (by simp [h])

end QL.KEM

/-! ### Keys of ML-DSA -/

namespace QL.DSA

open KEM

variable {n q k l η : ℕ} (ζ : ZMod q) (c : DSA.Coins n q k l η)

theorem power2Round_eq (t : ZMod q) : power2Round 13 t = (highPart t, lowPart t) := by
  have low : modPm t.val (2 ^ 13) = lowPart t := by
    have := lowPart_spec t
    simp only [modPm]
    split_ifs <;> omega
  simp only [power2Round, low, highPart]

theorem Coins.length_pk : (c.pk ζ).length = k * (l * (n * q.size)) + k * (n * highLen q) := by
  rw [Coins.pk, List.length_append, length_rows, List.length_flatMap_ofFn fun _ => length_byteEncode _]

private theorem length_bitPack (w : Fin k → Fin n → ℤ) (a b : ℕ) : (bitPack w a b).length = k * (n * (a + b).size) :=
  List.length_flatMap_ofFn (fun _ => length_byteEncode _) w

theorem Coins.length_sk : (c.sk ζ).length = ((l + k) * (2 * η).size + 13 * k) * n := by
  have size : (2 ^ 12 - 1 + 2 ^ 12 : ℕ).size = 13 := by decide +kernel
  simp only [Coins.sk, List.length_append, length_bitPack, size, ← Nat.two_mul]
  ring

private theorem fit_spec {x : ZMod q} {h : ℕ} {b : Fin (2 * η + 1)}
    (hb : (power2Round 13 (x + Nat.cast η - Nat.cast b.1)).1 = h) :
    (power2Round 13 (x + Nat.cast η - Nat.cast (fit η x h).1)).1 = h := by
  rw [fit]
  cases e : List.find? _ _ with
  | none => simpa [hb] using List.find?_eq_none.1 e b (List.mem_finRange b)
  | some b' => simpa using List.find?_some e

variable [NeZero q]

theorem decodeMat_pk : decodeMat 0 (c.pk ζ) = c.1 := decodeMat_rows (p := []) (by simp) ..

private theorem highPart_mem (t : ZMod q) : 0 ≤ highPart t ∧ (highPart t).toNat < 2 ^ highLen q := by
  have low := lowPart_spec t
  have high := mul_highPart t
  have val_lt := ZMod.val_lt t
  exact ⟨by omega, Nat.lt_of_le_of_lt (by omega) (Nat.lt_size_self _)⟩

theorem decodeHigh_pk (i j) : (decodeHigh q l (c.pk ζ) i j : ℤ) = c.t₁ ζ i j := by
  have range (i j) : 0 ≤ c.t₁ ζ i j ∧ (c.t₁ ζ i j).toNat < 2 ^ highLen q := by
    rw [Coins.t₁, power2Round_eq]
    exact highPart_mem _
  rw [decodeHigh, Coins.pk, List.drop_left' (length_rows _), ← List.append_nil (List.flatMap _ _),
    firstPart_flatMap fun i j => (range i j).2, Int.toNat_of_nonneg (range i j).1]

/-- The public key determines `Â` and `t₁`. -/
theorem Coins.eq_of_pk {c' : DSA.Coins n q k l η} (h : c'.pk ζ = c.pk ζ) : c'.1 = c.1 ∧ c'.t₁ ζ = c.t₁ ζ := by
  constructor
  · rw [← decodeMat_pk ζ c', h, decodeMat_pk]
  · ext
    rw [← decodeHigh_pk ζ c', h, decodeHigh_pk]

/-- The completion of the true `s₁` has the true public key. -/
theorem pk_complete : (complete (k := k) η ζ (c.pk ζ) c.s₁).pk ζ = c.pk ζ := by
  have t_apply (c : DSA.Coins n q k l η) (i j) :
      c.t ζ i j = mulVec ζ c.1 (red q c.s₁) i j + Nat.cast η - Nat.cast (c.2.2 i j).1 := by
    simp [Coins.t, Coins.s₂, red, add_sub_assoc]
  have same_matrix : (complete (k := k) η ζ (c.pk ζ) c.s₁).1 = c.1 := decodeMat_pk ζ c
  have same_secret : (complete (k := k) η ζ (c.pk ζ) c.s₁).s₁ = c.s₁ := by
    funext i j
    simp [complete, Coins.s₁]
  have same_high : (complete (k := k) η ζ (c.pk ζ) c.s₁).t₁ ζ = c.t₁ ζ := by
    funext i j
    rw [Coins.t₁, t_apply, same_secret, same_matrix, ← decodeHigh_pk, complete, decodeMat_pk]
    exact fit_spec (b := c.2.2 i j) (by rw [decodeHigh_pk, Coins.t₁, t_apply])
  rw [Coins.pk, same_matrix, same_high, Coins.pk]

end QL.DSA
