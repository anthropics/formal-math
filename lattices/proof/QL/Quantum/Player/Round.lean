/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Player.Program
public import QL.Quantum.Player.Runs
import QL.Poly.Tactic.Reuse.Unpack

/-! # The player plays the plot of a stream -/

public section

namespace QL.Long

open Crypto Crypto.Lang Crypto.Comp ITree QL.BinaryTree Machine

variable {Θ : QSig Empty Empty} {M n m T K : ℕ} {g : Heap} {μ : Mem.Val M} {c u : Fin M → Word}

/-! ## The next order -/

/-- A bit string, one bit a word. -/
abbrev spelt (n : ℕ) (s : List Bool) : Fin n → Word := fun j => bitW (s.getD j false)

theorem un_bits (s : List Bool) : (BinaryTree.bits s).un = s.length := by induction s <;> simp_all [BinaryTree.bits, un]

theorem take_spelt {s : List Bool} (hs : s.length ≤ n) :
    (List.ofFn fun j : Fin n => decide (spelt n s j ≠ 0)).take s.length = s :=
  List.ext_getElem (by simp [hs]) fun i _ hi => by simp only [decide_bitW_ne_zero]; simp [hi]

section
variable {m : Mem.Val M} (h : Good m g) {P : BinaryTree} (hc : g.Pts c P) (room : g.top + 15 * n + 3 ≤ M)
    {s s' : List Bool}
  (hs : s.length ≤ n)
include h hc room hs

/-- The program computes the order `a`. -/
theorem den_order {a : BinaryTree} (ev : Eval P (BinaryTree.bits s) (a ⫶ BinaryTree.bits s') n)
    (u₀ : Fin M → Word) :
    ∃ u, ∃ m' : Mem.Val M, ∃ g', ⟦order (Θ := Θ) M n (compile M stepEx)⟧ { c, ones := fun _ => 1 }
        (spelt n s, mask n s.length, u₀, m) = .done (spelt n s', mask n s'.length, u, m') ∧
      Good m' g' ∧ g.Ext (15 * n + 3) g' ∧ g'.Pts u a := by
  unpack m
  choose stack m₁ g₁ allocStack good₁ ext₁ ptsStack using h.alloc (Θ := Θ) hc g.pts_nil (by omega) fun _ => 0
  unpack m₁
  have top₁ := ext₁.le'
  choose state m₂ g₂ pushState good₂ ext₂ ptsState using
    good₁.pushBits (Θ := Θ) (mask n s.length) (spelt n s) (by omega) fun _ => 0
  unpack m₂
  have top₂ := ext₂.le'
  choose start m₃ g₃ allocStart good₃ ext₃ ptsStart using
    good₂.alloc (Θ := Θ) ptsState (ptsStack.mono ext₂) (by omega) fun _ => 0
  unpack m₃
  have top₃ := ext₃.le'
  choose final m₄ g₄ steps good ext₄ ptsFinal using
    (does_compile (Θ := Θ) stepEx).rounds (fun _ : Fin n => 1) good₃ ptsStart (by rw [rows_stepEx]; omega)
  unpack m₄
  rw [iterate_stepEx, filter_mask, take_spelt hs, List.countP_eq_length.2 (by simp), List.length_finRange,
    ev.iterate] at ptsFinal
  choose _ _ getResult ptsResult _ using good.get (Θ := Θ) ptsFinal
  choose act _ getParts ptsAct ptsNext using good.get (Θ := Θ) ptsResult
  have readNext := good.readBits (Θ := Θ) (n := n) ptsNext
  have maskNext := good.toMask (Θ := Θ) (n := n) ptsNext
  simp only [hd_cons, tl_cons, unbits_bits, un_bits] at readNext maskNext
  refine ⟨act, _, g₄, ?_, good, (((ext₁.trans ext₂).trans ext₃).trans (rows_stepEx ▸ ext₄)).mono (by omega), ptsAct⟩
  simp only [Mem.Val.A, Mem.Val.B] at *
  run_proc [order, allocStack, pushState, allocStart, steps, (forall_and.1 getResult).1, (forall_and.1 getParts).1,
    (forall_and.1 getParts).2, readNext, maskNext]

end

private theorem den_digit (h : Good μ g) {x : Bool} {v} (hu : g.Pts u (enc x ⫶ v)) : ∃ u', g.Pts u' v ∧ ∀ k : Word,
    ⟦digit (Θ := Θ) M⟧ ((), μ.A, μ.B, ()) (u, k, ()) = .done (u', k + k + bitW x, ()) := by
  obtain ⟨_, _, gets, flag, -⟩ := h.get (Θ := Θ) hu
  obtain ⟨u', next, rest⟩ := h.advance (Θ := Θ) hu
  have tested := h.test (Θ := Θ) flag
  refine ⟨u', rest, fun k => ?_⟩
  run_proc [digit, (forall_and.1 gets).1, tested, next]
  cases x <;> simp
  rfl

/-- The flag of a wire. -/
private abbrev flagWord (w : Spot) : Word := if w.1 then .allOnes 64 else 0

private theorem den_wireAt (h : Good μ g) {l : List Spot} (hu : g.Pts u (enc l)) (f z) : ∃ u', g.Pts u' (enc l.tail) ∧
    ⟦wireAt (Θ := Θ) M n⟧ ((), (), μ.A, μ.B, ()) (u, f, z, ()) =
      .done (u', flagWord (l.getD 0 default), spelt n (l.getD 0 default).2.bits, ()) := by
  obtain ⟨_, _, gets, wire, -⟩ := h.get (Θ := Θ) hu
  obtain ⟨_, _, gets', flag, -⟩ := h.get (Θ := Θ) wire
  obtain ⟨_, inner, number⟩ := h.advance (Θ := Θ) wire
  obtain ⟨u', next, rest⟩ := h.advance (Θ := Θ) hu
  have tested := h.test (Θ := Θ) flag
  have read := h.readBits (Θ := Θ) (n := n) number
  have parts : (enc l).tl = enc l.tail ∧ (enc l).hd.tl.unbits = (l.getD 0 default).2.bits ∧
      (if (enc l).hd.hd = .nil then 0 else .allOnes 64) = flagWord (l.getD 0 default) := by
    obtain _ | ⟨⟨_ | _, k⟩, l⟩ := l
    · exact ⟨rfl, rfl, rfl⟩
    all_goals exact ⟨rfl, (congrArg _ (enc_bits _)).trans (unbits_bits _), rfl⟩
  rw [parts.2.1] at read
  simp only [parts.2.2] at tested
  refine ⟨u', parts.1 ▸ rest, ?_⟩
  run_proc [wireAt, (forall_and.1 gets).1, (forall_and.1 gets').1, tested, inner, read, next]

/-- The kind of an order as a word. -/
private def number : Order → Word
  | .idle => 0
  | .gate .x _ => 1
  | .gate .h _ => 2
  | .gate .s _ => 3
  | .gate .t _ => 4
  | .gate .cnot _ => 5
  | .gate .ccx _ => 6
  | .read _ => 7
  | .fresh _ => 8

private theorem den_prepare (h : Good μ g) {P : BinaryTree} (hc : g.Pts c P) (room : g.top + 15 * n + 3 ≤ M)
    {s s' : List Bool} (hs : s.length ≤ n) {o : Order}
    (ev : Eval P (BinaryTree.bits s) (enc o ⫶ BinaryTree.bits s') n) (k f₀ f₁ f₂ z₀ z₁ z₂) :
    let w j := o.wires.getD j default
    ⟦prepare (Θ := Θ) M n (compile M stepEx)⟧ ((), (), c, μ.top, μ.A, μ.B, fun _ => (1 : Word), ())
      (k, f₀, f₁, f₂, spelt n s, mask n s.length, z₀, z₁, z₂, ()) =
      .done (number o, flagWord (w 0), flagWord (w 1), flagWord (w 2), spelt n s', mask n s'.length,
        spelt n (w 0).2.bits, spelt n (w 1).2.bits, spelt n (w 2).2.bits, ()) := by
  obtain ⟨_, m', g', ordered, good, -, act⟩ := den_order (Θ := Θ) h hc room hs ev fun _ => 0
  have copied := den_copyMem (Θ := Θ) μ { top := fun _ => 0, A := fun _ _ => 0, B := fun _ _ => 0 }
  obtain ⟨_, at₁, d₁⟩ := den_digit (Θ := Θ) good act
  obtain ⟨_, at₂, d₂⟩ := den_digit (Θ := Θ) good at₁
  obtain ⟨_, at₃, d₃⟩ := den_digit (Θ := Θ) good at₂
  obtain ⟨_, at₄, d₄⟩ := den_digit (Θ := Θ) good at₃
  obtain ⟨_, at₅, w₀⟩ := den_wireAt (Θ := Θ) (n := n) good at₄ f₀ z₀
  obtain ⟨_, at₆, w₁⟩ := den_wireAt (Θ := Θ) (n := n) good at₅ f₁ z₁
  obtain ⟨_, -, w₂⟩ := den_wireAt (Θ := Θ) (n := n) good at₆ f₂ z₂
  let next (k : Word) (x) := k + k + bitW x
  have kind : next (next (next (next 0 o.kind.1) o.kind.2.1) o.kind.2.2.1) o.kind.2.2.2 = number o := by
    rcases o with _ | ⟨_ | _ | _ | _ | _ | _, _⟩ | _ | _ <;> rfl
  simp only [List.getD_eq_getElem?_getD, List.getElem?_tail] at w₀ w₁ w₂ ⊢
  unpack μ; unpack m'
  simp only [Mem.Val.top, Mem.Val.A, Mem.Val.B] at *
  run_proc [prepare, copied, ordered, d₁, d₂, d₃, d₄, ← kind, w₀, w₁, w₂]

/-! ## The addresses -/

/-- The number of wires that stay in place. -/
abbrev limit (n m K : ℕ) : ℕ := min (K * m) (4 * 2 ^ n)

private theorem small (pos : 0 < n) {v : ℕ} (hv : v ≤ 2 ^ n * 16) : v < 2 ^ (64 * n) :=
  hv.trans_lt (by rw [show 16 = 2 ^ 4 from rfl, ← pow_add]; exact Nat.pow_lt_pow_right one_lt_two (by omega))

private theorem value (pos : 0 < n) {v : ℕ} (hv : v ≤ 2 ^ n * 16) : natOfWords (wordsOfNat n v) = v :=
  (natOfWords_wordsOfNat v).trans (Nat.mod_eq_of_lt (small pos hv))

private theorem natOfWords_not (x : Fin n → Word) : natOfWords (fun i => ~~~x i) + natOfWords x + 1 = 2 ^ (64 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := ih fun i => x i.succ
    have := (x 0).isLt
    simp only [natOfWords_succ, BitVec.toNat_not, Nat.mul_succ, pow_add, wordBits] at *
    omega

private theorem den_sumUp (pos : 0 < n) (short : m ≤ n * 3) : ⟦sumUp (Θ := Θ) n K⟧
    ((), (), wordsOfNat n m, wordsOfNat n (4 * 2 ^ n), ()) (wordsOfNat n (limit n m 0), ()) =
      .done (wordsOfNat n (limit n m K), ()) := by
  have power := n.lt_two_pow_self
  run_proc [sumUp]
  suffices ∃ s, Crypto.forM _ _ = ITree.done s ∧ s = (wordsOfNat n (limit n m K), ()) from this.elim fun _ h => h.2 ▸
    h.1
  refine forM_inv (fun k s => s = (wordsOfNat n (limit n m k), ())) rfl ?_
  rintro i _ rfl
  have low : limit n m i ≤ 4 * 2 ^ n := min_le_right ..
  have next : limit n m (i + 1) = if 4 * 2 ^ n < limit n m i + m then 4 * 2 ^ n else limit n m i + m := by
    simp only [limit, Nat.succ_mul]
    split <;> omega
  run_proc [addUp, value pos (v := 4 * 2 ^ n) (by omega), value pos (v := m) (by omega),
    value pos (v := limit n m i) (by omega), value pos (v := limit n m i + m) (by omega)]
  by_cases over : 4 * 2 ^ n < limit n m i + m <;> simp [over, next]

private theorem den_sizes (pos : 0 < n) (short : m ≤ n * 3) (one lim neg : Fin n → Word) :
    ⟦sizes (Θ := Θ) n m K pos⟧ {} (one, lim, neg, ()) = .done (wordsOfNat n 1, wordsOfNat n (limit n m K),
      wordsOfNat n (2 ^ (64 * n) - limit n m K), ()) := by
  have unit (v : Word) (small : v.toNat ≤ 4) : Function.update (fun _ : Fin n => (0 : Word)) ⟨0, pos⟩ v =
      wordsOfNat n v.toNat := by
    refine natOfWords_inj.1 (.trans ?_ (value pos (by have := n.two_pow_pos; omega)).symm)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 pos
    simp [natOfWords_succ, Fin.succ_ne_zero]
  have power := n.lt_two_pow_self
  let σ := Ctx.Val [.word, .vec n, .vec n, .vec n, .vec n, .vec n, .vec n]
  let I (k j : ℕ) (s : σ) := s.2.2.1 = wordsOfNat n (4 * 2 ^ k) ∧ s.2.2.2.1 = wordsOfNat n m ∧
    s.2.2.2.2.1 = wordsOfNat n 1 ∧ s.2.2.2.2.2.1 = wordsOfNat n (limit n m j)
  run_proc [sizes, unit 1 (by decide), unit 4 (by decide)]
  generalize counted : Fin.foldl m _ _ = s₀
  have h₀ : I 0 0 s₀ := counted ▸ foldl_inv (fun k (s : σ) => s.2.2.1 = wordsOfNat n (4 * 2 ^ 0) ∧
    s.2.2.2.1 = wordsOfNat n k ∧ s.2.2.2.2.1 = wordsOfNat n 1 ∧ s.2.2.2.2.2.1 = wordsOfNat n (limit n m 0))
      ⟨rfl, by simp, rfl, by simp⟩ fun i s h => ⟨h.1, natOfWords_inj.1 (by simp [h]), h.2.2⟩
  generalize doubled : Crypto.forM _ s₀ = t
  obtain ⟨s₁, rfl, h₁⟩ : ∃ s, t = .done s ∧ I n 0 s := doubled ▸ forM_inv (I · 0) h₀ fun i s h => by
    run_proc [sizes.double, h.1]
    exact ⟨_, rfl, natOfWords_inj.1 (by simp [pow_succ, mul_two, mul_add]), h.2⟩
  obtain ⟨_, _, _, _, _, _, _, ⟨⟩⟩ := s₁
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h₁
  have low : limit n m K ≤ 4 * 2 ^ n := min_le_right ..
  have sum := natOfWords_not (wordsOfNat n (limit n m K))
  rw [value pos (by omega)] at sum
  simp only [done_bind, den_sumUp pos short, ITree.map_done, value pos (v := 1) (by omega), ← sum]
  congr 5
  omega

/-- The number with the first `k` of these digits. -/
private def digits (z : Fin n → Word) (k : ℕ) : ℕ := ∑ j : Fin n, if j < k ∧ z j ≠ 0 then 2 ^ j.1 else 0

private theorem digits_succ (z : Fin n → Word) (i : Fin n) :
    digits z (i + 1) = digits z i + if z i ≠ 0 then 2 ^ i.1 else 0 := by
  rw [digits, digits, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Finset.sum_congr rfl fun j hj => if_congr (and_congr_left' (Nat.lt_succ_iff_lt_or_eq.trans
      (or_iff_left (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj))))) rfl rfl]
  simp [add_comm]

private theorem digits_spelt {c : ℕ} (hc : c < 2 ^ n) : digits (spelt n c.bits) n = c := by
  suffices ∀ k ≤ n, digits (spelt n c.bits) k = c % 2 ^ k from (this n le_rfl).trans (Nat.mod_eq_of_lt hc)
  intro k hk
  induction k with
  | zero => simp [digits, Nat.mod_one]
  | succ k ih =>
    rw [digits_succ _ ⟨k, hk⟩, ih (by omega), Nat.mod_pow_succ, ← Nat.toNat_testBit]
    have bit : c.bits.getD k false = c.testBit k := (Nat.testBit_eq_inth c k).symm
    cases h : c.testBit k <;> simp [-List.getD_eq_getElem?_getD, bit, h]

section
variable (pos : 0 < n) {L : ℕ} (two : 2 ≤ L) (le : L ≤ 4 * 2 ^ n)
include pos le

private theorem den_addMod {x a : ℕ} (hx : x < L) (ha : a < L) :
    ⟦addMod (Θ := Θ) n⟧ ((), wordsOfNat n x, wordsOfNat n L, wordsOfNat n (2 ^ (64 * n) - L), ()) (wordsOfNat n a, ()) =
      .done (wordsOfNat n ((a + x) % L), ()) := by
  have big := small pos (v := L) (by omega)
  run_proc [addMod, value pos (v := x) (by omega), value pos (v := a) (by omega), value pos (v := L) (by omega),
    value pos (v := a + x) (by omega)]
  by_cases low : a + x < L
  · simp [low, Nat.mod_eq_of_lt low]
  · have wrap : (a + x + (2 ^ (64 * n) - L) % 2 ^ (64 * n)) % 2 ^ (64 * n) = (a + x) % L % 2 ^ (64 * n) := by
      rw [Nat.add_mod_mod, show a + x + (2 ^ (64 * n) - L) = a + x - L + 2 ^ (64 * n) by omega, Nat.add_mod_right,
        Nat.mod_eq_sub_mod (not_lt.1 low), Nat.mod_eq_of_lt (show a + x - L < L by omega)]
    simp [low]
    exact congrArg (·, ()) (natOfWords_inj.1 (by simpa using wrap))

include two in
private theorem den_placeOf (f : Word) (z a : Fin n → Word) : ⟦placeOf (Θ := Θ) n⟧
    ((), f, z, wordsOfNat n 1, wordsOfNat n L, wordsOfNat n (2 ^ (64 * n) - L), ()) (a, ()) =
      .done (wordsOfNat n ((if f ≠ 0 then L else 0) + digits z n % L), ()) := by
  have lt (v) : v % L < L := Nat.mod_lt _ (by omega)
  run_proc [placeOf]
  generalize run : Crypto.forM _ _ = t
  obtain ⟨⟨_, _, _, _, ⟨⟩⟩, rfl, -, rfl⟩ : ∃ s : Ctx.Val [.word, .vec n, .vec n, .vec n], t = .done s ∧
      s.2.2.1 = wordsOfNat n (2 ^ n % L) ∧ s.2.2.2.1 = wordsOfNat n (digits z n % L) := by
    rw [← run]
    refine forM_inv (fun k (s : Ctx.Val [.word, .vec n, .vec n, .vec n]) => s.2.2.1 = wordsOfNat n (2 ^ k % L) ∧
      s.2.2.2.1 = wordsOfNat n (digits z k % L)) ⟨by simp [Nat.mod_eq_of_lt two], by simp [digits]⟩ fun i s h => ?_
    by_cases bit : z i = 0#64 <;> run_proc [placeOf.round, h.1, h.2, show (0 : Word) = 0#64 from rfl, bit, not_true,
      not_false_iff, ite_true, ite_false, den_addMod pos le (lt _) (lt _)] <;>
        exact ⟨_, rfl, by simp [pow_succ, mul_two], by simp [digits_succ, bit]⟩
  have := lt (digits z n)
  by_cases set : f = 0#64 <;> simp [set, value pos (v := L) (by omega), value pos (v := digits z n % L) (by omega),
    add_comm]

end

/-- The number `a`, or the least that is neither `x` nor `y`. -/
private def other (x y a : ℕ) : ℕ :=
  if a = x ∨ a = y then if 0 = x ∨ 0 = y then if 1 = x ∨ 1 = y then 2 else 1 else 0 else a

private theorem den_dodge (pos : 0 < n) {x y a : ℕ} (hx : x ≤ 2 ^ n * 16) (hy : y ≤ 2 ^ n * 16) (ha : a ≤ 2 ^ n * 16) :
    ⟦dodge (Θ := Θ) n⟧ ((), wordsOfNat n x, wordsOfNat n y, wordsOfNat n 1, ()) (wordsOfNat n a, ()) =
      .done (wordsOfNat n (other x y a), ()) := by
  have clashes {a} (ha : a ≤ 2 ^ n * 16) (c) :
    ⟦clash (Θ := Θ) n⟧ ((), wordsOfNat n x, wordsOfNat n y, wordsOfNat n a, ())
      (c, ()) = .done (bitW (a = x ∨ a = y), ()) := by
    run_proc [clash]
    simp [← natOfWords_inj, value pos, *, bitW_or]
  have := n.two_pow_pos
  have zero : (fun _ => 0 : Fin n → Word) = wordsOfNat n 0 := by simp
  have set : bitW true ≠ 0 := by decide
  by_cases first : a = x ∨ a = y <;> by_cases second : 0 = x ∨ 0 = y <;> by_cases third : 1 = x ∨ 1 = y <;>
    run_proc [dodge, clashes ha, zero, clashes (a := 0) (by omega), clashes (a := 1) (by omega), other, first, second,
      third, value pos (v := 1) (by omega), value pos (v := 0) (by omega), set, decide_true, decide_false, bitW_false,
      not_true, not_false_iff, ite_true, ite_false]

/-! ## The loop -/

/-- The words that the loop writes. -/
abbrev LoopWords (n m : ℕ) : Type :=
  Ctx.Val [.vec n, .vec n, .vec n, .word, .vec n, .vec n, .vec n, .vec n, .vec n, .vec m]

variable (K) in
/-- The words with the three sizes. -/
abbrev withSizes (p q r : Fin n → Word) (k : Word) (w : Ctx.Val [.vec n, .vec n, .vec m]) : LoopWords n m :=
  (p, q, r, k, wordsOfNat n 1, wordsOfNat n (limit n m K), wordsOfNat n (2 ^ (64 * n) - limit n m K), w)

section
variable (pos : 0 < n) (cells : 0 < K)
include pos cells

private theorem limit_bounds : 2 ≤ limit n (n * 3) K ∧ 2 * limit n (n * 3) K ≤ K * (n * 3) + K * (n * 3) := by
  have := Nat.one_lt_two_pow pos.ne'
  have := Nat.le_mul_of_pos_left (n * 3) cells
  unfold limit
  omega

private theorem den_locate {top A B ones k st mk y} {k' f₀ f₁ f₂ st' mk' z₀ z₁ z₂}
    (prepared : ⟦prepare (Θ := Θ) M n (compile M stepEx)⟧ ((), (), c, top, A, B, ones, ())
      (k, (0 : Word), (0 : Word), (0 : Word), st, mk, fun _ => (0 : Word), fun _ => (0 : Word), fun _ => (0 : Word),
        ()) =
        .done (k', f₀, f₁, f₂, st', mk', z₀, z₁, z₂, ())) (p q r : Fin n → Word) :
    let L := limit n (n * 3) K
    let spot (f : Word) z := (if f ≠ 0 then L else 0) + digits z n % L
    let a := spot f₀ z₀; let b := other a a (spot f₁ z₁); let d := other a b (spot f₂ z₂)
    ∃ p' q' r', ⟦locate (Θ := Θ) M n (n * 3) T K (compile M stepEx)⟧ ((), (), (), (), (), c, top, A, B, ones, ())
        (withSizes K p q r k (st, mk, y, ())) = .done (withSizes K p' q' r' k' (st', mk', y, ())) ∧
      (natOfWords p' = a ∧ natOfWords q' = b ∧ natOfWords r' = d) ∧
        Aims (K * (n * 3) + K * (n * 3)) (addresses (withSizes K p' q' r' k' (st', mk', y, ()))) := by
  intro L spot a b d
  obtain ⟨two, room⟩ := limit_bounds pos cells
  have le : L ≤ 4 * 2 ^ n := min_le_right ..
  have low f z : spot f z < 2 * L := by
    have := Nat.mod_lt (digits z n) (show 0 < L by omega); unfold spot; split <;> omega
  have apart x y v (lt : v < 2 * L) : other x y v < 2 * L ∧ other x y v ≠ x ∧ other x y v ≠ y := by
    unfold other; split_ifs <;> omega
  have ha := low f₀ z₀
  have hb := apart a a _ (low f₁ z₁)
  have hd := apart a b _ (low f₂ z₂)
  have values := And.intro (value pos (v := a) (by omega)) (And.intro (value pos (v := b) (by omega))
    (value pos (v := d) (by omega)))
  refine ⟨_, _, _, ?_, values, by simp only [Aims, addresses, values, reduceIte, Nat.reduceEqDiff]; omega⟩
  have := low f₁ z₁
  have := low f₂ z₂
  have second := den_dodge (Θ := Θ) pos (x := a) (y := a) (a := spot f₁ z₁) (by omega) (by omega) (by omega)
  have third := den_dodge (Θ := Θ) pos (x := a) (y := b) (a := spot f₂ z₂) (by omega) (by omega) (by omega)
  simp only [a, b, d, spot, L] at second third ⊢
  run_proc [locate, prepared, den_placeOf pos two le, second, third]

/-- Whatever the heap holds, three wires are found. -/
theorem exists_locate (x p q r k w) : ∃ p' q' r' k' w', ⟦locate (Θ := Θ) M n (n * 3) T K (compile M stepEx)⟧ x
    (withSizes K p q r k w) = .done (withSizes K p' q' r' k' w') ∧
      Aims (K * (n * 3) + K * (n * 3)) (addresses (withSizes K p' q' r' k' w')) := by
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, c, top, A, B, ones, ⟨⟩⟩ := x
  obtain ⟨st, mk, y, ⟨⟩⟩ := w
  have done {R W} (S : Stmt Θ R W []) (r w) : ∃ a, ⟦S⟧ r w = .done a := (S.classical_den r w).eq_done (S.total r w)
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩, prepared⟩ := done (prepare M n (compile M stepEx)) ..
  obtain ⟨_, _, _, found, -, aims⟩ := den_locate (T := T) (y := y) pos cells prepared p q r
  exact ⟨_, _, _, _, _, found, aims⟩

omit pos cells in
variable (Θ) in
/-- What is done to the three wires. -/
@[expose] def struck (k : Word) : Comp Θ Bool :=
  if k = 1 then .ask (.gate .x) (fun _ => 0) fun _ => .done false else
  if k = 2 then .ask (.gate .h) (fun _ => 0) fun _ => .done false else
  if k = 3 then .ask (.gate .s) (fun _ => 0) fun _ => .done false else
  if k = 4 then .ask (.gate .t) (fun _ => 0) fun _ => .done false else
  if k = 5 then .ask (.gate .cnot) ![0, 1] fun _ => .done false else
  if k = 6 then .ask (.gate .ccx) ![0, 1, 2] fun _ => .done false else
  if k = 7 then .ask .measure (0 : ℕ) .done else
  if k = 8 then .ask .measure (0 : ℕ) fun z => bif z then .ask (.gate .x) (fun _ => 0) fun _ => .done z else .done z
  else .done false

omit cells in
theorem den_obey (x) (p q r : Fin n → Word) (k : Word) (one lim neg st mk : Fin n → Word) (y : Fin m → Word) :
    ⟦obey (Θ := Θ) M n m T K pos⟧ x (p, q, r, k, one, lim, neg, st, mk, y, ()) = (struck Θ k).map fun z =>
      (p, q, r, k, one, lim, neg, if k = 7 then Function.update st ⟨0, pos⟩ (bitW z) else st, mk, y, ()) := by
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, c, top, A, B, ones, ⟨⟩⟩ := x
  have hit z : ⟦strike (Θ := Θ)⟧ (k, ()) (z, ()) = (struck Θ k).map fun z => (bitW z, ()) := by
    run_proc [strike]
    simp only [struck, apply_ite (ITree.map _)]
    iterate 7 refine ite_congr (propext BitVec.xor_eq_zero_iff) (fun _ => rfl) fun _ => ?_
    exact ite_congr (propext BitVec.xor_eq_zero_iff) (fun _ => congrArg _ (funext fun z => by cases z <;> simp))
      fun _ => rfl
  have same : placement (fun x => if x < 1 then x else if x - 1 < 1 then 1 + (x - 1) else if x - 1 - 1 < 1 then
      2 + (x - 1 - 1) else x - 1 - 1 - 1) 3 3 = _root_.id := by
    funext x
    simp only [placement, id_eq]
    split_ifs <;> omega
  run_proc [obey, hit, Comp.place, same, rename_id, BitVec.xor_eq_zero_iff]
  split <;> simp_all

private theorem locates : Locates (fun w => ∃ p q r k v, w = withSizes K p q r k v)
    (opening M n (n * 3) T K pos) (locate M n (n * 3) T K (compile (Θ := Θ) M stepEx)) (obey M n (n * 3) T K pos) where
  start := by
    rintro ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, c, top, A, B, ones, ⟨⟩⟩ ⟨p, q, r, k, one, lim, neg, st, mk, y, ⟨⟩⟩
    run_proc [opening, den_sizes pos le_rfl]
    exact .done ⟨_, _, _, _, _, rfl⟩
  place := by
    rintro x _ ⟨p, q, r, k, v, rfl⟩
    obtain ⟨_, _, _, _, _, found, aims⟩ := exists_locate (Θ := Θ) (T := T) pos cells x p q r k v
    exact found ▸ .done ⟨⟨_, _, _, _, _, rfl⟩, aims⟩
  act := by
    rintro x _ ⟨p, q, r, k, ⟨st, mk, y, ⟨⟩⟩, rfl⟩
    exact ((Stmt.total ..).of_path fun _ _ path => have ⟨_, _, e⟩ := path_map.1 (den_obey .. ▸ path)
      ⟨_, _, _, _, _, e⟩)

theorem three_le : 3 ≤ K * (n * 3) + K * (n * 3) := by have := limit_bounds pos cells; omega

variable (Θ M n T K) in
/-- `T` orders on new wires, which are then measured. -/
@[expose] def player : WalkStmt Θ M n (n * 3) T K :=
  walk (I := fun w => ∃ p q r k v, w = withSizes K p q r k v) (S₀ := opening M n (n * 3) T K pos)
    (S₁ := locate M n (n * 3) T K (compile M stepEx)) (S₂ := obey M n (n * 3) T K pos) (.s (.s (.s .z)))
    (.s (.s (.s (.s .z)))) (.s (.s .z)) (.s .z) (three_le pos cells) (by exact locates pos cells)
    (closing M n (n * 3) T K cells)

variable (Θ T K μ c) in
omit cells in
/-- The rounds for `k` orders. -/
noncomputable abbrev rounds (k : ℕ) : LoopWords n (n * 3) → Comp Θ (LoopWords n (n * 3)) :=
  walkM (locate M n (n * 3) T K (compile M stepEx)) (obey M n (n * 3) T K pos)
    ((), (), (), (), (), c, μ.top, μ.A, μ.B, fun _ => (1 : Word), ()) k

/-- The rounds carry out the plot. -/
private theorem rounds_eq (h : Good μ g) {P : BinaryTree} (hc : g.Pts c P) (room : g.top + 15 * n + 3 ≤ M) {b k s t top}
    (hb : b ≤ n) (grows : Stream.Grows b P k s t) (tidy : t.Tidy n (limit n (n * 3) K) top) (p q r j y) :
    (rounds Θ T K μ c pos k (withSizes K p q r j (spelt n s, mask n s.length, y, ()))).map (·.2.2.2.2.2.2.2) =
      (t.play Θ (limit n (n * 3) K)).map fun s => (spelt n s, mask n s.length, y, ()) := by
  induction grows generalizing top p q r j with
  | done => rfl
  | @next k s s' o t hs ev long _ ih =>
    obtain ⟨⟨fits, near⟩, later⟩ := tidy
    obtain ⟨p', q', r', found, values, aims⟩ := den_locate (T := T) (y := y) pos cells
      (den_prepare h hc room (hs.trans hb) (ev.mono hb) j 0 0 0 _ _ _) p q r
    have spot i : (if flagWord (o.wires.getD i default) ≠ 0 then limit n (n * 3) K else 0) +
        digits (spelt n (o.wires.getD i default).2.bits) n % limit n (n * 3) K =
          (o.wires.getD i default).place (limit n (n * 3) K) := by
      rw [digits_spelt (List.getD_of_forall fits.small n.two_pow_pos i)]
      obtain ⟨_ | _, _⟩ := o.wires.getD i default <;> rfl
    simp only [spot] at values
    obtain ⟨two, wide⟩ := limit_bounds pos cells
    have inside := (Order.scoped_play (Θ := Θ) (by omega) wide fits near).1
    have played : Comp.place (addresses (withSizes K p' q' r' (number o) (spelt n s', mask n s'.length, y, ())))
        3 (numQubits (Rings K (n * 3))) (struck Θ (number o)) = o.play Θ (limit n (n * 3) K) := by
      have kept {x y a} (hx : a ≠ x) (hy : a ≠ y) : other x y a = a := by simp [other, hx, hy]
      rcases o with _ | ⟨_ | _ | _ | _ | _ | _, ws⟩ | _ | _ <;>
        simp only [struck, number, Order.play, Order.wires, BitVec.reduceEq, reduceIte, Comp.place, rename_ask,
          renameQuery, rename_done] at values ⊢
      case gate.cnot =>
        have first := inside.2.1.ne (by decide : (1 : Fin 2) ≠ 0)
        rw [kept (by exact first) (by exact first)] at values
        congr; funext j; fin_cases j <;> simp [placement, addresses, values]
      case gate.ccx =>
        have first := inside.2.1.ne (by decide : (1 : Fin 3) ≠ 0)
        rw [kept (a := Spot.place _ (ws.getD 1 default)) (by exact first) (by exact first),
          kept (by exact inside.2.1.ne (by decide : (2 : Fin 3) ≠ 0))
          (by exact inside.2.1.ne (by decide : (2 : Fin 3) ≠ 1))] at values
        congr; funext j; fin_cases j <;> simp [placement, addresses, values]
      case fresh => congr <;> [skip; (funext z; cases z)] <;> simp [placement, addresses, values, renameQuery]
      all_goals simp [placement, addresses, values]
    rw [rounds, walkM, found, done_bind, den_obey, aimed, ite_eq_left aims, Plot.play, ITree.map_bind, ITree.map_bind,
      ← played,
      Comp.place, Comp.place, rename_map, ITree.bind_map]
    refine bind_congr_path fun _ z path => (Eq.trans ?_ (ih (o.reads && z) (later _) p' q' r' (number o)))
    have told : (if number o = 7 then Function.update (spelt n s') ⟨0, pos⟩ (bitW z) else spelt n s') =
        spelt n (o.told s' (o.reads && z)) ∧ s'.length = (o.told s' (o.reads && z)).length := by
      rcases o with _ | ⟨_ | _ | _ | _ | _ | _, _⟩ | _ | _ <;> try exact ⟨rfl, rfl⟩
      obtain ⟨_, s', rfl⟩ := List.exists_cons_of_ne_nil (long rfl)
      refine ⟨funext fun ⟨i, _⟩ => ?_, rfl⟩
      cases i <;> simp [number, Order.told, Order.reads]
    rw [told.1, told.2]

omit pos cells in
/-- The qubits in the order in which they are measured at the end: the first cell, then all. -/
abbrev finalReads (m K : ℕ) : List ℕ := List.range m ++ List.range (K * m + K * m)

omit pos cells in
theorem mem_finalReads {q} : q ∈ finalReads m (K + 1) ↔ q < (K + 1) * m + (K + 1) * m := by
  simp only [List.mem_append, List.mem_range, Nat.succ_mul]; omega

omit pos cells in
theorem getD_finalReads {q} {y : ℕ → Bool} (h : q < m) : ((finalReads m K).map y).getD q false = y q := by
  simp [List.getElem?_append_left, h]

omit pos cells in
private theorem forM_measure {σ : Type} (q : Fin m → ℕ) (put : Fin m → Bool → σ → σ) (w : σ) :
    Crypto.forM (fun i w => (.ask .measure (q i) fun b => .done (put i b w) : Comp Θ σ)) w =
      (measureAll Θ (.ofFn q)).map fun l => Fin.foldl m (fun w i => put i (l.getD i false) w) w := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih => simp [forM_succ, List.ofFn_succ, measureAll, ih, Fin.foldl_succ]

omit pos cells in
private theorem place_measureAll {α : Type} (a : ℕ) {ρ : ℕ → ℕ} (h : ∀ x < m, ρ x = a + x) (N) (f : List Bool → α) :
    Comp.place ρ m N ((measureAll Θ (.range m)).map f) = (measureAll Θ (.range' a m)).map f := by
  have renamed (qs : List ℕ) :
      rename (placement ρ m N) (measureAll Θ qs) = measureAll Θ (qs.map (placement ρ m N)) := by
    induction qs <;> simp [measureAll, renameQuery, rename_map, *]
  rw [Comp.place, rename_map, renamed, List.range'_eq_map_range,
    List.map_congr_left fun x hx => (placement_of_lt (List.mem_range.1 hx)).trans (h x (List.mem_range.1 hx))]

omit pos cells in
private theorem den_measureBits (y : Fin m → Word) : ⟦measureBits (Θ := Θ) (n := m)⟧ ((), ()) (y, ()) =
    (measureAll Θ (.range m)).map fun l => (fun i : Fin m => bitW (l.getD i false), ()) := by
  run_proc [measureBits, measureBits.round]
  refine (forM_measure Fin.val (fun i b (w : Ctx.Val [.vec m]) => (Function.update w.1 i (bitW b), w.2)) _).trans ?_
  rw [show List.ofFn Fin.val = List.range m from List.ext_getElem (by simp) (by simp)]
  refine congrArg (ITree.map · _) (funext fun l => Prod.ext (funext fun j => ?_) rfl)
  refine foldl_inv (fun k (w : Ctx.Val [.vec m]) => j < k → w.1 j = bitW (l.getD j false)) nofun
    (fun i w h lt => ?_) j.2
  obtain rfl | ne := eq_or_ne j i
  exacts [Function.update_self .., (Function.update_of_ne ne ..).trans (h (by have := Fin.val_ne_of_ne ne; omega))]

omit pos cells in
private theorem den_skimTape : ⟦skimTape (Θ := Θ) K m⟧ {} () = (measureAll Θ (.range (K * m))).map fun _ => () := by
  have one : ⟦skim (Θ := Θ) m⟧ {} () = (measureAll Θ (.range m)).map fun _ => () := by run_proc [skim, den_measureBits]
  run_proc [skimTape, one]
  have cell (i : ℕ) := place_measureAll (Θ := Θ) (m := m) (i * m) (ρ := fun x => if x < m then i * m + x else x - m)
    (fun _ h => ite_eq_left h) (K * m) fun _ => ()
  simp only [cell, ITree.map_map]
  clear cell
  induction K with
  | zero => simp [measureAll]
  | succ K ih => simp [forM_succ_last, ih, Nat.succ_mul, List.range_add, measureAll_append, ← List.range'_eq_map_range]

omit pos in
private theorem den_closing (x) (a : LoopWords n m) : (⟦closing (Θ := Θ) M n m T K cells⟧ x a).map (·.2.2.2.2.2.2.2) =
    (measureAll Θ (finalReads m K)).map fun l =>
      (a.2.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.2.1, fun i : Fin m => bitW (l.getD i false), ()) := by
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, _, _, _, _, _, ⟨⟩⟩ := x
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩ := a
  run_proc [closing, den_measureBits, den_skimTape]
  rw [place_measureAll 0 (by simp +contextual), place_measureAll 0 (by simp +contextual),
    place_measureAll (K * m) (by simp +contextual), finalReads, List.range_add, ← List.range'_eq_map_range]
  simp only [measureAll_append, ITree.map_bind, ITree.bind_map, ITree.map_map, ← List.range_eq_range']
  refine bind_congr_path fun _ l path => congrArg _ (funext fun _ => congrArg (ITree.map · _) (funext fun _ => ?_))
  have len : l.length = m := by simpa using (all_measureAll.path path).1
  simp [List.getElem?_append_left, len]

theorem den_sample (st mk y) : ⟦sample M n T K (player Θ M n T K pos cells)⟧
    ((), (), (), (), c, μ.top, μ.A, μ.B, fun _ => (1 : Word), ()) (st, mk, y, ()) =
      withQubits (K * (n * 3) + K * (n * 3)) (((rounds Θ T K μ c pos T
        (withSizes K (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 (st, mk, y, ()))).map (·.2.2.2.2.2.2.2)).bind fun a =>
          (measureAll Θ (finalReads (n * 3) K)).map fun l =>
            (a.1, a.2.1, fun i : Fin (n * 3) => bitW (l.getD i false), ())) := by
  have start (x) (w : LoopWords n (n * 3)) : ⟦opening (Θ := Θ) M n (n * 3) T K pos⟧ x w =
      .done (withSizes K w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.2.2.2) := by
    obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, _, _, _, _, _, ⟨⟩⟩ := x
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩ := w
    run_proc [opening, den_sizes pos le_rfl]
  run_proc [sample, player, den_walk, start]
  simp only [← den_closing (M := M) (T := T) cells ((), (), (), (), (), c, μ.top, μ.A, μ.B, fun _ => (1 : Word), ())]
  simp [withQubits, ITree.bind_assoc]
  rfl

/-- For a stream that fits: the plot is played on `2 L` qubits or more, which are then measured. -/
theorem den_sample_of_grows (h : Good μ g) {P : BinaryTree} (hc : g.Pts c P) (room : g.top + 15 * n + 3 ≤ M) {b s t}
    (hb : b ≤ n) (grows : Stream.Grows b P T s t) (tidy : t.Tidy b (K * (n * 3)) 0) :
    let L := limit n (n * 3) K
    3 * n ≤ L ∧ 2 * L ≤ K * (n * 3) + K * (n * 3) ∧ t.Tidy n L 0 ∧
    ⟦sample M n T K (player Θ M n T K pos cells)⟧ ((), (), (), (), c, μ.top, μ.A, μ.B, fun _ => (1 : Word), ())
      (spelt n s, mask n s.length, fun _ => (0 : Word), ()) = withQubits (K * (n * 3) + K * (n * 3))
        (((t.play Θ L).map fun s => (spelt n s, mask n s.length, fun _ : Fin (n * 3) => (0 : Word), ())).bind fun a =>
          (measureAll Θ (finalReads (n * 3) K)).map fun l =>
            (a.1, a.2.1, fun i : Fin (n * 3) => bitW (l.getD i false), ())) := by
  have near : t.Tidy n (limit n (n * 3) K) 0 := tidy.min hb n.two_pow_pos.le
  refine ⟨?_, (limit_bounds pos cells).2, near, by rw [den_sample, rounds_eq pos cells h hc room hb grows near]; rfl⟩
  have := Nat.le_mul_of_pos_left (n * 3) cells
  have := n.lt_two_pow_self
  unfold limit
  omega

end

/-! ## The host -/

private theorem den_thirds (y : Fin (n * 3) → Word) (x : Fin n → Word) :
    ⟦thirds (Θ := Θ) n⟧ { y } { x } = .done { x := fun i => y ⟨i * 3, by omega⟩ } := by
  run_proc [thirds]
  congr 2
  funext i
  congr 1
  exact Fin.ext (by simp; omega)

/-- The first `b` bits of the last state, if it is reported, or else of what was measured on every third wire. -/
@[expose] def answerOf (reports : Bool) (b : ℕ) (x : Ctx.Val [.vec n, .vec n, .vec (n * 3)]) : List Bool :=
  (List.ofFn fun i : Fin n => decide ((if reports then x.1 i else x.2.2.1 ⟨i * 3, by omega⟩) ≠ (0 : Word))).take b

/-- The flag that a tree stands for. -/
@[expose] def raised (v : BinaryTree) : Bool := v ≠ nil

theorem raised_enc (r : Bool) : raised (enc r) = r := by cases r <;> rfl

theorem length_answerOf {r b} (x : Ctx.Val [.vec n, .vec n, .vec (n * 3)]) : (answerOf r b x).length = min b n := by
  simp [answerOf]

/-- The answer that is read off the words is the answer of the stream. -/
theorem answerOf_eq {J : Stream} (hb : J.b ≤ n) (s : List Bool) (mk) (l : List Bool) {y : Spot → Bool}
    (found : ∀ k < J.b, l.getD (3 * k) false = y (false, 3 * k)) :
    answerOf J.reports J.b (spelt n s, mk, fun i : Fin (n * 3) => bitW (l.getD i false), ()) = J.answer s y := by
  unfold answerOf Stream.answer
  cases J.reports <;> refine List.ext_getElem (by simp [Stream.padded, Stream.outs, hb]) fun i hi _ => ?_ <;>
    simp only [List.getElem_take, List.getElem_ofFn, ite_true, Bool.false_eq_true, ite_false, spelt] <;>
    refine (decide_bitW_ne_zero _).trans ?_
  · simpa [Stream.outs, mul_comm] using found i (by simp at hi; omega)
  · simp [Stream.padded]

/-- The host is `sample`, then a function `φ` of the words that it leaves. -/
theorem den_hostWith {S : WalkStmt Θ M n (n * 3) T K} (h : Good μ g) {s : Fin M → Word} {v : BinaryTree}
    (hs : g.Pts s v) (room : g.top + (n + 1) ≤ M) (out : Fin M → Word) :
    ∃ c, ∃ φ : Ctx.Val [.vec n, .vec n, .vec (n * 3)] → (Fin M → Word) × Mem.Val M, g.Pts c v.tl.hd.tl ∧
      ⟦hostWith M n T K S⟧ { s } (out, μ) = (⟦sample M n T K S⟧
        ((), (), (), (), c, μ.top, μ.A, μ.B, fun _ => (1 : Word), ())
        (spelt n v.tl.tl.unbits, mask n v.tl.tl.un, fun _ => (0 : Word), ())).map φ ∧
      ∀ w, ∃ g', Good (φ w).2 g' ∧ g.Ext (n + 1) g' ∧ g'.Pts (φ w).1
        (BinaryTree.bits (answerOf (raised v.tl.hd.hd) v.hd.un w)) := by
  obtain ⟨width, stream, getRequest, hwidth, hstream⟩ := h.get (Θ := Θ) hs
  obtain ⟨getWidth, getStream⟩ := forall_and.1 getRequest
  obtain ⟨marked, _, getParts, hmarked, -⟩ := h.get (Θ := Θ) hstream
  obtain ⟨getMarked, -⟩ := forall_and.1 getParts
  obtain ⟨flag, _, getPair, hflag, -⟩ := h.get (Θ := Θ) hmarked
  obtain ⟨getFlag, -⟩ := forall_and.1 getPair
  obtain ⟨code, getCode, hcode⟩ := h.advance (Θ := Θ) hmarked
  obtain ⟨state, getState, hstate⟩ := h.advance (Θ := Θ) hstream
  choose o m' g' push pushed using fun x => h.pushBits (Θ := Θ) (mask n v.hd.un) x (by omega) out
  let kept (w : Ctx.Val [.vec n, .vec n, .vec (n * 3)]) : Fin n → Word :=
    if v.tl.hd.hd = nil then fun i => w.2.2.1 ⟨i * 3, by omega⟩ else w.1
  refine ⟨code, fun w => (o (kept w), m' (kept w)), hcode, ?_, fun w => ⟨g' (kept w), ?_⟩⟩
  swap
  · have stored := filter_mask _ _ ▸ pushed (kept w)
    by_cases measured : v.tl.hd.hd = nil <;> simpa [kept, measured, raised, answerOf] using stored
  have readFlag := h.test (Θ := Θ) hflag
  have ones : BitVec.allOnes 64 ≠ (0 : Word) := by decide
  have maskWidth := h.toMask (Θ := Θ) (n := n) hwidth
  have maskState := h.toMask (Θ := Θ) (n := n) hstate
  have readState := h.readBits (Θ := Θ) (n := n) hstate
  clear pushed
  unpack μ
  simp only [Mem.Val.top, Mem.Val.A, Mem.Val.B] at *
  by_cases measured : v.tl.hd.hd = nil <;> simp only [measured, ite_true, ite_false] at readFlag <;>
    run_proc [hostWith, getWidth, getStream, getMarked, getFlag, readFlag, getCode, getState, maskWidth, maskState,
      readState, den_thirds, push, kept, measured, ones, ite_true, ite_false]

end QL.Long
