/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import QL.Num.Interval.Attr
public import QL.Tactic.Small
import Crypto.Util.ByRecursor
import Mathlib.Algebra.BigOperators.Field
import QL.Num.Real.Error
import QL.Num.Round.Floor

/-! # Midpoint-radius interval arithmetic in fixed point, for evaluation by the kernel

A ball is a midpoint `m` and a radius `r` in units of `1 / U`, or the whole line. -/

public section

namespace QL.Interval

open Crypto Finset

/-- The reciprocal of the unit, a little above `2^128`; not a power of two, so that the kernel's hash codes of the
numbers differ. -/
@[expose] def U : ℕ := 340282366920938463474775322251091409941

theorem le_U : (2 : ℝ) ^ 128 ≤ U := by norm_num [U]

theorem U_le : (U : ℝ) ≤ 2 ^ 129 := by norm_num [U]

theorem U_pos : (0 : ℝ) < U := le_U.trans_lt' (by positivity)

/-- A ball. -/
inductive Ball
  | top
  | mk (m : ℤ) (r : ℕ)

namespace Ball

instance : Inhabited Ball := ⟨top⟩

/-- `x` lies in the ball. -/
@[expose] def Mem : Ball → ℝ → Prop
  | top, _ => True
  | mk m r, x => |x * U - m| ≤ r

instance : Membership ℝ Ball := ⟨Mem⟩

theorem mem_mk {x : ℝ} {m : ℤ} {r : ℕ} : x ∈ mk m r ↔ |x * U - m| ≤ r := .rfl

/-- The largest modulus of a point of a ball. -/
theorem abs_mul_le {x : ℝ} {m : ℤ} {r : ℕ} (h : |x * U - m| ≤ r) : |x| * U ≤ |(m : ℝ)| + r := by
  linarith [abs_sub_abs_le_abs_sub (x * U) m, show |x * U| = |x| * U by rw [abs_mul, abs_of_pos U_pos]]

theorem abs_mul_le_of_ble {x : ℝ} {m : ℤ} {r c : ℕ} (h : |x * U - m| ≤ r) (test : (m.natAbs + r).ble c) : |x| * U ≤ c :=
  (abs_mul_le h).trans (by simpa [Nat.cast_natAbs] using (Nat.cast_le (α := ℝ)).2 (Nat.le_of_ble_eq_true test))

/-- `mk m r` with both numbers evaluated. -/
@[expose] def force (m : ℤ) (r : ℕ) : Ball := strictInt m fun m => strict r (mk m)

@[simp] theorem force_eq (m : ℤ) (r : ℕ) : force m r = mk m r := by simp [force]

/-- A function of the midpoint and the radius. At the whole line an operation gives the whole line, a test fails. -/
@[expose] def on {β : Type} [Inhabited β] (a : Ball) (f : ℤ → ℕ → β) : β := Ball.casesOn a default f

variable {a b : Ball} {x y : ℝ}

theorem mem_on {f : ℤ → ℕ → Ball} (ha : x ∈ a) (h : ∀ (m : ℤ) (r : ℕ), |x * U - m| ≤ r → y ∈ f m r) : y ∈ a.on f := by
  cases a with
  | top => trivial
  | mk m r => exact h m r ha

theorem of_on {f : ℤ → ℕ → Bool} (h : a.on f = true) : ∃ m r, a = mk m r ∧ f m r = true := by
  cases a with
  | top => cases h
  | mk m r => exact ⟨m, r, rfl, h⟩

theorem mem_congr (ha : x ∈ a) (h : x = y) : y ∈ a := h ▸ ha

/-- An operation on balls of positive numbers. -/
@[expose] def onPos (a : Ball) (f : ℕ → ℕ → Ball) : Ball :=
  a.on fun m r => Int.casesOn m (fun n => bif r.blt n then f n r else top) fun _ => top

theorem mem_onPos {f : ℕ → ℕ → Ball} (ha : x ∈ a)
    (h : ∀ n r : ℕ, r < n → 0 < x → x ∈ mk (.ofNat n) r → y ∈ f n r) : y ∈ a.onPos f := mem_on ha fun m r near => by
  rcases m with n | n
  swap
  · trivial
  show _ ∈ cond _ _ _
  cases test : r.blt n
  · trivial
  have lt : r < n := by simpa using test
  refine h n r lt ((mul_pos_iff_of_pos_right U_pos).1 ?_) near
  have : (r : ℝ) < (Int.ofNat n : ℤ) := by simpa using lt
  linarith [(abs_le.1 near).1]

/-- The ball with the midpoint `m / n` and the radius `s / d`, both rounded. -/
@[expose] def quot (m : ℤ) (n s d : ℕ) : Ball := force (m.ediv (.ofNat n)) ((s.div d).add 2)

theorem mem_quot {m : ℤ} {n s d : ℕ} (h : |x * U - m / n| ≤ s / d) : x ∈ quot m n s d := by
  have radius : (s / d : ℝ) < (s.div d : ℕ) + 1 := (Nat.cast_div_bounds s d).2
  have midpoint : |(m / n : ℝ) - (m.ediv (.ofNat n) : ℤ)| ≤ 1 := abs_div_sub_ediv_le m n
  rw [quot, force_eq, mem_mk, Nat.add_eq, Nat.cast_add, Nat.cast_two]
  linarith [abs_sub_le (x * U) (m / n) (m.ediv (.ofNat n) : ℤ)]

/-- The ball of a natural number. -/
@[expose] def ofNat (n : ℕ) : Ball := force (.ofNat (n.mul U)) 0

theorem mem_ofNat (n : ℕ) : (n : ℝ) ∈ ofNat n := by simp [ofNat, mem_mk]

/-- `0`. -/
@[expose] def zero : Ball := mk 0 0

theorem mem_zero : (0 : ℝ) ∈ zero := by simp [zero, mem_mk]

/-- `1`. -/
@[expose] def one : Ball := mk (.ofNat U) 0

theorem mem_one : (1 : ℝ) ∈ one := by simp [one, mem_mk]

/-- `n / d`. -/
@[expose] def ofFrac (n d : ℕ) : Ball := quot (.ofNat (n.mul U)) d 0 1

theorem mem_ofFrac (n d : ℕ) : (n / d : ℝ) ∈ ofFrac n d := mem_quot (by simp [div_mul_eq_mul_div])

/-- The ball of a rational number. -/
@[expose] def ofRat (q : ℚ) : Ball := quot (q.num.mul (.ofNat U)) q.den 0 1

@[enclosure] theorem mem_ofRat (q : ℚ) : (q : ℝ) ∈ ofRat q := mem_quot (by simp [Rat.cast_def, div_mul_eq_mul_div])

/-- The sum. -/
@[expose] def add (a b : Ball) : Ball := a.on fun m r => b.on fun m' r' => force (m.add m') (r.add r')

@[enclosure]
theorem mem_add (ha : x ∈ a) (hb : y ∈ b) : x + y ∈ a.add b := mem_on ha fun m r h => mem_on hb fun m' r' h' => by
  simp only [force_eq, mem_mk, Int.add_def, Nat.add_eq]; push_cast
  exact (show (x * U - m) + (y * U - m') = (x + y) * U - (m + m') by ring) ▸ (abs_add_le _ _).trans (add_le_add h h')

/-- The negative. -/
@[expose] def neg (a : Ball) : Ball := a.on fun m r => force m.neg r

@[enclosure] theorem mem_neg (ha : x ∈ a) : -x ∈ a.neg := mem_on ha fun m r h => by
  simp only [force_eq, mem_mk, show m.neg = -m from rfl]; push_cast
  exact (show -(x * U - m) = -x * U - -m by ring) ▸ (abs_neg _).trans_le h

/-- The difference. -/
@[expose] def sub (a b : Ball) : Ball := a.add b.neg

@[enclosure] theorem mem_sub (ha : x ∈ a) (hb : y ∈ b) : x - y ∈ a.sub b := sub_eq_add_neg x y ▸ mem_add ha (mem_neg hb)

/-- The product. -/
@[expose] def mul (a b : Ball) : Ball := a.on fun m r => b.on fun m' r' =>
  quot (m.mul m') U (((m.natAbs.add r).mul r').add (m'.natAbs.mul r)) U

@[enclosure]
theorem mem_mul (ha : x ∈ a) (hb : y ∈ b) : x * y ∈ a.mul b := mem_on ha fun m r h => mem_on hb fun m' r' h' => by
  have hU := U_pos
  have size : |x * U| ≤ |(m : ℝ)| + r := (abs_mul ..).trans_le (abs_of_pos hU ▸ abs_mul_le h :)
  refine mem_quot ?_
  simp only [Int.mul_def, Nat.add_eq, Nat.mul_eq]
  rw [show x * y * U - (m * m' : ℤ) / U = (y * U * (x * U) - m' * m) / U by push_cast; field_simp, abs_div,
    abs_of_pos hU]
  gcongr
  exact (norm_mul_sub_mul_le (R := ℝ) h' h le_rfl size).trans_eq (by simp [Nat.cast_natAbs]; ring)

/-- The product with a natural number. -/
@[expose] def mulNat (a : Ball) (n : ℕ) : Ball := a.on fun m r => force (m.mul (.ofNat n)) (r.mul n)

theorem mem_mulNat (ha : x ∈ a) (n : ℕ) : x * n ∈ a.mulNat n := mem_on ha fun m r h => by
  simp only [force_eq, mem_mk, Int.mul_def, Nat.mul_eq, Int.ofNat_eq_natCast]; push_cast
  rw [show x * n * U - m * n = (x * U - m) * n by ring, abs_mul, Nat.abs_cast]
  gcongr

/-- The quotient by a natural number. -/
@[expose] def divNat (a : Ball) (n : ℕ) : Ball := bif n.beq 1 then a else a.on fun m r => quot m n r n

theorem mem_divNat (ha : x ∈ a) (n : ℕ) : x / n ∈ a.divNat n := by
  unfold divNat
  cases one : n.beq 1
  · refine mem_on ha fun m r h => mem_quot ?_
    rw [show x / n * U - m / n = (x * U - m) / n by ring, abs_div, Nat.abs_cast]
    gcongr
  · simpa [Nat.eq_of_beq_eq_true one] using ha

/-- The radius grows by `e` units. -/
@[expose] def widen (a : Ball) (e : ℕ) : Ball := a.on fun m r => force m (r.add e)

theorem mem_widen (ha : x ∈ a) {e : ℕ} (h : |y - x| * U ≤ e) : y ∈ a.widen e := mem_on ha fun m r h' => by
  simp only [force_eq, mem_mk, Nat.add_eq]; push_cast
  have : |y * U - x * U| = |y - x| * U := by rw [← sub_mul, abs_mul, abs_of_pos U_pos]
  linarith [abs_sub_le (y * U) (x * U) m]

/-- The inverse of a ball of positive numbers. -/
@[expose] def inv (a : Ball) : Ball :=
  a.onPos fun n r => quot (.ofNat (U.mul U)) n ((U.mul U).mul r) (n.mul (n.sub r))

@[enclosure] theorem mem_inv (ha : x ∈ a) : x⁻¹ ∈ a.inv := mem_onPos ha fun n r lt pos near => mem_quot <| by
  have hU := U_pos
  have hn : (0 : ℝ) < n := mod_cast lt.pos
  have low : (n : ℝ) - r ≤ x * U := by linarith [(abs_le.1 (show |x * U - n| ≤ r from near)).1]
  have error : |1 / (x * U) - (n : ℝ)⁻¹| ≤ (0 + |(n : ℝ)⁻¹| * r) / (n - r) :=
    norm_div_sub_le (F := ℝ) (by simp [hn.ne']) near (sub_pos.2 (mod_cast lt)) (low.trans (le_abs_self _))
  simp only [Nat.mul_eq, Nat.sub_eq, Int.ofNat_eq_natCast]
  push_cast [lt.le]
  rw [show x⁻¹ * U - U * U / n = U * U * (1 / (x * U) - (n : ℝ)⁻¹) by field, abs_mul, abs_of_pos (mul_pos hU hU)]
  exact (mul_le_mul_of_nonneg_left error (by positivity)).trans_eq (by rw [abs_of_pos (inv_pos.2 hn)]; field)

/-- The quotient. -/
@[expose] def div (a b : Ball) : Ball := a.mul b.inv

@[enclosure]
theorem mem_div (ha : x ∈ a) (hb : y ∈ b) : x / y ∈ a.div b := div_eq_mul_inv x y ▸ mem_mul ha (mem_inv hb)

/-- All points of `a` are smaller than all points of `b`. -/
@[expose] def lt (a b : Ball) : Bool := a.on fun m r => b.on fun m' r' => decide (m.add (.ofNat (r.add r')) < m')

theorem lt_of_lt (ha : x ∈ a) (hb : y ∈ b) (h : a.lt b = true) : x < y := by
  obtain ⟨m, r, rfl, second⟩ := of_on h
  obtain ⟨m', r', rfl, h⟩ := of_on second
  have h' : ((m + (r + r' : ℕ) : ℤ) : ℝ) < m' := by exact_mod_cast of_decide_eq_true h
  push_cast at h'
  exact lt_of_mul_lt_mul_right (by linarith [(abs_le.1 (mem_mk.1 ha)).2, (abs_le.1 (mem_mk.1 hb)).1]) U_pos.le

by_recursor
/-- `f (n-1)`, then `f (n-2)`, …, `f 0`. -/
@[expose] def iter : ℕ → (ℕ → Ball → Ball) → Ball → Ball
  | 0, _, a => a
  | i + 1, f, a => (f i a).on fun m r => iter i f (mk m r)

theorem mem_iter {n : ℕ} {f : ℕ → Ball → Ball} (s : ℕ → ℝ) (h : ∀ i < n, ∀ b, s (i + 1) ∈ b → s i ∈ f i b)
    (ha : s n ∈ a) : s 0 ∈ iter n f a := by
  induction n generalizing a with
  | zero => exact ha
  | succ n ih => exact mem_on (h n n.lt_succ_self a ha) fun m r h' => ih (fun i hi => h i (by omega)) h'

/-- `∑_(k<n) c_k y^k / (d_0 ⋯ d_(k-1))` by Horner's rule. -/
@[expose] def horner (n : ℕ) (y : Ball) (c : ℕ → Ball) (d : ℕ → ℕ) : Ball :=
  iter n (fun i a => (c i).add ((y.mul a).divNat (d i))) zero

theorem mem_horner {n : ℕ} {c : ℕ → Ball} {d : ℕ → ℕ} {t : ℕ → ℝ} (hy : y ∈ b) (h : ∀ i < n, t i ∈ c i) :
    ∑ k ∈ range n, t k * y ^ k / ∏ i ∈ range k, (d i : ℝ) ∈ horner n b c d := by
  have := mem_iter (n := n) (f := fun i a => (c i).add ((b.mul a).divNat (d i))) (a := zero)
    (fun j => ∑ k ∈ Ico j n, t k * y ^ (k - j) / ∏ i ∈ Ico j k, (d i : ℝ)) (fun j hj a ha => ?_)
    (by simpa using mem_zero)
  · simpa only [horner, ← range_eq_Ico, Nat.sub_zero] using this
  refine mem_congr (mem_add (h j hj) (mem_divNat (mem_mul hy ha) _)) ?_
  rw [sum_eq_sum_Ico_succ_bot hj, mul_sum, sum_div]
  congr 1
  · simp
  refine sum_congr rfl fun k hk => ?_
  have hk := (mem_Ico.1 hk).1
  rw [prod_eq_prod_Ico_succ_bot hk, show k - j = k - (j + 1) + 1 by omega]
  ring

/-- `a^(2^k)`. -/
@[expose] def sqIter (k : ℕ) (a : Ball) : Ball := iter k (fun _ a => a.mul a) a

theorem mem_sqIter (ha : x ∈ a) (k : ℕ) : x ^ 2 ^ k ∈ sqIter k a := by
  have := mem_iter (n := k) (f := fun _ a => a.mul a) (a := a) (fun j => x ^ 2 ^ (k - j)) (fun j hj a ha => ?_)
    (by simpa using ha)
  · simpa [sqIter] using this
  exact mem_congr (mem_mul ha ha) (by rw [show k - j = k - (j + 1) + 1 by omega]; ring)

/-- The first ball is contained in the second. -/
@[expose] def within (a b : Ball) : Bool := a.on fun m r => b.on fun m' r' => ((m.sub m').natAbs.add r).ble r'

theorem mem_of_within (ha : x ∈ a) (h : a.within b = true) : x ∈ b := by
  obtain ⟨m, r, rfl, second⟩ := of_on h
  obtain ⟨m', r', rfl, h⟩ := of_on second
  have h' : (((m - m').natAbs + r : ℕ) : ℝ) ≤ r' := by exact_mod_cast Nat.le_of_ble_eq_true h
  push_cast [Nat.cast_natAbs] at h'
  exact mem_mk.2 (by linarith [abs_sub_le (x * U) m m', mem_mk.1 ha])

theorem mem_of_isRat {n : ℤ} {d : ℕ} (h : Mathlib.Meta.NormNum.IsRat x n d) : x ∈ ofRat (mkRat n d) :=
  mem_congr (mem_ofRat _) (by rw [h.to_raw_eq, Rat.rawCast, Rat.cast_mkRat_of_ne_zero _ (mod_cast h.den_nz)])

end Ball

end QL.Interval
