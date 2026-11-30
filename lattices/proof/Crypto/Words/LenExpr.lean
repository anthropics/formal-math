/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Util.Magnitude
public import CryptoDefs.Foundations
import Crypto.Util.ByRecursor

/-! # Length expressions: numbers of words, substitution, bounds on the subexpressions -/

namespace Crypto.LenExpr

open Magnitude

/-- The number of words that hold `e` bits. -/
public abbrev words (e : LenExpr) : LenExpr := .div (.add e (.const 63)) 64

/-- `e` with the level variable replaced by `d`: `e` read at level `d`. -/
@[expose] public def subst : LenExpr → LenExpr → LenExpr
  | .const k, _ => .const k
  | .var, d => d
  | .add a b, d => .add (subst a d) (subst b d)
  | .mul a b, d => .mul (subst a d) (subst b d)
  | .sub a b, d => .sub (subst a d) (subst b d)
  | .div a k, d => .div (subst a d) k
  | .pow a k, d => .pow (subst a d) k
  | .log2 a, d => .log2 (subst a d)
  | .nextPow2 a, d => .nextPow2 (subst a d)

/-- The value of a substitution: evaluate the inner expression first. -/
@[simp] public theorem eval_subst (d : LenExpr) (n : ℕ) : (e : LenExpr) → (e.subst d).eval n = e.eval (d.eval n)
  | .const _ | .var => rfl
  | .add a b | .mul a b | .sub a b => by simp only [subst, eval, eval_subst d n a, eval_subst d n b]
  | .div a _ | .pow a _ | .log2 a | .nextPow2 a => by simp only [subst, eval, eval_subst d n a]

by_recursor
/-- An upper bound on the values of all subexpressions, monotone in the level. -/
@[expose] public def peak {α : Type} [Add α] [Mul α] [Max α] [Magnitude α] (n : α) : LenExpr → α
  | const k => num k
  | var => n
  | add a b => a.peak n + b.peak n
  | mul a b => max (a.peak n * b.peak n) (max (a.peak n) (b.peak n))
  | sub a b => max (a.peak n) (b.peak n)
  | div a k => max (a.peak n) (num k)
  | log2 a => a.peak n
  | pow a k => max (Magnitude.pow (max (a.peak n) (num 1)) k) (a.peak n)
  | nextPow2 a => num 2 * a.peak n + num 2

by_recursor
/-- A bound for the values of all subexpressions at the level `n`. -/
@[expose] public def reach (n : ℕ) : LenExpr → ℕ
  | const k => k
  | var => n
  | add a b => max (a.eval n + b.eval n) (max (a.reach n) (b.reach n))
  | mul a b => max (a.eval n * b.eval n) (max (a.reach n) (b.reach n))
  | sub a b => max (a.reach n) (b.reach n)
  | div a k => max (a.reach n) k
  | log2 a => a.reach n
  | pow a k => max (max (a.eval n) 1 ^ k) (a.reach n)
  | nextPow2 a => max (Crypto.nextPow2 (a.eval n)) (a.reach n)

public theorem peak_mono {n N : ℕ} (e : LenExpr) (h : n ≤ N) : e.peak n ≤ e.peak N := by
  induction e <;> simp only [peak, num_nat, pow_nat] <;> gcongr

public theorem eval_le_peak (e : LenExpr) (n : ℕ) : e.eval n ≤ e.peak n := by
  induction e with
  | const | var => rfl
  | add _ _ ha hb => exact Nat.add_le_add ha hb
  | mul _ _ ha hb => exact (Nat.mul_le_mul ha hb).trans (le_max_left ..)
  | sub _ _ ha => exact (Nat.sub_le ..).trans (ha.trans (le_max_left ..))
  | div _ _ ha => exact (Nat.div_le_self ..).trans (ha.trans (le_max_left ..))
  | pow _ _ ha => exact (Nat.pow_le_pow_left (ha.trans (le_max_left ..)) _).trans (le_max_left ..)
  | log2 _ ha => exact (Nat.log2_le_self _).trans ha
  | nextPow2 a ha =>
    rcases Nat.eq_zero_or_pos (a.eval n) with h | h
    · simp [eval, peak, h, Crypto.nextPow2, bitLen]
    · have := Nat.log2_self_le h.ne'
      simp only [eval, peak, num_nat, Crypto.nextPow2, bitLen, Nat.pow_succ]; omega

public theorem reach_le_peak (e : LenExpr) (n : ℕ) : e.reach n ≤ e.peak n := by
  induction e with
  | const | var => rfl
  | add a b ha hb => exact max_le ((add a b).eval_le_peak n) (max_le (le_add_right ha) (le_add_left hb))
  | mul a b ha hb => exact max_le ((mul a b).eval_le_peak n) (le_max_of_le_right (max_le_max ha hb))
  | sub _ _ ha hb => exact max_le_max ha hb
  | div _ _ ha => exact max_le_max ha le_rfl
  | log2 _ ha => exact ha
  | pow a k ha => exact max_le_max (Nat.pow_le_pow_left (max_le_max (a.eval_le_peak n) le_rfl) _) ha
  | nextPow2 a ha => exact max_le ((nextPow2 a).eval_le_peak n) (ha.trans (by simp only [peak, num_nat]; omega))

end Crypto.LenExpr
