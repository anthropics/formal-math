/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Util.Magnitude
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Ring
import Crypto.Util.ByRecursor

/-! # Polynomials with natural coefficients, as upper bounds that the kernel evaluates -/

namespace Crypto

/-- Polynomials with natural coefficients, in Horner form. -/
public inductive NatPoly : Type where
  | zero
  /-- `c + X * p` -/
  | cons (c : ℕ) (p : NatPoly)

namespace NatPoly

by_recursor
/-- The value at `x`. -/
@[expose] public def eval (x : ℕ) : NatPoly → ℕ
  | zero => 0
  | cons c p => c + x * p.eval x

by_recursor
/-- Combine the coefficients of equal degree. -/
@[expose] public def zip (f : ℕ → ℕ → ℕ) : NatPoly → NatPoly → NatPoly
  | zero, q => q
  | cons a p, q => match q with
    | zero => cons a p
    | cons b q => cons (f a b) (zip f p q)

by_recursor
/-- Apply `f` to each coefficient. -/
@[expose] public def map (f : ℕ → ℕ) : NatPoly → NatPoly
  | zero => zero
  | cons c p => cons (f c) (p.map f)

by_recursor
/-- The product. -/
@[expose] public def mul (q : NatPoly) : NatPoly → NatPoly
  | zero => zero
  | cons c p => zip (· + ·) (q.map (c * ·)) (cons 0 (mul q p))

/-- The polynomial with these coefficients, the constant one first. -/
@[expose] public def ofList (l : List ℕ) : NatPoly := l.foldr cons zero

/-- A constant. -/
@[expose] public def C (c : ℕ) : NatPoly := cons c zero

/-- The variable. -/
@[expose] public def X : NatPoly := cons 0 (C 1)

public instance : Zero NatPoly := ⟨zero⟩
public instance : Add NatPoly := ⟨zip (· + ·)⟩
public instance : Max NatPoly := ⟨zip max⟩
public instance : Mul NatPoly := ⟨mul⟩

/-- The coefficients divided by `k`, rounded up. -/
@[expose] public def div (p : NatPoly) (k : ℕ) : NatPoly := p.map fun c => (c + k - 1) / k

/-- A power. -/
@[expose] public def pow (p : NatPoly) (k : ℕ) : NatPoly := k.rec (C 1) fun _ q => q * p

/-- The first of two upper bounds is an upper bound for the smaller value. -/
public instance : Min NatPoly := ⟨fun p _ => p⟩

/-- As an upper bound, a number is as good as its predecessor. -/
public instance : Magnitude NatPoly := { num := C, short _ := C (2 ^ 64), pred := id, pow, words p := p.div 64 }

/-- The sum of the coefficients is at most `c`, and there are at most `d` of them. -/
@[expose] public noncomputable def under (p : NatPoly) : (c d : ℕ) → Bool :=
  p.rec (fun _ _ => true) fun a _ ih c d => a.ble c && (1 : ℕ).ble d && ih (c - a) (d - 1)

by_recursor
/-- `f p`, with `p` written out up to its coefficients. -/
@[expose] public def force {β : Type} : NatPoly → (NatPoly → β) → β
  | zero, f => f zero
  | cons c p, f => p.force fun q => f (cons c q)

by_recursor
@[expose, inherit_doc force] public def forceAll {β : Type} : List NatPoly → (List NatPoly → β) → β
  | [], f => f []
  | p :: l, f => p.force fun q => forceAll l fun m => f (q :: m)

variable {x a b k : ℕ} {p q : NatPoly}

theorem force_eq {β : Type} (f : NatPoly → β) : p.force f = f p := by induction p generalizing f <;> simp [force, *]

public theorem forceAll_eq {β : Type} (l : List NatPoly) (f : List NatPoly → β) : forceAll l f = f l := by
  induction l generalizing f <;> simp [forceAll, force_eq, *]

@[simp] public theorem eval_zero : eval x 0 = 0 := rfl
@[simp] public theorem eval_C : eval x (C a) = a := rfl
@[simp] public theorem eval_X : eval x X = x := by simp [X, eval]

@[simp] public theorem eval_add : (p + q).eval x = p.eval x + q.eval x := by
  change eval x (zip _ p q) = _
  induction p generalizing q <;> cases q <;> simp [zip, eval, Nat.mul_add, *]; omega

@[simp] public theorem eval_mul : (p * q).eval x = p.eval x * q.eval x := by
  have scale (c) : eval x (p.map (c * ·)) = c * p.eval x := by induction p <;> simp [map, eval, *]; ring
  induction q with
  | zero => rfl
  | cons c q ih => exact eval_add.trans (by rw [scale, eval, eval, show eval x (mul p q) = _ from ih]; ring)

@[simp] public theorem eval_pow : (p.pow k).eval x = p.eval x ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => exact eval_mul.trans (by rw [Nat.pow_succ, ← ih]; rfl)

public theorem le_eval_max : p.eval x ≤ (max p q).eval x ∧ q.eval x ≤ (max p q).eval x := by
  change _ ≤ eval x (zip _ p q) ∧ _ ≤ eval x (zip _ p q)
  induction p generalizing q <;> cases q <;> simp only [zip, eval, Nat.zero_le, le_refl, and_self]
  rename_i ih _ _
  exact ⟨Nat.add_le_add le_sup_left (Nat.mul_le_mul_left _ ih.1), Nat.add_le_add le_sup_right
    (Nat.mul_le_mul_left _ ih.2)⟩

public theorem max_le_eval (h : a ≤ p.eval x) (h' : b ≤ q.eval x) : max a b ≤ (max p q).eval x :=
  Nat.max_le.2 ⟨h.trans le_eval_max.1, h'.trans le_eval_max.2⟩

public theorem le_mul_div (hk : 0 < k) : p.eval x ≤ k * (p.div k).eval x := by
  induction p with
  | zero => exact Nat.zero_le _
  | cons c p ih =>
    have := Nat.div_add_mod (c + k - 1) k; have := Nat.mod_lt (c + k - 1) hk
    have := Nat.mul_le_mul_left x ih
    simp only [div, map, eval, Nat.mul_add, Nat.mul_left_comm k] at *; omega

public theorem div_le (h : a ≤ p.eval x) : a / k ≤ (p.div k).eval x := by
  rcases k.eq_zero_or_pos with rfl | hk
  exacts [by simp, Nat.div_le_of_le_mul (h.trans (le_mul_div hk))]

public theorem eval_le_of_under (hx : 1 ≤ x) (h : p.under a (k + 1)) : p.eval x ≤ a * x ^ k := by
  suffices ∀ {c d}, p.under c d → p.eval x * x ≤ c * x ^ d from
    Nat.le_of_mul_le_mul_right (by rw [Nat.mul_assoc, ← Nat.pow_succ]; exact this h) hx
  clear h
  intro c d h
  induction p generalizing c d with
  | zero => simp [eval]
  | cons a p ih =>
    simp only [under, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨coefficient, degree⟩, rest⟩ := h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one.2 degree
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le coefficient
    have tail : p.eval x * x ≤ c * x ^ d := ih (by simpa [under] using rest)
    calc (a + x * p.eval x) * x = a * x + x * (p.eval x * x) := by ring
      _ ≤ a * x ^ (d + 1) + x * (c * x ^ d) := by gcongr; exact Nat.le_self_pow d.succ_ne_zero x
      _ = (a + c) * x ^ (d + 1) := by ring

end NatPoly

end Crypto
