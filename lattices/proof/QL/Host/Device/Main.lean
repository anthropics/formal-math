/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Oblivious.Round
public import QL.Machine.Static.Tame
public import Crypto.Lang.Program.Surface
import QL.Tactic.Kernel.Le

/-! # The text of the program that runs the tree machine

It is told `Λ = 2 ^ a + 2 ^ b + 2 ^ j + L` with `L < 2 ^ j`, `j < b < a`; it reads `L` words, makes `2 ^ j + L`
rounds and writes as many words. A handler may take time linear in `2 ^ a` and qubits linear in `2 ^ b`. -/

public section

namespace QL.Machine

open Crypto Crypto.Lang

/-! ## The level -/

/-- The number that the program is told. -/
@[expose] def packed (a b j L : ℕ) : ℕ := 2 ^ a + (2 ^ b + (2 ^ j + L))

/-- The value of the leading binary digit. -/
@[expose] def lead (e : LenExpr) : LenExpr := .div (.nextPow2 e) 2

/-- A number without its leading binary digit. -/
@[expose] def rest (e : LenExpr) : LenExpr := .sub e (lead e)

/-- The second size of the device. -/
@[expose] def width : LenExpr := lead (rest .var)

/-- The number of rounds and of words written. -/
@[expose] def mid : LenExpr := rest (rest .var)

/-- The number of words read. -/
@[expose] def low : LenExpr := rest mid

theorem eval_lead_rest {e : LenExpr} {n j x : ℕ} (h : e.eval n = 2 ^ j + x) (hx : x < 2 ^ j) :
    (lead e).eval n = 2 ^ j ∧ (rest e).eval n = x := by
  have : (2 ^ j + x).log2 = j := (Nat.log2_eq_iff (by positivity)).2 ⟨Nat.le_add_right .., by rw [pow_succ]; omega⟩
  simp [lead, rest, LenExpr.eval, h, nextPow2, bitLen, this, pow_succ]

/-- The four numbers can be read off `packed a b j L`. -/
structure Packs (a b j L : ℕ) : Prop where
  low_lt : L < 2 ^ j
  mid_lt : j < b
  width_lt : b < a

namespace Packs

variable {a b j L : ℕ} (h : Packs a b j L)
include h

theorem two_mul_mid : 2 * 2 ^ j ≤ 2 ^ b := pow_succ' 2 j ▸ Nat.pow_le_pow_right two_pos h.mid_lt

theorem two_mul_width : 2 * 2 ^ b ≤ 2 ^ a := pow_succ' 2 b ▸ Nat.pow_le_pow_right two_pos h.width_lt

theorem eval : (lead .var).eval (packed a b j L) = 2 ^ a ∧ width.eval (packed a b j L) = 2 ^ b ∧
    mid.eval (packed a b j L) = 2 ^ j + L ∧ low.eval (packed a b j L) = L := by
  have := h.low_lt
  have := h.two_mul_mid
  have := h.two_mul_width
  have first := eval_lead_rest (e := .var) (n := packed a b j L) rfl (by omega)
  have second := eval_lead_rest first.2 (by omega)
  exact ⟨first.1, second.1, second.2, (eval_lead_rest second.2 h.low_lt).2⟩

theorem packed_lt : packed a b j L < 2 * 2 ^ a := by
  have := h.low_lt
  have := h.two_mul_mid
  have := h.two_mul_width
  unfold packed; omega

end Packs

/-! ## The program -/

variable {Ω Ξ : Type}

/-- The number of rows of the heap. -/
abbrev rows (R : ℕ) : ℕ := R * (400 * R + 480)

/-- The number of rows is computed, then the run is made. -/
@[expose] proc whole {Θ : QSig Ω Ξ} (w L R T K : ℕ)
    (S : Stmt Θ [.nat L, .nat (rows R), .nat R, .nat T, .nat K, .vec L] [.vec R] [.vec w .one])
    (size L R T K) (in x : vec L) (var y : vec R) (wire q : vec w) using Θ :=
  S x y q

/-- The program at the level `Λ`, the stack being written by `e`. -/
@[expose] def mainOf {Θ : ℕ → QSig Ω Ξ} {w : ℕ → ℕ} (N H : Handlers Θ w) (e : ∀ L M, Code (Θ L) M) (Λ : ℕ) :
    Main (Θ (low.eval Λ)) Λ [.vec (w (mid.eval Λ)) .one] (mid.eval Λ) where
  layout := layout%
  body := whole _ (low.eval Λ) (mid.eval Λ) ((lead .var).eval Λ) (width.eval Λ) (body _ _ _ _ _ _ (e ..) (N ..) (H ..))
  result := place% (var y) => y

/-- The test of the kernel for a handler. -/
theorem Tame.handler {Θ : QSig Ω Ξ} {w L M R T K x : ℕ} {S : MainHandler Θ w L M R T K} (hL : L ≤ x) (hM : M ≤ x)
    (hR : R ≤ x) (hx : 1 ≤ x) (h : tame (S.growth ⟨[.X, .X, .X, .C T, .C K], [0, 0, 0, 0, 0, 0, 0, 0]⟩)) : Tame S x :=
  .of_growth hx _ (by simp [*]) (by simp) h

/-! ## The program without handlers -/

theorem tame_bare {Θ : QSig Ω Ξ} {w L M R x : ℕ} (T K : ℕ) (hL : L ≤ x) (hM : M ≤ x) (hR : R ≤ x) (hx : 1 ≤ x) :
    Tame (body (Θ := Θ) w L M R T K (loadUnit M) .skip (.seq .skip .skip)) x :=
  .of_growth hx ⟨[.X, .X, .X, .C T, .C K, 0], [0]⟩ (by simp [*]) (by simp) (by kernel_rfl)

/-- Its text is short and hosts nothing. One test, so that the kernel computes the text once. -/
theorem code_bare {Θ : ℕ → QSig Ω Ξ} {w : ℕ → ℕ} :
    let c := (mainOf (Θ := Θ) (w := w) (fun _ _ _ _ _ => .skip) (fun _ _ _ _ _ => .seq .skip .skip)
      (fun _ => loadUnit) 0).code
    c.overhead ≤ 100000 ∧ c.hostFree := by
  intro c
  have test : (c.overhead.ble 100000 && c.hostFree) = true := by kernel_rfl
  simpa only [Bool.and_eq_true, Nat.ble_eq] using test

end QL.Machine
