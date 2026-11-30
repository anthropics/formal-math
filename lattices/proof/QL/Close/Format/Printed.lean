/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Bound.Quasi
import Mathlib.Algebra.Order.Monoid.Prod
import QL.Num.Logs.Basic
public import QLStatement.Base.Tie.Gauss.Oracle
public import QL.Poly.Sizes.Two

/-! # From polynomial bounds to the bounds `(m β) ^ C` and `2 ^ (C ln² 2N) (m β) ^ C` -/

public section

namespace QL

open Real

private theorem two_pow_le_of_large {s y : ℕ} (hs : 0 < s) (large : 2 ^ s ≤ y) (k : ℕ) : 2 ^ k ≤ y ^ (k / s + 1) :=
  ((Nat.pow_le_pow_right two_pos (Nat.lt_mul_div_succ k hs).le).trans_eq (pow_mul ..)).trans
    (Nat.pow_le_pow_left large _)

/-- The exponent of a bound when all sizes are at least `2 ^ s`: the constant factor costs only a part `1 / s`. -/
theorem PBd.exists_le_pow_of_large {Γ : Ctx} {n : Γ.ι → ℕ} (h : PBd Γ n) {s : ℕ} (hs : 0 < s)
    (large : ∀ i, 2 ^ s ≤ Γ.sz i) : ∃ᵈ d : ℕ, ∀ i, n i ≤ Γ.sz i ^ d := by
  obtain ⟨d, h⟩ := h.exists_lt
  refine ⟨(d.1 + d.2) / s + 1 + d.2, fun i => (h i).le.trans ?_⟩
  have pos : 1 ≤ Γ.sz i := Nat.one_le_two_pow.trans (large i)
  calc 2 ^ d.1 * (Γ.sz i + 1) ^ d.2 ≤ 2 ^ d.1 * (2 * Γ.sz i) ^ d.2 := by gcongr; omega
    _ = 2 ^ (d.1 + d.2) * Γ.sz i ^ d.2 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (two_pow_le_of_large hs (large i) _)).trans_eq (pow_add ..).symm

/-- The exponents of a bound in the two parts of the size; the first part is at least `2 ^ s` and pays for the constant
factor. -/
theorem PBd.exists_pow_mul_pow {ι : Type} {inp : ι → BinaryTree} {x y n : ι → ℕ} (h : PBd (.two ι inp x y) n) {s : ℕ}
    (hs : 0 < s) (large : ∀ i, 2 ^ s ≤ x i) (pos : ∀ i, 0 < y i) :
    ∃ᵈ (a : ℕ) (b : ℕ), ∀ i, n i ≤ x i ^ a * y i ^ b := by
  obtain ⟨⟨c, a, b⟩, h⟩ := h.exists_two
  refine ⟨(c + a + b) / s + 1 + a, b, fun i => (h i).le.trans ?_⟩
  have := pos i
  have : 1 ≤ x i := Nat.one_le_two_pow.trans (large i)
  calc 2 ^ c * ((x i + 1) ^ a * (y i + 1) ^ b) ≤ 2 ^ c * ((2 * x i) ^ a * (2 * y i) ^ b) := by gcongr <;> omega
    _ = 2 ^ (c + a + b) * (x i ^ a * y i ^ b) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (two_pow_le_of_large hs (large i) _)).trans_eq (by ring)

/-- One exponent for the product of the two parts, which is at least `2 ^ s` and pays the constant factor. -/
theorem PBd.exists_mul_pow {ι : Type} {inp : ι → BinaryTree} {x y n : ι → ℕ} (h : PBd (.two ι inp x y) n) {s : ℕ}
    (hs : 0 < s) (large : ∀ i, 2 ^ s ≤ x i * y i) : ∃ᵈ C : ℕ, ∀ i, n i ≤ (x i * y i) ^ C := by
  obtain ⟨⟨c, a, b⟩, h⟩ := h.exists_two
  refine ⟨(c + a + b) / s + 1 + Max.max a b, fun i => (h i).le.trans ?_⟩
  obtain ⟨hx, hy⟩ : 0 < x i ∧ 0 < y i := CanonicallyOrderedAdd.mul_pos.1 (s.two_pow_pos.trans_le (large i))
  logs [two_pow_le_of_large hs (large i) (c + a + b), x i + 1 ≤ 2 * x i, y i + 1 ≤ 2 * y i, le_max_left a b,
    le_max_right a b]

/-- The exponent of a bound when all sizes are at least two. -/
theorem PBd.exists_le_pow {Γ : Ctx} {n : Γ.ι → ℕ} (h : PBd Γ n) (h₂ : ∀ i, 2 ≤ Γ.sz i) :
    ∃ᵈ d : ℕ, ∀ i, n i ≤ Γ.sz i ^ d := h.exists_le_pow_of_large one_pos h₂

/-- The exponents in the bounds for the steps, the bit lengths of calls and output, the space, and the bit lengths of
the calls in the sense of P01 Definition C.2. Paper 1 takes one constant. -/
structure Expo (α : Type) : Type where
  (steps calls out space bits : α)
  deriving @[expose] Inhabited

namespace Expo

/-- One constant for all bounds. -/
abbrev all {α : Type} (C : α) : Expo α := ⟨C, C, C, C, C⟩

instance {α : Type} [Preorder α] : Preorder (Expo α) where
  le e e' := e.steps ≤ e'.steps ∧ e.calls ≤ e'.calls ∧ e.out ≤ e'.out ∧ e.space ≤ e'.space ∧ e.bits ≤ e'.bits
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ := fun ⟨steps, calls, out, space, bits⟩ ⟨steps', calls', out', space', bits'⟩ =>
    ⟨steps.trans steps', calls.trans calls', out.trans out', space.trans space', bits.trans bits'⟩

/-- A constant that serves for all bounds. -/
@[expose] def sum {α : Type} [Add α] (e : Expo α) : α := e.steps + e.calls + e.out + e.space + e.bits

theorem le_all {α : Type} [AddCommMonoid α] [PartialOrder α] [CanonicallyOrderedAdd α] {e : Expo α} {C : α}
    (h : e.sum ≤ C) : e ≤ all C :=
  have four : e.steps + e.calls + e.out + e.space ≤ C := le_self_add.trans h
  have three : e.steps + e.calls + e.out ≤ C := le_self_add.trans four
  have two : e.steps + e.calls ≤ C := le_self_add.trans three
  ⟨le_self_add.trans two, le_add_self.trans two, le_add_self.trans three, le_add_self.trans four, le_add_self.trans h⟩

theorem le_all_pair {e : Expo (ℕ × ℕ)} {C : ℕ} (h : e.sum.1 + e.sum.2 ≤ C) : e ≤ all (C, C) :=
  le_all ⟨le_self_add.trans h, le_add_self.trans h⟩

end Expo

/-- The bound `m ^ i β ^ j`; paper 1 takes `i = j`. -/
abbrev powers (m β : ℕ) (p : ℕ × ℕ) : ℕ := m ^ p.1 * β ^ p.2

theorem powers_mono {m m' β β' : ℕ} {p p' : ℕ × ℕ} (pos : 0 < m') (pos' : 0 < β') (hm : m ≤ m') (hβ : β ≤ β')
    (h : p ≤ p') : powers m β p ≤ powers m' β' p' :=
  Nat.mul_le_mul ((Nat.pow_le_pow_left hm _).trans (Nat.pow_le_pow_right pos h.1))
    ((Nat.pow_le_pow_left hβ _).trans (Nat.pow_le_pow_right pos' h.2))

theorem PBd.powers {Γ : Ctx} {m β : Γ.ι → ℕ} (hm : PBd Γ m) (hβ : PBd Γ β) (p : ℕ × ℕ) :
    PBd Γ fun i => powers (m i) (β i) p := (hm.pow p.1).mul (hβ.pow p.2)

/-- The call is made on a sampling instance of positive dimension at most `D` and of at most `K` bits, or it asks for at
most `K` random bits. -/
@[expose] def OnInstanceOf (D K : ℕ) : SamplingAndCoins.Query → Prop :=
  Sum.elim (fun I => I.Valid ∧ 1 ≤ I.D ∧ I.D ≤ D ∧ leafCount I ≤ K) fun n : ℕ => n ≤ K

theorem OnInstanceOf.mono {D D' K K' : ℕ} (h : D ≤ D') (h' : K ≤ K') :
    ∀ q, OnInstanceOf D K q → OnInstanceOf D' K' q
  | .inl _, hq => ⟨hq.1, hq.2.1, hq.2.2.1.trans h, hq.2.2.2.trans h'⟩
  | .inr _, hq => le_trans hq h'

theorem onInstanceOf_of_size {D K : ℕ} : ∀ q, OnInstance D q → (InterfaceCode.q q).size ≤ K → OnInstanceOf D K q
  | .inl _, ⟨a, b, c⟩, h => ⟨a, b, c, (Nat.le_add_left ..).trans h⟩
  | .inr n, _, h => (Nat.le_succ n).trans ((BinaryTree.size_ofUnary n).ge.trans ((Nat.le_add_left ..).trans h))

theorem OnInstanceOf.onInstance {D K : ℕ} : ∀ q, OnInstanceOf D K q → OnInstance D q
  | .inl _, ⟨a, b, c, _⟩ => ⟨a, b, c⟩
  | .inr _, _ => trivial

theorem OnInstanceOf.size_le {D K : ℕ} : ∀ q, OnInstanceOf D K q → (InterfaceCode.q q).size ≤ K + 3
  | .inl I, h => by
    have : leafCount I ≤ K := h.2.2.2
    change 1 + leafCount I ≤ _
    omega
  | .inr n, h => by
    have : @LE.le ℕ _ n K := h
    change 2 + (BinaryTree.ofUnary n).size ≤ _
    rw [BinaryTree.size_ofUnary]
    omega

/-- The factor `2 ^ (C ln² 2N)`. -/
@[expose] noncomputable def quasiR (C N : ℕ) : ENNReal := .ofReal (2 ^ (C * log (2 * N) ^ 2))

theorem one_le_quasiR {C N : ℕ} : 1 ≤ quasiR C N :=
  ENNReal.one_le_ofReal.2 (one_le_rpow one_le_two (by positivity))

theorem quasiR_mono_left {C C' N : ℕ} (h : C ≤ C') : quasiR C N ≤ quasiR C' N :=
  ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_exponent_le one_le_two (by gcongr))

theorem quasiR_mono_right {C N N' : ℕ} (h₁ : 1 ≤ N) (h : N ≤ N') : quasiR C N ≤ quasiR C N' :=
  ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_exponent_le one_le_two (by gcongr; logs))

theorem quasiR_le {n : ℕ} (hn : 1 ≤ n) (C : ℕ) : quasiR C n ≤ (quasi n ^ C : ℕ) := by
  have digits : log (2 * n) ^ 2 ≤ (n.size + 1) ^ 2 := by gcongr <;> logs
  rw [quasiR, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by logs [quasi])

private theorem log_two_mul_two_pow (a : ℕ) : log (2 * (2 ^ a : ℕ)) ^ 2 = log 2 ^ 2 * ((a + 1) ^ 2 : ℕ) := by
  push_cast
  rw [← pow_succ', log_pow]
  push_cast
  ring

/-- For `n = 2 ^ a` the factor is at most a power of `2 ^ (log₂² 2n)`, as `ln² 2 < 1/2`. -/
theorem quasiR_two_pow_le (C a : ℕ) : quasiR C (2 ^ a) ≤ ((2 ^ (a + 1) ^ 2) ^ (C / 2 + 1) : ℕ) := by
  rw [quasiR, log_two_mul_two_pow, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by logs [log 2 ^ 2 ≤ 1 / 2, C * log 2 ^ 2 ≤ (C / 2 + 1 : ℕ)])

/-- From a power of `2 ^ (log₂² 2n) · m · β` to the bound with `ln² 2n`, as `ln² 2 > 10/21`. -/
theorem quasi_mul_pow_le {a m m' β d : ℕ} {C : ℝ} (hm : m ≤ m') (h : 1 ≤ m * β) (hC : 21 * d ≤ 10 * C) :
    ((2 ^ (a + 1) ^ 2 * m * β) ^ d : ℕ) ≤ 2 ^ (C * log (2 * (2 ^ a : ℕ)) ^ 2) * (m' * β : ℝ) ^ C := by
  rw [log_two_mul_two_pow]
  logs [10 / 21 ≤ log 2 ^ 2, d ≤ C * log 2 ^ 2, (d : ℝ) ≤ C, m * β ≤ m' * β]

end QL
