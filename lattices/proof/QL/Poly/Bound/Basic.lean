/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Bound.Factor
public import QL.Poly.Bound.Monomial
import Mathlib.Tactic.Ring

/-! # A constant factor times the largest of some monomials -/

public section

namespace QL

open Power Monomial

/-- The constant factor and the monomials. -/
structure Tier where
  factor : Factor
  monos : List Monomial
deriving @[expose] DecidableEq

namespace Tier

variable (P Q : Tier)

/-- The value at the sizes `v`. -/
@[expose] def val (v : List ℕ) : ℕ := P.factor.val * evalMax P.monos v

/-- The larger of two bounds. -/
@[expose] def max : Tier := ⟨Max.max P.factor Q.factor, union P.monos Q.monos⟩

/-- The sum of two bounds. -/
@[expose] def add : Tier := ⟨P.factor + Q.factor, union P.monos Q.monos⟩

/-- The product of two bounds. -/
@[expose] def mul : Tier := ⟨P.factor * Q.factor, products P.monos Q.monos⟩

/-- A power of a bound. -/
@[expose] def pow (c : ℕ) : Tier := ⟨P.factor ^ c, if c = 0 then [] else P.monos.map (·.map (·.times c))⟩

/-- The same bound when a further size stands in front. -/
@[expose] def shift : Tier := ⟨P.factor, P.monos.map (0 :: ·)⟩

/-- The bound in one size `K` that has `(K + 1) ^ f a` for each monomial `a`. -/
@[expose] def collapse (f : Monomial → ℕ) : Tier := ⟨P.factor, P.monos.map fun a => [⟨f a, 0⟩]⟩

/-- The greatest value of `f` at a monomial. -/
@[expose] def top (f : Monomial → ℕ) : ℕ := (P.monos.map f).foldr Max.max 0

/-- An exponent of two that bounds the constant factor. -/
@[expose] def bits : ℕ := P.factor.bits

/-- The degree. -/
@[expose] def deg : ℕ := P.top (·.sum.deg)

/-- The monomials of `P` that `Q` bounds are charged to `Q`. -/
@[expose] def cede : Tier × Tier :=
  let rest := P.monos.filter fun a => !Q.monos.any (ble a)
  if rest.length = P.monos.length then (P, Q) else (⟨P.factor, rest⟩, ⟨Q.factor + P.factor, Q.monos⟩)

variable {P Q} {a : Monomial} {v : List ℕ} {c x y : ℕ}

theorem val_pos : 0 < P.val v := Nat.mul_pos Factor.val_pos evalMax_pos

private theorem le_union : evalMax P.monos v ≤ evalMax (union P.monos Q.monos) v ∧
    evalMax Q.monos v ≤ evalMax (union P.monos Q.monos) v :=
  ⟨(evalMax_mono fun _ h => le_evalMax (by simp [h])).trans evalMax_le_union,
    (evalMax_mono fun _ h => le_evalMax (by simp [h])).trans evalMax_le_union⟩

theorem le_max : P.val v ≤ (P.max Q).val v ∧ Q.val v ≤ (P.max Q).val v :=
  ⟨Nat.mul_le_mul Factor.le_max.1 le_union.1, Nat.mul_le_mul Factor.le_max.2 le_union.2⟩

theorem le_add : P.val v + Q.val v ≤ (P.add Q).val v :=
  (Nat.add_le_add (Nat.mul_le_mul_left _ le_union.1) (Nat.mul_le_mul_left _ le_union.2)).trans
    ((Nat.add_mul ..).ge.trans (Nat.mul_le_mul_right _ Factor.le_add))

theorem le_mul : P.val v * Q.val v ≤ (P.mul Q).val v :=
  (mul_mul_mul_comm ..).trans_le (Nat.mul_le_mul Factor.le_mul evalMax_mul_le)

theorem le_pow : P.val v ^ c ≤ (P.pow c).val v := by
  obtain rfl | hc := eq_or_ne c 0
  · exact val_pos
  obtain ⟨a, ha, e⟩ := exists_evalMax P.monos v
  rw [val, mul_pow, e, eval_pow, val, pow, ite_eq_right hc]
  obtain rfl | ha := List.mem_cons.1 ha
  exacts [Nat.mul_le_mul Factor.le_pow evalMax_pos, Nat.mul_le_mul Factor.le_pow (le_evalMax (List.mem_map_of_mem ha))]

theorem le_shift : P.val v ≤ P.shift.val (x :: v) :=
  Nat.mul_le_mul_left _ (evalMax_le.2 ⟨evalMax_pos, fun _ h =>
    eval_zero_cons.ge.trans (le_evalMax (List.mem_map_of_mem (f := (0 :: ·)) h))⟩)

theorem val_mono_head (h : x ≤ y) : P.val (x :: v) ≤ P.val (y :: v) :=
  Nat.mul_le_mul_left _ (evalMax_mono fun _ ha => (eval_mono_head h).trans (le_evalMax ha))

theorem le_collapse {f : Monomial → ℕ} (h : ∀ a, eval a v ≤ (x + 1) ^ f a) : P.val v ≤ (P.collapse f).val [x] :=
  Nat.mul_le_mul_left _ (evalMax_mono fun a ha => (h a).trans (le_trans (by simp [eval])
    (le_evalMax (List.mem_map_of_mem (f := fun a => [Power.mk (f a) 0]) ha))))

theorem le_top {f : Monomial → ℕ} (h : a ∈ P.monos) : f a ≤ P.top f := by
  unfold top; generalize P.monos = A at h
  induction h <;> simp [*]

theorem le_deg_of_mem (h : a ∈ P.monos) : a.sum.deg ≤ P.deg := le_top (f := (·.sum.deg)) h

theorem le_deg : P.val v ≤ 2 ^ P.bits * (v.sum + 1) ^ P.deg :=
  Nat.mul_le_mul Factor.le_bits (evalMax_le.2 ⟨Nat.pow_pos (by omega), fun _ h =>
    eval_le_val.trans (val_le_pow.trans (Nat.pow_le_pow_right (by omega) (le_deg_of_mem h)))⟩)

theorem le_cede : P.val v + Q.val v ≤ (P.cede Q).1.val v + (P.cede Q).2.val v := by
  unfold cede
  dsimp only
  split
  · exact le_rfl
  have grown : Q.factor.val * evalMax Q.monos v + P.factor.val * evalMax Q.monos v ≤
      val ⟨Q.factor + P.factor, Q.monos⟩ v := (add_mul ..).ge.trans (Nat.mul_le_mul_right _ Factor.le_add)
  obtain ⟨a, ha, e⟩ := exists_evalMax P.monos v
  by_cases bounded : Q.monos.any (ble a)
  · obtain ⟨b, hb, le⟩ := List.any_eq_true.1 bounded
    have := Nat.mul_le_mul_left P.factor.val ((eval_le_of_ble (v := v) le).trans (le_evalMax hb))
    simp only [val, e] at *
    omega
  · refine Nat.add_le_add (Nat.mul_le_mul_left _ (e ▸ ?_)) ((Nat.le_add_right ..).trans grown)
    obtain rfl | ha := List.mem_cons.1 ha
    exacts [evalMax_pos, le_evalMax (List.mem_filter.2 ⟨ha, by simpa using bounded⟩)]

end Tier

end QL
