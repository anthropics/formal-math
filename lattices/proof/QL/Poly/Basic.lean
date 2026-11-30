/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Rules.Command

/-! # Tests in polynomial time; sizes of results -/

public section

namespace QL

open QL.BinaryTree

local_rules Poly from PolyT

local_rules [foundAt] Poly from PolyT

local_rules [le, weaken, weakenSub] Ctx.Bdd Small

local_rules [cond] PBd Small

namespace Poly

variable {Γ : Ctx} {α β γ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)] {R R' : Γ.ι → Prop}
  {a a' : ∀ i, α i}

/-- A case distinction on whether the tree `c i` is a leaf. -/
theorem ifNil {c : Γ.ι → BinaryTree} (hc : PolyT Γ c) (h : Poly (Γ.sub fun i => c i ≠ .nil) fun p => a p.1)
    (h' : Poly (Γ.sub fun i => c i = .nil) fun p => a p.1) : Poly Γ a := cond hc.1 (.self c) h h'

theorem not (h : Poly Γ R) : Poly Γ fun i => ¬R i := by
  classical exact (h.ite (b := fun _ => False) (b' := fun _ => True) .false .true).congr fun i => by simp
theorem and (h : Poly Γ R) (h' : Poly (Γ.sub R) fun p => R' p.1) : Poly Γ fun i => R i ∧ R' i := by
  classical exact (h.ite (b' := fun _ => False) h' .false).congr fun i => by by_cases R i <;> simp [*]
theorem or (h : Poly Γ R) (h' : Poly Γ R') : Poly Γ fun i => R i ∨ R' i := by
  classical exact (h.ite (b := fun _ => True) .true h'.weakenSub).congr fun i => by by_cases R i <;> simp [*]
theorem imp (h : Poly Γ R) (h' : Poly (Γ.sub R) fun p => R' p.1) : Poly Γ fun i => R i → R' i := by
  classical exact (h.ite (b' := fun _ => True) h' .true).congr fun i => by by_cases R i <;> simp [*]

theorem and' (h : Poly Γ R) (h' : Poly Γ R') : Poly Γ fun i => R i ∧ R' i := h.and h'.weakenSub
theorem imp' (h : Poly Γ R) (h' : Poly Γ R') : Poly Γ fun i => R i → R' i := h.imp h'.weakenSub
theorem ite' [∀ i, Decidable (R i)] (h : Poly Γ R) (ha : Poly Γ a) (ha' : Poly Γ a') :
    Poly Γ fun i => if R i then a i else a' i := h.ite ha.weakenSub ha'.weakenSub
theorem congr_iff (h : Poly Γ R) (e : ∀ i, R i ↔ R' i) : Poly Γ R' := h.congr fun i => propext (e i)

/-! ## Sharper sizes of results -/

variable {x : ∀ i, α i} {y : ∀ i, β i} {w : ∀ i, γ i}

private theorem resize_lt {n : Γ.ι → ℕ} (j : ℕ) (hn : PBd Γ n) (e : ∀ i, QL.leafCount (w i) < 2 ^ j * (n i + 1))
    (h : Poly Γ w) : Poly Γ w := by
  refine h.resize (((PBd.two_pow j).succ_mul hn).of_le fun i => ?_)
  rw [Nat.sub_add_cancel Nat.one_le_two_pow]
  exact Nat.le_sub_one_of_lt (e i)

/-- The result is at most about `2 ^ j` times as long as an argument. -/
theorem resize₁ (j : ℕ) (hx : Poly Γ x) (e : ∀ i, QL.leafCount (w i) < 2 ^ j * (QL.leafCount (x i) + 1))
    (h : Poly Γ w) :
    Poly Γ w := resize_lt j hx.leafCount e h

/-- … as the longer of two arguments. -/
theorem resize₂ (j : ℕ) (hx : Poly Γ x) (hy : Poly Γ y)
    (e : ∀ i, QL.leafCount (w i) < 2 ^ j * (max (QL.leafCount (x i)) (QL.leafCount (y i)) + 1)) (h : Poly Γ w) :
    Poly Γ w :=
  resize_lt j (hx.leafCount.max hy.leafCount) e h

end Poly

end QL
