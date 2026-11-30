/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tasks.Linear
public import QL.Poly.Tactic.Derive
public import QL.Comb.Enum
public import QL.Tree.Injective

/-! # Lists of index types; small objects of the basic types -/

public section

namespace QL

open QL.BinaryTree

/-- The elements of the index types are listed in polynomial time. -/
@[poly_role enum]
abbrev PolyEnum (Γ : Ctx) (J : Γ.ι → Type) [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] : Prop :=
  Poly Γ fun i => (Enumeration.list : List (J i))

variable {Γ : Ctx} {α β σ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (σ i)] {P : ∀ i, α i → Prop}
  {s : ∀ i, σ i} {l : ∀ i, List (α i)} {m n : Γ.ι → ℕ}

@[poly] theorem PBd.length (hl : Poly Γ l) : PBd Γ fun i => (l i).length :=
  hl.leafCount.of_le fun _ => (length_lt_leafCount _).le

theorem PBd.leafCount_un (h : PBd Γ n) : PBd Γ fun i => leafCount (UnaryNumber.mk (n i)) :=
  (h.add (.const 1)).of_le fun _ => by simp [leafCount]

namespace Small

theorem mem (hl : Poly Γ l) : Small Γ α fun i x => x ∈ l i := .of_le hl.leafCount fun _ _ => leafCount_le_of_mem

theorem sublist (hl : Poly Γ l) : Small Γ (fun i => List (α i)) fun i u => u.Sublist (l i) :=
  .of_le hl.leafCount fun _ _ => leafCount_le_of_sublist

theorem sum {Q : ∀ i, β i → Prop} (h : Small Γ α P) (h' : Small Γ β Q) :
    Small Γ (fun i => α i ⊕ β i) fun i => Sum.elim (P i) (Q i) := by
  obtain ⟨m, hm, left_le⟩ := h
  obtain ⟨n, hn, right_le⟩ := h'
  refine .of_le (m := fun i => m i + n i + 2) (by poly) fun i x hx => ?_
  cases x with
  | inl a =>
    change 1 + leafCount a ≤ _
    grw [left_le i a hx]
    omega
  | inr b =>
    change 2 + leafCount b ≤ _
    grw [right_le i b hx]
    omega

theorem list (h : Small Γ α P) (hn : PBd Γ n) :
    Small Γ (fun i => List (α i)) fun i u => u.length ≤ n i ∧ ∀ x ∈ u, P i x := by
  obtain ⟨m, hm, member_le⟩ := h
  refine .of_le (m := fun i => n i * m i + 1) (by poly) fun i u ⟨short, members⟩ => ?_
  grw [leafCount_le_mul fun x hx => member_le i x (members x hx), short]

theorem option (h : Small Γ α P) : Small Γ (fun i => Option (α i)) fun i o => ∀ x ∈ o, P i x := by
  obtain ⟨m, hm, value_le⟩ := h
  refine .of_le (m := fun i => 2 + m i) (by poly) fun i o ho => ?_
  cases o with
  | none => exact Nat.le_add_right ..
  | some x => exact Nat.add_le_add_left (value_le i x (ho x rfl)) 2

theorem prop : Small Γ (fun _ => Prop) fun _ _ => True := .of_le (.const 2) fun _ p _ => leafCount_prop_le p

theorem unit {P} : Small Γ (fun _ => Unit) P := .of_le (.const 1) fun _ _ _ => le_rfl

theorem bool {P} : Small Γ (fun _ => Bool) P := .of_le (.const 2) fun _ b _ => by cases b <;> simp [leafCount]

theorem option_bool {P} : Small Γ (fun _ => Option Bool) P :=
  .of_le (.const 4) fun _ o _ => (by decide : ∀ o : Option Bool, leafCount o ≤ 4) o

theorem all_bool : Small Γ (fun _ => Bool) fun _ _ => True := bool

theorem length_le (hn : PBd Γ n) : Small Γ (fun _ => List Bool) fun i l => l.length ≤ n i :=
  (all_bool.list hn).mono fun _ _ h => ⟨h, fun _ _ => trivial⟩

theorem length_eq (hn : PBd Γ n) : Small Γ (fun _ => List Bool) fun i l => l.length = n i :=
  (length_le hn).mono fun _ _ => le_of_eq

theorem un (hn : PBd Γ n) : Small Γ (fun _ => UnaryNumber) fun i u => u.n ≤ n i :=
  .of_le (hn.add (.const 1)) fun _ ⟨_⟩ h => by simpa [leafCount] using h

/-- The states of an iteration that adds at most `m i` to the size in each step. -/
theorem iterate_add {f : ∀ i, σ i → σ i} (hn : PBd Γ n) (hs : Poly Γ s) (hm : PBd Γ m)
    (h : ∀ i x, QL.leafCount (f i x) ≤ QL.leafCount x + m i) : Small Γ σ fun i x => ∃ j ≤ n i, x = (f i)^[j] (s i) := by
  refine .of_le (m := fun i => leafCount (s i) + n i * m i) (by poly) fun i x ⟨j, hj, e⟩ => ?_
  grw [e, leafCount_iterate_le (h i), hj]

end Small

end QL
