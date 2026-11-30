/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Syntax.Expr
import Crypto.Util.ByRecursor

/-! # Positions and entries of argument lists -/

namespace Crypto.Lang

universe u

variable {κ β : Type} {A B C : κ → Type u} {Γ : List κ} {k k' : κ}

public theorem Var.eq_of_ix_eq (v : Var Γ k) (v' : Var Γ k') (h : v.ix = v'.ix) : k = k' ∧ HEq v v' := by
  induction v with
  | z => cases v' <;> first | exact ⟨rfl, .rfl⟩ | cases h
  | s v ih =>
    cases v' with
    | z => cases h
    | s v' => obtain ⟨rfl, rfl⟩ := ih v' (Nat.succ.inj h); exact ⟨rfl, .rfl⟩

public theorem Var.ix_lt (v : Var Γ k) : v.ix < Γ.length := by
  induction v <;> simp [*]

public theorem Var.exists_ix {i : ℕ} (h : i < Γ.length) : ∃ k, ∃ v : Var Γ k, v.ix = i := by
  induction Γ generalizing i with
  | nil => cases h
  | cons k Γ ih =>
    cases i with
    | zero => exact ⟨k, .z, rfl⟩
    | succ i => obtain ⟨_, v, e⟩ := ih (Nat.lt_of_succ_lt_succ h); exact ⟨_, .s v, congrArg (· + 1) e⟩

namespace Args

/-- The first entry and the others. -/
@[expose, implicit_reducible] public def Uncons (A : κ → Type u) : List κ → Type u
  | [] => PUnit
  | k :: Γ => A k × Args A Γ

by_recursor
@[inherit_doc Uncons, expose] public def uncons : {Γ : List κ} → Args A Γ → Uncons A Γ
  | _, nil => ⟨⟩
  | _, cons a σ => (a, σ)

by_recursor
/-- The entry at a position, by recursion on the position, so that the kernel compares no contexts. -/
@[expose] public def get : {Γ : List κ} → {k : κ} → Args A Γ → Var Γ k → A k
  | _, _, σ, .z => σ.uncons.1
  | _, _, σ, .s v => σ.uncons.2.get v

@[simp] public theorem get_z (a : A k) (σ : Args A Γ) : (cons a σ).get .z = a := rfl

@[simp] public theorem get_s (a : A k') (σ : Args A Γ) (v : Var Γ k) : (cons a σ).get v.s = σ.get v := rfl

variable (σ : Args A Γ)

@[simp] public theorem get_map (f : ∀ {k}, A k → B k) (v : Var Γ k) : (σ.map f).get v = f (σ.get v) := by
  induction v <;> cases σ <;> simp [*]

public theorem map_map {f : ∀ {k}, A k → B k} {g : ∀ {k}, B k → C k} {h : ∀ {k}, A k → C k}
    (e : ∀ k (a : A k), g (f a) = h a) : (σ.map f).map g = σ.map h := by
  induction σ <;> simp [*]

public theorem map_id : (σ.map fun a => a) = σ := by induction σ <;> simp [*]

public theorem toList_map (f : ∀ {k}, A k → B k) (g : ∀ {k}, B k → β) :
    (σ.map f).toList g = σ.toList fun a => g (f a) := by
  induction σ <;> simp [*]

@[simp] public theorem length_toList (f : ∀ {k}, A k → β) : (σ.toList f).length = Γ.length := by
  induction σ <;> simp [*]

public theorem getElem?_toList (f : ∀ {k}, A k → β) (v : Var Γ k) : (σ.toList f)[v.ix]? = some (f (σ.get v)) := by
  induction v <;> cases σ <;> simp [*]

public theorem mem_toList {f : ∀ {k}, A k → β} {b : β} : b ∈ σ.toList f ↔ ∃ k, ∃ v : Var Γ k, f (σ.get v) = b := by
  refine ⟨fun h => ?_, fun ⟨_, v, h⟩ => h ▸ List.mem_of_getElem? (σ.getElem?_toList f v)⟩
  induction σ with
  | nil => cases h
  | cons a σ ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, .z, rfl⟩
    · obtain ⟨_, v, h⟩ := ih h; exact ⟨_, .s v, h⟩

public theorem forall_toList {γ : Type} {f : ∀ {k}, A k → β} {g : ∀ {k}, A k → γ} {P : β → Prop} {P' : γ → Prop}
    (hf : ∀ b ∈ σ.toList f, P b) (h : ∀ k (a : A k), P (f a) → P' (g a)) : ∀ c ∈ σ.toList g, P' c :=
  fun _ hc => have ⟨_, v, e⟩ := σ.mem_toList.1 hc; e ▸ h _ _ (hf _ (σ.mem_toList.2 ⟨_, v, rfl⟩))

public theorem pairwise_get {f : ∀ {k}, A k → β} {P : β → β → Prop} (symm : ∀ a b, P a b → P b a)
    (h : (σ.toList f).Pairwise P) (v : Var Γ k) (v' : Var Γ k') (ne : v.ix ≠ v'.ix) :
    P (f (σ.get v)) (f (σ.get v')) := by
  induction σ with
  | nil => cases v
  | cons a σ ih =>
    rw [toList, List.pairwise_cons] at h
    cases v <;> cases v'
    · exact (ne rfl).elim
    · exact h.1 _ (σ.mem_toList.2 ⟨_, _, rfl⟩)
    · exact symm _ _ (h.1 _ (σ.mem_toList.2 ⟨_, _, rfl⟩))
    · exact ih h.2 _ _ (by simpa using ne)

end Args

by_recursor
/-- All the variables, in order. -/
@[expose] public def Args.vars : (Γ : List κ) → Args (Var Γ) Γ
  | [] => .nil
  | _ :: Γ => .cons .z ((vars Γ).map .s)

/-- All the variables but the first. -/
public abbrev Args.tail (k : κ) (Γ : List κ) : Args (Var (k :: Γ)) Γ := (vars Γ).map .s

/-- `P` holds of each entry. -/
@[expose, simp] public def Args.All (P : ∀ {k}, A k → Prop) : {Γ : List κ} → Args A Γ → Prop
  | _, nil => True
  | _, cons a σ => P a ∧ σ.All P

variable {V : κ → Type}

@[simp] public theorem Args.get_val (σ : Args A Γ) (f : ∀ {k}, A k → V k) (v : Var Γ k) :
    v.get (σ.val f) = f (σ.get v) := by
  induction v <;> cases σ <;> simp [*]

@[simp] public theorem Var.get_set (v : Var Γ k) (g : Tuple V Γ) (x : V k) : v.get (v.set g x) = x := by
  induction v <;> simp [*]

@[simp] public theorem Var.set_set (v : Var Γ k) (g : Tuple V Γ) (x y : V k) : v.set (v.set g x) y = v.set g y := by
  induction v <;> simp [*]

end Crypto.Lang
