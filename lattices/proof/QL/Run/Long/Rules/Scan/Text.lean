/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Rules.Basic
public import QL.Run.Long.Stack.Moves.Trees

/-! # The loop over two lists: the rounds and what they cost -/

public section

namespace QL.Alg

variable {S : Interface} {α β γ σ ρ : Type}

/-- What is left of the lists, the state, the output so far. -/
abbrev ScanSt (α β σ γ : Type) : Type := List α × List β × σ × List γ

/-- What a round of `pass` asks for: to throw the output so far away, to go on in the first list, in the second list. -/
abbrev Orders : Type := Bool × Bool × Bool

/-- The output so far is thrown away. -/
abbrev Orders.clear (φ : Orders) : Bool := φ.1
/-- The first list is read on. -/
abbrev Orders.left (φ : Orders) : Bool := φ.2.1
/-- The second list is read on. -/
abbrev Orders.right (φ : Orders) : Bool := φ.2.2

/-- The lists, the state and the output after a round that returns `.inl x`. -/
@[expose, simp] def passOn (p : ScanSt α β σ γ) (x : σ × List γ × Orders) : ScanSt α β σ γ :=
  (bif x.2.2.left then p.1.tail else p.1, bif x.2.2.right then p.2.1.tail else p.2.1, x.1,
    (bif x.2.2.clear then [] else p.2.2.2) ++ x.2.1)

/-- The state after a round of `pass`, or the output. -/
@[expose] def passNext (p : ScanSt α β σ γ) (r : (σ × List γ × Orders) ⊕ ρ) : ScanSt α β σ γ ⊕ (List γ × ρ) :=
  r.elim (fun x => .inl (passOn p x)) fun y => .inr (p.2.2.2, y)

/-- One round of `pass`. -/
@[expose] def passStep (step : Option α → Option β → σ → Alg S ((σ × List γ × Orders) ⊕ ρ))
    (p : ScanSt α β σ γ) : Alg S (ScanSt α β σ γ ⊕ (List γ × ρ)) :=
  (step p.1.head? p.2.1.head? p.2.2.1).bind fun r => .pure (passNext p r)

/-- Two lists are read from the left. A round sees their first members and the state. It returns the result, or the new
state, members for the output and orders. -/
@[expose] def pass (step : Option α → Option β → σ → Alg S ((σ × List γ × Orders) ⊕ ρ)) (l : List α)
    (l' : List β) (s : σ) : Alg S (List γ × ρ) := .loop (passStep step) (l, l', s, [])

variable [Enc α] [Enc β] [Enc γ] [Enc σ] [Enc ρ]

/-- The work for going on in a list. -/
@[expose] def advCost (b : Bool) (l : List α) : ℕ := bif b then leafCount l.head? + leafCount l.tail.head? else 0

/-- The work on the stacks at the end of a round. -/
@[expose] def passWork (p : ScanSt α β σ γ) (r : (σ × List γ × Orders) ⊕ ρ) : ℕ :=
  leafCount r + leafCount p.2.2.1 + r.elim (fun x => advCost x.2.2.left p.1 + advCost x.2.2.right p.2.1 +
    bif x.2.2.clear then leafCount p.2.2.2 else 0) fun _ => leafCount p.1 + leafCount p.2.1 + leafCount p.2.2.2

/-- What is kept in store for reading a list. -/
@[expose] def listStore (l : List α) : ℕ := 2 * leafCount l.tail + leafCount l.head?

/-- What is kept in store for the work to come. -/
@[expose] def passStore (p : ScanSt α β σ γ) : ℕ :=
  listStore p.1 + listStore p.2.1 + leafCount p.2.2.1 + leafCount p.2.2.2

private theorem listStore_adv (b : Bool) (l : List α) :
    advCost b l + listStore (bif b then l.tail else l) ≤ listStore l + 4 := by
  cases b with
  | false => simp [advCost]
  | true => rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [advCost, listStore, leafCount] <;> omega

private theorem le_listStore (l : List α) : leafCount l ≤ listStore l := by
  cases l <;> simp [listStore, leafCount]
  omega

theorem listStore_le (l : List α) : listStore l ≤ 3 * leafCount l + 1 :=
  (add_le_add (Nat.mul_le_mul_left 2 (leafCount_tail_le l)) (leafCount_head?_le l)).trans_eq (by omega)

theorem passWork_paid (p : ScanSt α β σ γ) (r : (σ × List γ × Orders) ⊕ ρ) :
    passWork p r + 1 + (passNext p r).elim passStore 0 ≤ passStore p + (10 + 1) * leafCount r := by
  obtain ⟨l, l', s, o⟩ := p
  rcases r with ⟨s', o', φ⟩ | y
  · have left := listStore_adv φ.left l
    have right := listStore_adv φ.right l'
    have output := leafCount_append o o'
    have pos := (enc φ).size_pos
    cases e : φ.clear <;> simp [passWork, passNext, passStore, leafCount, e] at * <;> omega
  · have left := le_listStore l
    have right := le_listStore l'
    simp [passWork, passNext, passStore, leafCount] at *
    omega

theorem passWork_le (p : ScanSt α β σ γ) (r : (σ × List γ × Orders) ⊕ ρ) :
    passWork p r ≤ 11 * leafCount r + 3 * leafCount p + 2 := by
  obtain ⟨l, l', s, o⟩ := p
  have paid := passWork_paid (l, l', s, o) r
  have left := listStore_le l
  have right := listStore_le l'
  have parts : leafCount (l, l', s, o) = leafCount l + (leafCount l' + (leafCount s + leafCount o)) := rfl
  simp only [passStore] at paid
  omega

end QL.Alg
