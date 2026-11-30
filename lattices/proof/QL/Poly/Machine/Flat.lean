/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Basic
public import QL.Tree.Host
import QL.Tree.Ex

/-! # Programs that do not read their trees

Values that share subtrees may be large. They are passed on, taken apart and put together at no cost for their size. -/

public section

namespace QL

open QL.BinaryTree

/-- All trees, at no cost for their size. -/
abbrev Ctx.flat : Ctx := ⟨BinaryTree, fun x => x, fun _ => 0⟩

/-- One more object is given, of which `P` is known; its size does not count. -/
@[expose, reducible] def Ctx.raw (Γ : Ctx) (α : Γ.ι → Type) [∀ i, Enc (α i)] (P : ∀ i, α i → Prop) : Ctx :=
  Γ.pull (κ := Σ i, {a : α i // P i a}) (·.1) fun p => Γ.inp p.1 ⫶ enc p.2.1

/-- A program computes `F` in a fixed number of steps. -/
abbrev ConstTime (F : BinaryTree → BinaryTree) : Prop := ∃ᵈ b, ∃ s, (∀ Γ, PBd Γ fun _ => s) ∧ ∀ y, Eval b y (F y) s

variable {Γ Δ : Ctx} {n : Γ.ι → ℕ} {c v k : Γ.ι → BinaryTree} {α : Γ.ι → Type} [∀ i, Enc (α i)] {P : ∀ i, α i → Prop}
  {F : BinaryTree → BinaryTree}

theorem Ctx.Le.raw {φ : Γ.ι → Δ.ι} (h : Γ.Le Δ φ) : (Γ.raw α P).Le Δ fun p => φ p.1 :=
  (refl.pull Computes.inp.hd).trans h

theorem ConstTime.computes (h : ConstTime F) (hv : Computes Γ v) : Computes Γ fun i => F (v i) :=
  have ⟨b, _, hs, e⟩ := h
  Computes.via (Δ := .flat) ⟨b, _, hs _, e⟩ v hv (.const 0)

namespace Computes

/-- A function on all trees takes a constant number of steps. -/
theorem constTime (h : Computes .flat F) : ConstTime F :=
  have ⟨b, _, h, e⟩ := h; have ⟨_, h, _, le⟩ := h.exists_mono
  ⟨b, _, fun _ => h.via (fun _ => 0) (.const 0), fun v => (e v).mono (le v)⟩

theorem foreign (hc : Computes Γ c) : Computes Γ fun i => (c i).foreign := hc.hd.tl.tl.tl.tl.tl.tl.tl.tl.tl.tl

theorem next (hv : Computes Γ v) (hc : Computes Γ c) (hk : Computes Γ k) :
    Computes Γ fun i => (next (v i) (c i) (k i)).1 ⫶ (next (v i) (c i) (k i)).2 :=
  have ⟨_, _, t, e⟩ := hv.cons (hc.cons hk)
  ⟨_, _, (t.add (.const stepEx.steps)).add (.const 1), fun i => (e i).comp (eval_stepEx .. ▸ stepEx.eval_code _)⟩

theorem next_val (hv : Computes Γ v) (hc : Computes Γ c) (hk : Computes Γ k) :
    Computes Γ fun i => (BinaryTree.next (v i) (c i) (k i)).1 := (hv.next hc hk).hd

theorem next_stack (hv : Computes Γ v) (hc : Computes Γ c) (hk : Computes Γ k) :
    Computes Γ fun i => (BinaryTree.next (v i) (c i) (k i)).2 := (hv.next hc hk).tl

theorem loop (hF : Computes .flat F) (hn : PBd Γ n) (hv : Computes Γ v) (h : ∀ i, Loops F (n i) (v i) (k i)) :
    Computes Γ k :=
  have ⟨_, _, hs, body⟩ := hF.constTime; have ⟨_, _, t, start⟩ := hv
  ⟨_, _, (t.add ((hn.add (.const 1)).mul ((hs Γ).add (.const 3)))).add (.const 1),
    fun i => (start i).comp (.loops body (h i))⟩

/-- The value after `n` steps; the time is linear in `n`, however large the values are. -/
theorem iterate (hn : PolyU Γ n) (hv : Computes Γ v) (hk : Computes Γ k) :
    Computes Γ fun i => (step^[n i] (v i, k i)).1 := by
  have V := (inp (Γ := .flat)).hd.hd
  have K := (inp (Γ := .flat)).hd.tl
  have N := (inp (Γ := .flat)).tl
  refine loop (N.ifNil ((const (nil ⫶ nil)).cons V)
    ((const nil).cons ((K.ifNil (V.cons K) (V.next K.hd K.tl)).cons N.tl)))
    hn.bd ((hv.cons hk).cons hn.1) fun i => ?_
  dsimp only [enc_un]
  generalize n i = n, v i = v, k i = k
  induction n generalizing v k with
  | zero => exact .stop (by simp [ofUnary_zero])
  | succ n ih => exact .go (by cases k <;> simp [ofUnary_succ, step]) (ih (step (v, k)).1 (step (v, k)).2)

end Computes

/-- A tree that is put together from constants, parts of the input, tests and steps is built in constantly many
steps. -/
macro "build" : tactic => `(tactic| (beta_reduce; apply Computes.constTime; repeat' first
  | exact .const _ | exact .inp | apply Computes.ifNil | with_reducible apply Computes.next | apply Computes.cons
  | with_reducible apply Computes.next_val | with_reducible apply Computes.next_stack
  | apply Computes.hd | apply Computes.tl))

end QL
