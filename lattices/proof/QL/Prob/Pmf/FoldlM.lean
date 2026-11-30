/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Monad

/-! # Experiments that change a state along a list: `foldlM` -/

public section

namespace PMF

variable {α σ τ : Type} {f g : σ → α → PMF σ} {l : List α} {s : σ}

@[pmf] theorem foldlM_nil (f : σ → α → PMF σ) (s : σ) : ([] : List α).foldlM f s = pure s := rfl

@[pmf] theorem foldlM_cons (f : σ → α → PMF σ) (s : σ) (a : α) (l : List α) :
    (a :: l).foldlM f s = (f s a).bind fun s' => l.foldlM f s' := rfl

@[pmf] theorem foldlM_append (f : σ → α → PMF σ) (s : σ) (l l' : List α) :
    (l ++ l').foldlM f s = (l.foldlM f s).bind fun s' => l'.foldlM f s' := List.foldlM_append

theorem foldlM_concat (f : σ → α → PMF σ) (s : σ) (l : List α) (a : α) :
    (l ++ [a]).foldlM f s = (l.foldlM f s).bind (f · a) := by
  simp only [pmf]

theorem mem_support_foldlM_concat {a : α} {y : σ} :
    y ∈ ((l ++ [a]).foldlM f s).support ↔ ∃ x ∈ (l.foldlM f s).support, y ∈ (f x a).support := by
  simp only [pmf, mem_support_bind_iff]

/-- An invariant that speaks of the part of the list that has been processed. -/
theorem foldlM_induction (I : List α → σ → Prop) (h₀ : I [] s)
    (h : ∀ u a x, u ++ [a] <+: l → I u x → ∀ y ∈ (f x a).support, I (u ++ [a]) y) :
    ∀ x ∈ (l.foldlM f s).support, I l x := by
  induction l using List.reverseRecOn with
  | nil => simpa [pmf]
  | append_singleton u a ih =>
    intro y hy
    obtain ⟨x, hx, hy⟩ := mem_support_foldlM_concat.1 hy
    exact h _ _ _ List.prefix_rfl (ih (fun u a x p => h u a x (p.trans (List.prefix_append ..))) x hx) y hy

theorem foldlM_inv {I : σ → Prop} (h : ∀ x, I x → ∀ a ∈ l, ∀ y ∈ (f x a).support, I y) (hs : I s) :
    ∀ y ∈ (l.foldlM f s).support, I y :=
  foldlM_induction (fun _ => I) hs fun _ a x p hx => h x hx a (p.subset (by simp))

/-- Two experiments whose states correspond by a map that depends on the part of the list that has been processed. -/
theorem map_foldlM_prefix {g : τ → α → PMF τ} (π : List α → σ → τ)
    (h : ∀ u a v x, l = u ++ a :: v → (f x a).map (π (u ++ [a])) = g (π u x) a) :
    (l.foldlM f s).map (π l) = l.foldlM g (π [] s) := by
  induction l using List.reverseRecOn with
  | nil => simp only [pmf]
  | append_singleton u a ih =>
    simp only [foldlM_concat, map_bind, h u a [] _ rfl,
      ← ih fun u' b v x e => h u' b (v ++ [a]) x (by simp [e]), bind_map, Function.comp_def]

theorem map_foldlM {π : σ → τ} {g : τ → α → PMF τ} (h : ∀ a ∈ l, ∀ s, (f s a).map π = g (π s) a) (s : σ) :
    (l.foldlM f s).map π = l.foldlM g (π s) :=
  map_foldlM_prefix (fun _ => π) fun _ a _ x e => h a (by simp [e]) x

end PMF
