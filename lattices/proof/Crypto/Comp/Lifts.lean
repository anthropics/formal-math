/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Simulate

/-! # Comparing two computations through what follows them

A comparison `T u n f g` of computations on `n` qubits, at a grade `u`, has a left side that may read a value `x`. It
is lifted to computations with results by asking that it pass from the continuations to the whole. -/

namespace Crypto.Comp

open ITree

variable {Ω Ξ Ω' Ξ' α β γ σ τ X Y : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} {w : ℕ}

/-- However `s` and `t` are placed, continuations in `C` that compare on related results compare after them. -/
@[expose] public def Lifts (C : Comp Θ' γ → Prop) (T : Y → ℕ → (X → Comp Θ' γ) → Comp Θ' γ → Prop) (w : ℕ)
    (R : α → Y → β → Prop) (u : Y) (s : X → Comp Θ' α) (t : Comp Θ' β) : Prop :=
  ∀ top ρ, IsPlacement w top ρ → ∀ (k : X → α → Comp Θ' γ) (l : β → Comp Θ' γ), (∀ x a, C (k x a)) → (∀ b, C (l b)) →
    (∀ a u' b, R a u' b → T u' top (k · a) (l b)) →
      T u top (fun x => (rename ρ (s x)).bind (k x)) ((rename ρ t).bind l)

variable {C : Comp Θ' γ → Prop} {T : Y → ℕ → (X → Comp Θ' γ) → Comp Θ' γ → Prop}

theorem Lifts.rename {R : α → Y → β → Prop} {u : Y} {s : X → Comp Θ' α} {t : Comp Θ' β} {w' : ℕ} {ρ : ℕ → ℕ}
    (h : Lifts C T w R u s t) (hρ : IsPlacement w w' ρ) : Lifts C T w' R u (fun x => rename ρ (s x)) (rename ρ t) :=
  fun top ρ' hρ' => by simpa only [rename_rename] using h top _ (hρ'.comp hρ)

/-- Simulation by handlers whose answers compare; the invariant may read what is left of the computation. -/
public theorem Lifts.simulate {H : X → Handler Θ Θ' σ} {G : Handler Θ Θ' τ}
    (bind : ∀ {δ : Type} (t : Comp Θ' δ) {k}, (∀ a, C (k a)) → C (t.bind k))
    (ask : ∀ u n e q (k : X → _ → Comp Θ' γ) l,
      (∀ r, T u (topAfter n e q) (k · r) (l r)) → T u n (fun x => .ask e q (k x)) (.ask e q l))
    (I : Comp Θ α → σ → Y → τ → Prop) (own : ∀ x, (H x).own = G.own)
    (call : ∀ o q k s u s', I (.ask (.call o) q k) s u s' → Lifts C T G.own
      (fun a u b => a.1 = b.1 ∧ I (k a.1) a.2 u b.2) u (fun x => (H x).call o q s) (G.call o q s'))
    (qcall : ∀ o q k s u s', I (.ask (.qcall o) q k) s u s' → Lifts C T (Θ.block o + G.own)
      (I (k ())) u (fun x => (H x).qcall o s) (G.qcall o s'))
    (step : ∀ e q k s u s', (∀ o, e ≠ .call o) → (∀ o, e ≠ .qcall o) → I (.ask e q k) s u s' → ∀ r, I (k r) s u s')
    {t : Comp Θ α} (ht : Scoped w t) {s : σ} {u : Y} {s' : τ} (hs : I t s u s')
    (silent : (∀ x, (H x).Silent) ∧ G.Silent := by exact ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩) :
    Lifts C T (w + G.own) (fun a u b => a.1 = b.1 ∧ I (.done a.1) a.2 u b.2) u (fun x => simulate (H x) w t s)
      (simulate G w t s') := by
  intro top ρ hρ k l ck cl hk
  suffices ∀ d n, n = top + d → ScopedFrom w (w + d) t → T u n
      (fun x => (Comp.rename ρ (Comp.simulate (H x) (w + d) t s)).bind (k x))
      ((Comp.rename ρ (Comp.simulate G (w + d) t s')).bind l) from this 0 top rfl ht
  clear ht
  induction t generalizing s u s' with
  | done a =>
    rintro d _ rfl h
    obtain rfl : d = 0 := by simpa using h
    exact hk _ u _ ⟨rfl, hs⟩
  | ask e q κ ih =>
    rintro d _ rfl h
    have hρ' : IsPlacement (w + d + G.own) (top + d) ρ := Nat.add_right_comm .. ▸ hρ.add d
    have ih' := fun h h' r => ih r (step e q κ s u s' h h' hs r)
    cases e <;> simp only [Comp.simulate, own, silent.1 _ _ _, silent.2 _ _, rename_done, done_bind, rename_bind,
      ITree.bind_assoc, rename_ask, ask_bind]
    case call o =>
      exact (call o q κ s u s' hs).rename (isPlacement_own ..) _ ρ hρ' _ _ (fun _ _ => bind _ (ck _))
        (fun _ => bind _ cl) fun a u b r => r.1 ▸ ih a.1 r.2 d _ rfl (h _)
    case qcall o =>
      exact (qcall o q κ s u s' hs).rename (isPlacement_blockWindow h.1 h.2.1 _) _ ρ hρ' _ _ (fun _ _ => bind _ (ck _))
        (fun _ => bind _ cl) fun a u b r => ih () r d _ rfl h.2.2
    all_goals replace ih' := ih' nofun nofun
    case idle => exact ih' () d _ rfl h
    all_goals refine ask _ _ _ _ _ _ fun r => ?_
    case gate | measure => exact ih' r d _ rfl (h.next r)
    case alloc => exact Nat.add_assoc w .. ▸ ih' r (d + q) _ (Nat.add_assoc ..) (Nat.add_assoc .. ▸ h)
    case free =>
      have hq : q ≤ d := Nat.le_of_add_le_add_left h.1
      exact Nat.add_sub_assoc hq w ▸ ih' r _ _ (Nat.add_sub_assoc hq _) (Nat.add_sub_assoc hq w ▸ h.2)
    case abort => exact r.elim

end Crypto.Comp
