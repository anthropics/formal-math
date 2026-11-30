/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Short.Subst
import QL.Poly.Tactic.Derive
import QL.Text.Alg.Loops.Lists

/-! # The rules by which the tactic `poly` follows the text of an algorithm -/

public section

namespace QL.Feas

attribute [poly] pure note step bind loop retry tick inl inr

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β γ : Γ.ι → Type} [∀ i, Enc (β i)]
  [∀ i, Enc (γ i)] {ans : ∀ i, AllowedAnswers (S i)} {t : ∀ i, Alg (S i) (β i)} {pace : Pace} {space : Space}

@[poly] theorem pure_do {a : ∀ i, β i} (h : Poly Γ a) : Feas Γ ans fun i => Pure.pure (a i) := pure h

@[poly] theorem bind_do {k : ∀ i, β i → Alg (S i) (γ i)} (h : Feas Γ ans t)
    (hk : Feas (Γ.ext β fun i => (t i).Out (ans i)) (fun p => ans p.1) fun p => k p.1 p.2.1) :
    Feas Γ ans fun i => t i >>= k i := bind h hk

@[poly] theorem map_do {f : ∀ i, β i → γ i} (h : Feas Γ ans t)
    (hf : Poly (Γ.ext β fun i => (t i).Out (ans i)) fun p => f p.1 p.2.1) : Feas Γ ans fun i => f i <$> t i :=
  bind h (pure hf)

variable {α : Γ.ι → Type} [∀ i, Enc (α i)]

open Alg
variable {σ : Γ.ι → Type} [∀ i, Enc (σ i)] {l : ∀ i, List (α i)} {s : ∀ i, σ i}

@[poly] theorem forEach_do {f : ∀ i, α i → σ i → Alg (S i) (σ i)} (hl : Poly Γ l) (hs : Poly Γ s)
    (hf : Feas (Γ.ext (fun i => α i × σ i) fun i p => ∃ u v, l i = u ++ p.1 :: v ∧
      (Alg.forEach u (s i) (f i)).Out (ans i) p.2) (fun p => ans p.1) fun p => f p.1 p.2.1.1 p.2.1.2)
    (small : Small Γ σ fun i x => ∃ u v, l i = u ++ v ∧ (Alg.forEach u (s i) (f i)).Out (ans i) x) :
    Feas Γ ans fun i => Alg.forEach (l i) (s i) (f i) :=
  forEach _ (fun _ => .stop rfl) (fun _ _ _ _ _ _ h _ => out_forEach_snoc h) small hl hs hf

@[poly] theorem forEachUntil_do {f : ∀ i, α i → σ i → Alg (S i) (σ i ⊕ β i)} (hl : Poly Γ l) (hs : Poly Γ s)
    (hf : Feas (Γ.ext (fun i => α i × σ i) fun i p => ∃ u v, l i = u ++ p.1 :: v ∧
      (Alg.forEachUntil u (s i) (f i)).Out (ans i) (.inl p.2)) (fun p => ans p.1) fun p => f p.1 p.2.1.1 p.2.1.2)
    (small : Small Γ σ fun i x => ∃ u v, l i = u ++ v ∧ (Alg.forEachUntil u (s i) (f i)).Out (ans i) (.inl x)) :
    Feas Γ ans fun i => Alg.forEachUntil (l i) (s i) (f i) :=
  forEachUntil _ (fun _ => .stop rfl) (fun _ _ _ _ _ _ _ h => out_forEachUntil_snoc h) small hl hs hf

end QL.Feas
