/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Answers

/-! # Refinement: a computation whose returning paths are those of another -/

namespace Crypto.Comp

open ITree

variable {Ω Ξ Ω' Ξ' α β σ : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'}

/-- Every path of `t` that returns is one of `t'`, with a related result. -/
@[expose] public def Refines {α β : Type*} (R : α → β → Prop) (t : Comp Θ α) (t' : Comp Θ β) : Prop :=
  ∀ es a, t.Path es a → ∃ b, t'.Path es b ∧ R a b

namespace Refines

variable {R : α → β → Prop} {t : Comp Θ α} {t' : Comp Θ β}

/-- Unless it never returns, the refinement starts with the same effect. -/
public theorem of_ask {e q} {k : Θ.effects.Out e → Comp Θ α} (h : Refines R (.ask e q k) t') :
    (∀ es a, ¬Path (.ask e q k) es a) ∨ ∃ l, t' = .ask e q l ∧ ∀ r, Refines R (k r) (l r) := by
  refine (em _).imp_right fun live => ?_
  obtain ⟨_, a, p⟩ : ∃ es a, Path (.ask e q k) es a := by simpa only [not_forall, not_not] using live
  cases p with | ask r p =>
  obtain ⟨_, p', -⟩ := h _ _ (.ask r p)
  cases p'
  refine ⟨_, rfl, fun r _ _ p => (h _ _ (.ask r p)).imp fun _ q => ⟨?_, q.2⟩⟩
  cases q.1; assumption

public theorem simulate (h : Refines R t t') (H : Handler Θ Θ' σ) (top : ℕ) (s : σ) :
    Refines (fun a b => R a.1 b.1 ∧ a.2 = b.2) (simulate H top t s) (simulate H top t' s) := fun _ x p => by
  obtain ⟨_, p', same⟩ := path_simulate p
  obtain ⟨b, q, r⟩ := h _ _ p'
  exact ⟨(b, x.2), same q, r, rfl⟩

end Refines

end Crypto.Comp
