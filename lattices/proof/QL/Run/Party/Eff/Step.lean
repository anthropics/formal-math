/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Party.Eff.Adversary
public import QL.Run.Texts.Ask

/-! # Steps on a state

The judgment that handlers are efficient: the situations `Γ` hold the query and what is small in terms of it, the
state is kept apart, and running time, invariant and sizes are treated at once. -/

public section

namespace QL.Cryptography

open Process

variable {Γ : Ctx} {T : Γ.ι → Interface}
  [∀ i, InterfaceCode (T i)] {σ α : Γ.ι → Type} [∀ i, Enc (σ i)] [∀ i, Enc (α i)]
  {ex : Γ.ι → Bool} {ans : ∀ i, AllowedAnswers (T i)}
  {I J : ∀ i, σ i → Prop}

/-- From the state `s` to the result `r`: the new state has `J`, and the answer and the growth of the state are at most
`m`. -/
structure Within {σ α : Type} [Enc σ] [Enc α] (J : σ → Prop) (m : ℕ) (s : σ) (r : α × σ) : Prop where
  keeps : J r.2
  answer : leafCount r.1 ≤ m
  grows : leafCount r.2 ≤ leafCount s + m

/-- In a state with `I`, the party `t` returns an object that is small in `Γ`, and a state with `J` that is longer by a
small amount. -/
structure Step (Γ : Ctx) {T : Γ.ι → Interface} [∀ i, InterfaceCode (T i)] {σ α : Γ.ι → Type} [∀ i, Enc (σ i)]
    [∀ i, Enc (α i)]
    (ex : Γ.ι → Bool) (ans : ∀ i, AllowedAnswers (T i)) (I J : ∀ i, σ i → Prop)
      (t : ∀ i, σ i → Process (T i) (α i × σ i)) :
      Prop where
  eff : EffI (Γ.ext σ I) (fun p => ex p.1) (fun p => ans p.1) fun p => t p.1 p.2.1
  bound : Γ.Bdd fun i m => ∀ s, I i s → ∀ r, (t i s).CanReturn (ans i) r → Within (J i) m s r

namespace Step

variable {t : ∀ i, σ i → Process (T i) (α i × σ i)}

/-- The size of the returned object is forgotten. -/
theorem move (h : Step Γ ex ans I J t) : Move Γ ex ans I J t :=
  have ⟨m, hm, b⟩ := h.bound
  ⟨h.eff, m, hm, fun i s hs r o => ⟨(b i s hs r o).keeps, (b i s hs r o).grows⟩⟩

end Step

end QL.Cryptography
