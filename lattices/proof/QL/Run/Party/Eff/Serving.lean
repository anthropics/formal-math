/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Party.Eff.Step

/-! # Handlers whose answers are small -/

public section

namespace QL.Cryptography

open Process

variable {Γ : Ctx} {S T : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
  [∀ i, InterfaceCode (T i)] {σ : Γ.ι → Type} [∀ i, Enc (σ i)]
  {ex : Γ.ι → Bool} {ans : ∀ i, AllowedAnswers (T i)}
  {I : ∀ i, σ i → Prop}

/-- A handler of the queries in `ok` whose answers are small in terms of the query. -/
abbrev ServingOn (Γ : Ctx) {S T : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (T i)]
    {σ : Γ.ι → Type} [∀ i, Enc (σ i)] (ok : ∀ i, (S i).Query → Prop) (ex : Γ.ι → Bool) (ans : ∀ i, AllowedAnswers (T i))
    (I : ∀ i, σ i → Prop) (h : ∀ i q, σ i → Process (T i) ((S i).Answer q × σ i)) : Prop :=
  Step (Γ.query S ok) (fun p => ex p.1) (fun p => ans p.1) (fun p => I p.1) (fun p => I p.1) fun p => h p.1 p.2.1

/-- A handler whose answers are small in terms of the query. -/
abbrev Serving (Γ : Ctx) {S T : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (T i)] {σ : Γ.ι → Type}
    [∀ i, Enc (σ i)] (ex : Γ.ι → Bool) (ans : ∀ i, AllowedAnswers (T i)) (I : ∀ i, σ i → Prop)
    (h : ∀ i q, σ i → Process (T i) ((S i).Answer q × σ i)) :
    Prop :=
  ServingOn Γ (fun _ _ => True) ex ans I h

end QL.Cryptography
