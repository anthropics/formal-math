/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Party.Eff.Uniform

/-! # Adversaries: parties that are efficient whatever they are answered -/

public section

namespace QL

open Cryptography Process

/-- An adversary: efficient in terms of a bound for the sizes of the answers, which is given in unary; the number and
the sizes of the queries are bounded whatever the answers. -/
structure Party (Γ : Ctx) {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β : Γ.ι → Type} [∀ i, Enc (β i)]
    (ex : Γ.ι → Bool)
    (t : ∀ i, Process (S i) (β i)) : Prop where
  costs : Γ.Bdd fun i N => (t i).Costs (fun q => (InterfaceCode.q q).size) N
  bounded : EffI Γ.prec (fun p => ex p.1) (fun p _ a => leafCount a ≤ p.2.1.n) fun p => t p.1

variable {Γ Δ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
  {β : Γ.ι → Type} [∀ i, Enc (β i)]
  {ex : Γ.ι → Bool}

namespace Party

variable {t : ∀ i, Process (S i) (β i)}

local_rules [le, cond] Party

local_rules Party

/-! ## The forms for the tactic `poly` -/

end Party

/-- A goal `Eff`, `EffI` or `Party` on a handler for `S ⊞ S'` becomes two goals, for `S` and for `S'`. -/
macro "split_query" : tactic => `(tactic|
  (first | apply Eff.answer_cases | apply Eff.reply_cases | apply EffI.answer_cases | apply EffI.reply_cases |
    apply Party.answer_cases | apply Party.reply_cases) <;> answer_types)

end QL
