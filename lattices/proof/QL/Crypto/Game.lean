/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Party.Eff.Adversary
import QL.Prob.Test.Planted
import QL.Text.Party.Laws
public import QL.Text.Alg.Compare.Loops

/-! # Repetition of a party; estimating a probability -/

public section

namespace QL

open Cryptography

variable {Γ : Ctx} {ex : Γ.ι → Bool} {α : Γ.ι → Type} [∀ i, Enc (α i)] {m : Γ.ι → ℕ}

@[poly] theorem EffI.times {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {v : ∀ i, Process (S i) (α i)} (hm : PolyU Γ m) (h : EffI Γ ex ans v) :
    EffI Γ ex ans fun i => Process.times (m i) (v i) :=
  mapM hm.un_units h.weaken

derive_poly Process.estimate

end QL
