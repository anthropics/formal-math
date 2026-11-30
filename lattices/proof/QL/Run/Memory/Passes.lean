/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Long.Paced.Loops
import QL.Run.Long.Rules.Texts
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Loops
public import QL.Run.Long.Paced.Calls
import QL.Comb.List.Sorted
import QL.Poly.Tactic.Reuse.Keep
public import QL.Data.Index.Choices
import QL.Run.Memory.Access

/-! # Passes with a counter: their time -/

public section

namespace QL

open Alg

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
  {ans : ∀ i, AllowedAnswers (S i)} {n : Γ.ι → ℕ}

namespace Paced

variable [∀ i, SigBig (S i)] {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {T c : Γ.ι → ℕ}

theorem each {ans : ∀ i, AllowedAnswers (S i)} {f : ∀ i, ℕ → Alg (S i) Unit} (hn : Poly Γ n)
    (hf : Paced (Γ.ext (fun _ => ℕ) fun i j => j < n i) (fun p => V p.1) (fun p => c p.1) (fun p => M p.1)
      (fun p => ans p.1) fun p => f p.1 p.2.1)
    (hT : Fit Γ (fun i => T i) fun i => n i * (c i + 1)) : Paced Γ V T M ans fun i => each (n i) (f i) :=
  forRange (fun i _ => c i) (hT.of_le fun _ => by simp) (fun _ _ _ => True) (fun _ => trivial)
    (fun _ _ _ _ _ _ _ => trivial) hn (.const ()) hf.weakenHid

/-- Each round is a short text. -/
theorem eachFeas {ans : ∀ i, AllowedAnswers (S i)} {f : ∀ i, ℕ → Alg (S i) Unit} (hn : Poly Γ n)
    (hf : Brisk (Γ.ext (fun _ => ℕ) fun i j => j < n i) (fun p => ans p.1) fun p => f p.1 p.2.1)
    (short : ∀ i j, (f i j).Asks (ans i) SigBig.Small) (hT : Fit Γ (fun i => T i) n) :
    Paced Γ V T M ans fun i => .each (n i) (f i) :=
  each (c := fun _ => 0) hn (feas hf fun _ => short _ _) (hT.of_le fun _ => by simp)

end Paced

end QL
