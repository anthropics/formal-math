/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Library.Beads.Sort
public import QL.Run.Long.Paced.Calls
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Cases

/-! # Long data: lines of a text whose values are short objects or long lists -/

public section

namespace QL.Paced


variable {Γ : Ctx} {B : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {T C : Γ.ι → ℕ} {S : Γ.ι → Interface}
  [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] {ans : ∀ i, AllowedAnswers (S i)}

variable {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {a : ∀ i, α i} {l : List ℕ}
  {f : ∀ i, α i → Alg (S i) (β i)}

/-- A line whose value is computed from long objects and handed to the rest. -/
theorem stepBead (ha : Bead Γ B T M a)
    (hf : Poly (Γ.ext α fun i x => x = a i) (fun p => a p.1) →
      Paced (Γ.ext α fun i x => x = a i) (fun p => B p.1) (fun p => T p.1) (fun p => M p.1) (fun p => ans p.1)
        fun p => f p.1 (a p.1)) : Paced Γ B T M ans fun i => (Alg.step l (a i)).bind (f i) :=
  .load (f := fun i x => (Alg.step l x).bind (f i)) ha.lng ha.short
    (.step_bind .var (at_value hf))

/-- A line whose value is a long list, made in time `C`; the rest reads the record. -/
theorem stepBeads {a : ∀ i, List (α i)} {f : ∀ i, List (α i) → Alg (S i) (β i)}
    (ha : Beads Γ B C M a) (hT : Fit Γ (fun i => T i) C)
    (hf : Beads (Γ.hid _ fun i => (Alg.step l (a i)).Out (ans i)) (fun p => enc p.2.1.val :: B p.1) (fun p => C p.1)
      (fun p => M p.1) (fun p => a p.1) → Paced (Γ.hid _ fun i => (Alg.step l (a i)).Out (ans i))
        (fun p => enc p.2.1.val :: B p.1) (fun p => T p.1) (fun p => M p.1) (fun p => ans p.1) fun p => f p.1 (a p.1)) :
    Paced Γ B T M ans fun i => (Alg.step l (a i)).bind (f i) :=
  have recorded := (Paced.stepLong (ans := ans) l ha.lng).var.congr fun p => Alg.out_step.1 p.2.2
  ((Paced.stepLong l ha.lng).monoT hT).bind
    ((hf ⟨recorded, ha.small.weaken, ha.lg.weaken⟩).congr fun p => by rw [Alg.out_step.1 p.2.2])

/-- The last line of a text. -/
theorem stepEnd (ha : Bead Γ B T M a) : Paced Γ B T M ans fun i => Alg.step l (a i) :=
  .step l ha.lng ha.short

end QL.Paced
