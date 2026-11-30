/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Applying
public import QLStatement.Base.Tie.Given.Inside
public import QLStatement.Base.Tie.Party.Course

/-! TRUSTED. The circuit of a given program. -/

public section

namespace QL

open Common Cryptography

variable {I O : Type} [Enc I] [Enc O] (R : I → Text outcomeSig (Option O))

/-- The unitary circuit that carries out the text `R x` when its input register holds `x`; the output register spells
the output, and the given circuit answers the queries. -/
@[expose] def running : Construction := fun _ _ 𝓢 a o 𝓢' =>
  ∃ (r : ℕ) (E : ∀ ⦃a o⦄ (𝓢 : Socket a o), _ → Caller 𝓢.W r _), purification E 𝓢 𝓢' ∧ ∀ x, (bitsOf x).length ≤ a ∧
    ((E 𝓢 fun k : Fin a => (bitsOf x).getD k false).map fun z : Fin o → Bool => reading (.ofFn z)).Enacts (R x) 0
      (𝓢.answer reading)

/-- The algorithm `A` calls the circuit for the runs `R x` of given programs (`Code.Draw`, `RunQ`); a circuit for which
a run asks is applied gate by gate, by a universal circuit. -/
@[expose] def Printed.running {α : Type} (A : Printed α) : Printed α := fun _ _ 𝓢 s =>
  ∃ ok, (∀ x C, (R x).party.Asked ⊤ C → ok C) ∧ (A.after (QL.running R)).after (applying ok) 𝓢 s

end QL
