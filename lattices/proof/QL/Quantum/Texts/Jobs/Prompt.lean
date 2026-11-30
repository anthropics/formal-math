/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Texts.Jobs.Closing

/-! # Algorithms that terminate in every execution -/

public section

namespace QL

/-- One program carries out the quantum algorithms `t i`, in polynomially many steps in every execution
of positive probability. -/
abbrev Prompt (Γ : Ctx) {β : Γ.ι → Type} [∀ i, Enc (β i)] (t : ∀ i, Alg circSig (β i)) : Prop :=
  Brisk Γ (fun _ => circLaws.ans) t

theorem Prompt.of_any {Γ : Ctx} {β : Γ.ι → Type} [∀ i, Enc (β i)] {t : ∀ i, Alg circSig (β i)}
    (h : Brisk Γ (fun _ => circAns) t) : Prompt Γ t := h.mono fun _ => circAns_of_laws

theorem Alg.Asks.occurs {α : Type} {t : Alg circSig α} {ok} (h : t.Asks circAns ok) : t.Asks circLaws.ans ok :=
  fun J o => h J (o.mono circAns_of_laws)

end QL
