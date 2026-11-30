/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stages.Rules.Acts

/-! # Amplitudes beside blank wires -/

public section

namespace QL

/-- An amplitude on some wires, the others being in the state `|0⟩`. -/
@[expose] noncomputable def Amp.ext {ι κ : Type} (e : ι → κ) : Amp ι →ₗ[ℂ] Amp κ :=
  Acts.push (Function.extend e · fun _ => false)

section
variable {ι κ : Type} {e : ι → κ} (he : e.Injective)
include he

theorem Amp.ext_extend (ψ : Amp ι) (u : ι → Bool) : Amp.ext e ψ (Function.extend e u fun _ => false) = ψ u :=
  (Function.extend_injective he _).extend_apply ψ _ u

open Classical in
theorem Amp.ext_apply (ψ : Amp ι) (y : κ → Bool) :
    Amp.ext e ψ y = if Function.extend e (y ∘ e) (fun _ => false) = y then ψ (y ∘ e) else 0 := by
  split
  · rw [← Amp.ext_extend he ψ, ‹Function.extend e _ _ = y›]
  · refine Function.extend_apply' ψ (fun _ => (0 : ℂ)) y ?_
    rintro ⟨u, rfl⟩
    exact ‹¬_› (by rw [Function.extend_comp he])

theorem Amp.ext_ket (u : ι → Bool) : Amp.ext e (.ket u) = .ket (Function.extend e u fun _ => false) :=
  Acts.push_ket (Function.extend_injective he _) u

end

end QL
