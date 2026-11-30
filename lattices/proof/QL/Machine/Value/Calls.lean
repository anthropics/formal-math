/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Value.Basic
public import Crypto.Comp.Cases

/-! # Valuations that speak of calls only; steps that are paid later -/

public section

namespace QL.Tape

open Crypto Crypto.Comp ITree
open scoped ENNReal

variable {Ω Ξ ω : Type} {Θ : QSig Ω Ξ} {V : FnT (effSig Θ) ω} {τ : ℝ≥0∞}

/-- The calls of a program, as an interface. -/
@[expose, reducible] def callSig (Θ : QSig Ω Ξ) : Interface := ⟨Σ o, BitVec (Θ.inW o), fun q => BitVec (Θ.outW q.1)⟩

/-- Calls are worth what `E` says; nothing is claimed of other effects. -/
@[expose] noncomputable def byCalls (E : FnT (callSig Θ) ω) : FnT (effSig Θ) ω
  | ⟨.call o, q⟩, f, μ => E ⟨o, q⟩ f μ
  | _, _, _ => ⊤

/-- What `V` says of the calls. -/
abbrev callsOf (V : FnT (effSig Θ) ω) : FnT (callSig Θ) ω := fun q => V ⟨.call q.1, q.2⟩

theorem good_byCalls {E : FnT (callSig Θ) ω} (hE : E.Good ⊤) : (byCalls E).Good ⊤ :=
  .of_apply fun ⟨e, q⟩ f g c le μ => by
    cases e
    case call o => exact hE.le_apply ⟨o, q⟩ _ _ c le μ
    all_goals exact le_add_self

/-! ## Steps that are paid later -/

/-- The steps before a call may be paid after it. -/
@[expose] def Defers {S : Interface} (τ : ℝ≥0∞) (E : FnT S ω) : Prop :=
  ∀ q c f μ, τ * c + E q f μ ≤ E q (fun a μ => τ * c + f a μ) μ

theorem Defers.byCalls {E : FnT (callSig Θ) ω} (h : Defers τ E) : Defers τ (byCalls E) := by
  rintro ⟨e, q⟩ c f μ
  cases e
  case call o => exact h ⟨o, q⟩ c f μ
  all_goals exact le_top

theorem Defers.val {α : Type _} (h : Defers τ V) (hV : V.Good ⊤) (t : Comp Θ α) (c) (f : α → ω → ℝ≥0∞) (μ) :
    τ * c + val V t f μ ≤ val V t (fun a μ => τ * c + f a μ) μ := by
  induction t generalizing μ with
  | done => exact le_rfl
  | ask e q k ih => exact (h ⟨e, q⟩ c _ μ).trans (hV.mono_apply ⟨e, q⟩ (fun a _ => ih a) μ)

end QL.Tape
