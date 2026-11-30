/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Close.Words.Shapes
import QL.Data.Sizes.Rules
public import QLStatement.Base.Model.Quantum
import QLStatement.Base.Model.Crypto
public import QL.Run.Texts.Ask
import QL.Data.Basic.Prefix

/-! # Bounds of the coherent forms -/

public section

namespace QL

open Common

theorem Common.PolyOracleProgram.CoherentWithState.mono {α γ G G' : Type} [Enc α] [Enc γ] [Gates G] [Gates.Matrices G]
    [Gates G'] [Gates.Matrices G'] [Enc G'] {P : PolyOracleProgram} {u : ℕ} {x : α} {C : QuantumCircuit G} {σ : C.State}
    {ok ok' : Template G' → Prop} {Q T Q' T' : ℕ} {Φ Φ' : PMF (Option γ) → Prop}
    (h : P.CoherentWithState u x C σ ok Q T Φ) (hok : ∀ S, ok S → ok' S) (hQ : Q ≤ Q') (hT : T ≤ T')
    (hΦ : ∀ μ, Φ μ → Φ' μ) : P.CoherentWithState u x C σ ok' Q' T' Φ' :=
  have := h.runs.total
  ⟨h.runs.mono (fun _ => le_rfl) (fun S => .imp_right (hok S)) le_rfl hΦ, h.calls.mono hQ, h.size.mono hT⟩

theorem Common.PolyOracleProgram.Coherent.mono {α γ G G' : Type} [Enc α] [Enc γ] [Gates G] [Gates.Matrices G] [Gates G']
    [Gates.Matrices G'] [Enc G'] {P : PolyOracleProgram} {u : ℕ} {x : α} {C : QuantumCircuit G}
    {Q T Q' T' : ℕ} {Φ Φ' : PMF (Option γ) → Prop} (h : P.Coherent u x C Q T Φ G') (hQ : Q ≤ Q') (hT : T ≤ T')
    (hΦ : ∀ μ, Φ μ → Φ' μ) :
    P.Coherent u x C Q' T' Φ' G' :=
  ⟨h.runs.imp hΦ, h.calls.mono hQ, h.size.mono hT⟩

/-- A polynomially bounded number, in terms of the length of the input. -/
theorem PBd.exists_le_told_pow {ι : Type} {u c : ι → ℕ} {α : ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i}
    (hc : PBd (told u x) c) (e : ℕ) : ∃ᵈ d : ℕ, ∀ i,
    c i ≤ ((bitsOf (x i)).length + u i + 2) ^ d ∧
      2 * (leafCount (x i) + u i + 2) ^ e ≤ ((bitsOf (x i)).length + u i + 2) ^ d := by
  obtain ⟨d, le⟩ := hc.exists_le
  refine ⟨2 * d ⊔ (e + 1), fun i => ?_⟩
  have short := leafCount_le_length_bitsOf (x i)
  refine ⟨(le i).trans ?_,
    (Nat.mul_le_mul_right _ (Nat.le_add_left 2 _)).trans ((pow_succ' ..).ge.trans (by gcongr <;> omega))⟩
  calc _ = (u i + leafCount (x i) + 1 + 2) ^ d := by simp [leafCount, Nat.add_right_comm]
    _ ≤ (((bitsOf (x i)).length + u i + 2) ^ 2) ^ d := by gcongr; nlinarith
    _ ≤ _ := by
      rw [← pow_mul]
      gcongr
      omega

end QL
