/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Applied
public import QL.Quantum.Texts.Gates.Undo
public import QL.Quantum.Listing.Words.Within
public import QL.Quantum.Density.Unitary
import QL.Quantum.Density.Read

/-! # The steps of a circuit are replaced by words from a table -/

public section

namespace QL

open Crypto Matrix Ket Density

variable {G : Type} [Gates G] [Gates.Matrices G] {δ : ℝ} {n : ℕ}

namespace Common.WordTable

variable (W : WordTable G δ)

/-- The gates of the machine that apply a step. -/
@[expose] def gates : Step n G → List (Placed n)
  | .gate g => (W.word false g.gate).map (·.move g.distinct)
  | .inverse g => (W.word true g.gate).map (·.move g.distinct)
  | .measure _ => []

theorem within_gate (g : Placed n G) : Placed.Within δ [g] (W.gates (.gate g)) := (W.near g.gate).move g.distinct

theorem circuitOp_inverse (g : Placed n G) :
    circuitOperator (W.gates (.inverse g)) = (circuitOperator (W.gates (.gate g)))ᴴ := by
  simp only [gates, circuitOp_move, W.undoes, onQubits_conjTranspose]

/-- The errors of the words add up. -/
theorem near_circuit [Gates.Lawful G] (h₀ : 0 ≤ δ) (C : Density.StepList n G) :
    NearUpToPhase (C.length * δ) (circuitOperator (C.flatMap W.gates)) C.matrix := by
  have gate (g : Placed n G) : NearUpToPhase δ (circuitOperator (W.gates (.gate g))) g.operator := by
    simpa [circuitOperator] using Placed.within_iff.1 (W.within_gate g)
  have step : ∀ s, NearUpToPhase δ (circuitOperator (W.gates s)) s.matrix
    | .gate g => gate g
    | .inverse g => W.circuitOp_inverse g ▸ (gate g).adj
    | .measure _ => .refl h₀
  simpa [circuitOp_words] using NearUpToPhase.wordProd fun s (_ : s ∈ C) => ⟨circuitOp_isUnitary _, s.isUnitary, step s⟩

end Common.WordTable

namespace Gates.Compiles

variable [Enc G] {s : ℕ} {down : ℕ → List (Placed (s + 1) G)} {up : ℕ → ∀ g : G, List (Placed (arity g))}
  (words : Compiles G s down up)

/-- The words of a compiler and their inverses. -/
@[expose] def table (t : ℕ) : Common.WordTable G (2⁻¹ ^ t) where
  word inv g := bif inv then Placed.undoAll (up t g) else up t g
  near g := Placed.within_iff.2 <| by
    simpa [circuitOperator, Placed.operator, onQubits_id] using (words.near_up t g).symm
  undoes _ := Placed.circuitOp_undoAll _

end Gates.Compiles

end QL
