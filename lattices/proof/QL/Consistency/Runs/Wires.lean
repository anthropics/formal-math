/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Party.Wires
import QL.Circuit.Wiring.Formed
import QL.Circuit.Wiring.Outputs
import QL.Run.Party.Texts.Tape
public import QL.Text.Party.Shown

/-! # What a circuit that carries out a text has on its wires -/

public section

namespace QL.BoolCircuit

open Circuit Cryptography Process

variable {ι α : Type} {C : BoolCircuit} {ok : ι → Prop} {x : ι → BitSequence}

/-- CONSISTENCY of `Runs`: the wires hold the records of every execution of the text. -/
theorem Runs.holds_traced {t : ι → Text silent α} (h : C.Runs ok x t) :
    ∃ W, ∀ i, ok i → ∀ p ∈ (t i).traced.support, bitsOf p.1 <+: eval { C with outputs := W } (x i) := by
  obtain ⟨certain, W, holds⟩ := h
  refine ⟨W, fun i hi p hp => ?_⟩
  obtain rfl : p = _ := by simpa [(certain i hi).traced] using hp
  exact holds i hi

/-- CONSISTENCY of `RunsAlg`: whichever party unrolls the loops, the algorithm has exactly one complete execution, and
the wires hold its records. -/
theorem RunsAlg.holds_shown {t : ι → Alg silent α} (h : C.RunsAlg ok x t) : ∃ W, ∀ i, ok i →
    ∃ l a, (∀ l' a', (t i).Shown .listed l' (some a') ↔ l' = l ∧ a' = a) ∧
      bitsOf l <+: eval { C with outputs := W } (x i) := by
  obtain ⟨u, unfolds, -, W, holds⟩ := h
  exact ⟨W, fun i hi => ⟨_, _, fun _ _ => (unfolds i hi).shown_iff, holds i hi⟩⟩

/-- Each bit of the word of the records is the value of one wire, the same for all inputs. -/
theorem Records.exists_wire {r : ι → List BinaryTree} (h : C.Records ok x r) (k : ℕ) : ∃ w : Wire, ∀ i, ok i →
    ∀ b ∈ (bitsOf (r i))[k]?, w.value id (x i) (C.values (binary false BinaryGate.value) id (x i)) = b := by
  obtain ⟨W, holds⟩ := h
  refine ⟨W.getD k (.const false), fun i hi b hb => ?_⟩
  obtain ⟨rest, e⟩ := holds i hi
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  have same := congrArg (·[k]?) e
  simp only [List.getElem?_append_left hk, List.getElem?_eq_getElem hk, eval, evalWith, List.getElem?_map] at same
  obtain ⟨w, hw, value⟩ := Option.map_eq_some_iff.1 same.symm
  rw [List.getD_eq_getElem?_getD, hw]
  exact value

end QL.BoolCircuit
