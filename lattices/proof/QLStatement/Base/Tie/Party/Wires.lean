/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Wiring
public import QLStatement.Base.Tie.Party.Unfold

/-! TRUSTED; no machine here. A Boolean circuit carries out a text: the values of the printed lines stand on wires that
are chosen before the input. As for programs, how a value is computed between two records, and whether
it is the one that is used later, is not seen. What the circuit returns is said beside these clauses,
for the same inputs. -/

public section

namespace QL.BoolCircuit

open Cryptography

variable {ι α : Type}

/-- One list of wires serves all inputs `x i` with `ok i`: its values begin with the word of the list `r i`. Bits that
are the same for all these inputs may be constants, and copies of input bits may be input wires. -/
@[expose] def Records (C : BoolCircuit) (ok : ι → Prop) (x : ι → BitSequence) (r : ι → List BinaryTree) : Prop :=
  ∃ W, ∀ i, ok i → bitsOf (r i) <+: eval { C with outputs := W } (x i)

/-- On the input `x i` the circuit carries out the text `t i`, which draws nothing. -/
@[expose] def Runs (C : BoolCircuit) (ok : ι → Prop) (x : ι → BitSequence) (t : ι → Text silent α) : Prop :=
  (∀ i, ok i → (t i).Certain) ∧ C.Records ok x fun i => ((t i).upTo []).1

/-- The same for algorithms with loops, which are unrolled. -/
@[expose] def RunsAlg (C : BoolCircuit) (ok : ι → Prop) (x : ι → BitSequence) (t : ι → Alg silent α) : Prop :=
  ∃ u, (∀ i, ok i → (t i).Unfolds ⊤ (u i)) ∧ C.Runs ok x u

end QL.BoolCircuit
