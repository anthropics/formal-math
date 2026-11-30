/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Requests
public import Crypto.Quantum.Gate
import Mathlib.Tactic.DeriveFintype

/-! # The selectors by which a round of the tableau reads a request -/

namespace Crypto.Complexity.Tableau

open Requests

/-- The kinds of selector; a round has one wire of each kind for each position of the bank. -/
public inductive Selector : Type where
  /-- the position is operand `j` of a request for gate `g` -/
  | operand (g : Gate) (j : Fin g.numQubits)
  /-- the position is to be measured -/
  | measured
  /-- the bank is resized, and the position lies outside it -/
  | dropped
deriving Fintype

/-- The value of a selector at position `l` under a request. -/
@[expose] public def selects : Request ℕ → Selector → ℕ → Bool
  | .gate g q, .operand g' j, l => if h : g' = g then q (j.cast (by rw [h])) = l else false
  | .meas p, .measured, l => p = l
  | .resize w, .dropped, l => w ≤ l
  | _, _, _ => false

end Crypto.Complexity.Tableau
