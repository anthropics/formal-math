/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Device.Views
public import QL.Close.Short.Words
public import QL.Text.Alg.Records.Strays

/-! # What programs with an oracle on words show -/

public section

namespace QL

open Crypto Machine Behavior

/-- One exchange; the answer is the list of the bits of a word. -/
@[expose] def bitCall (W : ℕ) : ∀ q, Behavior (Sight (oracleAndCoin W)) (bitSig.Answer q)
  | none => once fun y l => ∃ a : Word, y = bitList a ∧ l.map (·.1) = [.call ⟨none, (0 : BitVec 0), a⟩]
  | some q => once fun y l => ∃ a, y = bitList a ∧ l.map (·.1) = [.call ⟨some none, word W q, a⟩]

/-- Single exchanges with allowed answers. -/
abbrev Machine.wordDisplay {W : ℕ} (allowed : BitVec W → BitVec W → Prop) :
    Display bitSig (Sight (oracleAndCoin W)) := (Display.plain.withCalls (bitCall W)).within (bitAns allowed)

theorem Machine.closed_wordDisplay {W : ℕ} {allowed : BitVec W → BitVec W → Prop} : (wordDisplay allowed).Closed :=
  (closed_withCalls fun q => by cases q <;> exact closed_once _).within

end QL
