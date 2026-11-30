/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Strings
public import Mathlib.Computability.Language

/-! # Deciding a language, alone or with an oracle for another one

One oracle answers membership in `L`. Its queries have `poly d n` bits by definition, `d` being the program's choice
(the convention of a bounded query tape: PSPACE^PSPACE = PSPACE depends on it). A query spells the bits below its
highest 1, so that every shorter string can be asked. -/

namespace Crypto.Complexity

/-- The strings of length `n`. -/
public abbrev Strings (n : ℕ) : Type := {x : List Bool // x.length = n}

open Classical in
/-- The verdict on `x` as a bit. -/
@[expose] public noncomputable def verdictBit (L : Language Bool) (x : List Bool) : BitVec 1 := if x ∈ L then 1 else 0

/-- Decide membership in `K`. -/
@[expose, reducible] public noncomputable def decision (K : Language Bool) (n : ℕ) : Problem Empty Empty :=
  .compute (α := Strings n) (inputWords ·.1) fun x => verdictBit K x.1

/-- The string a query spells: its bits below the highest 1, low bit first; both 0 and 1 spell the empty string. -/
@[expose] public def spelled {w : ℕ} (q : BitVec w) : List Bool := q.toNat.bits.dropLast

/-- One oracle: `w` bits in, one bit out, price 1, asked classically or coherently. -/
public abbrev askArity (w : ℕ) : Arity Unit Unit :=
  { inLen _ := w, outLen _ := 1, price _ := 1, emb _ := (), qprice _ := 1, qdepth _ := 1 }

/-- The oracle for `L`. -/
@[expose] public noncomputable def member (L : Language Bool) {w : ℕ} : Oracle (askArity w) :=
  fun _ _ q => verdictBit L (spelled q)

/-- Decide membership in `K` with an oracle for `L`, asked classically or coherently. -/
@[expose, reducible] public noncomputable def decisionWith (L : Language Bool) (d : ℕ) (K : Language Bool) (n : ℕ) :
    Problem Unit Unit :=
  { ar := askArity (poly d n), Inst := Strings n, input := (inputWords ·.1), oracle _ := member L
    outLen := 1, score x _ y := winScore (y = verdictBit K x.1) }

end Crypto.Complexity
