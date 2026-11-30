/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Notions

/-! # Strings as inputs and outputs of the machine; string functions

A program is started with the size `|x|` and the words of `x`. An output of variable length is read off the last
store at no cost, so each notion bounds its length. -/

namespace Crypto.Complexity

/-- A bit string as the machine's input words: bit `i` is bit `i % 64` of word `i / 64`. -/
@[expose] public def inputWords (x : List Bool) : List Word := toWords (BitVec.ofBoolListLE x)

/-- The bits of a word, low bit first. -/
@[expose] public def bitList {n : ℕ} (x : BitVec n) : List Bool := (List.range n).map x.getLsbD

/-- The store holds `y`: its length in address register 2, its bits at the address in address register 0. -/
@[expose] public def HoldsString (y : List Bool) (D : Prog.Store) : Prop :=
  D.aregs 2 = y.length ∧ ∀ i (hi : i < y.length), (D.mem (D.aregs 0 + i / 64)).getLsbD (i % 64) = y[i]

namespace Machine

/-- On the input `x` the program halts in time `T` and space `S` and puts out `y`, of length at most `T`. -/
public structure Outputs (P : Prog Empty Empty) (x y : List Bool) (T : ℕ) (S : ℕ∞ := ⊤) : Prop where
  halts : ∀ r ∈ P.run .empty nofun nofun [x.length] T (inputWords x) 0, r.halted ∧ r.space ≤ S
  short : y.length ≤ T
  holds : ∀ r ∈ Prog.exec .empty nofun nofun T (.start P [x.length] (inputWords x) []), HoldsString y r.1.C

/-- The probability, over its measurements, that `P` halts on `x` in time `T` with the result `y`: the trusted `run`
reads as many bits as `y` has, at the address in address register 0. -/
@[expose] public noncomputable def outProb (P : Prog Empty Empty) (T : ℕ) (x : List Bool) {m : ℕ} (y : BitVec m) : ℝ :=
  Prog.haltedPayoff (fun r => if r.out = y then 1 else 0) (P.run .empty nofun nofun [x.length] T (inputWords x) m)

/-- One classical program halts in polynomial time on every list of words, and puts out `f x` on the words of `x`. -/
@[expose] public def PolyTimeStr (f : List Bool → List Bool) : Prop :=
  ∃ (P : Prog Empty Empty) (c : ℕ), P.classical ∧ (∀ n, P.Uses .empty [n] { time := poly c n }) ∧
    ∀ x, Outputs P x (f x) (poly c x.length)

/-- One classical program puts out `f x`, polynomially long, on each `x` in polynomial space; the time is free. -/
@[expose] public def PolySpaceStr (f : List Bool → List Bool) : Prop :=
  ∃ (P : Prog Empty Empty) (c : ℕ), P.classical ∧
    ∀ x, (f x).length ≤ poly c x.length ∧ ∃ T, Outputs P x (f x) T (poly c x.length)

end Machine

/-- The string function of a typed family: the `m.eval |x|` bits of `f |x| x`, low bit first. -/
@[expose] public def strFn (m : LenExpr) (f : (n : ℕ) → BitVec n → BitVec (m.eval n)) (x : List Bool) : List Bool :=
  bitList (f x.length (BitVec.ofBoolListLE x))

end Crypto.Complexity
