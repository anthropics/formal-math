/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Short.ToPoly
public import ConsistencyDefs.Turing
import CryptoConsistency.Theorems.Functions
import CryptoConsistency.Hosting.Declare
import QL.Close.Short.FP

/-! # Polynomial time in the statements is polynomial time on Turing machines

The library `Crypto` proves this for programs that are told the number of bits of their input. The programs of the
statements
are told a number of words, and the string of their input is followed by arbitrary bits. The classes `InP`, `InNP`
and `PPT` are defined through `FP`. -/

namespace QL

open Crypto Complexity Prog

/-! ## From the format of the statements to that of the library -/

/-- The number of words for `n` bits, with room to spare. -/
abbrev room : LenExpr := .add (.div .var 64) (.const 1)

/-- The time for an input of `n` bits. -/
abbrev limit (C : ℕ) : LenExpr := .pow (.mul (.const 64) room) C

variable {V : Prog Empty Empty} {C : ℕ}

theorem PolyTime.within (h : PolyTime V C) (n : ℕ) : V.Within .empty [room.eval n] 0 ((limit C).eval n) :=
  uses_time_iff.1 (h.uses (Nat.le_add_left ..))

/-- The words that `V` is given. -/
def padded (s : List Bool) : List Word := readWords (memOf (inputWords s)) 0 (room.eval s.length)

/-- What `V` has written when it halts. -/
noncomputable def written (V : Prog Empty Empty) (C : ℕ) (s : List Bool) : List Bool :=
  let T := (limit C).eval s.length
  Complexity.bitList (V.result .empty nofun [room.eval s.length] (padded s) T T)

theorem PolyTime.computable_written (h : PolyTime V C) : Machine.PolyTimeStr (written V C) :=
  polyTimeStr_result room room (limit C) h.classical (limit C).polyBd h.within

theorem gives_padded {α : Type} [Enc α] (x : α) : Gives (room.eval (bitsOf x).length) (padded (bitsOf x)) x := by
  have fits : (bitsOf x).length < 64 * room.eval (bitsOf x).length := by
    simp only [LenExpr.eval]
    omega
  refine ⟨by simp [padded, readWords], List.prefix_iff_getElem.2 ⟨by simpa using fits.le, fun i hi => ?_⟩⟩
  have word : (padded (bitsOf x))[i / 64]? = some (memOf (inputWords (bitsOf x)) (i / 64)) := by
    simp [padded, readWords, show i / 64 < room.eval (bitsOf x).length by omega]
  rw [List.getElem_ofFn, testBit_wordsNum, word, Option.getD_some, getLsbD_input, List.getD_eq_getElem _ _ hi]

theorem prefix_written {α β : Type} [Enc α] [Enc β] {x : α} {y : β} (maps : Maps V C x y) :
    true :: bitsOf y <+: written V C (bitsOf x) := by
  let T := (limit C).eval (bitsOf x).length
  have spelt : Says (V.result .empty nofun [room.eval (bitsOf x).length] (padded (bitsOf x)) T T) y :=
    (maps _ _ (gives_padded x)).2
  refine spelt.trans (List.prefix_iff_getElem.2 ⟨by simp [written, T], fun j _ => ?_⟩)
  simp only [written, T, List.getElem_ofFn, getElem_bitList]

/-! ## The two notions agree -/

variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i} {f : ∀ i, β i}

/-- The interpreter runs a program in the format of the library. -/
theorem poly_of_computable {g : List Bool → List Bool} (h : Machine.PolyTimeStr g)
    (writes : ∀ i, true :: bitsOf (f i) <+: g (bitsOf (x i))) : Poly (.given x) f := by
  obtain ⟨P, c, classical, uses, h⟩ := h
  have string : Poly (.given x) fun i => bitsOf (x i) := Poly.given.bitsOf
  have length := string.un_length
  have input : Poly (.given x) fun i => inputWords (bitsOf (x i)) := Poly.given.wordsOf.congr fun i =>
    ((congrArg toWords (ofBoolListLE_eq _)).trans (Tape.word_eq_pack _)).symm
  have time : PolyU (.given x) fun i => poly c (bitsOf (x i)).length := by unfold poly; poly
  have told : PBd (.given x) fun i => [(bitsOf (x i)).length].sum := length.bd.of_le fun _ => by simp
  refine .of_says time (.result P (length.toPoly.cons .nil) told input time time (fun _ => classical) fun i O R l _ =>
    (uses _).time O R l trivial) fun i => ?_
  have out := h (bitsOf (x i))
  refine (writes i).trans (List.prefix_iff_getElem.2 ⟨by simpa using out.short, fun j hj => ?_⟩)
  rw [List.getElem_ofFn]
  exact (out.getLsbD_result classical hj (hj.trans_le out.short)).symm

/-- `f i` is computed from `x i` in polynomial time on the machine iff a Turing machine (Mathlib's `TM2`), given the
string of `x i`, writes a one and the string of `f i` in polynomial time. -/
public theorem fp_iff_turing : FP x f ↔ ∃ g, TM2.PolyTimeStr g ∧ ∀ i, true :: bitsOf (f i) <+: g (bitsOf (x i)) :=
  ⟨fun ⟨V, C, time, maps⟩ =>
      ⟨written V C, polyTimeStr_iff.1 time.computable_written, fun i => prefix_written (maps i)⟩,
    fun ⟨_, machine, writes⟩ => (poly_of_computable (polyTimeStr_iff.2 machine) writes).fp⟩

end QL
