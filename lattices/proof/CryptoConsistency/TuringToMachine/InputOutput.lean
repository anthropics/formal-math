/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Strings.Input
public import CryptoConsistency.TuringToMachine.OneStep
public import Crypto.Lang.Lib.BitArray
import Crypto.Words.Memory
import Batteries.Data.BitVec.Lemmas

/-! # Before and after the run: the input goes on its stack, the output is read off its stack -/

namespace Crypto.Complexity.TuringToMachine

open Turing Function Lang TM2

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {H : ℕ} (A : TM2ComputableAux Bool Bool)

/-- Push the bits `x`, the last one first. -/
@[expose] public noncomputable proc pushBits {n H : ℕ} (size n H) (in x : vec n) (var m : Columns A H) :=
  for a in rev x do
    if a = 0 then push A ⟨_, A.inputAlphabet.symm false⟩ m else push A ⟨_, A.inputAlphabet.symm true⟩ m

/-- The height of a stack of bits, from its two columns. -/
@[expose] public proc height {H : ℕ} (size H) (in x y : vec (H + 1)) (var len : idx (H + 1 + 1)) :=
  len := 0
  for h in range (H + 1), a in x, b in y do
    if a ||| b ≠ 0 then len := h + 1

/-- The length of the input, the height of the columns, the bits of a counter. -/
public context Sizes (n H B : ℕ) where
  size n H B

/-- The length of the output; the words of input and output; the control; the columns; a counter and its carry. -/
public noncomputable context Vars (H B : ℕ) where
  len : idx (H + 1 + 1)
  y : vec (H + 1)
  q : idx (controls A)
  m : Columns A H
  t : vec B
  c : word

/-- The first `n` bits of the words `y` go on the input stack; control and counter start. -/
@[expose] public noncomputable proc before {n H B : ℕ} (h : n ≤ (H + 1) * 64) (in .. Sizes n H B) (var .. Vars A H B) :=
  var bits : vec n
  unpackBits h y bits
  m := 0
  pushBits A bits m
  goto A (control A A.tm.main A.tm.initialState) q m
  t := 0
  c := 0

/-- The bits on the output stack go to the words `y`, their number to `len`. -/
@[expose] public noncomputable proc after {n H B : ℕ} (in .. Sizes n H B) (var .. Vars A H B) :=
  height m[0] m[1] len
  packBits (n := H + 1) (k := H + 1) (Nat.le_mul_of_pos_right _ (by decide)) m[0] y

variable {A} {x z : List Bool} {n B : ℕ}

/-- The variables while the machine is in the configuration `s`. -/
public noncomputable abbrev vars (s : Config A) (len : Fin (H + 1 + 1)) (y : Fin (H + 1) → Word) (t : Fin B → Word)
    (c : Word) : Vars.Val A H B :=
  (len, y, control A s.l s.var, columns A H s.stk, t, c, ())

theorem den_pushBits : ⟦pushBits A⟧ { x := fun i : Fin x.length => bitW x[i.1] } { m := fun _ _ => 0 } =
    .done { m := columns A H (startOn A x).stk } := by
  run_proc [pushBits]
  refine forM_eq (fun i => (columns A H (update (fun _ => []) A.tm.k₀
    ((x.drop (x.length - i)).map A.inputAlphabet.symm)), ())) (by unfold columns; simp [mark]) (fun i => ?_)
    (by simp [initList_eq])
  rw [show x.length - i = x.length - (i + 1) + 1 by omega, List.drop_eq_getElem_cons (i := _ - (_ + 1)) (by omega)]
  cases e : x[x.length - (i + 1)] <;> simp [den_push, e]

/-- The variables hold the start. -/
public theorem den_before (h : x.length ≤ (H + 1) * 64) (r : Sizes.Val x.length H B) (len q m t c) :
    let y (j : Fin (H + 1)) := Prog.memOf (inputWords x) j
    ⟦before (Θ := Θ) A (B := B) h⟧ r (len, y, q, m, t, c, ()) = .done (vars (startOn A x) len y (fun _ => 0) 0) := by
  have bits (i : Fin x.length) : (natOfWords fun j : Fin (H + 1) => Prog.memOf (inputWords x) j).testBit i = x[i.1] :=
    (testBit_natOfWords_input x (by rw [words_eq]; omega) i).trans (List.getD_eq_getElem ..)
  unpack r
  run_proc [before, goto, den_unpackBits, bits, den_pushBits]
  rfl

theorem den_height (h : z.length ≤ H + 1) (len) :
    ⟦height⟧ { x := fun i : Fin (H + 1) => bitW (z[i.1]? = some true), y := fun i => bitW (z[i.1]? = some false) }
      { len } = .done { len := ⟨z.length, by omega⟩ } := by
  run_proc [height]
  refine congrArg (fun x => ITree.done (x, ())) ((foldl_eq (fun i => (⟨min i z.length, by omega⟩ : Fin _)) (by simp)
    fun i => ?_).trans (by simp [h]))
  by_cases hi : i < z.length
  · cases e : z[i.1] <;> simp [hi, e]
  · simp [hi, Nat.min_eq_right (Nat.not_lt.1 hi), Nat.min_eq_right ((Nat.not_lt.1 hi).trans (Nat.le_succ _))]

/-- The words of the string `z`. -/
public def outputWords (H : ℕ) (z : List Bool) : Fin (H + 1) → Word :=
  wordsOfBits _ (.ofFnLE fun i : Fin (H + 1) => z[i.1]? = some true)

/-- The words hold the string. -/
public theorem bits_outputWords (h : z.length ≤ H + 1) :
    (List.range z.length).map (natOfWords (outputWords H z)).testBit = z :=
  List.ext_getElem (by simp) fun i _ hi => by
    simp [outputWords, hi, show i < H + 1 by omega, show i < 64 * (H + 1) by omega]

theorem haltWith_output : (haltWith A z).stk A.tm.k₁ = z.map A.outputAlphabet.symm := by simp [haltList]

/-- The output is as long as its stack is high. -/
public theorem InColumns.length_le {b : ℕ} (h : InColumns (haltWith A z).stk b) : z.length ≤ b := by
  simpa [haltWith_output] using (h A.tm.k₁).1

/-- The output is read off the halt. -/
public theorem den_after (h : z.length ≤ H + 1) (r : Sizes.Val n H B) (len y t c) :
    ⟦after (Θ := Θ) A (n := n) (B := B)⟧ r (vars (haltWith A z) len y t c) =
      .done (vars (haltWith A z) ⟨z.length, by omega⟩ (outputWords H z) t c) := by
  unpack r
  run_proc [after, outputWords, show columns A H _ ⟨0, _⟩ = _ from columns_output haltWith_output true _,
    show columns A H _ ⟨1, _⟩ = _ from columns_output haltWith_output false _, den_height h, den_packBits]

end Crypto.Complexity.TuringToMachine
