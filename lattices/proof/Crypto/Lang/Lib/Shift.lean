/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Lib.Vec

/-! # A vector of words as a stack: all entries move -/

namespace Crypto.Lang

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {H : ℕ}

/-- Move the entries one place on and put `b` first. -/
@[expose] public proc shiftIn (b : Word) {H : ℕ} (size H) (var x : vec (H + 1)) :=
  var t : vec H
  copy x[0 ..+ H] t
  copy t x[1 ..+ H]
  x[0] := b

/-- Drop the first entry. -/
@[expose] public proc shiftOut {H : ℕ} (size H) (var x : vec (H + 1)) :=
  var t : vec H
  copy x[1 ..+ H] t
  copy t x[0 ..+ H]
  x[H] := 0

/-- The last entry is lost. -/
public theorem den_shiftIn (b : Word) (f : ℕ → Word) : ⟦shiftIn b⟧ {} { x := fun i : Fin (H + 1) => f i } =
    .done { x := fun i => if i.1 = 0 then b else f (i - 1) } := by
  run_proc [shiftIn]
  refine congrArg (fun x => ITree.done (x, ())) (funext fun i => ?_)
  simp only [Function.update_apply, splice, slice, Fin.ext_iff]; grind

/-- A zero comes in. -/
public theorem den_shiftOut (f : ℕ → Word) (h : f (H + 1) = 0) : ⟦shiftOut⟧ {} { x := fun i : Fin (H + 1) => f i } =
    .done { x := fun i => f (i + 1) } := by
  run_proc [shiftOut]
  refine congrArg (fun x => ITree.done (x, ())) (funext fun i => ?_)
  simp only [Function.update_apply, splice, slice, Fin.ext_iff]; grind

end Crypto.Lang
