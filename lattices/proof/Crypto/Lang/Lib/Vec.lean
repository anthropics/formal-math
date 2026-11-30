/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Proc
public import Crypto.Lang.Lib.Views

/-! # Vectors of words: copy, fill, exclusive or, equality -/

namespace Crypto.Lang

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {n : ℕ} (x y : Fin n → Word) (c : Word)

/-- `y := x` -/
@[expose] public proc copy {n : ℕ} (size n) (in x : vec n) (var y : vec n) :=
  for a in x, b in y do b := a

@[den] public theorem den_copy : ⟦copy⟧ { x } { y } = .done { y := x } := by
  run_proc [copy]

/-- `c` in every entry of `y`. -/
@[expose] public proc fill {n : ℕ} (size n) (in c : word) (var y : vec n) :=
  for b in y do b := c

@[den] public theorem den_fill : ⟦fill⟧ { c } { y } = .done { y := fun _ => c } := by
  run_proc [fill]

/-- `y := y ⊕ x` -/
@[expose] public proc xorInto {n : ℕ} (size n) (in x : vec n) (var y : vec n) :=
  for a in x, b in y do b := b ^^^ a

@[den] public theorem den_xorInto :
    ⟦xorInto⟧ { x } { y } = .done { y := fun i => y i ^^^ x i } := by
  run_proc [xorInto]

/-- `c := [x = y]` -/
@[expose] public proc equal {n : ℕ} (size n) (in x y : vec n) (var c : word) :=
  c := 1
  for a in x, b in y do c := c &&& weq a b

@[den] public theorem den_equal : ⟦equal⟧ { x, y } { c } = .done { c := bitW (x = y) } := by
  simp only [equal, den]
  refine congrArg _ ((foldl_eq (fun k => (bitW (∀ i : Fin n, i < k → x i = y i), ())) (by simp) fun i => ?_).trans
    (by simp [funext_iff]))
  rw [bitW_and]; congr 2; grind

end Crypto.Lang
