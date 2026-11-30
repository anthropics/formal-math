/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Host.Device.Input
public import QL.Text.Alg.Ask.Sampling
public import QL.Host.Device.Source

/-! # Objects on the input and in the result of a program

An object is read and written as the word `BinaryTree.prefixCode` of its encoding. -/

public section

namespace QL

open Machine

namespace Machine

variable {β : Type} [Enc β]

/-- An output is written after a one; the zero word says «failure». -/
@[expose] def mark (y : β) : List Bool := true :: (enc y).prefixCode

/-- «Failure» is written as the zero word. -/
@[expose] def markO (o : Option β) : List Bool := o.elim [] mark

/-- The level at which the program runs when it is told `ps`; it returns as many machine words. -/
@[expose] def Source.words (s : Source) (ps : List ℕ) : ℕ := s.level.eval (Par.params ps)

end Machine

theorem Poly.roundsAt {Γ : Ctx} {s : Γ.ι → ℕ} (hs : Poly Γ s) (a : ℕ × ℕ) : Poly Γ fun i => roundsAt a (s i) := by
  have un (c : ℕ) : PolyU Γ fun _ => c := .of_bd (.const c) (.const c)
  have factor : Poly Γ fun _ => 2 ^ a.1 := (Poly.const 2).nat_pow (un a.1)
  have power : Poly Γ fun i => (s i + 2) ^ a.2 := (hs.nat_add (.const 2)).nat_pow (un a.2)
  exact factor.nat_mul power

theorem PolyU.roundsAt {Γ : Ctx} {s : Γ.ι → ℕ} (hs : PolyU Γ s) (a : ℕ × ℕ) : PolyU Γ fun i => roundsAt a (s i) :=
  .of_bd (hs.toPoly.roundsAt a) (hs.bd.roundsAt a)

end QL
