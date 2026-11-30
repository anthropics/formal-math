/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Machine

/-! # The instructions that the machine leaves to its host, and records -/

public section

namespace QL.BinaryTree

/-- Run a circuit, toss a coin or ask: the first of the instructions that the host carries out. -/
@[expose] def circ : BinaryTree := ofUnary 11 ⫶ nil

/-- `(j, s) ↦ nil`, and `s` is pushed on the stack `j`. -/
@[expose] def pushC : BinaryTree := ofUnary 12 ⫶ nil

/-- `j ↦` the top of the stack `j`, which is removed. -/
@[expose] def popC : BinaryTree := ofUnary 13 ⫶ nil

/-- The call to the outside. -/
@[expose] def extC : BinaryTree := ofUnary 14 ⫶ nil

/-- `nil ↦ nil`; the string on top of the stack `0` is recorded, and removed with its mark. -/
@[expose] def stampC : BinaryTree := ofUnary 15 ⫶ nil

/-- An interpreted run ends here; the stack below is kept for its cells only. -/
@[expose] def stopC : BinaryTree := ofUnary 16 ⫶ nil

/-- The instruction comes before `stopC`. -/
abbrev Goes (c : BinaryTree) : Prop := c.op ≤ 15

theorem circ_op : ¬circ.Own := by decide

/-! ## Tests on the number of an instruction -/

/-- `nil` for the instructions that the machine carries out itself. -/
abbrev foreign (c : BinaryTree) : BinaryTree := c.hd.tl.tl.tl.tl.tl.tl.tl.tl.tl.tl

/-- `nil` for the instructions up to `circ`. -/
abbrev pastCall (c : BinaryTree) : BinaryTree := c.foreign.tl

/-- `nil` for the instructions up to `pushC`. -/
abbrev pastPush (c : BinaryTree) : BinaryTree := c.pastCall.tl

/-- `nil` for the instructions up to `popC`. -/
abbrev pastPop (c : BinaryTree) : BinaryTree := c.pastPush.tl

/-- `nil` for the instructions before `stopC`. -/
abbrev stops (c : BinaryTree) : BinaryTree := c.pastPop.tl.tl

/-- `nil` for the instructions that the machine carries out itself and does not record. -/
abbrev special (c : BinaryTree) : BinaryTree := if c.hd.hd = nil then c.foreign else nil ⫶ nil

theorem foreign_eq_nil (c : BinaryTree) : c.foreign = nil ↔ c.Own := iterate_tl_eq_nil 10 c.hd

theorem stops_eq_nil (c : BinaryTree) : c.stops = nil ↔ c.Goes := iterate_tl_eq_nil 15 c.hd

theorem special_eq_nil (c : BinaryTree) (own : c.Own) (quiet : c.Quiet) : c.special = nil :=
  (ite_eq_left quiet).trans (c.foreign_eq_nil.2 own)

/-! ## Records -/

/-- `l ⫶ r ↦` the head of `l` goes to `r`; `r` is returned if `l` is empty. -/
@[expose] def turnC : BinaryTree := comp (pair fst id)
  (cond (pair (quote (nil ⫶ nil)) snd) (pair (quote nil) (pair (comp fst snd) (pair (comp fst fst) snd))))

/-- The head of a list of bits is pushed on the stack `0`. -/
@[expose] def layC : BinaryTree := comp (pair id id) (cond (quote ((nil ⫶ nil) ⫶ nil))
  (pair (comp (pair (quote nil) (pair (quote (nil ⫶ nil)) fst)) pushC) snd))

/-- The mark is pushed on the stack `0`. -/
@[expose] def endC : BinaryTree := comp (quote (nil ⫶ nil ⫶ nil)) pushC

/-- For the host with stacks: a list of bits is laid on the stack `0` and recorded from there. -/
@[expose] def spillC : BinaryTree :=
  comp (pair id (quote nil)) <| comp (loop turnC) <| comp (pair endC id) <| comp snd <| comp (loop layC) stampC

/-- `v ↦ nil`, as `quote nil`; a host that keeps records sees by the head of the instruction that `v` is to be
recorded. -/
@[expose] def noteC : BinaryTree := (spillC ⫶ nil) ⫶ nil

end QL.BinaryTree
