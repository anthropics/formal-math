/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Foundations
public import QL.Tree.Enc

/-! # The input and the output of the tree machine -/

public section

namespace QL.Machine

open QL.BinaryTree

/-- What the program of level `B` starts from: `B` in unary and the bits of the first `B` words of the input. -/
@[expose] def start (B : ℕ) (input : List Crypto.Word) : BinaryTree :=
  ofUnary B ⫶ bits (List.ofFn fun i : Fin (64 * B) => (Crypto.wordsNum input).testBit i)

/-- The first `m` bits of a result. -/
@[expose] def outBits (m : ℕ) (y : BinaryTree) : BitVec m := .ofFnLE fun i => y.unbits.getD i false

end QL.Machine
