/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Arith
public import Crypto.Words.LenExpr
import Crypto.Util.ByRecursor

/-! # Length expressions as arithmetic on the level -/

namespace Crypto.LenExpr

open Asm

by_recursor
/-- The expression on the store, `x` being the level. -/
@[expose] public def arith (x : Arith) : LenExpr → Arith
  | const k => .lit k
  | var => x
  | add a b => (a.arith x).mkAdd (b.arith x)
  | mul a b => (a.arith x).mkMul (b.arith x)
  | sub a b => (a.arith x).mkSub (b.arith x)
  | div a k => (a.arith x).mkDiv k
  | pow a k => k.rec (.lit 1) fun _ y => y.mkMul (a.arith x)
  | log2 a => (a.arith x).mkLog2
  | nextPow2 a => (a.arith x).mkNextPow2

end Crypto.LenExpr
