/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Foundations

/-! TRUSTED. One list of instructions in front of every program. -/

public section

namespace Crypto

variable {Ω Ξ : Type}

/-- The targets of jumps are moved by `k`. -/
@[expose] def Instr.later (k : ℕ) : Instr Ω Ξ → Instr Ω Ξ
  | .aje a b t => .aje a b (t + k)
  | .jmp t => .jmp (t + k)
  | .jz c t => .jz c (t + k)
  | i => i

/-- The text for a place `k` positions later. -/
@[expose] def Prog.later (k : ℕ) : Prog Ω Ξ → Prog Ω Ξ
  | .nil => .nil
  | .cons i P => .cons (i.later k) (P.later k)

/-- The instructions `l`, then `A`. -/
@[expose] def Prog.behind (l : List (Instr Ω Ξ)) (A : Prog Ω Ξ) : Prog Ω Ξ := l.foldr .cons (A.later l.length)

end Crypto
