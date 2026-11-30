/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.HostProgram
public import CryptoDefs.Complexity

/-! The asymptotic notions on the machine, uniform throughout: single texts run at every
level `n` (address register 1) with fuel their time bound. -/

namespace Crypto

/-! ## Negligibility; poly-time computability -/

/-- The polynomial bounds `n ^ c + c`: every polynomial is below one of them. -/
public abbrev poly (c n : ℕ) : ℕ := n ^ c + c

/-- `ε` is negligible: for every `c`, eventually `|ε n| < 1 / n ^ c`. -/
@[expose] public def Negligible (ε : ℕ → ℝ) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, |ε n| < 1 / (n : ℝ) ^ c

/-- Poly-time, output length `m` (bound stated, not derived): one text always gives `f n x`. -/
@[expose] public def PolyComputable (m : LenExpr) (f : (n : ℕ) → BitVec n → BitVec (m.eval n)) : Prop :=
  ∃ (C : Prog (Adjoin Empty) Empty) (c : ℕ), C.classical ∧ (∀ n, m.eval n ≤ poly c n) ∧
    C.Solves (fun n => .compute toWords (f n)) (fun n => { time := poly c n }) 1

end Crypto
