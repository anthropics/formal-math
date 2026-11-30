/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Measured
public import Crypto.Lang.Program.Growth
public import Crypto.Lang.Program.Sound
import Crypto.Lang.Program.GrowthSound

/-! # Bounds on the static measures of a statement -/

public section

namespace QL.Machine

open Crypto Crypto.Lang Crypto.Asm

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W : Ctx} {Q : List Shape} {S : Stmt Θ R W Q} {x : ℕ}

/-- The bounds that hold of every short procedure whose sizes are at most `x`: what `Stmt.Measured.of_growth` gives if
the work is below `2 ^ 35 x ^ 6`, the numbers below `2 ^ 65 x ^ 3` (two words) and the space below `2 ^ 24 x ^ 3`. -/
abbrev Tame (S : Stmt Θ R W Q) (x : ℕ) : Prop :=
  S.Measured (2 ^ 37 * x ^ 9) (2 ^ 35 * x ^ 6) (2 ^ 65 * x ^ 3) (2 ^ 24 * x ^ 3) (2 ^ 24 * x ^ 3)

/-- The bounds of `Tame` for a procedure that takes no further qubits. -/
abbrev Slight (S : Stmt Θ R W Q) (x : ℕ) : Prop :=
  S.Measured (2 ^ 37 * x ^ 9) (2 ^ 35 * x ^ 6) (2 ^ 65 * x ^ 3) (2 ^ 24 * x ^ 3) 0

theorem Tame.slight (h : Tame S x) (none : S.ancillas = 0) : Slight S x := ⟨h.ops, h.calls, h.peak, h.stack, none.le⟩

theorem Slight.skip : Slight (.skip : Stmt Θ R W Q) x := ⟨zero_le, zero_le, zero_le, zero_le, zero_le⟩

/-- The bounds for a handler whose sizes are at most `x`: linear in `T` and `K`. -/
abbrev Light (S : Stmt Θ R W Q) (x T K : ℕ) : Prop :=
  S.Measured (2 ^ 55 * x ^ 9 * (T + K + 1)) (2 ^ 50 * x ^ 6 * (T + 1)) (2 ^ 70 * x ^ 3 * (T + K + 1)) (2 ^ 40 * x ^ 3)
    (2 ^ 40 * x ^ 3 + 24 * x * (K + 1))

theorem Tame.light (h : Tame S x) (T K : ℕ) : Light S x T K := by
  refine h.mono ?_ ?_ ?_ (by omega) (by omega) <;> exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

/-- The test for `Tame`, which the kernel evaluates. -/
@[expose] noncomputable def tame (g : Growth) : Bool :=
  g.work.under (2 ^ 35) 7 && g.extent.under (2 ^ 65) 4 && g.space.under (2 ^ 24) 4 && g.given.isEmpty

theorem Tame.of_growth (hx : 1 ≤ x) (L : Majorants) (hR : R.Below L.R x) (hW : W.Below L.W x)
    (h : tame (S.growth L)) : Tame S x := Stmt.Measured.of_growth hx L hR hW h

end QL.Machine
