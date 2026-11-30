/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Program.Steps
public import Crypto.Machine.Resources
public import Crypto.Lang.Within

/-! # The text and the time of a reduction, from the measures of its parts -/

public section

namespace Crypto.Lang

open Asm

variable {Ω Ξ Ω' Ξ' : Type} {Θ : QSig Ω Ξ} {ar : Arity Ω' Ξ'} {Q : List Shape} {n ℓ m m' : ℕ}

namespace Reduction

variable {s : List ℕ} (X : Reduction ar Θ n ℓ m m' s Q)

/-- The first part is replaced by one that is at most `2 k` times as long. -/
theorem overheadAt_le {Ω'' Ξ'' : Type} [Fintype Ω''] [Fintype Ξ''] [DecidableEq Ω''] [DecidableEq Ξ'']
    {S : Site Ω Ξ Ω'' Ξ''} {first : Block} {k : ℕ} {pre : Stmt Θ (toldCtx s X.R) X.W Q} (h : X.pre.Below k pre)
    (houses : X.layout.Houses X.host pre X.post := by exact Layout.houses) :
    X.overheadAt S first ≤ 2 * k * { X with pre, houses }.overheadAt S first := by
  simp only [overheadAt, plug_body, around, Code.mapNames_id]
  exact Code.Within.overhead (e := .skip)
    (.andThen (.left (.left (.left (h.code _) (.refl h.pos)) (.refl h.pos)) (.refl h.pos)) _)

@[inherit_doc overheadAt_le]
theorem overhead_le [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] {k : ℕ}
    {pre : Stmt Θ (toldCtx s X.R) X.W Q} (h : X.pre.Below k pre)
    (houses : X.layout.Houses X.host pre X.post := by exact Layout.houses) :
    X.overhead ≤ 2 * k * { X with pre, houses }.overhead :=
  X.overheadAt_le h houses

end Reduction

end Crypto.Lang
