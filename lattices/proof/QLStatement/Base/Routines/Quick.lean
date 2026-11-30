/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Draw
public import QLStatement.Base.Tasks.Quick

/-! TRUSTED. The time of the procedures that approximate real numbers (P02 Fact A.1 (b)). -/

public section

namespace QL

open Matrix Real

/-! ## Single functions at rational arguments -/

/-- `π` -/
@[expose] def QuickPi [HasApp π] : Prop := QuickApp (fun _ : Unit => π) fun _ => ()

/-- `ln x` -/
@[expose] def QuickLog [∀ x : ℚ, HasApp (log x)] : Prop := QuickApp (fun x : ℚ => log x) fun x => x

/-- `√x` -/
@[expose] def QuickSqrt [∀ x : ℚ, HasApp √x] : Prop := QuickApp (fun x : ℚ => √x) fun x => x

/-- the distribution function of `ν_1`, that is, the standard normal one at `√(2π) x` (second sentence of A.1 (b)) -/
@[expose] def QuickCdf [∀ x : ℚ, HasApp (Draw.cdf x)] : Prop := QuickApp (fun x : ℚ => Draw.cdf x) fun x => x

/-! ## The samplers -/

/-- The numbers `s_i²` and `ĉ_i` of a pass. -/
abbrev Klein.Point : Type := Σ k, (Fin k → ℚ) × (Fin k → ℚ)

attribute [local instance] Draw.Reals.weight Draw.Reals.accept in
/-- The procedures take polynomial time. The number `h`, about `2 √(p + lg k)` for the precision `p`, counts in
unary. -/
structure Draw.Reals.Quick [Draw.Reals] : Prop where
  weight : QuickApp (fun x : ℚ × ℚ × ℤ => Draw.weight x.1 x.2.1 x.2.2) fun x => x
  accept : QuickApp (fun x : {x : Klein.Point // 0 ≤ x.2.1} × ℕ => Draw.accept x.1.1.2.1 x.1.1.2.2 x.2) (·.1.1.2) (·.2)

end QL
