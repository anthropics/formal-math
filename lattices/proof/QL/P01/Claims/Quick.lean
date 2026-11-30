/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Decode.Radius
public import QL.P01.Data.Apps
public import QL.P01.Dense.Query
public import QL.P01.LongCircuits.Summands
public import QL.P01.MLWE.Decode
public import QL.P01.SIS.Lattice
public import QLStatement.P01.Forms.Quick
public import QLStatement.P01.Forms.WithOracle
import QL.P01.Decode.PacedBelow
import QL.Close.Short.Quick
import QL.P01.Counts.Machine.Elementary
import QL.P01.MLWE.Poly
import QL.Quantum.Built.Prepare.Quick

/-! # Paper 1, Parts 1 to 3: the methods of the library take polynomial time -/

public section

namespace QL

theorem Elimination.quick : Elimination.Quick := FPIn.of_rule fun _ _ hD ho => .orthList hD ho.ofFn_fun

namespace ModuleLattices

theorem quickMethods : QuickMethods where
  apps := have ⟨_, C, apps⟩ := Part3.exists_approximations; ⟨_, C, apps⟩
  log := QuickApp.of_rule fun _ _ _ hr => .logRat hr
  exp := QuickApp.of_rule fun _ φ bound hy => PolyA.expRat hy <|
    bound.bd.of_le fun i => Nat.ceil_le.2 (mod_cast Nat.le_ceil (φ i))
  means := Means.quick
  elimination := Elimination.quick

section
variable {Γ : Ctx} {a b : Γ.ι → ℕ} (sum : PolyU Γ fun i => a i + b i)
include sum

private theorem left (ha : Poly Γ a) : PolyU Γ a := .of_le ha sum fun _ => Nat.le_add_right ..

private theorem right (hb : Poly Γ b) : PolyU Γ b := .of_le hb sum fun _ => Nat.le_add_left ..

end

theorem quickGap : QuickGap := FPIn.of_rule fun _ _ sum x =>
  .gapTask x.fst (left sum x.snd.fst) x.snd.snd.fst (right sum x.snd.snd.snd)

theorem quickRadius : QuickRadius := FPIn.of_rule fun _ _ sum x =>
  .radiusSq x.fst (left sum x.snd.fst) (right sum x.snd.snd.fst) x.snd.snd.snd.fst x.snd.snd.snd.snd.fst
    x.snd.snd.snd.snd.snd

theorem quickLam0 : QuickLam0 := FPIn.of_rule fun _ _ hr x => .lam0Task hr x.snd.fst x.snd.snd

theorem quickDense : QuickDense := FPIn.of_rule fun _ _ sum x =>
  .denseTask (left sum x.fst) (right sum x.snd.fst) x.snd.snd

theorem quickHalfGap : QuickHalfGap := FPIn.of_rule fun _ _ sum x =>
  .halfGapTask (left sum x.fst) (right sum x.snd.snd) x.snd.fst

theorem quickWidths : QuickWidths := FPIn.of_rule fun _ φ sum x =>
  have hr := left sum x.fst
  have hg := right sum x.snd.fst
  have pos i : 0 < (φ i).1.2.2 := (φ i).2.2.2
  (SIS.widthSq.poly hr hg x.snd.snd pos).mk ((SIS.twoSq.poly hr hg x.snd.snd pos).mk
    (SIS.supSq.poly hr hg x.snd.snd pos))

end ModuleLattices

end QL
