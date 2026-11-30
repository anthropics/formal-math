/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P04.Text.Machine
public import QLStatement.Base.Tie.Run.Asking
public import QLStatement.Base.RealModel

/-! TRUSTED; no machine here. Paper 4, Lemma A.5: the list of affine functions and operations is a program of
`RealModel`, and the vectors `z_l` are the registers after its layers. -/

public section

namespace QL.Common

open P04

/-- The affine function of an entry, at the vector `r`; further entries are zero. -/
@[expose] def RCell.arg (c : RCell) (r : List ℚ) : ℚ := (List.zipWith (· * ·) c.1 r).sum + c.2.1

variable [Draw.Reals]

/-- P04 Lemma A.5: the operations (d), (b), (c), (e) and (a), with the precision `ν`. -/
@[expose] noncomputable def ROp.sim (ν : ℕ) : ROp → ℚ → Alg coinSig ℚ
  | keep, x => .pure x
  | floor, x => .pure ⌊x⌋
  | gauss ρ, x => if 0 < ρ then (sampleZ (4 ^ ν * ρ) 0 ν).bind fun v => .pure (x + v / 2 ^ ν) else .pure x
  | unif, x => (Draw.bits ν).bind fun u => .pure (x + u / 2 ^ ν)
  | disc ρ, x => (sampleZ ρ x ν).bind fun v => .pure v

/-- The vectors `z_1, …, z_r` are computed in turn; the last one is returned. -/
@[expose] noncomputable def RProg.sim (ν : ℕ) (P : RProg) (r : List ℚ) : Alg coinSig (List ℚ) :=
  Alg.forEach P r fun l r => (Alg.mapA l fun c => c.2.2.sim ν (c.arg r)).bind (.step [9, 6, 2])

/-- The machine of Lemma A.5; the number `x.2` of entries of `z_r` is written with the list. -/
@[expose] noncomputable def simReal (t : ℕ) (x : RProg × ℕ) : Alg coinSig (Option (RAns x)) := do
  let ν ← .step [9, 6, 1] (precision (leafCount x + t))
  let z ← x.1.sim ν []
  .step [9, 6, 3] (some fun i => ⌊z.getD i 0⌋)

/-- Each computation with real numbers is carried out by this machine. -/
@[expose] noncomputable def _root_.QL.Alg.withBits {α : Type} (u : Alg RAsk α) (t : ℕ) : Alg coinSig α :=
  u.via realBd (simReal t)

end QL.Common
