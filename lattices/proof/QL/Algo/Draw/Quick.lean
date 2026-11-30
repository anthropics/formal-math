/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Draw.Lattice.Bits
public import QL.Algo.Draw.Gaussian.Half
public import QL.Close.Short.Quick
public import QLStatement.Base.Routines.Quick

/-! # The procedures of the library that approximate real numbers take polynomial time -/

public section

namespace QL

open Real

theorem quickPi : QuickPi := QuickApp.of_rule fun _ _ _ _ => .pi

theorem quickLog : QuickLog := QuickApp.of_rule fun _ _ _ hx => .logRat hx

theorem quickSqrt : QuickSqrt := QuickApp.of_rule fun _ _ _ hx => .sqrtRat hx

theorem quickCdf : QuickCdf := QuickApp.of_rule fun _ _ _ hx => Draw.polyA_cdf hx

theorem Draw.Reals.quick : Draw.Reals.Quick where
  weight := .of_rule fun _ _ _ hx => (PolyA.pi.neg.mul (.ratCast (by poly))).exp_of_nonpos fun _ =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 pi_pos.le) (by positivity)
  accept := .of_rule fun _ x hh hx => Draw.polyA_accept hx.fst hx.snd hh fun i => (x i).1.2

end QL
