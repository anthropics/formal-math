/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Coins.Text
public import QL.P02.Probe.Coins
public import QL.P02.Q.Prep.Amp
public import QLStatement.P02.Quick
import QL.Algo.Draw.Quick
import QL.Num.Logs.Basic

/-! # Paper 2: the methods of the library for real numbers take polynomial time -/

public section

namespace QL.P02

open Real

theorem Reals.quick : Reals.Quick where
  eta := .of_rule fun Γ ε _ (hε : Poly Γ fun i => (ε i).1) => by
    have ne (i) : (2.001 / (ε i).1 : ℝ) ≠ 0 := by have := (ε i).2.1; positivity
    have size : PLog Γ fun i => (2.001 / (ε i).1 : ℝ) :=
      (PLog.ratCast ((Poly.const (2.001 : ℚ)).rat_div hε)).congr fun i => by push_cast; norm_num
    exact ((((PolyA.ofScientific _ _ _).div (.invRat hε)).log ne size).div
      (PolyA.pi.inv (fun _ => pi_ne_zero) PLog.pi)).sqrt
  root := quickSqrt
  width := .of_rule fun _ x _ hx =>
    have size := (PBdR.of_abs_le (f := fun i => ((x i).1.2 : ℝ)) 1 fun i => mod_cast (x i).2).mul
      ((PLog.ratCast hx.fst).div_ofNat 2)
    ((PolyA.ratCast hx.snd).mul ((PolyA.logRat hx.fst).div (.invOfNat 2))).exp size.ceil
  cutoff := .of_rule fun Γ x _ hx => by
    have arg := (((PolyA.natCast hx.fst).mul (.natCast hx.snd.fst)).mul
      (((PolyA.logRat hx.snd.snd.snd).div (.invOfNat 2)).add .one)).div (.invRat hx.snd.snd.fst)
    have one_le (i) : (1 : ℝ) ≤ |(x i).1.1 * (x i).1.2.1 * (log (x i).1.2.2.2 / 2 + 1) / (x i).1.2.2.1| := by
      obtain ⟨⟨n, m, δ, ρ⟩, hn, hm, ⟨pos, le⟩, hρ⟩ := x i
      logs
    exact arg.log (fun i => abs_pos.1 (one_pos.trans_le (one_le i))) (PLog.of_one_le arg one_le)
  wide := .of_rule fun _ _ _ hρ => PolyA.pi.mul (.logRat hρ)
  narrow := .of_rule fun _ _ _ _ => (PolyA.ofNat 2).mul_pi

theorem Rand.Logs.quick : Rand.Logs.Quick where
  ln := quickLog
  omega := .of_rule fun _ _ _ hτ => PolyA.zero.max (PolyA.one.sub ((PolyA.logRat hτ).logb .inv_log_two).abs)

theorem Prep.Series.quick : Prep.Series.Quick :=
  QuickApp.of_rule fun _ _ _ hx => polyA_mass hx.fst hx.snd.fst hx.snd.snd

end QL.P02
