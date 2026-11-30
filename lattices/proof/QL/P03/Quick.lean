/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Invert.Methods
public import QL.P03.Levels.Coherent
public import QL.P03.Sivp.Transfer
import QL.Algo.Draw.Quick
import QL.P02.Quick
import QL.P03.Peel.Time
import QL.Quantum.Built.Prepare.Quick
import QL.Num.Logs.Basic

/-! # Paper 3: the methods of the library take polynomial time -/

public section

namespace QL.P03

open QL.Common Real

theorem Reals.quick : Reals.Quick where
  cdf := quickCdf
  height := .of_rule fun _ _ _ hx => (PolyA.logRat hx).div (PolyA.pi.inv (fun _ => pi_ne_zero) PLog.pi)
  rootMul := .of_rule fun _ _ _ hx => (PolyA.ratCast hx.fst).mul (.sqrtRat hx.snd)
  pi := quickPi
  root := quickSqrt
  overTwoPi := .of_rule fun _ _ _ hq =>
    (PolyA.ratCast hq).mul ((PolyA.ofNat 2).mul_pi.inv_of_one_le fun _ => by linarith [pi_gt_three])
  reps := .of_rule fun _ _ _ hx => (PolyA.ofScientific _ _ _).mul (.logRat hx)
  sinSq := .of_rule fun Γ t _ (ht : Poly Γ t) => by poly

private theorem Lv.polyA_ell {Γ : Ctx} {P : Γ.ι → Lv} (h : Poly Γ fun i => (P i).data) :
    PolyA Γ fun i => app (log (((P i).nb * (P i).m / (P i).δ : ℚ) : ℝ)) :=
  .logRat ((h.snd.fst.rat_natCast.rat_mul h.fst.rat_natCast).rat_div h.snd.snd)

theorem Lv.Apx.quick : Lv.Apx.Quick where
  root := .of_rule fun _ _ _ h => (polyA_ell h).sqrt
  root' := .of_rule fun _ _ _ h => ((PolyA.natCast h.snd.fst).mul (polyA_ell h)).sqrt
  width := .of_rule fun _ _ _ h => (PolyA.ofNat 2).mul (polyA_ell h).sqrt
  ratio := .of_rule fun Γ x hj h => by
    have step : Poly Γ fun i => ((x i).2 * (x i).1.1.δ / 16 : ℚ) :=
      (hj.toPoly.rat_natCast.rat_mul h.snd.snd).rat_div (.const 16)
    have inverse : Poly Γ fun i => (1 / (x i).1.1.m : ℚ) := (Poly.const 1).rat_div h.fst.rat_natCast
    refine (((PolyA.ratCast step).mul (.sqrtRat inverse)).exp (hj.bd.of_le fun i => Nat.ceil_le.2 ?_)).mul
      (.sqrtRat (.const _))
    obtain ⟨pos, le⟩ := (x i).1.2
    have le : ((x i).1.1.δ : ℝ) ≤ 1 := mod_cast le
    have root : √((1 / (x i).1.1.m : ℚ) : ℝ) ≤ 1 := sqrt_le_one.2 (by simpa using Nat.cast_inv_le_one _)
    push_cast at root ⊢
    grw [root, le, mul_one, mul_one, div_le_self (by positivity) (by norm_num)]
  bound := .of_rule fun Γ P _ h => by
    have hm := h.fst
    have hnb := h.snd.fst
    have hδ := h.snd.snd
    exact ((PolyA.natCast (.const _)).mul (PolyA.natCast (by poly)).sqrt).mul (.logRat (by poly))

theorem TestMeans.quick : TestMeans.Quick where
  lg := .of_rule fun _ δ _ hδ => ((PolyA.ofNat 2).div (.invRat hδ)).log (fun i => by have := (δ i).2.1; positivity)
    ((PLog.ratCast ((Poly.const (2 : ℚ)).rat_div hδ)).congr fun i => by push_cast; norm_num)
  test := .of_rule fun _ x sum hx =>
    have samples := PolyU.of_le hx.fst sum fun _ => Nat.le_add_right ..
    have digits := PolyU.of_le hx.snd.fst sum fun _ => Nat.le_add_left ..
    have rest := hx.snd.snd.snd
    P02.poly_cosLast (q := fun i => (x i).2.2.2.1) samples hx.snd.snd.fst digits rest.fst rest.snd.fst rest.snd.snd

theorem LevelMeans.quick : LevelMeans.Quick :=
  ⟨Reals.quick, Means.quick, P02.Prep.Series.quick, Draw.Reals.quick, quickCdf, Lv.Apx.quick, TestMeans.quick⟩

theorem quickExact_sivp : QuickExact id (SIVP · 1) :=
  FPIn.of_rule fun _ x power hB => Mic08.poly_exactSMP power.of_two_pow power.of_two_pow power.bd hB fun i => (x i).2.2

theorem quickExact_svp : QuickExact PNat.val fun n => SVP n 1 :=
  FPIn.of_rule fun _ x power hB => Mic08.poly_exactSVP power.of_two_pow power.of_two_pow power.bd hB fun i => (x i).2.2

attribute [local instance] sivpMethods in
theorem SivpMethods.quick : SivpMethods.Quick where
  omegaSq := .of_rule fun Γ nb _ (hnb : Poly Γ nb) =>
    (PolyA.logNat (by poly)).div (PolyA.pi.inv (fun _ => pi_ne_zero) PLog.pi)
  uZero := .of_rule fun _ _ _ hx => polyA_uZero hx.fst hx.snd.fst hx.snd.snd
  lgNd := .of_rule fun _ _ _ hx => polyA_lgNd hx (Poly.detSq hx)
  height := .of_rule fun Γ x _ (hx : Poly Γ x) => by poly
  xi := .of_rule fun _ _ hi _ => poly_xiApp hi.weaken .var
  draw := Draw.Reals.quick
  logs := P02.Rand.Logs.quick
  smith := quickSmith
  exact := quickExact_sivp

attribute [local instance] sivpMethods in
theorem quickB : QuickB := ⟨SivpMethods.quick, LevelMeans.quick⟩

theorem quickSvp : QuickSvp := ⟨Means.quick, P02.Prep.Series.quick, Draw.Reals.quick⟩

theorem quickCvp {G : Type} [Gates G] [Gates.Matrices G] [Enc G] [P02.Turns] (turns : P02.Turns.Quick G) :
    QuickCvp G :=
  ⟨Reals.quick, P02.Reals.quick, quickSvp, turns⟩

theorem Invert.Methods.quick : Invert.Methods.Quick where
  below := FPIn.of_rule fun _ x _ hB => poly_below hB fun i => (x i).2.2
  select := FPIn.of_rule fun _ _ hn hu => poly_select hn hu
  solve := .of_rule fun _ _ hk hx => poly_solve (.fin hk) hx.fst hx.snd
  perp := .of_rule fun _ _ hn hx => poly_perp (.fin hn) hx.fst hx.snd

end QL.P03
