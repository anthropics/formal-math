/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Prepare.Angle
public import QLStatement.Base.Tie.Circuit.Quick
import QL.Close.Short.Quick

/-! # The words and approximations of the library are computed in polynomial time -/

public section

namespace QL

open Real

/-- Proof of A.10 (b): a word within `ε / (2 j)` has the size `poly (log (j / ε))`. -/
private theorem length_sharp_le {e j k : ℕ} (hk : k ≤ 9 * (ByBits.sharp e j + 1) ^ 6 * 193546) :
    2 * k ≤ (e + j.log2 + 2) ^ 34 := by
  have digits : Nat.clog 2 j ≤ j.log2 + 1 := Nat.clog_le_of_le_pow Nat.lt_log2_self.le
  have precision : ByBits.sharp e j + 1 ≤ 2 * (e + j.log2 + 2) := by unfold ByBits.sharp; omega
  calc 2 * k ≤ 2 * (9 * (2 * (e + j.log2 + 2)) ^ 6 * 193546) := by grw [hk, precision]
    _ ≤ 2 ^ 28 * (e + j.log2 + 2) ^ 6 := by rw [mul_pow]; omega
    _ ≤ (e + j.log2 + 2) ^ 28 * (e + j.log2 + 2) ^ 6 := by gcongr; omega
    _ = (e + j.log2 + 2) ^ 34 := (pow_add ..).symm

theorem Means.quick : Means.Quick where
  words := FPIn.of_rule fun Γ φ sum input => by
    have he : PolyU Γ fun i => (φ i).1 := .of_le input.fst sum fun _ => Nat.le_add_right ..
    have hj : PolyU Γ fun i => (φ i).2.1 := .of_le input.snd.fst sum fun _ => Nat.le_add_left ..
    have hb : PolyU Γ fun i => (φ i).2.2.1 := .of_le input.snd.snd.fin_val hj fun i => (φ i).2.2.2.le
    have angle := ((Poly.const 2).rat_pow hb).rat_div ((Poly.const 2).rat_pow hj)
    have code {w : Γ.ι → List OneQubit.Letter} (hw : Poly Γ w) :
        Poly Γ fun i => (w i).map fun g => (decide (g = .h), decide (g = .t)) := by poly
    exact (code (ByBits.poly_halfRotationWord (ByBits.polyU_sharp he hj) angle)).mk
      (code (ByBits.poly_zeroShiftWord (ByBits.polyU_sharp he hj) angle))
  short := ⟨34, fun e j b _ => by
    have half := length_sharp_le (ByBits.length_halfRotationWord_le (ByBits.sharp e j) (2 ^ b / 2 ^ j))
    have turn := length_sharp_le (ByBits.length_zeroShiftWord_le (ByBits.sharp e j) (2 ^ b / 2 ^ j))
    change (ByBits.halfRotationWord ..).length + (ByBits.zeroShiftWord ..).length ≤ _
    omega⟩
  angle := QuickApp.of_rule fun _ _ _ hp => (PolyA.sqrtRat hp).arcsin.div
    ((PolyA.ofNat 2).mul_pi.inv_of_one_le fun _ => by linarith [pi_gt_three])
  root := QuickApp.of_rule fun _ _ _ hx => PolyA.sqrtRat hx
  gauss := QuickApp.of_rule fun _ φ bound hx => (PolyA.pi.neg.mul (.ratCast hx)).exp <|
    ((PBd.const 4).mul bound.bd).of_le fun i => Nat.ceil_le.2 <| by
      have le : (-φ i : ℝ) ≤ ⌈-φ i⌉₊ := mod_cast Nat.le_ceil (-φ i)
      calc -π * φ i = π * -φ i := by ring
        _ ≤ π * ⌈-φ i⌉₊ := by gcongr
        _ ≤ (4 * ⌈-φ i⌉₊ : ℕ) := by push_cast; gcongr; exact pi_le_four

end QL
