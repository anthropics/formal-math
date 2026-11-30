/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Side.Methods
public import QL.P01.Exchange.Flags.Flags
public import QL.P01.Ideal.Input
public import QL.P01.Pair.Prepare.Recover
public import QL.P01.Twostep.Enumerate
import QL.Close.Short.Quick
import QL.P01.Exchange.Flags.FlagsPoly
import QL.P01.Twostep.Correct
import QL.Data.Real.Fun

/-! # The methods of the library for the tasks of Parts 4 and 5 take polynomial time -/

public section

namespace QL

open Real

theorem Roots.quick : Roots.Quick := FPIn.of_rule fun _ _ hq hx => Poly.runRoots hx.fst hq

theorem NumberFields.Presents.quick : NumberFields.Presents.Quick :=
  let table (F : NumberFields.FieldInp) := (NumberFields.given (K := F.K)).data.1
  have one : Poly (.given table) fun F : NumberFields.FieldInp => (1 : F.K) := NumberFields.poly_one_based .given
  (NumberFields.poly_data one).fp

theorem Pair.Sines.quick : Pair.Sines.Quick := QuickApp.of_rule fun Γ x bound input => by
  obtain ⟨hs, hg, hq, hc⟩ : Poly Γ (fun i => (x i).sSq) ∧ Poly Γ (fun i => (x i).g) ∧ Poly Γ (fun i => (x i).q) ∧
      Poly Γ fun i => (x i).c := ⟨input.fst, input.snd.fst, input.snd.snd.fst, input.snd.snd.snd⟩
  have samples := hq.enum_of_fun
  have nonneg i : (0 : ℝ) ≤ ((x i).g * (x i).sSq : ℚ) := mod_cast mul_nonneg (x i).pos.2.2 (x i).pos.2.1.le
  have small : PBdR Γ fun i => -π * ((x i).g * (x i).sSq : ℚ) :=
    (PBdR.of_abs_le 4 fun _ => by simpa [abs_of_pos pi_pos] using pi_le_four).mul
      ⟨_, bound.bd, fun i => (abs_of_nonneg (nonneg i)).trans_le (mod_cast Nat.le_ceil _)⟩
  have rho : PolyA Γ fun i => app (exp (-π * ((x i).g * (x i).sSq : ℚ))) :=
    (PolyA.pi.neg.mul (.ratCast (hg.rat_mul hs))).exp small.ceil
  have weight : PolyA Γ fun i => app ((x i).ν * ((x i).sSq * exp (-π * ((x i).g * (x i).sSq : ℚ))))⁻¹ :=
    ((PolyA.natCast samples.un.toPoly).mul ((PolyA.ratCast hs).mul rho)).inv
      (fun i => have ⟨_, _, _⟩ := (x i).pos; by positivity)
      ((PLog.natCast samples.un.toPoly).mul ((PLog.ratCast hs).mul small.log_exp))
  change PolyA Γ fun i => app (((x i).ν * ((x i).sSq * exp (-π * ((x i).g * (x i).sSq : ℚ))))⁻¹ *
    ∑ j, sin (2 * π * (x i).q j) * (x i).c j)
  poly

theorem Exchange.Numbering.quick : Exchange.Numbering.Quick := by
  let ι := Σ m, {p : Submodule ℤ (Fin m → ℚ) × Matrix (Fin m) (Fin m) ℚ × ℕ //
    (∃ S e, IsPi S p.1 p.2.1 e) ∧ p.2.2 < flagCount (corank p.1 p.2.1)}
  have input := Poly.given (x := fun x : ι => (List.ofFn (zBasis x.2.1.1), x.2.1.2))
  have map := input.snd.fst
  have lattice := ((Poly.pi_zero map.enum_of_matrix (.const (0 : ℚ))).mk input.fst).of_enc
    (b := fun x : ι => x.2.1.1) fun _ => rfl
  choose S e valid using fun x : ι => x.2.2.1
  have flags := poly_flagOf lattice map input.snd.snd valid
    (Pair.small_near map.enum_of_matrix lattice (valid · |>.lat) (.const 1))
  exact (flags.list_map Poly.var.zgen_list).fp

theorem Pair.twostepQuick : Pair.TwostepQuick where
  elements := FPIn.of_rule fun _ _ order input => poly_enumerate (.of_unary input.fst) order input.snd.val
  elementsUpTo := FPIn.of_rule fun _ _ cap input => poly_enumerate (.of_unary input.fst) cap input.snd.val.fst
  classBasis := FPIn.of_rule fun _ _ rank input => poly_classBasis rank input.fst
  spanning := FPIn.of_rule fun _ _ rank input => poly_spanning rank input

end QL
