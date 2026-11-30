/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Algebra.Table
import QL.NumberField.Order.Inverse
public import QL.NumberField.Place.Vector
public import QL.NumberField.Place.Mean

/-! # Heights in a number field whose order is the ring of integers -/

public section

namespace QL.NumberFields

open NumberField Module

variable {K : Type} [Field K] [NumberField K] {x : K} {d M m : ℕ} {S : K → Prop}

/-- The order is the ring of integers. -/
class Maximal (K : Type) [Field K] [NumberField K] [Enc K] {n : outParam ℕ} {b : outParam (Basis (Fin n) ℚ K)}
    [TableAlg K b] : Prop where
  mem_order_iff {x : K} : x ∈ TableAlg.order K ↔ IsIntegral ℤ x

export Maximal (mem_order_iff)

variable [Enc K] {n : ℕ} {b : Basis (Fin n) ℚ K} [TableAlg K b] [Maximal K]

theorem tame_iff : Tame d M x ↔ IsIntegral ℤ (d * x) ∧ house K x ≤ M :=
  TableAlg.tame_iff.trans (and_congr_left' mem_order_iff)

/-- The image in another field. -/
theorem _root_.QL.Tame.map {L : Type} [Field L] [NumberField L] [Enc L] {k : ℕ} {c : Basis (Fin k) ℚ L} [TableAlg L c]
    [Maximal L] (h : Tame d M x) (τ : K →+* L) : Tame d M (τ x) :=
  tame_iff.2 ⟨by simpa using (tame_iff.1 h).1.map τ.toIntAlgHom, (house_map_le τ x).trans (tame_iff.1 h).2⟩

theorem _root_.QL.Tame.aut (h : Tame d M x) (τ : K ≃ₐ[ℚ] K) : Tame d M (τ x) := h.map (τ : K →+* K)

theorem _root_.QL.HtOn.aut (h : HtOn m S) : HtOn m fun y => ∃ x, ∃ τ : K ≃ₐ[ℚ] K, S x ∧ y = τ x :=
  h.imp fun _ h => ⟨h.1, h.2.1, fun _ ⟨x, τ, hx, e⟩ => e ▸ (h.2.2 x hx).aut τ⟩

omit [Maximal K] in
theorem _root_.QL.HtOn.ratCast' {S : ℚ → Prop} (h : HtOn m S) : HtOn m fun x : K => ∃ q, S q ∧ x = q := by
  refine h.imp fun d h => ⟨h.1, h.2.1, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨⟨z, hz⟩, le⟩ := tame_rat.1 (h.2.2 q hq)
  exact TableAlg.tame_iff.2 ⟨(Tame.of_mul_eq (z := z) h.1 (mod_cast hz)).den,
    house_le_iff.2 fun σ => by rw [map_ratCast, Complex.norm_ratCast]; exact_mod_cast le⟩

/-- An integral multiple `w` of `x ≠ 0` has an integer norm `N`, and `N / w` is integral. -/
theorem _root_.QL.HtOn.exists_tame_inv (h : HtOn m (· = x)) :
    ∃ N ∈ Set.Ioc 0 (2 ^ (finrank ℚ K * (2 * m))), Tame N (2 ^ (finrank ℚ K * (2 * m) + m)) x⁻¹ := by
  obtain rfl | hx := eq_or_ne x 0
  · exact ⟨1, ⟨one_pos, Nat.one_le_two_pow⟩, by simpa using .zero⟩
  obtain ⟨d, pos, le, tame⟩ := h
  have multiplier : Tame 1 (2 ^ m) (d : K) := (Tame.natCast d).mono dvd_rfl le
  let w : 𝓞 K := ⟨d * x, (tame_iff.1 (tame x rfl)).1⟩
  have d_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.2 pos.ne'
  have hw : w ≠ 0 := RingOfIntegers.coe_ne_zero_iff.1 (mul_ne_zero d_ne hx)
  have w_le : house K w ≤ 2 ^ (2 * m) :=
    (tame_iff.1 (multiplier.mul (tame x rfl))).2.trans_eq (by push_cast; ring)
  have inverse : Tame (Algebra.norm ℤ w).natAbs (2 ^ (finrank ℚ K * (2 * m))) (w : K)⁻¹ :=
    tame_iff.2 ⟨isIntegral_norm_mul_inv hw, mod_cast house_inv_le hw w_le⟩
  have inv_eq : x⁻¹ = (w : K)⁻¹ * d := (inv_mul_eq_iff_eq_mul₀ (mul_ne_zero d_ne hx)).2 (by field_simp) |>.symm
  refine ⟨_, ⟨natAbs_norm_pos hw, mod_cast (natAbs_norm_eq_prod w).trans_le (prod_norm_le w_le _)⟩, ?_⟩
  simpa only [← inv_eq, mul_one, ← pow_add] using inverse.mul multiplier

theorem _root_.QL.HtOn.field_inv (h : HtOn m (· = x)) : HtOn (finrank ℚ K * (2 * m) + m) (· = x⁻¹) :=
  have ⟨_, ⟨pos, le⟩, tame⟩ := h.exists_tame_inv
  .of_tame tame pos (le.trans (Nat.pow_le_pow_right two_pos le_self_add)) le_rfl

end QL.NumberFields
