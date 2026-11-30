/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Integer.Content
public import QL.Data.ZModule.Subgroup
import QL.Num.Round.Places
public import QLStatement.Base.Math.ListSpan

/-! # Polynomial time: the small operations on vectors and matrices -/

public section

namespace QL

open Matrix

variable {Γ : Ctx} {n j : Γ.ι → ℕ} {α ι : Γ.ι → Type} [∀ i, Enc (α i)]

@[poly] theorem poly_ext0 [∀ i, Zero (α i)] {f : ∀ i, Fin (n i) → α i} (hf : Poly Γ f)
    (h0 : Poly Γ fun i => (0 : α i)) (hj : Poly Γ j) : Poly Γ fun i => extendByZero (f i) (j i) :=
  (hf.ofFn_fun.list_getD hj h0).congr fun i => by unfold extendByZero; split <;> simp [*]

@[poly] theorem poly_supNorm [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)]
    [∀ i, Enc.Injective (ι i)] {z : ∀ i, ι i → ℤ} (hz : Poly Γ z) : Poly Γ fun i => supNorm (z i) := by
  have := hz.enum_of_fun
  poly [supNorm]

variable {z : ∀ i, Fin (n i) → ℤ}

@[poly] theorem poly_content (hz : Poly Γ z) : Poly Γ fun i => content (z i) :=
  (hz.fun_map (φ := fun _ => Int.natAbs) Poly.var.int_natAbs).ofFn_fun.nat_list_gcd.congr
    fun _ => (content_eq_foldr _).symm

@[poly] theorem poly_listSpan {l : ∀ i, List (Fin (n i) → ℤ)} (hn : PolyEnum Γ fun i => Fin (n i)) (hl : Poly Γ l) :
    Poly Γ fun i => listSpan ℤ (l i) := .zspan_list (.pi_zero hn (.const _)) hl

@[poly] theorem poly_ofCols {l : ∀ i, List (Fin (n i) → ℚ)} (hn : PolyEnum Γ fun i => Fin (n i)) (hl : Poly Γ l) :
    Poly Γ fun i => ofCols (l i) :=
  .matrix_ext hn hn ((hl.weaken.list_getD (.fin_val .var₂) (.pi_zero hn.weaken (.const _))).app .var₁)

variable {B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {x : ∀ i, Fin (n i) → ℚ}

@[poly] theorem poly_roundVec (hj : PolyU Γ j) (hx : Poly Γ x) : Poly Γ fun i => roundVec (j i) (x i) :=
  hx.fun_map (φ := fun i => nearPlaces (j i)) (by poly [nearPlaces_eq])

@[poly] theorem poly_latCoef (inverse : Poly Γ fun i => (B i)⁻¹) (hx : Poly Γ x) :
    Poly Γ fun i => latCoef (B i) (x i) := by
  have coordinates : Poly Γ fun i => (B i)⁻¹ *ᵥ x i := by poly
  exact coordinates.fun_map (φ := fun _ => Rat.num) Poly.var.rat_num

@[poly] theorem poly_modCell (hB : Poly Γ B) (inverse : Poly Γ fun i => (B i)⁻¹) (hx : Poly Γ x) :
    Poly Γ fun i => modCell (B i) (x i) := by
  have coordinates : Poly Γ fun i => (B i)⁻¹ *ᵥ x i := by poly
  have fractions := coordinates.fun_map (φ := fun _ => Int.fract) Poly.var.rat_fract
  exact .mulVec (.const 1) hB fractions

end QL
