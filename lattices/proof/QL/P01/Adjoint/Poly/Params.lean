/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Adjoint.Chains.Params
public import QL.Poly.Tactic.Derive
import QL.Data.Ring.Sum
public import QLStatement.P01.Data.Groups
public import QLStatement.P01.Text.Five.Pairs
import QL.Num.Logs.Basic

/-! # Polynomial time: the parameters of Table 36.1 (the last sentence of 36.2 (a))

`PolyU` says that a number is computed in polynomial time and is polynomially bounded. -/

public section

namespace QL.Adjoint

variable {r : ℕ} {Rsq : ℚ}

/-- Proof of 36.2 (a): `4^(a² - 1) < 169 r² (r + 2d)`. -/
theorem four_pow_aSq_lt (hr : 1 ≤ r) : 4 ^ (aSq r Rsq - 1) < 169 * r ^ 2 * (r + 2 * dd r Rsq) :=
  Nat.pow_pred_clog_lt_self (by norm_num) (by nlinarith [Nat.one_le_pow 2 r hr])

/-- Proof of 36.2 (a): hence `ν` is polynomial in `r` and `d`. -/
theorem nu_le_poly (hr : 1 ≤ r) : nu r Rsq ≤ 8 * dd r Rsq * (r + 2 * dd r Rsq) * (8 * (r + dd r Rsq)) := by
  refine Nat.mul_le_mul_left _ ((Nat.pow_le_pow_iff_left (n := 14) (by norm_num)).1 ?_)
  calc (2 ^ ((aSq r Rsq + 6) / 7)) ^ 14 ≤ 4 ^ 7 * 4 ^ (aSq r Rsq - 1) := by logs
    _ ≤ 4 ^ 7 * (169 * r ^ 2 * (r + 2 * dd r Rsq)) := by grw [four_pow_aSq_lt hr]
    _ ≤ 4 ^ 7 * (169 * (r + dd r Rsq) ^ 2 * (2 * (r + dd r Rsq))) := by gcongr <;> omega
    _ ≤ _ := by logs

end QL.Adjoint

namespace QL.Poly

open Adjoint

variable {Γ : Ctx} {r D j : Γ.ι → ℕ} {μ : Γ.ι → List ℕ} {Rsq : Γ.ι → ℚ}

derive_poly unary kap len

section
variable (hr : PolyU Γ r) (hR : Poly Γ Rsq)
include hr hR

derive_poly unary Adjoint.lam dd aSq

@[poly] theorem un_nu : PolyU Γ fun i => nu (r i) (Rsq i) := by
  refine .of_le (n := fun i => 8 * dd (r i) (Rsq i) * (r i + 2 * dd (r i) (Rsq i)) *
    (8 * (r i + dd (r i) (Rsq i)) + 1)) (by poly [nu]) (by poly) fun i => ?_
  obtain zero | pos := (r i).eq_zero_or_pos
  · simpa [nu, aSq, zero] using Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · exact (nu_le_poly pos).trans (by gcongr; omega)

derive_poly sSq sStarSq szMax eps₁

@[poly] theorem un_ww (hD : PolyU Γ D) (hμ : Poly Γ μ) : PolyU Γ fun i => ww (r i) (D i) (μ i) (Rsq i) :=
  .of_le (by poly [ww]) (hD.un_add (Adjoint.dd.polyU hr hR).un_succ) fun i => by unfold ww; split <;> omega

derive_poly ww'

end

derive_poly gens muSum muBar sz

variable (hD : PolyU Γ D) (hμ : Poly Γ μ) (h : ∀ i, ∀ x ∈ μ i, x ≤ D i)
include hD hμ h

@[poly] theorem un_gens (hj : Poly Γ j) : PolyU Γ fun i => gens (D i) (μ i) (j i) :=
  .of_le (by poly) hD fun i => gens_le_of (h i) _

derive_poly unary muSum

@[poly] theorem un_muBar (hR : Poly Γ Rsq) : PolyU Γ fun i => muBar (D i) (μ i) (Rsq i) :=
  .of_le (n := fun i => D i + Nat.clog 2 (16 * len (μ i) (Rsq i) * (1 + muSum (D i) (μ i) (Rsq i))))
    (by poly) (by poly) fun i =>
      Nat.add_le_add_right (Finset.sup_le fun j _ => gens_le_of (h i) j) _

end QL.Poly

namespace QL.Adjoint

/-- The last sentence of Lemma 36.2 (a), in any situation (on the machine: `parameters`): the numbers of the
table are computed in polynomial time, and all but `s²`, `s_*²`, `w'`, `𝖲`, `𝖲_max`, `ε₁` are polynomially bounded. -/
theorem poly_params {Γ : Ctx} {r D : Γ.ι → ℕ} {μ : Γ.ι → List ℕ} {R₁sq Rsq : Γ.ι → ℚ}
    (h : ∀ i, Params (r i) (D i) (μ i) (R₁sq i) (Rsq i)) (hr : PolyU Γ r) (hD : Poly Γ D) (hμ : Poly Γ μ)
    (h₁ : Poly Γ R₁sq) (hR : Poly Γ Rsq) :
    (PolyU Γ fun i => lam (r i) (Rsq i)) ∧ (PolyU Γ fun i => kap (Rsq i)) ∧ (PolyU Γ fun i => len (μ i) (Rsq i)) ∧
    (PolyU Γ fun i => dd (r i) (Rsq i)) ∧ (PolyU Γ fun i => aSq (r i) (Rsq i)) ∧
    (Poly Γ fun i => sSq (r i) (R₁sq i) (Rsq i)) ∧ (PolyU Γ fun i => nu (r i) (Rsq i)) ∧
    (Poly Γ fun i => sStarSq (r i) (R₁sq i) (Rsq i)) ∧ (PolyU Γ fun i => ww (r i) (D i) (μ i) (Rsq i)) ∧
    (Poly Γ fun i => ww' (r i) (D i) (μ i) (Rsq i)) ∧ (PolyU Γ fun i => muSum (D i) (μ i) (Rsq i)) ∧
    (PolyU Γ fun i => muBar (D i) (μ i) (Rsq i)) ∧ (Poly Γ fun i => sz (r i) (D i) (μ i) (Rsq i)) ∧
    (Poly Γ fun i => szMax (r i) (Rsq i)) ∧ (Poly Γ fun i => eps₁ (r i) (Rsq i)) := by
  have hD : PolyU Γ D := .of_le hD (hr.un_pow 2) fun i => (h i).D_le
  have hm i x hx := ((h i).mem x hx).2
  poly

end QL.Adjoint
