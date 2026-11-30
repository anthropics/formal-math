/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import QL.Algebra.AddChar.Basic

/-! # Fourier analysis on finite abelian groups -/

public section

namespace QL.Fourier

open Finset
open scoped BigOperators

/-- The Fourier coefficient `ĝ(ξ)` of a function on a finite abelian group. -/
@[expose] noncomputable def hat {G : Type} [AddCommGroup G] [Fintype G] (g : G → ℂ) (ξ : AddChar G ℂ) : ℂ :=
  𝔼 x, g x * starRingEnd ℂ (ξ x)

variable {q : ℕ} [NeZero q] {ι : Type} [Fintype ι]

/-- The character `e_y` of frequency `y`. -/
@[expose] noncomputable def ch (y : ι → ZMod q) : AddChar (ι → ZMod q) ℂ where
  toFun b := ZMod.stdAddChar (∑ j, y j * b j)
  map_zero_eq_one' := by simp
  map_add_eq_mul' b b' := by simp [mul_add, sum_add_distrib, AddChar.map_add_eq_mul]

/-- The Fourier coefficient `F̌(y)` at `y` of a function on `ℤ_q^ι`; it is `hat F (ch y)` (`ft_eq_hat`). -/
@[expose] noncomputable def ft [DecidableEq ι] (F : (ι → ZMod q) → ℂ) (y : ι → ZMod q) : ℂ := 𝔼 b, F b * ch y (-b)

end QL.Fourier

theorem ZMod.sum_stdAddChar (q : ℕ) [Fact q.Prime] : ∑ j : ZMod q, (ZMod.stdAddChar j : ℂ) = 0 :=
  AddChar.sum_eq_zero_of_ne_one (by simpa using ZMod.isPrimitive_stdAddChar q one_ne_zero)

namespace QL.Fourier

open Complex Finset
open scoped Real BigOperators ComplexConjugate

/-! ## Functions on a finite abelian group -/

section Group

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The Fourier expansion. -/
theorem sum_hat_mul (g : G → ℂ) (x : G) : ∑ ξ : AddChar G ℂ, hat g ξ * ξ x = g x := by
  classical
  have term (y : G) (ξ : AddChar G ℂ) : g y * conj (ξ y) * ξ x = g y * ξ (x - y) := by
    rw [sub_eq_neg_add, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, mul_assoc]
  calc ∑ ξ : AddChar G ℂ, hat g ξ * ξ x = 𝔼 y, g y * ∑ ξ : AddChar G ℂ, ξ (x - y) := by
        simp only [hat, expect_mul, term, mul_sum, expect_sum_comm]
    _ = g x := by
        simp only [AddChar.sum_apply_eq_ite, sub_eq_zero]
        simpa only [mul_comm] using expect_boole_mul g x

/-- Parseval's identity. -/
theorem sum_hat_mul_conj (f g : G → ℂ) : ∑ ξ : AddChar G ℂ, hat f ξ * conj (hat g ξ) = 𝔼 x, f x * conj (g x) := by
  have conj_hat (ξ : AddChar G ℂ) : conj (hat g ξ) = 𝔼 x, ξ x * conj (g x) := by
    simp only [hat, map_expect, map_mul, conj_conj, mul_comm]
  simp only [conj_hat, mul_expect, ← expect_sum_comm, ← mul_assoc, ← sum_mul, sum_hat_mul]

theorem sum_norm_hat_sq (g : G → ℂ) : ∑ ξ : AddChar G ℂ, ‖hat g ξ‖ ^ 2 = 𝔼 x, ‖g x‖ ^ 2 := by
  refine ofReal_injective ?_
  simp only [ofReal_sum, ofReal_expect, ofReal_pow, ← mul_conj', sum_hat_mul_conj]

end Group

/-! ## The characters of `ℤ_q^ι` -/

variable {q : ℕ} [NeZero q] {ι : Type} [Fintype ι]

theorem ch_eq (y b : ι → ZMod q) : ch y b = ZMod.stdAddChar (y ⬝ᵥ b) := rfl

@[simp] theorem ch_zero : ch (0 : ι → ZMod q) = 0 := AddChar.ext _ _ fun b => by simp [ch]

variable [DecidableEq ι]

/-- The characters of `ℤ_q^ι` are the `e_y`. -/
theorem ch_bijective : Function.Bijective (ch : (ι → ZMod q) → AddChar (ι → ZMod q) ℂ) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun y y' h => funext fun j => ?_, AddChar.card_eq.symm⟩
  simpa [Pi.single_apply] using ZMod.injective_stdAddChar (DFunLike.congr_fun h (Pi.single j 1))

/-- `F̌(y) = F̂(e_y)`. -/
theorem ft_eq_hat {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι] (F : (ι → ZMod q) → ℂ) (y : ι → ZMod q) :
    ft F y = hat F (ch y) := by
  simp only [ft, hat, AddChar.map_neg_eq_conj]

/-- Parseval's identity `∑_y |F̌(y)|² = E_b |F(b)|²`. -/
theorem sum_norm_ft_sq {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι] (F : (ι → ZMod q) → ℂ) :
    ∑ y, ‖ft F y‖ ^ 2 = 𝔼 b, ‖F b‖ ^ 2 := by
  simp only [ft_eq_hat, ch_bijective.sum_comp fun ξ => ‖hat F ξ‖ ^ 2, sum_norm_hat_sq]

end QL.Fourier
