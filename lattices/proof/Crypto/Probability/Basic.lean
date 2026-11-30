/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Probability
public import Mathlib.Data.FinEnum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators

/-! # Finite probability

Expectations `Ex` in a field `K` of characteristic 0 (rationals for probabilities, or reals): linearity and
monotonicity. Pushforward and product, with Fubini's theorem. -/

namespace Crypto

open Finset

variable {α β : Type} [Fintype α] {K : Type} [Field K] [CharZero K] (μ : Distribution α)

/-! ## Expectations -/

public theorem Ex_congr {f g : α → K} (h : ∀ a, f a = g a) : Ex μ f = Ex μ g := by simp only [Ex, h]

theorem Ex_ratCast (f : α → ℚ) : Ex μ (fun a => (f a : K)) = ((Ex μ f : ℚ) : K) := by
  simp only [Ex, Rat.cast_sum, Rat.cast_mul, Rat.cast_id]

@[simp] public theorem Ex_const (c : K) : Ex μ (fun _ => c) = c := by
  rw [Ex, ← sum_mul, ← Rat.cast_sum, μ.sum_mass, Rat.cast_one, one_mul]

public theorem Ex_const_mul (c : K) (f : α → K) : Ex μ (fun a => c * f a) = c * Ex μ f := by
  simp only [Ex, mul_sum, mul_left_comm]

public theorem Ex_mul_const (f : α → K) (c : K) : Ex μ (fun a => f a * c) = Ex μ f * c := by
  simp only [Ex, sum_mul, mul_assoc]

public theorem Ex_sum {ι : Type} (s : Finset ι) (f : ι → α → K) :
    Ex μ (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, Ex μ (f i) := by
  simp only [Ex, mul_sum]; exact sum_comm

/-- Total expectation over the values of `y`. -/
theorem Ex_apply_eq_sum {Y : Type} [Fintype Y] [DecidableEq Y] (y : α → Y) (f : Y → α → K) :
    Ex μ (fun a => f (y a) a) = ∑ y₀, Ex μ (fun a => (if y a = y₀ then (1 : K) else 0) * f y₀ a) := by
  rw [← Ex_sum]
  exact Ex_congr _ fun a => by simp [Finset.sum_ite_eq]

@[simp] public theorem Ex_indicator (E : α → Prop) [DecidablePred E] :
    Ex μ (fun a => if E a then 1 else 0) = (Pr μ E : K) := by
  rw [Pr, ← Ex_ratCast]; exact Ex_congr _ fun a => by split <;> simp

@[simp] public theorem Ex_uniform [Nonempty α] (f : α → K) : Ex (uniform α) f = (∑ a, f a) / Fintype.card α := by
  simp [Ex, uniform, ← mul_sum, div_eq_inv_mul]

public theorem Ex_uniform_bijective [Fintype β] [Nonempty α] [Nonempty β] {e : α → β} (he : Function.Bijective e)
    (f : β → K) : Ex (uniform α) (fun a => f (e a)) = Ex (uniform β) f := by
  rw [Ex_uniform, Ex_uniform, Fintype.card_of_bijective he, Fintype.sum_bijective e he _ _ fun _ => rfl]

section Ordered
variable [LinearOrder K] [IsStrictOrderedRing K]

public theorem Ex_mono {f g : α → K} (h : ∀ a, f a ≤ g a) : Ex μ f ≤ Ex μ g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (by exact_mod_cast μ.mass_nonneg a)

public theorem const_le_Ex {f : α → K} {c : K} (h : ∀ a, c ≤ f a) : c ≤ Ex μ f :=
  (Ex_const μ c).symm.trans_le (Ex_mono μ h)

public theorem Ex_nonneg {f : α → K} (hf : ∀ a, 0 ≤ f a) : 0 ≤ Ex μ f := const_le_Ex μ hf

end Ordered

public theorem Pr_eq_sum (E : α → Prop) [DecidablePred E] : Pr μ E = ∑ a, if E a then μ.mass a else 0 := by
  simp only [Pr, Ex, Rat.cast_id, mul_ite, mul_one, mul_zero]

/-! ## Pushforward, product -/

section Constructions
variable [Fintype β]

namespace Distribution

/-- The pushforward of `μ` along `f`: the law of `f a` for `a` drawn from `μ`. -/
@[expose] public protected def map [DecidableEq β] (f : α → β) (μ : Distribution α) : Distribution β where
  mass b := ∑ a, if f a = b then μ.mass a else 0
  mass_nonneg b := sum_nonneg fun a _ => by split <;> simp [μ.mass_nonneg]
  sum_mass := by rw [sum_comm]; simp [μ.sum_mass]

@[ext] public theorem ext {μ ν : Distribution α} (h : ∀ a, μ.mass a = ν.mass a) : μ = ν := by
  cases μ; cases ν; congr; funext a; exact h a

@[simp] public theorem mass_map [DecidableEq β] (f : α → β) (μ : Distribution α) (b : β) :
    (μ.map f).mass b = ∑ a, if f a = b then μ.mass a else 0 := rfl

/-- The mass a pushforward puts on a point is the probability of its fiber. -/
public theorem mass_map_eq_Pr [DecidableEq β] (μ : Distribution α) (f : α → β) (b : β) :
    (μ.map f).mass b = Pr μ fun a => f a = b := by
  rw [Distribution.mass_map, Pr_eq_sum]

/-- Independent draws from `μ` and `ν`. -/
@[expose] public protected def prod (μ : Distribution α) (ν : Distribution β) : Distribution (α × β) where
  mass p := μ.mass p.1 * ν.mass p.2
  mass_nonneg p := mul_nonneg (μ.mass_nonneg _) (ν.mass_nonneg _)
  sum_mass := by rw [Fintype.sum_prod_type]; simp [← mul_sum, ν.sum_mass, μ.sum_mass]

@[simp] public theorem mass_prod (μ : Distribution α) (ν : Distribution β) (p : α × β) :
    (μ.prod ν).mass p = μ.mass p.1 * ν.mass p.2 := rfl

@[simp] public theorem mass_uniform [Nonempty α] (a : α) : (uniform α).mass a = 1 / Fintype.card α := rfl

end Distribution

public theorem Ex_map [DecidableEq β] (f : α → β) (h : β → K) : Ex (μ.map f) h = Ex μ fun a => h (f a) := by
  rw [Ex_apply_eq_sum μ f fun b _ => h b]
  simp only [Ex_mul_const, Ex_indicator, ← Distribution.mass_map_eq_Pr]; rfl

variable (ν : Distribution β)

/-- Fubini. -/
public theorem Ex_prod (f : α × β → K) : Ex (μ.prod ν) f = Ex μ fun a => Ex ν fun b => f (a, b) := by
  simp only [Ex, Distribution.mass_prod, Fintype.sum_prod_type, Rat.cast_mul, mul_sum, mul_assoc]

public theorem Ex_comm (f : α → β → K) :
    (Ex μ fun a => Ex ν fun b => f a b) = Ex ν fun b => Ex μ fun a => f a b := by
  simp only [Ex, mul_sum, mul_left_comm]; exact sum_comm

end Constructions

end Crypto
