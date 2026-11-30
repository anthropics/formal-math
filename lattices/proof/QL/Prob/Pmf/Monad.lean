/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Mean
public import QL.Prob.Pmf.Tv
public import QL.Prob.Pmf.Draws
public import QL.Prob.Pmf.Attr

/-! # The monad laws of `PMF`

`simp only [pmf]` brings an experiment into the form `μ.bind fun a => ν.bind fun b => κ.map f`. -/

public section

namespace PMF

universe u

variable {α β γ : Type*} (μ : PMF α)

@[pmf] theorem monad_pure_eq_pure {α : Type u} (a : α) : (Pure.pure a : PMF α) = pure a := rfl

@[pmf] theorem monad_bind_eq_bind {α β : Type u} (μ : PMF α) (f : α → PMF β) : μ >>= f = μ.bind f := rfl

attribute [pmf] monad_map_eq_map pure_bind bind_pure bind_bind bind_const map_bind pure_map map_id Function.comp_def

@[pmf] theorem map_id' : μ.map (fun a => a) = μ := μ.map_id

@[pmf] theorem map_const' (b : β) : μ.map (fun _ => b) = pure b := μ.map_const b

@[pmf] theorem map_map (f : α → β) (g : β → γ) : (μ.map f).map g = μ.map fun a => g (f a) := μ.map_comp f g

@[pmf] theorem bind_map' (f : α → β) (g : β → PMF γ) : (μ.map f).bind g = μ.bind fun a => g (f a) := μ.bind_map f g

@[pmf] theorem bind_pure_fun (f : α → β) : (μ.bind fun a => pure (f a)) = μ.map f := rfl

theorem bind_map_comm (ν : PMF β) (f : α → β → γ) : (μ.bind fun a => ν.map (f a)) = ν.bind fun b => μ.map (f · b) :=
  bind_comm ..

variable {μ}

theorem bind_ext {f g : α → PMF β} (h : ∀ a, f a = g a) : μ.bind f = μ.bind g := congrArg _ (funext h)

theorem eq_of_mem_support_pure {a b : α} (h : a ∈ (pure b).support) : a = b := (mem_support_pure_iff ..).1 h

theorem bind_congr_support {f g : α → PMF β} (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g :=
  PMF.ext fun b => tsum_mul_congr fun a ha => by rw [h a ha]

theorem map_congr_support {f g : α → β} (h : ∀ a ∈ μ.support, f a = g a) : μ.map f = μ.map g :=
  bind_congr_support fun a ha => congrArg pure (h a ha)

theorem map_eq_self {f : α → α} (h : ∀ a ∈ μ.support, f a = a) : μ.map f = μ := (map_congr_support h).trans μ.map_id

theorem eq_pure_of_support {a : α} (h : ∀ b ∈ μ.support, b = a) : μ = pure a := by
  rw [← μ.map_const' a, map_eq_self fun b hb => (h b hb).symm]

/-- Exactly one pair of values gives `y`. -/
theorem bind_map_apply (μ : PMF α) (ν : α → PMF β) {f : α → β → γ} {y : γ} {a₀ : α} {b₀ : β}
    (h : ∀ a b, f a b = y ↔ a = a₀ ∧ b = b₀) : (μ.bind fun a => (ν a).map (f a)) y = μ a₀ * ν a₀ b₀ := by
  classical
  simp only [bind_apply, map_apply, @eq_comm _ y, h]
  rw [tsum_eq_single a₀ (by simp +contextual), tsum_eq_single b₀ (by simp +contextual)]
  simp

theorem bind_map_prod_apply (μ : PMF α) (f : α → PMF β) (a : α) (b : β) :
    (μ.bind fun a => (f a).map (a, ·)) (a, b) = μ a * f a b := μ.bind_map_apply f (by simp)

theorem real_bind_map_prod (μ : PMF α) (f : α → PMF β) (a : α) (b : β) :
    (μ.bind fun a => (f a).map (a, ·)).real (a, b) = μ.real a * (f a).real b := by
  rw [real, bind_map_prod_apply, ENNReal.toReal_mul, real, real]

theorem map_apply_of_injective (μ : PMF α) {f : α → β} (hf : f.Injective) (a : α) : μ.map f (f a) = μ a := by
  rw [map_apply, tsum_eq_single a fun b hb => by simp [hf.eq_iff, hb.symm]]
  simp

/-- A law is carried along a bijection. -/
theorem map_eq_of_bijective {ν : PMF β} {f : α → β} (hf : f.Bijective) (h : ∀ a, ν (f a) = μ a) : μ.map f = ν := by
  ext b
  obtain ⟨a, rfl⟩ := hf.2 b
  rw [h, μ.map_apply_of_injective hf.1]

/-- The weight of one point is determined by the others. -/
theorem ext_of_ne {ν : PMF α} (x : α) (h : ∀ a ≠ x, μ a = ν a) : μ = ν := by
  wlog le : ν x ≤ μ x generalizing μ ν
  · exact (this (fun a ha => (h a ha).symm) (le_of_not_ge le)).symm
  exact eq_of_le fun a => (eq_or_ne a x).elim (· ▸ le) fun ha => (h a ha).ge

theorem ext_some {μ ν : PMF (Option α)} (h : ∀ a, μ (some a) = ν (some a)) : μ = ν :=
  ext_of_ne none (by rintro (_ | a) <;> simp [h])

theorem ext_real_some {μ ν : PMF (Option α)} (h : ∀ y, μ.real (some y) = ν.real (some y)) : μ = ν :=
  ext_some fun a => (ENNReal.toReal_eq_toReal_iff' (μ.apply_ne_top _) (ν.apply_ne_top _)).1 (h a)

end PMF
