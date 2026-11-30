/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Ket.State.Basic

/-! # The weight of a set of basis states -/

public section

namespace QL.Ket

open Crypto Crypto.Quantum Matrix

variable {A B : Type} [Fintype A]

open Classical in
/-- The probability that a measurement of `ψ` in the computational basis gives a member of `S`. -/
@[expose] noncomputable def weight (ψ : A → ℂ) (S : Set A) : ℝ := ∑ a with a ∈ S, ‖ψ a‖ ^ 2

@[simp] theorem weight_univ (ψ : A → ℂ) : weight ψ Set.univ = nsq ψ := by simp [weight, nsq]

theorem weight_mono (ψ : A → ℂ) {S T : Set A} (h : S ⊆ T) : weight ψ S ≤ weight ψ T := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun a => by simpa using @h a) fun _ _ _ => sq_nonneg _

theorem weight_add_compl (ψ : A → ℂ) (S : Set A) : weight ψ S + weight ψ Sᶜ = nsq ψ := by
  classical
  simpa [weight, nsq] using Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S) fun a => ‖ψ a‖ ^ 2

variable [Fintype B]

theorem weight_funMatrix [DecidableEq B] {f : A → B} (hf : f.Injective) (ψ : A → ℂ) (S : Set B) :
    weight (funMatrix f *ᵥ ψ) S = weight ψ (f ⁻¹' S) := by
  classical simpa [weight, Finset.sum_filter] using sum_funMatrix_mul hf ψ fun b => if b ∈ S then 1 else 0

theorem weight_preimage (ψ : A → ℂ) (f : A → B) (T : Set B) [DecidablePred (· ∈ T)] :
    weight ψ (f ⁻¹' T) = ∑ b with b ∈ T, weight ψ {a | f a = b} := by
  classical
  simp only [weight, Finset.sum_filter (s := Finset.univ (α := A))]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by simp

theorem weight_comp_equiv (e : A ≃ B) (ψ : B → ℂ) {B₀ : Set A} {T : Set B} (h : ∀ r, r ∈ B₀ ↔ e r ∈ T) :
    weight (ψ ∘ e) B₀ = weight ψ T := by
  classical simp only [weight, Finset.sum_filter, ← e.sum_comp, h, Function.comp]

theorem weight_fst (ψ : A × B → ℂ) (a : A) : weight ψ {x | x.1 = a} = nsq fun b => ψ (a, b) := by
  classical simp [weight, nsq, Finset.sum_filter, Fintype.sum_prod_type_right]

theorem weight_snd (ψ : A × B → ℂ) (b : B) : weight ψ {x | x.2 = b} = nsq fun a => ψ (a, b) := by
  classical simp [weight, nsq, Finset.sum_filter, Fintype.sum_prod_type]

end QL.Ket
