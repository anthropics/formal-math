/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Quantum.Norm
public import Crypto.Quantum.Products
public import QLStatement.Base.Registers.Hiding
public import QL.Tactic.Small

/-! # States of registers with finitely many basis states

On the vectors `A → ℂ` (`nsq`, `knorm`, `funMatrix`): the inner product, norms, basis states, and states
that are carried along a map of basis states. -/

public section

namespace QL.Ket

open Crypto Crypto.Quantum Matrix
open scoped InnerProductSpace

variable {A B J : Type}

theorem funMatrix_comp {C : Type} [Fintype A] [DecidableEq A] [DecidableEq B] (f : A → B) (g : C → A) :
    funMatrix (f ∘ g) = funMatrix f * funMatrix g := (funMatrix_mul g f).symm

variable [Fintype A]

/-! ## Inner products -/

theorem braket_self (φ : A → ℂ) : braket φ φ = nsq φ := by
  simp [braket, nsq, dotProduct, Complex.conj_mul']

theorem braket_mulVec [Fintype B] (M : Matrix B A ℂ) (φ : B → ℂ) (ψ : A → ℂ) :
    braket φ (M *ᵥ ψ) = braket (Mᴴ *ᵥ φ) ψ := by
  rw [braket, braket, star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

theorem braket_unitary [DecidableEq A] {U : Matrix A A ℂ} (hU : IsUnitary U) (φ ψ : A → ℂ) :
    braket (U *ᵥ φ) (U *ᵥ ψ) = braket φ ψ := by
  rw [braket_mulVec, mulVec_mulVec, hU, one_mulVec]

theorem braket_smul_left (c : ℂ) (φ ψ : A → ℂ) : braket (c • φ) ψ = star c * braket φ ψ := by simp [braket]

theorem braket_smul_right (c : ℂ) (φ ψ : A → ℂ) : braket φ (c • ψ) = c * braket φ ψ := by simp [braket]

theorem braket_sum_left (s : Finset J) (φ : J → A → ℂ) (ψ : A → ℂ) :
    braket (∑ j ∈ s, φ j) ψ = ∑ j ∈ s, braket (φ j) ψ := by
  simp [braket, sum_dotProduct]

theorem braket_sum_right (s : Finset J) (φ : A → ℂ) (ψ : J → A → ℂ) :
    braket φ (∑ j ∈ s, ψ j) = ∑ j ∈ s, braket φ (ψ j) := by
  simp [braket, dotProduct_sum]

theorem braket_add_left (φ φ' ψ : A → ℂ) : braket (φ + φ') ψ = braket φ ψ + braket φ' ψ := by simp [braket]

theorem braket_add_right (φ ψ ψ' : A → ℂ) : braket φ (ψ + ψ') = braket φ ψ + braket φ ψ' := by simp [braket]

theorem braket_sub_left (φ φ' ψ : A → ℂ) : braket (φ - φ') ψ = braket φ ψ - braket φ' ψ := by simp [braket]

theorem braket_sub_right (φ ψ ψ' : A → ℂ) : braket φ (ψ - ψ') = braket φ ψ - braket φ ψ' := by simp [braket]

theorem braket_ket [DecidableEq A] (a a' : A) : braket (ket a) (ket a') = if a = a' then 1 else 0 := by
  simp [braket, Pi.single_apply, eq_comm]

theorem inner_toLp (φ ψ : A → ℂ) : ⟪(WithLp.toLp 2 φ : EuclideanSpace ℂ A), WithLp.toLp 2 ψ⟫_ℂ = braket φ ψ :=
  dotProduct_comm ..

/-! ## Norms -/

theorem nsq_eq_zero_iff {v : A → ℂ} : nsq v = 0 ↔ v = 0 := by
  simp [nsq, Finset.sum_eq_zero_iff_of_nonneg, funext_iff]

theorem nsq_comp_equiv [Fintype B] (e : A ≃ B) (v : B → ℂ) : nsq (v ∘ e) = nsq v := e.sum_comp fun x => ‖v x‖ ^ 2

theorem nsq_sub (φ ψ : A → ℂ) : nsq (φ - ψ) = nsq φ + nsq ψ - 2 * (braket φ ψ).re := by
  rw [sub_eq_add_neg, nsq_add, nsq_neg, dotProduct_neg, Complex.neg_re, braket]; ring

@[simp] theorem nsq_ket [DecidableEq A] (a : A) : nsq (ket a) = 1 := by
  simp [nsq, Pi.single_apply, apply_ite]

theorem norm_toLp_eq_one {ψ : A → ℂ} (h : nsq ψ = 1) : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ A)‖ = 1 := by
  rw [norm_toLp, knorm, h, Real.sqrt_one]

theorem knorm_phase_smul {z : ℂ} (hz : ‖z‖ = 1) (ψ : A → ℂ) : knorm (z • ψ) = knorm ψ := by
  simp [knorm_eq_sqrt, nsq_smul, hz]

/-- A bound that holds for each content of a register. -/
theorem knorm_le_of_slices {C : Type} [Fintype B] [Fintype C] {v : C × B → ℂ} {w : C × A → ℂ} {ε : ℝ} (h0 : 0 ≤ ε)
    (h : ∀ c, knorm (fun b => v (c, b)) ≤ ε * knorm fun a => w (c, a)) : knorm v ≤ ε * knorm w := by
  refine (pow_le_pow_iff_left₀ (knorm_nonneg _) (mul_nonneg h0 (knorm_nonneg _)) two_ne_zero).1 ?_
  have key (c) := pow_le_pow_left₀ (knorm_nonneg _) (h c) 2
  simp only [mul_pow, ← nsq_eq_sq_knorm] at key ⊢
  simpa only [nsq, Fintype.sum_prod_type, Finset.mul_sum] using Finset.sum_le_sum (s := .univ) fun c _ => key c

/-! ## Along a map of basis states -/

variable [DecidableEq B] {E : A → B}

/-- Only the values at the basis states that occur matter. -/
theorem funMatrix_mulVec_congr {f g : A → B} {φ : A → ℂ} (h : ∀ r, φ r ≠ 0 → f r = g r) :
    funMatrix f *ᵥ φ = funMatrix g *ᵥ φ := funext fun s => Finset.sum_congr rfl fun r _ => by
  by_cases e : φ r = 0 <;> simp [funMatrix_apply, e, h r]

theorem funMatrix_mul_mul_conjTranspose (f : A → B) (σ : Matrix A A ℂ) :
    funMatrix f * σ * (funMatrix f)ᴴ = ∑ u, ∑ v, single (f u) (f v) (σ u v) := by
  ext p q
  simp only [Matrix.sum_apply, mul_apply, conjTranspose_apply, funMatrix_apply, single_apply, Finset.sum_mul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_)
  by_cases hp : p = f u <;> by_cases hq : q = f v <;> simp [hp, hq, eq_comm]

/-- A vector that vanishes outside the image of `E` comes from the basis states of `A`. -/
theorem eq_funMatrix_of_support (hE : E.Injective) {v : B → ℂ} (h : ∀ b ∉ Set.range E, v b = 0) :
    v = funMatrix E *ᵥ (v ∘ E) := funext fun b => by
  by_cases hb : b ∈ Set.range E
  · obtain ⟨a, rfl⟩ := hb
    exact (funMatrix_mulVec_apply hE (v ∘ E) a).symm
  · exact (h b hb).trans (funMatrix_mulVec_of_ne (fun a e => hb ⟨a, e.symm⟩) _).symm

variable [Fintype B]

theorem sum_funMatrix_mul {f : A → B} (inj : f.Injective) (φ : A → ℂ) (c : B → ℝ) :
    ∑ s, ‖(funMatrix f *ᵥ φ) s‖ ^ 2 * c s = ∑ r, ‖φ r‖ ^ 2 * c (f r) :=
  (Fintype.sum_of_injective f inj _ _ (fun s hs => by simp [funMatrix_mulVec_of_ne fun r e => hs ⟨r, e.symm⟩])
    fun r => by rw [funMatrix_mulVec_apply inj]).symm

/-- A vector that has its whole weight on the image of `E` is supported there. -/
theorem eq_funMatrix_of_nsq (hE : E.Injective) {v : B → ℂ} (h : nsq (v ∘ E) = nsq v) : v = funMatrix E *ᵥ (v ∘ E) := by
  refine eq_funMatrix_of_support hE fun b hb => ?_
  have parts := Finset.sum_add_sum_compl (Finset.univ.map ⟨E, hE⟩) fun b => ‖v b‖ ^ 2
  rw [Finset.sum_map] at parts
  have outside : ∑ b ∈ (Finset.univ.map ⟨E, hE⟩)ᶜ, ‖v b‖ ^ 2 = 0 := by
    simp only [nsq, Function.comp_apply, Function.Embedding.coeFn_mk] at h parts
    linarith
  simpa using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 outside b (by simpa using hb)

end QL.Ket
