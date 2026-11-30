/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Series.Basic
public import QL.Ket.State.Basic
public import QL.Ket.State.Amplitudes
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # States in `ℓ²(I)`: gates and product states -/

public section

namespace QL.Ket

open Matrix Crypto.Quantum
open scoped ENNReal InnerProductSpace

/-- The states of registers with the basis `I`. -/
abbrev L2 (I : Type) : Type := lp (fun _ : I => ℂ) 2

namespace L2

variable {I J A B B' : Type}

/-- The vector with the amplitudes `f`. -/
@[expose] def mk (f : I → ℂ) (h : Summable fun i => ‖f i‖ ^ 2) : L2 I := ⟨f, by exact memℓp_two_iff.2 h⟩

@[simp] theorem mk_apply (f : I → ℂ) (h i) : mk f h i = f i := rfl

theorem norm_eq_sqrt {f : L2 I} {a : ℝ} (h : HasSum (fun i => ‖f i‖ ^ 2) a) : ‖f‖ = √a := by
  rw [← (lp.hasSum_norm_sq f).unique h, Real.sqrt_sq (norm_nonneg f)]

theorem norm_eq_one {f : L2 I} (h : HasSum (fun i => ‖f i‖ ^ 2) 1) : ‖f‖ = 1 := (norm_eq_sqrt h).trans Real.sqrt_one

/-- A state of a register with finitely many basis states. -/
noncomputable abbrev ofFintype [Fintype I] (ψ : I → ℂ) : L2 I := mk ψ .of_finite

theorem norm_ofFintype [Fintype I] (ψ : I → ℂ) : ‖ofFintype ψ‖ = knorm ψ := norm_eq_sqrt (hasSum_fintype _)

theorem norm_ofFintype_eq_one [Fintype I] {ψ : I → ℂ} (h : nsq ψ = 1) : ‖ofFintype ψ‖ = 1 :=
  norm_eq_one (h ▸ hasSum_fintype _)

theorem inner_eq (f g : L2 I) : ⟪f, g⟫_ℂ = ∑' i, star (f i) * g i := by
  rw [lp.inner_eq_tsum]; exact tsum_congr fun i => by simp [mul_comm]

/-- The sum of the squared moduli. -/
@[expose] noncomputable def mass (f : I → ℂ) : ℝ≥0∞ := ∑' i, .ofReal (‖f i‖ ^ 2)

theorem mass_coe (f : L2 I) : mass f = .ofReal (‖f‖ ^ 2) := by
  rw [mass, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (lp.hasSum_norm_sq f).summable,
    (lp.hasSum_norm_sq f).tsum_eq]

theorem summable_of_mass {f : I → ℂ} (h : mass f ≠ ⊤) : Summable fun i => ‖f i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal h

theorem mass_prod [Fintype B] (f : A × B → ℂ) : mass f = ∑' a, .ofReal (nsq fun b => f (a, b)) := by
  simp only [mass, ENNReal.tsum_prod', tsum_fintype, nsq, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]

/-- A linear map of amplitudes that keeps the sum of the squared moduli. -/
@[expose] noncomputable def iso (T : (I → ℂ) →ₗ[ℂ] J → ℂ) (h : ∀ f, mass (T f) = mass f) : L2 I →ₗᵢ[ℂ] L2 J where
  toFun f := mk (T f) (summable_of_mass (by rw [h, mass_coe]; exact ENNReal.ofReal_ne_top))
  map_add' f g := lp.ext (T.map_add f g)
  map_smul' c f := lp.ext (T.map_smul c f)
  norm_map' f := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      ((ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).1 ?_)
    rw [← mass_coe, ← mass_coe]; exact h f

/-- A classical reversible gate: `|i⟩ ↦ |e i⟩`. -/
@[expose] noncomputable def perm (e : I ≃ J) : L2 I →ₗᵢ[ℂ] L2 J :=
  iso (LinearMap.funLeft ℂ ℂ e.symm) fun f => e.symm.tsum_eq fun i => ENNReal.ofReal (‖f i‖ ^ 2)

@[simp] theorem perm_apply (e : I ≃ J) (f : L2 I) (j) : perm e f j = f (e.symm j) := rfl

variable [Fintype B] [Fintype B']

/-- `1 ⊗ U` on amplitudes. -/
@[expose] def blockMap (A : Type) (U : Matrix B' B ℂ) : (A × B → ℂ) →ₗ[ℂ] A × B' → ℂ where
  toFun f x := (U *ᵥ fun b => f (x.1, b)) x.2
  map_add' f g := by funext x; simp [mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by funext x; simp [mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

/-- `1 ⊗ U` -/
@[expose] noncomputable def block [DecidableEq B] (U : Matrix B' B ℂ) (h : Uᴴ * U = 1) :
    L2 (A × B) →ₗᵢ[ℂ] L2 (A × B') :=
  iso (blockMap A U) fun f => by
    rw [mass_prod, mass_prod]
    exact tsum_congr fun a => congrArg ENNReal.ofReal (nsq_mulVec_of_isometry U h fun b => f (a, b))

@[simp] theorem block_apply [DecidableEq B] (U : Matrix B' B ℂ) (h) (f : L2 (A × B)) (x) :
    block U h f x = (U *ᵥ fun b => f (x.1, b)) x.2 := rfl

/-- `|a⟩ ↦ |a⟩ |χ a⟩` -/
@[expose] noncomputable def attach (χ : A → B → ℂ) (h : ∀ a, nsq (χ a) = 1) : L2 A →ₗᵢ[ℂ] L2 (A × B) :=
  iso ⟨⟨fun f x => f x.1 * χ x.1 x.2, fun _ _ => funext fun _ => add_mul ..⟩, fun _ _ => funext fun _ => mul_assoc ..⟩
    fun f => by
    rw [mass_prod]
    exact tsum_congr fun a => congrArg _ ((nsq_smul (f a) (χ a)).trans (by rw [h, mul_one]))

@[simp] theorem attach_apply (χ : A → B → ℂ) (h) (f : L2 A) (x) : attach χ h f x = f x.1 * χ x.1 x.2 := rfl

variable {N : ℕ}

theorem hasSum_tensor (f : Fin N → L2 I) : HasSum (fun x : Fin N → I => ‖∏ j, f j (x j)‖ ^ 2) (∏ j, ‖f j‖ ^ 2) := by
  obtain ⟨h₁, h₂⟩ := tsum_prod_pi (u := fun j i => ‖f j i‖ ^ 2) fun j => (lp.hasSum_norm_sq (f j)).summable.norm
  simp only [(lp.hasSum_norm_sq _).tsum_eq] at h₂
  simpa only [norm_prod, Finset.prod_pow, ← h₂] using h₁.of_norm.hasSum

/-- The product state. -/
@[expose]
noncomputable def tensor (f : Fin N → L2 I) : L2 (Fin N → I) := mk (fun x => ∏ j, f j (x j)) (hasSum_tensor f).summable

theorem norm_tensor {f : Fin N → L2 I} (h : ∀ j, ‖f j‖ = 1) : ‖tensor f‖ = 1 :=
  norm_eq_one (by simpa [h, tensor] using hasSum_tensor f)

theorem inner_tensor (f g : Fin N → L2 I) : ⟪tensor f, tensor g⟫_ℂ = ∏ j, ⟪f j, g j⟫_ℂ := by
  simp only [inner_eq]
  rw [← (tsum_prod_pi fun j => ?_).2]
  · simp [tensor, Finset.prod_mul_distrib]
  · simpa [mul_comm] using (lp.hasSum_inner (𝕜 := ℂ) (f j) (g j)).summable.norm

end L2

end QL.Ket
