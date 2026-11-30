/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Ket.State.L2
public import QL.Ket.Measure.Measurement
public import QL.Prob.Pmf.Pi
import QL.Prob.Distance.Rules

/-! # Measurements of states in `ℓ²(I)`; mixtures and fidelity -/

public section

namespace QL.Ket.L2

open scoped InnerProductSpace

variable {I J A B X : Type} {N : ℕ}

/-- The measurement of all registers. -/
@[expose] noncomputable def measure (I : Type) : Measurement (L2 I) I := .ofKraus (lp.evalCLM ℂ _ 2) lp.hasSum_norm_sq

/-- The distribution of its outcome. -/
@[expose] noncomputable def law (f : L2 I) (h : ‖f‖ = 1) : PMF I := (measure I).law f h

theorem law_real (f : L2 I) (h i) : (law f h).real i = ‖f i‖ ^ 2 := Measurement.law_ofKraus _ _ h i

theorem law_apply (f : L2 I) (h i) : law f h i = .ofReal (‖f i‖ ^ 2) := by
  rw [← law_real f h, PMF.ofReal_real]

/-- The distribution of the outcome in the second of three registers. -/
theorem law_map_middle [Fintype B] [DecidableEq B] [Fintype X] (f : L2 (A × B × X)) (h y) :
    (law f h).map (·.2.1) y = ∑' a, ∑ z, .ofReal (‖f (a, y, z)‖ ^ 2) := by
  simp only [PMF.map_apply, ENNReal.tsum_prod', law_apply, tsum_fintype, Fintype.sum_prod_type]
  refine tsum_congr fun a => ?_
  rw [Finset.sum_eq_single y (fun c _ ne => by simp [ne.symm]) (by simp)]
  simp only [ite_true]

/-- The number `⟨ζ|A|ζ⟩` for the density operator `A` of the mixture of the states `Ω x`, `x ∼ μ`. -/
@[expose] noncomputable def fidelity (μ : PMF X) (Ω : X → L2 I) (ζ : L2 I) : ℝ :=
  μ.expectation fun x => ‖⟪ζ, Ω x⟫_ℂ‖ ^ 2

theorem abs_sq_inner_le {f g : L2 I} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) : |‖⟪f, g⟫_ℂ‖ ^ 2| ≤ 1 :=
  (abs_of_nonneg (sq_nonneg _)).trans_le
    (pow_le_one₀ (norm_nonneg _) ((norm_inner_le_norm f g).trans (by rw [hf, hg, one_mul])))

private theorem bdd_sq_inner {Ω : X → L2 I} {ζ : L2 I} (hΩ : ∀ x, ‖Ω x‖ = 1) (hζ : ‖ζ‖ = 1) :
    PMF.Bdd fun x => ‖⟪ζ, Ω x⟫_ℂ‖ ^ 2 :=
  .of_abs_le fun x => abs_sq_inner_le hζ (hΩ x)

theorem fidelity_mem (μ : PMF X) {Ω : X → L2 I} {ζ : L2 I} (hΩ : ∀ x, ‖Ω x‖ = 1) (hζ : ‖ζ‖ = 1) :
    fidelity μ Ω ζ ∈ Set.Icc (0 : ℝ) 1 :=
  μ.ex_mem_Icc fun x => ⟨sq_nonneg _, le_of_abs_le (abs_sq_inner_le hζ (hΩ x))⟩

theorem fidelity_map (V : L2 I →ₗᵢ[ℂ] L2 J) (μ : PMF X) (Ω : X → L2 I) (ζ : L2 I) :
    fidelity μ (fun x => V (Ω x)) (V ζ) = fidelity μ Ω ζ := by simp only [fidelity, V.inner_map_map]

/-- If a density operator and a unit vector have the fidelity `φ`, the distributions of the outcomes of the measurement
of all registers are within `(1 - φ)^(1/2)` [NC00, Sections 9.2.1 and 9.2.3]. -/
theorem tv_le_sqrt_fidelity (μ : PMF X) {Ω : X → L2 I} {ζ : L2 I} (hΩ : ∀ x, ‖Ω x‖ = 1) (hζ : ‖ζ‖ = 1) :
    (μ.bind fun x => law (Ω x) (hΩ x)).totalVariation (law ζ hζ) ≤ √(1 - fidelity μ Ω ζ) := by
  have bounded := bdd_sq_inner hΩ hζ
  calc _ ≤ μ.expectation fun x => √(1 - ‖⟪ζ, Ω x⟫_ℂ‖ ^ 2) := (μ.tv_bind_le_ex ..).trans
        (PMF.ex_le_ex fun x _ => (PMF.tv_comm ..).trans_le ((measure I).tv_le_sqrt hζ (hΩ x)))
    _ ≤ √(μ.expectation fun x => 1 - ‖⟪ζ, Ω x⟫_ℂ‖ ^ 2) :=
        PMF.ex_sqrt_le fun x => sub_nonneg.2 (le_of_abs_le (abs_sq_inner_le hζ (hΩ x)))
    _ = _ := by rw [PMF.HasEx.ex_sub, PMF.ex_const, fidelity]

/-- The outcomes on a product state are independent. -/
theorem law_tensor {f : Fin N → L2 I} (h : ∀ j, ‖f j‖ = 1) :
    law (tensor f) (norm_tensor h) = PMF.pi fun j => law (f j) (h j) :=
  PMF.ext_real fun x => by simp [law_real, PMF.real_pi, tensor, Finset.prod_pow]

theorem fidelity_tensor (μ : Fin N → PMF X) (Ω : Fin N → X → L2 I) (ζ : Fin N → L2 I) :
    fidelity (PMF.pi μ) (fun x => tensor fun j => Ω j (x j)) (tensor ζ) = ∏ j, fidelity (μ j) (Ω j) (ζ j) := by
  simp only [fidelity, inner_tensor, norm_prod, ← Finset.prod_pow]
  exact PMF.ex_pi_prod μ fun j x => ‖⟪ζ j, Ω j x⟫_ℂ‖ ^ 2

end QL.Ket.L2
