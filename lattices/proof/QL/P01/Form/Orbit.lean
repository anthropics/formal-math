/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Orbits
import Mathlib.MeasureTheory.Group.Integral
public import QL.Analysis.Measure.CompactGroup
import QL.Algebra.Rep.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.PID
public import QLStatement.Base.Number.Forms
public import Mathlib.Analysis.Matrix.Order
import QL.LinAlg.Positive.Relative
import QL.LinAlg.Positive.Sup

/-! # Means over an irreducible representation, forms on an orbit (P01 Lemma 17.2 (a), second assertion)

A representation is given in coordinates: matrices `ρ γ` and an invariant subspace `X` of `ι → ℂ`. -/

public section

namespace QL

open Matrix Module MeasureTheory
open scoped MatrixOrder Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {G : Type} [Group G] [TopologicalSpace G] {ρ : G →* Matrix ι ι ℂ} {X : Submodule ℂ (ι → ℂ)}

theorem IsIrred.finrank_ne_zero (h : IsIrred ρ X) : (finrank ℂ X : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 (mt Submodule.finrank_eq_zero.1 h.ne_bot)

variable [IsTopologicalGroup G] [CompactSpace G]

section Mean

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- By Schur's lemma the mean of the conjugates of an operator with values in `X` is a scalar, found from the trace. -/
theorem IsIrred.integral_conj_mulVec (h : IsIrred ρ X) {M : Matrix ι ι ℂ} (hM : ∀ v, M *ᵥ v ∈ X) {y : ι → ℂ}
    (hy : y ∈ X) : (∫ γ, ρ γ * M * ρ γ⁻¹ ∂μ) *ᵥ y = (M.trace / finrank ℂ X) • y := by
  have hρ := h.continuous
  have hf : Continuous fun γ => ρ γ * M * ρ γ⁻¹ := by fun_prop
  set A := ∫ γ, ρ γ * M * ρ γ⁻¹ ∂μ
  have mem (v) : A *ᵥ v ∈ X := by
    refine ((X.comap ((mulVecBilin ℂ ℂ).flip v)).restrictScalars ℝ).convex.integral_mem
      (Submodule.closed_of_finiteDimensional _) (.of_forall fun γ => ?_)
      (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    simpa only [mulVec_mulVec, ← mul_assoc] using! h.invariant γ _ (hM (ρ γ⁻¹ *ᵥ v))
  have commutes (δ) : A * ρ δ = ρ δ * A := calc
    _ = ∫ γ, ρ γ * M * ρ γ⁻¹ * ρ δ ∂μ := map_mean μ (.mulRight ℂ (ρ δ)) hf
    _ = ∫ γ, ρ (δ * γ) * M * ρ (δ * γ)⁻¹ * ρ δ ∂μ := (integral_mul_left_eq_self _ δ).symm
    _ = ∫ γ, ρ δ * (ρ γ * M * ρ γ⁻¹) ∂μ := by simp [mul_assoc, ← map_mul ρ _ δ]
    _ = ρ δ * A := (map_mean μ (.mulLeft ℂ (ρ δ)) hf).symm
  have trace_eq : A.trace = M.trace := by
    simpa [trace_mul_cycle _ M, ← map_mul] using map_mean μ (traceLinearMap ι ℂ ℂ) hf
  obtain ⟨c, scalar⟩ := exists_mulVec_eq_smul h.invariant h.irred (fun x _ => mem x) fun γ x _ => by
    rw [mulVec_mulVec, mulVec_mulVec, commutes]
  have restrict_eq : (toLin' A).restrict (fun x _ => mem x) = c • LinearMap.id :=
    LinearMap.ext fun x => Subtype.ext (scalar x x.2)
  rw [scalar y hy, ← trace_eq, ← trace_toLin'_eq, ← LinearMap.trace_restrict_eq_of_forall_mem X (toLin' A) mem,
    restrict_eq]
  simp [h.finrank_ne_zero]

omit [DecidableEq ι] in
private theorem trace_vecMulVec_mul {G' : Matrix ι ι ℝ} (hG : G'.IsHermitian) (p : ι → ℂ) :
    (vecMulVec p (star p) * G'.map Complex.ofReal).trace = (hermitianProduct G' p : ℂ) := by
  rw [vecMulVec_mul, trace_vecMulVec, hG.ofReal_hermitianProduct, sesq_apply, dotProduct_mulVec, dotProduct_comm]
  rfl

variable {T : Matrix ι ι ℝ} (hT : T.PosDef) (h : IsIrred ρ ⊤) (keep : ∀ γ, (ρ γ)ᴴ * T.map (↑) * ρ γ = T.map (↑))
  {p : ι → ℂ} (unit : hermitianProduct T p = 1)
include hT h keep unit

/-- Proof of 17.2 (a): the mean of `t ⊗ t̄` over the orbit is `1 / rank` times the tensor dual to `T`. -/
theorem IsIrred.card_smul_mean :
    (Fintype.card ι : ℂ) • ∫ γ, vecMulVec (ρ γ *ᵥ p) (star (ρ γ *ᵥ p)) ∂μ = T⁻¹.map (↑) := by
  have := h.continuous
  have e (γ) : vecMulVec (ρ γ *ᵥ p) (star (ρ γ *ᵥ p)) * T.map (↑) =
      ρ γ * (vecMulVec p (star p) * T.map (↑)) * ρ γ⁻¹ := by
    conv_rhs => rw [← keep γ]
    simp [mul_vecMulVec, vecMulVec_mul, star_mulVec, mul_assoc, ← map_mul]
  have e' : (T.map (↑))⁻¹ = T⁻¹.map ((↑) : ℝ → ℂ) := Matrix.inv_map_ringHom Complex.ofRealHom T
  refine (inv_eq_left_inv (ext_iff_mulVec.2 fun y => ?_)).symm.trans e'
  rw [Matrix.smul_mul, smul_mulVec, ← LinearMap.mulRight_apply ℂ, map_mean μ _ (by fun_prop)]
  simp only [LinearMap.mulRight_apply, e, h.integral_conj_mulVec μ (fun _ => trivial) (Submodule.mem_top (x := y)),
    trace_vecMulVec_mul hT.isHermitian, unit]
  simp [smul_smul, show (Fintype.card ι : ℂ) ≠ 0 by simpa using h.finrank_ne_zero]

/-- Proof of 17.2 (a), the displayed identity: `Tr(T⁻¹G') = rank · mean G'(t, t̄)`. -/
theorem IsIrred.trace_eq_card_mul_mean {G' : Matrix ι ι ℝ} (hG : G'.IsHermitian) :
    (T⁻¹ * G').trace = Fintype.card ι * ∫ γ, hermitianProduct G' (ρ γ *ᵥ p) ∂μ := by
  have := h.continuous
  refine Complex.ofReal_injective ?_
  have e := map_mean μ (traceLinearMap ι ℂ ℂ ∘ₗ .mulRight ℂ (G'.map (↑)))
    (f := fun γ => vecMulVec (ρ γ *ᵥ p) (star (ρ γ *ᵥ p))) (by fun_prop)
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, traceLinearMap_apply, trace_vecMulVec_mul hG,
    integral_complex_ofReal] at e
  rw [Complex.ofReal_mul, ← e, Complex.ofReal_natCast, ← smul_eq_mul (_ : ℂ), ← trace_smul, ← Matrix.smul_mul,
    h.card_smul_mean μ hT keep unit]
  simp [trace, mul_apply]

end Mean

variable {T G' : Matrix ι ι ℝ} {P : Set (ι → ℂ)} (h : IsOrbit T P) (hT : T.PosDef)
  (unit : ∀ p ∈ P, hermitianProduct T p = 1) (hG : G'.PosSemidef)

include h hT unit hG in
/-- Proof of 17.2 (a), the displayed inequality: `Tr(T⁻¹G') ≤ ‖G'‖_P · rank`. -/
theorem IsOrbit.trace_le : (T⁻¹ * G').trace ≤ supForm P G' * Fintype.card ι := by
  obtain ⟨Γ, _, _, _, _, ρ, h, keep, p, rfl⟩ := h
  borelize Γ
  obtain ⟨μ, _, _⟩ := exists_invariant_prob Γ
  have := h.continuous
  rw [h.trace_eq_card_mul_mean μ hT keep (unit p ⟨1, by simp⟩) hG.isHermitian, mul_comm]
  gcongr
  simpa using integral_mono (μ := μ) (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
    (integrable_const _) fun γ => le_supForm (isCompact_range (f := fun γ => ρ γ *ᵥ p) (by fun_prop)) G' ⟨γ, rfl⟩

/-- P01 Lemma 17.2 (a), second assertion, at one place: `G' ≤ ‖G'‖_P · rank · T`. -/
theorem IsOrbit.le_smul (h : IsOrbit T P) (hT : T.PosDef) (unit : ∀ p ∈ P, hermitianProduct T p = 1)
    (hG : G'.PosSemidef) : G' ≤ (supForm P G' * Fintype.card ι) • T :=
  (Matrix.le_trace_smul hT hG).trans (smul_le_smul_of_nonneg_right (h.trace_le hT unit hG) hT.posSemidef.nonneg)

end QL
