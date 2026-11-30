/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Distort.Map
public import QL.LinAlg.Euclid.GramSchmidtNorm
public import QLStatement.Base.Tasks.Gram
import QL.LinAlg.Span.Basic

/-! # Families of vectors whose linear combinations have comparable norms -/

public section

namespace QL.Euclid

open InnerProductSpace (gramSchmidt)
open Submodule Set

section Normed

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {a b : ℝ} {ι : Type} [Fintype ι] {v : ι → E} {w : ι → E'}

/-- The norms of the points with the same coordinates in `v` and `w` differ by factors between `a` and `b`. -/
abbrev FamilyDistorts (a b : ℝ) (v : ι → E) (w : ι → E') : Prop :=
  NormRatio a b (Fintype.linearCombination ℝ v) (Fintype.linearCombination ℝ w) ⊤

namespace FamilyDistorts

/-- It is enough to compare the norms of the points with rational coordinates. -/
theorem of_rat (ha : 0 < a) (hb : 0 < b) (h : ∀ t : ι → ℚ,
    a * ‖∑ i, (t i : ℝ) • v i‖ ≤ ‖∑ i, (t i : ℝ) • w i‖ ∧ ‖∑ i, (t i : ℝ) • w i‖ ≤ b * ‖∑ i, (t i : ℝ) • v i‖) :
    FamilyDistorts a b v w := by
  have dense := DenseRange.piMap fun _ : ι => Rat.denseRange_cast (𝕜 := ℝ)
  refine ⟨ha, hb, fun t _ => ?_, fun t _ => ?_⟩ <;> simp only [Fintype.linearCombination_apply]
  · exact dense.induction_on t (isClosed_le (by fun_prop) (by fun_prop)) fun q => (h q).1
  · exact dense.induction_on t (isClosed_le (by fun_prop) (by fun_prop)) fun q => (h q).2

variable (h : FamilyDistorts a b v w)
include h

theorem lower (t : ι → ℝ) : a * ‖∑ i, t i • v i‖ ≤ ‖∑ i, t i • w i‖ := NormRatio.lower h t trivial

theorem upper (t : ι → ℝ) : ‖∑ i, t i • w i‖ ≤ b * ‖∑ i, t i • v i‖ := NormRatio.upper h t trivial

variable (hv : LinearIndependent ℝ v)
include hv

/-- The linear map that carries `v` to `w`. -/
theorem exists_distorts : ∃ f : E →ₗ[ℝ] E', f ∘ v = w ∧ Distorts a b f (span ℝ (range v)) := by
  obtain ⟨f, rfl⟩ := hv.exists_comp_eq w
  rw [← Fintype.range_linearCombination, LinearMap.range_eq_map]
  exact ⟨f, rfl, NormRatio.map_iff.2 (h.congr (fun _ _ => rfl) fun t _ => by simp [Fintype.linearCombination_apply])⟩

theorem indep : LinearIndependent ℝ w :=
  have ⟨_, same, hf⟩ := h.exists_distorts hv
  same ▸ hv.map hf.disjoint_ker

end FamilyDistorts

end Normed

variable {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  {a b : ℝ}

theorem familyDistorts_iff_quad {ι : Type} [Fintype ι] {v : ι → E} {w : ι → E'} (ha : 0 < a) (hb : 0 < b) :
    FamilyDistorts a b v w ↔ ∀ t, a ^ 2 * quad (Matrix.gram ℝ v) t ≤ quad (Matrix.gram ℝ w) t ∧
      quad (Matrix.gram ℝ w) t ≤ b ^ 2 * quad (Matrix.gram ℝ v) t := by
  simp [NormRatio.iff_sq ha hb, quad_gram, Fintype.linearCombination_apply]

namespace FamilyDistorts

variable {k : ℕ} {v : Fin k → E} {w : Fin k → E'} (h : FamilyDistorts a b v w) (hv : LinearIndependent ℝ v)
include h hv

theorem norm_gramSchmidtVector_le [FiniteDimensional ℝ E'] (i) :
    ‖gramSchmidt ℝ w i‖ ≤ b * ‖gramSchmidt ℝ v i‖ := by
  obtain ⟨f, rfl, hf⟩ := h.exists_distorts hv
  exact norm_gramSchmidtVector_map_le hf.upper i

theorem maxGramSchmidtNorm_le [FiniteDimensional ℝ E'] : maxGramSchmidtNorm w ≤ b * maxGramSchmidtNorm v :=
  Euclid.maxGramSchmidtNorm_le (mul_nonneg h.upper_pos.le (maxGramSchmidtNorm_nonneg v)) fun i =>
    (h.norm_gramSchmidtVector_le hv i).trans
    (mul_le_mul_of_nonneg_left (norm_gramSchmidtVector_le_maxGramSchmidtNorm v i) h.upper_pos.le)

end FamilyDistorts

end QL.Euclid
