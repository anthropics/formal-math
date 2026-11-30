/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.NumberField.Real.Norm
import QL.NumberField.Place.Span

/-! # `K_ℝ = K ⊗ ℝ`: independence, spans, density of `K` -/

public section

namespace QL.NumberFields

open NumberField NumberField.ComplexEmbedding Module
open scoped ComplexConjugate InnerProductSpace

variable {K : Type} [Field K] [NumberField K]

theorem linearIndependent_emb {ι : Type} {y : ι → K} :
    LinearIndependent ℝ (fun i => (ι₀ (y i) : RealAlgebra K)) ↔ LinearIndependent ℚ y := by
  refine ⟨fun h => linearIndependent_iff'.2 fun s g hg i hi => ?_, fun h => ?_⟩
  · have := congrArg (ι₀ : K → RealAlgebra K) hg
    simp only [map_sum, emb_rat_smul, map_zero] at this
    exact Rat.cast_eq_zero.1 (linearIndependent_iff'.1 h s _ this i hi)
  · have places := linearIndependent_atPlaces (𝕜 := ℂ)
      (h.map' (LinearEquiv.funUnique Unit ℚ K).symm.toLinearMap (LinearEquiv.ker _))
    refine .of_comp (.pi fun σ => .pi fun _ : Unit => (RealAlgebra.evHom σ).toLinearMap) ?_
    convert places.restrict_scalars' ℝ using 1
    exact funext fun i => funext₂ fun σ _ => RealAlgebra.ev_emb σ (y i)

theorem emb_mem_span {ι : Type} {e : ι → K} {y : K} (hy : y ∈ Submodule.span ℚ (Set.range e)) :
    (ι₀ y : RealAlgebra K) ∈ Submodule.span ℝ (Set.range fun i => ι₀ (e i)) := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  simp only [Finsupp.sum, map_sum, emb_rat_smul]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- `K_ℝ` is `K ⊗ ℝ`: a `ℚ`-basis of `K` is an `ℝ`-basis of `K_ℝ`. -/
theorem span_emb_basis {ι : Type} [Fintype ι] (b : Basis ι ℚ K) :
    Submodule.span ℝ (Set.range fun i => (ι₀ (b i) : RealAlgebra K)) = ⊤ :=
  (linearIndependent_emb.2 b.linearIndependent).span_eq_top_of_card_eq_finrank'
    (by rw [finrank_realAlgebra, finrank_eq_card_basis b])

/-- GUARD. `realTrace` is the trace of `K ⊗ ℝ` over `ℝ`. -/
theorem trR_eq_trace : realTrace = Algebra.trace ℝ (RealAlgebra K) := by
  let b := finBasis ℚ K
  let β := Basis.mk (linearIndependent_emb.2 b.linearIndependent) (span_emb_basis b).ge
  have hβ (j) : β j = ι₀ (b j) := Basis.mk_apply ..
  have repr (x : K) (i) : β.repr (ι₀ x) i = b.repr x i := by
    conv_lhs => rw [← b.sum_repr x]
    simp [emb_rat_smul, ← hβ, Finsupp.single_apply, -Basis.sum_repr]
  refine LinearMap.ext_on_range (span_emb_basis b) fun i => ?_
  simp [Algebra.trace_eq_matrix_trace β, Algebra.trace_eq_matrix_trace b, Matrix.trace,
    Algebra.leftMulMatrix_eq_repr_mul, hβ, ← map_mul, repr]

theorem denseRange_emb : DenseRange (algebraMap K (RealAlgebra K)) := fun v => by
  induction (span_emb_basis (finBasis ℚ K)).ge (Submodule.mem_top (x := v)) using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact subset_closure ⟨_, rfl⟩
  | zero => exact subset_closure ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    refine map_mem_closure₂ continuous_add hx hy ?_
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x + y, map_add ..⟩
  | smul r x _ hx =>
    refine map_mem_closure₂ continuous_smul (Rat.denseRange_cast r) hx ?_
    rintro _ ⟨q, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨q • y, emb_rat_smul ..⟩

/-- A diagonal form that is nonnegative on `K` has nonnegative coefficients. -/
theorem weight_nonneg {w : (K →+* ℂ) → ℝ} (hw : ∀ σ, w (conjugate σ) = w σ)
    (h : ∀ x : K, 0 ≤ ∑ σ, w σ * ‖σ x‖ ^ 2) (σ) :
    0 ≤ w σ := by
  have nonneg (x : RealAlgebra K) : 0 ≤ ∑ σ, w σ * ‖x.ev σ‖ ^ 2 :=
    denseRange_emb.induction_on x (isClosed_le continuous_const (by simp only [RealAlgebra.norm_ev]; fun_prop))
      (by simpa using h)
  have at_self : (RealAlgebra.single (.mk σ) 1).at (.mk σ) = 1 := RealAlgebra.at_single_self fun _ => Complex.one_im
  by_contra! neg
  refine (nonneg (.single (.mk σ) 1)).not_gt (Finset.sum_neg' (fun ρ _ => ?_) ⟨σ, Finset.mem_univ _, ?_⟩)
  · by_cases hρ : InfinitePlace.mk ρ = .mk σ
    · have same : w ρ = w σ := by rcases InfinitePlace.mk_eq_iff.1 hρ with rfl | rfl <;> simp [hw]
      exact mul_nonpos_of_nonpos_of_nonneg (same ▸ neg.le) (sq_nonneg _)
    · simp [RealAlgebra.norm_ev, RealAlgebra.at_single_of_ne hρ]
  · simpa [RealAlgebra.norm_ev, at_self]

/-- A point of `K_ℝ` whose traces against a basis of `K` are rational lies in `K`. -/
theorem exists_emb_eq {ι : Type} [Fintype ι] (b : Basis ι ℚ K) {x : RealAlgebra K}
    (h : ∀ i, ∃ q : ℚ, realTrace (x * ι₀ (b i)) = q) : ∃ a : K, ι₀ a = x :=
  (exists_eq_of_sum_rat b (t := x.ev) fun i => (h i).imp fun q hq => by
    simpa [ofReal_realTrace, mul_comm] using congrArg ((↑) : ℝ → ℂ) hq).imp
    fun a ha => RealAlgebra.ext_ev fun σ => by rw [RealAlgebra.ev_emb, ha]

end QL.NumberFields
