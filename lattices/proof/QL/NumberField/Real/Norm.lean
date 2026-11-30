/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.NumberField.Real.Basic
import QL.NumberField.Place.Above
public import QLStatement.Base.Number.Saturated

/-! # `K_ℝ` as a Euclidean space: inner product, trace, norms, orthonormal coordinates -/

public section

namespace QL.NumberFields

open NumberField NumberField.ComplexEmbedding Module
open scoped ComplexConjugate InnerProductSpace

variable {K E : Type} [Field K] [Field E] [NumberField K] [NumberField E]

namespace RealAlgebra

variable (x y : RealAlgebra K)

theorem inner_def (x y : RealAlgebra K) : ⟪x, y⟫_ℝ = ∑ v : InfinitePlace K, v.mult * (x.at v * conj (y.at v)).re := rfl

theorem norm_sq (x : RealAlgebra K) : ‖x‖ ^ 2 = ∑ v : InfinitePlace K, v.mult * ‖x.at v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def]
  exact Finset.sum_congr rfl fun v _ => by rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem sum_ev {f : ℂ → ℝ} (hf : ∀ u, f (conj u) = f u) (x : RealAlgebra K) :
    ∑ σ : K →+* ℂ, f (x.ev σ) = ∑ v : InfinitePlace K, v.mult * f (x.at v) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f (x.at v)) fun σ hσ => ?_, Finset.sum_const, InfinitePlace.card_filter_mk_eq,
    nsmul_eq_mul]
  obtain rfl := (Finset.mem_filter.1 hσ).2
  unfold ev; split <;> simp [hf]

theorem norm_sq_eq_sum_ev : ‖x‖ ^ 2 = ∑ σ, ‖x.ev σ‖ ^ 2 := by
  rw [sum_ev (f := fun u => ‖u‖ ^ 2) (by simp), norm_sq]

instance : NormedStarGroup (RealAlgebra K) :=
  ⟨fun x => le_of_eq (by rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq, norm_sq]; simp)⟩

/-- Complex conjugation as a real isometry. -/
@[expose] noncomputable def starIsometry : RealAlgebra K ≃ₗᵢ[ℝ] RealAlgebra K :=
  ⟨⟨⟨⟨star, star_add⟩, star_smul⟩, star, star_star, star_star⟩, norm_star⟩

@[simp] theorem starIsometry_apply : starIsometry x = star x := rfl

/-! ## The largest component -/

theorem norm_at_le_sup (x : RealAlgebra K) (v) : ‖x.at v‖ ≤ x.sup := by
  exact le_ciSup (f := fun v => ‖x.at v‖) (Set.finite_range _).bddAbove v

theorem sup_le_norm (x : RealAlgebra K) : x.sup ≤ ‖x‖ := by
  refine ciSup_le fun v => abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [RealAlgebra.norm_sq]
  refine le_trans ?_ (Finset.single_le_sum (f := fun v : InfinitePlace K => v.mult * ‖x.at v‖ ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ v))
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast v.mult_pos)

theorem norm_le_sup (x : RealAlgebra K) : ‖x‖ ≤ √(finrank ℚ K) * x.sup := by
  have h0 : 0 ≤ x.sup := Real.iSup_nonneg fun _ => norm_nonneg _
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_eq_sum_ev, mul_pow, Real.sq_sqrt (by positivity)]
  refine (Finset.sum_le_card_nsmul _ _ (x.sup ^ 2) fun σ _ => ?_).trans_eq (by simp [Embeddings.card])
  rw [norm_ev]
  gcongr
  exact x.norm_at_le_sup _

theorem norm_mul_le (x y : RealAlgebra K) : ‖x * y‖ ≤ x.sup * ‖y‖ := by
  have h0 : 0 ≤ x.sup := Real.iSup_nonneg fun _ => norm_nonneg _
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, RealAlgebra.norm_sq, RealAlgebra.norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [RealAlgebra.at_mul, norm_mul, mul_pow, mul_left_comm]
  gcongr
  exact x.norm_at_le_sup v

theorem norm_mul_le_mul (x y : RealAlgebra K) : ‖x * y‖ ≤ ‖x‖ * ‖y‖ :=
  (x.norm_mul_le y).trans (mul_le_mul_of_nonneg_right x.sup_le_norm (norm_nonneg _))

/-! ## Orthonormal coordinates -/

private theorem sum_sq_re_add_im (x : RealAlgebra K) : ∑ σ, ((x.ev σ).re + (x.ev σ).im) ^ 2 = ‖x‖ ^ 2 := by
  have h := Equiv.sum_comp (ComplexEmbedding.involutive_conjugate K).toPerm fun σ => (x.ev σ).re * (x.ev σ).im
  simp only [Function.Involutive.coe_toPerm, ev_conjugate, Complex.conj_re, Complex.conj_im, mul_neg,
    Finset.sum_neg_distrib] at h
  simp only [norm_sq_eq_sum_ev, Complex.sq_norm, Complex.normSq_apply, add_sq, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  simp only [sq]
  linarith

/-- Orthonormal coordinates `Re x_σ + Im x_σ`, the embeddings being numbered by `e`. -/
@[expose]
noncomputable def chart {ι : Type} [Fintype ι] (e : ι ≃ (K →+* ℂ)) :
    RealAlgebra K ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  .ofSurjective
    { toFun x := .toLp 2 fun i => (x.ev (e i)).re + (x.ev (e i)).im
      map_add' _ _ := by
        ext
        simp
        ring
      map_smul' _ _ := by
        ext
        simp
        ring
      norm_map' x := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, ← x.sum_sq_re_add_im,
          ← e.sum_comp]
        rfl }
    fun t => by
      let g (σ) : ℂ := ⟨(t (e.symm σ) + t (e.symm (conjugate σ))) / 2, (t (e.symm σ) - t (e.symm (conjugate σ))) / 2⟩
      have hg (σ) : g (conjugate σ) = conj (g σ) := by apply Complex.ext <;> simp [g, involutive_conjugate K σ] <;> ring
      exact ⟨ofFun fun v => g v.embedding, PiLp.ext fun i => by simp [ev_ofFun _ hg, g]; ring⟩

@[fun_prop] theorem continuous_at (v : InfinitePlace K) : Continuous fun x : RealAlgebra K => x.at v := by
  exact (RealAlgebra.atHom v).toLinearMap.continuous_of_finiteDimensional

instance : IsTopologicalRing (RealAlgebra K) := by
  have : ContinuousMul (RealAlgebra K) := ⟨(LinearMap.mkContinuous₂ (LinearMap.mul ℝ (RealAlgebra K)) 1 fun x y => by
    rw [one_mul]; exact x.norm_mul_le_mul y).continuous₂⟩
  exact {}

/-- P01, proof of Proposition 30.5, Step 1: `‖x‖² = [K : E] ‖x‖_E²` on `E_ℝ`. -/
theorem norm_sq_map [Algebra E K] (x : RealAlgebra E) :
    ‖map (algebraMap E K) x‖ ^ 2 = finrank E K * ‖x‖ ^ 2 := by
  simp only [norm_sq_eq_sum_ev, ev_map]
  exact sum_below fun τ => ‖x.ev τ‖ ^ 2

end RealAlgebra

theorem finrank_realAlgebra : finrank ℝ (RealAlgebra K) = finrank ℚ K := by
  simp [(RealAlgebra.chart (.refl _)).toLinearEquiv.finrank_eq, Embeddings.card]

theorem norm_emb (a : K) : ‖(ι₀ a : RealAlgebra K)‖ = canonicalNorm a := by
  rw [canonicalNorm, ← Real.sqrt_sq (norm_nonneg _), RealAlgebra.norm_sq_eq_sum_ev]
  simp

/-! ## The trace -/

open RealAlgebra

variable (x y : RealAlgebra K)

theorem realTrace_apply : realTrace x = ∑ σ, (x.ev σ).re := (sum_ev (f := Complex.re) (by simp) x).symm

theorem ofReal_realTrace : (realTrace x : ℂ) = ∑ σ, x.ev σ := by
  rw [realTrace_apply, ← Complex.re_sum, ← Complex.conj_eq_iff_re, map_sum]
  simpa using (involutive_conjugate K).bijective.sum_comp x.ev

@[simp] theorem realTrace_emb (a : K) : realTrace (ι₀ a : RealAlgebra K) = Algebra.trace ℚ K a :=
  Complex.ofReal_injective (by simp [ofReal_realTrace, trace_eq_sum])

theorem inner_eq_realTrace : ⟪x, y⟫_ℝ = realTrace (x * star y) := by simp [inner_def, realTrace]

theorem inner_emb_star (a b : K) :
    ⟪(ι₀ a : RealAlgebra K), star (ι₀ b : RealAlgebra K)⟫_ℝ = Algebra.trace ℚ K (a * b) := by
  rw [inner_eq_realTrace, star_star, ← map_mul, realTrace_emb]

/-! ## Isomorphic fields -/

private theorem sum_comp_equiv (τ : E ≃ₐ[ℚ] K) (g : (E →+* ℂ) → ℝ) : ∑ σ : K →+* ℂ, g (σ.comp τ) = ∑ σ, g σ :=
  Function.Bijective.sum_comp (e := fun σ : K →+* ℂ => σ.comp (τ : E →+* K))
    ⟨fun _ _ h => (RingHom.cancel_right τ.surjective).1 h, fun σ => ⟨σ.comp τ.symm, by ext; simp⟩⟩ g

@[simp] theorem canonicalNorm_map (τ : E ≃ₐ[ℚ] K) (x : E) : canonicalNorm (τ x) = canonicalNorm x :=
  congrArg _ (sum_comp_equiv τ fun σ => ‖σ x‖ ^ 2)

theorem realTrace_map (τ : E ≃ₐ[ℚ] K) (x : RealAlgebra E) :
    realTrace (RealAlgebra.map (τ : E →+* K) x) = realTrace x := by
  simp only [realTrace_apply, RealAlgebra.ev_map, sum_comp_equiv τ fun σ => (x.ev σ).re]

end QL.NumberFields
