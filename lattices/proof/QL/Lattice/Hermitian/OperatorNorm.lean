/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Basic
public import QL.Lattice.Hermitian.Metric.Basic
import QL.Lattice.Hermitian.Metric.Density
import QL.Lattice.Hermitian.Metric.Quotient
import QL.NumberField.Place.Span

/-! # The norms of a map of lattices at the places; the order of forms on a lattice -/

public section

namespace QL.HermitianLattice

open NumberField Matrix

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] {ι κ : Type} [Fintype ι] [Fintype κ] (M : HermitianLattice E ι 𝕜)

/-- `‖A‖_v ≤ c_v` for all `v`, for the map `M ⊗_v 𝕜 → 𝕜^κ` and the metric `h'`. -/
@[expose] def OpLe (A : Matrix κ ι E) (h' : Metric E κ 𝕜) (c : Place E 𝕜 → ℝ) : Prop :=
  ∀ v, ∀ x ∈ M.fiber v, h'.normOver v (A.map v *ᵥ x) ≤ c v * M.metric.normOver v x

section
variable {A : Matrix κ ι E} {h' : Metric E κ 𝕜} {c : Place E 𝕜 → ℝ}

/-- `‖F‖_v` is the least bound. -/
theorem isLeast_mapNormAt (v : Place E 𝕜) (F : Matrix κ ι 𝕜) (h' : Metric E κ 𝕜) :
    IsLeast {c | 0 ≤ c ∧ ∀ x ∈ M.fiber v, h'.normOver v (F *ᵥ x) ≤ c * M.metric.normOver v x} (M.mapNormAt v F h') := by
  refine ⟨⟨Real.sInf_nonneg fun _ h => h.1, fun x hx => ?_⟩, fun _ hc => csInf_le ⟨0, fun _ h => h.1⟩ hc⟩
  obtain ⟨e, -, he⟩ := M.metric.exists_isometry v
  obtain ⟨e', -, he'⟩ := h'.exists_isometry v
  let T := (e'.toLinearMap ∘ₗ F.mulVecLin ∘ₗ e.symm.toLinearMap).toContinuousLinearMap
  have hT (y) : h'.normOver v (F *ᵥ y) ≤ ‖T‖ * M.metric.normOver v y := by simpa [T, he, he'] using T.le_opNorm (e y)
  rcases eq_or_ne x 0 with rfl | h0
  · simp [he, he']
  have hp : 0 < M.metric.normOver v x := Real.sqrt_pos.2 (M.metric.squaredNormOver_pos v h0)
  exact (div_le_iff₀ hp).1 (le_csInf ⟨_, norm_nonneg T, fun y _ => hT y⟩ fun c hc => (div_le_iff₀ hp).2 (hc.2 x hx))

theorem operatorNorm_nonneg (v : Place E 𝕜) : 0 ≤ M.operatorNorm A h' v := (M.isLeast_mapNormAt v _ h').1.1

theorem opLe_operatorNorm : M.OpLe A h' (M.operatorNorm A h') := fun v => (M.isLeast_mapNormAt v _ h').1.2

theorem opLe_iff_operatorNorm_le (hc : ∀ v, 0 ≤ c v) : M.OpLe A h' c ↔ ∀ v, M.operatorNorm A h' v ≤ c v :=
  ⟨fun h v => (M.isLeast_mapNormAt v _ h').2 ⟨hc v, h v⟩,
    fun h v x hx => (M.opLe_operatorNorm v x hx).trans (mul_le_mul_of_nonneg_right (h v) (Real.sqrt_nonneg _))⟩

/-- A map that is not zero on `M` has a positive norm at every place. -/
theorem operatorNorm_pos (hA : ∃ x ∈ M.carrierModule, A *ᵥ x ≠ 0) (v : Place E 𝕜) : 0 < M.operatorNorm A h' v := by
  obtain ⟨x, hx, h0⟩ := hA
  have e := M.opLe_operatorNorm (A := A) (h' := h') v (atPlace v x) (Submodule.subset_span ⟨x, hx, rfl⟩)
  rw [← atPlace_mulVec] at e
  exact pos_of_mul_pos_left ((h'.normAt_pos v h0).trans_le e) (Real.sqrt_nonneg _)

theorem normOver_le_iff {v : Place E 𝕜} {c : ℝ} (hc : 0 ≤ c) (x : ι → 𝕜) (y : κ → 𝕜) :
    h'.normOver v y ≤ c * M.metric.normOver v x ↔ h'.squaredNormOver v y ≤ c ^ 2 * M.metric.squaredNormOver v x := by
  rw [← Metric.normOver_sq M.metric, ← mul_pow]
  exact Real.sqrt_le_left (mul_nonneg hc (Real.sqrt_nonneg _))

/-- A bound for the norms, in squares. -/
theorem opLe_iff_fiber (hc : ∀ v, 0 ≤ c v) :
    M.OpLe A h' c ↔ ∀ v, ∀ x ∈ M.fiber v,
      h'.squaredNormOver v (A.map v *ᵥ x) ≤ c v ^ 2 * M.metric.squaredNormOver v x :=
  forall₃_congr fun v _ _ => M.normOver_le_iff (hc v) ..

variable [NumberField E]

/-- For a map `F` that is real if `v` is real, a bound at the place `v` can be tested on `M`. -/
theorem squaredNormOver_mulVec_le {v : Place E 𝕜} {F : Matrix κ ι 𝕜} (hF : star v = v → Fᴴ = Fᵀ) {c : ℝ}
    (h : ∀ x ∈ M.carrierModule, h'.squaredNormOver v (F *ᵥ atPlace v x) ≤ c * M.metric.squaredNormAt v x) :
    ∀ x ∈ M.fiber v, h'.squaredNormOver v (F *ᵥ x) ≤ c * M.metric.squaredNormOver v x := by
  have e (x : ι → 𝕜) : 0 ≤ RCLike.re (star x ⬝ᵥ (c • M.metric.gram v - Fᴴ * h'.gram v * F) *ᵥ x) ↔
      h'.squaredNormOver v (F *ᵥ x) ≤ c * M.metric.squaredNormOver v x := by
    simp only [Metric.squaredNormOver, Metric.form_eq, star_mulVec, ← mulVec_mulVec, ← dotProduct_mulVec, sub_mulVec,
      smul_mulVec, dotProduct_sub, dotProduct_smul, map_sub, RCLike.smul_re, sub_nonneg]
  refine fun x hx => (e x).1 (nonneg_on_spanAt (fun hv => ((M.metric.isSymm hv).smul _).sub ?_)
    (fun y hy => (e _).2 (h y hy)) x hx)
  rw [hF hv, IsSymm, transpose_mul, transpose_mul, transpose_transpose, h'.isSymm hv, Matrix.mul_assoc]

/-- A bound for the norms can be tested on `M`. -/
theorem opLe_iff (hc : ∀ v, 0 ≤ c v) :
    M.OpLe A h' c ↔ ∀ v, ∀ x ∈ M.carrierModule, h'.squaredNormAt v (A *ᵥ x) ≤ c v ^ 2 * M.metric.squaredNormAt v x := by
  simp only [M.opLe_iff_fiber hc, Metric.squaredNormAt, atPlace_mulVec]
  exact forall_congr' fun v => ⟨fun h x hx => h _ (Submodule.subset_span ⟨x, hx, rfl⟩),
    M.squaredNormOver_mulVec_le fun hv => by rw [← map_star_transpose, hv]⟩

/-- Bounds `c_v` for the norms `‖f‖_v` of a map that is not zero. -/
theorem OpLe.mean_log_operatorNorm_le {M : HermitianLattice E ι 𝕜} (hA : M.OpLe A h' c) (hc : ∀ v, 0 < c v)
    (h0 : ∃ x ∈ M.carrierModule, A *ᵥ x ≠ 0) :
    (mean fun v => Real.log (M.operatorNorm A h' v)) ≤ mean fun v => Real.log (c v) :=
  mean_le_mean fun v => Real.log_le_log (M.operatorNorm_pos h0 v)
    ((M.opLe_iff_operatorNorm_le fun v => (hc v).le).1 hA v)

end

/-- The projection onto a quotient has norm at most one. -/
theorem opLe_pushForward [DecidableEq ι] [DecidableEq κ] {B : Matrix κ ι E} (hB : Function.Surjective B.mulVec) :
    M.OpLe B (M.metric.pushForward B hB) fun _ => 1 :=
  fun v x _ => (M.metric.normOver_pushForward_le hB v x).trans_eq (one_mul _).symm

/-- A map `A` that vanishes on `ker B ⊆ M_E` induces a map `C` on the image of `M` under `B` with the quotient metric,
with the same bounds for the norms (proof of P01 Lemma 10.5 (Images): the map `f̄`). -/
theorem OpLe.exists_pushForward [NumberField E] [DecidableEq ι] [DecidableEq κ] {σ : Type} [Fintype σ]
    {A : Matrix σ ι E} {h' : Metric E σ 𝕜} {c : Place E 𝕜 → ℝ} {M : HermitianLattice E ι 𝕜} (hA : M.OpLe A h' c)
    (hc : ∀ v, 0 ≤ c v) {B : Matrix κ ι E} (hB : Function.Surjective B.mulVec)
    (hM : LinearMap.ker B.mulVecLin ≤ M.span) (hk : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) :
    ∃ C : Matrix σ κ E, C * B = A ∧ (M.pushForward B hB).OpLe C h' c := by
  obtain ⟨C, hC⟩ := Matrix.exists_mul_eq_of_ker_le hk
  refine ⟨_, hC, (opLe_iff _ hc).2 fun v y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨y, same, -, sq_eq⟩ := M.metric.exists_proj_pushForward hB v (atPlace v x)
  have same_image : A.map v *ᵥ y = A.map v *ᵥ atPlace v x := by
    rw [← hC, Matrix.map_mul, ← mulVec_mulVec, same, mulVec_mulVec]
  have mem : y ∈ M.fiber v := by
    obtain ⟨z, hz⟩ := Matrix.exists_eq_map_mulVec (v := v) (range_subMat _).ge (z := atPlace v x - y)
      (by rw [mulVec_sub, same, sub_self])
    simpa using sub_mem (atPlace_mem_spanAt (Submodule.subset_span hx) v)
      (hz ▸ map_mulVec_mem_spanAt ((range_subMat _).le.trans hM) v _ : atPlace v x - y ∈ M.fiber v)
  have bound := (M.opLe_iff_fiber hc).1 hA v y mem
  rw [← sq_eq, same_image] at bound
  simpa only [Metric.squaredNormAt, LinearMap.restrictScalars_apply, mulVecLin_apply, mulVec_mulVec _ C, hC,
    atPlace_mulVec v A, atPlace_mulVec v B, pushForward] using bound

variable (M : HermitianLattice E ι) {v : Place E}

/-- `F ≤ G` on `M` (P01 Definition 15.4), for forms over `E`. -/
@[expose] def Le (F G : Matrix ι ι E) : Prop := ∀ v, M.IsAtMostAt v (F.map v) (G.map v)

theorem isAtMostAt_iff_posSemidef [M.Full] {F G : Matrix ι ι ℝ} (h : (G - F).IsSymm) :
    M.IsAtMostAt v F G ↔ (G - F).PosSemidef := by
  simp [IsAtMostAt, spaceAt_eq, fiber_eq_top, posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm, h, sub_mulVec]

end QL.HermitianLattice
