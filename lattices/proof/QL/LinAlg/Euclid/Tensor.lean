/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Notions
public import QL.LinAlg.Tensor.Two
public import QL.LinAlg.Euclid.Gram
import Mathlib.Analysis.InnerProductSpace.Trace
import QL.LinAlg.Euclid.Norm

/-! # Models of the tensor product of two Euclidean spaces -/

public section

namespace QL.Euclid

open Module Submodule Matrix
open scoped InnerProductSpace

section
variable {F G H : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {t : F →ₗ[ℝ] G →ₗ[ℝ] H} {α β : Type}

theorem IsTensor.norm_apply (ht : IsTensor t) (x : F) (y : G) : ‖t x y‖ = ‖x‖ * ‖y‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ht]

theorem IsTensor.gram_eq (ht : IsTensor t) (b : α → F) (c : β → G) :
    gram ℝ (fun p : α × β => t (b p.1) (c p.2)) = kroneckerMap (· * ·) (gram ℝ b) (gram ℝ c) := by
  ext p q
  exact ht ..

/-- The product `(x_i y_j)_(i,j)` of two vectors. -/
@[expose] noncomputable def vecTensor (α β : Type) :
    EuclideanSpace ℝ α →ₗ[ℝ] EuclideanSpace ℝ β →ₗ[ℝ] EuclideanSpace ℝ (α × β) :=
  (tensorOfTwo.compl₁₂ (WithLp.linearEquiv 2 ℝ _).toLinearMap (WithLp.linearEquiv 2 ℝ _).toLinearMap).compr₂
    (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap

/-- The vectors `(x_i y_j)_(i,j)` multiply inner products. -/
theorem isTensor_vecTensor [Fintype α] [Fintype β] : IsTensor (vecTensor α β) := fun x y x' y' =>
  tensorOfTwo_dotProduct x'.ofLp x.ofLp y'.ofLp y.ofLp

end

/-! ## The space `V ⊗ ℝ^ι` of families of columns, with the Frobenius inner product -/

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type}

/-- The subspace `W ⊗ E` of the maps with values in `W`. -/
@[expose] def subTensor (W : Submodule ℝ F) (ι : Type) : Submodule ℝ (Tens F ι) :=
  (Submodule.pi .univ fun _ => W).comap (WithLp.linearEquiv 2 ℝ _).toLinearMap

theorem mem_subTensor {W : Submodule ℝ F} {X : Tens F ι} : X ∈ subTensor W ι ↔ ∀ i, X i ∈ W :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

@[simp] theorem tmul_apply (v : F) (x : EuclideanSpace ℝ ι) (i) : tmul v x i = x i • v := rfl

theorem tmul_mem_subTensor {W : Submodule ℝ F} {w : F} (hw : w ∈ W) (x : EuclideanSpace ℝ ι) :
    tmul w x ∈ subTensor W ι :=
  fun _ _ => W.smul_mem _ hw

variable [Fintype ι]

/-- The value `X ζ` of the map `X` at `ζ`. -/
@[expose] noncomputable def evalAt : Tens F ι →ₗ[ℝ] EuclideanSpace ℝ ι →ₗ[ℝ] F :=
  (Fintype.bilinearCombination ℝ ℝ).compl₁₂ (WithLp.linearEquiv 2 ℝ _).toLinearMap
    (WithLp.linearEquiv 2 ℝ _).toLinearMap

theorem evalAt_apply (X : Tens F ι) (ζ : EuclideanSpace ℝ ι) : evalAt X ζ = ∑ i, ζ i • X i := rfl

theorem inner_tmul (v w : F) (x y : EuclideanSpace ℝ ι) : ⟪tmul v x, tmul w y⟫_ℝ = ⟪v, w⟫_ℝ * ⟪x, y⟫_ℝ := by
  simp only [tmul_apply, PiLp.inner_apply, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp; ring

theorem isTensor_tmul : IsTensor (tmul (F := F) (ι := ι)) := fun v x w y => inner_tmul v w x y

theorem norm_tmul (v : F) (x : EuclideanSpace ℝ ι) : ‖tmul v x‖ = ‖v‖ * ‖x‖ := isTensor_tmul.norm_apply v x

theorem sum_tmul_single [DecidableEq ι] (X : Tens F ι) : ∑ i, tmul (X i) (EuclideanSpace.single i 1) = X := by
  ext
  simp

theorem evalAt_tmul (v : F) (x ζ : EuclideanSpace ℝ ι) : evalAt (tmul v x) ζ = ⟪x, ζ⟫_ℝ • v := by
  simp [evalAt_apply, smul_smul, ← Finset.sum_smul, PiLp.inner_apply]

theorem inner_tmul_left (v : F) (x : EuclideanSpace ℝ ι) (X : Tens F ι) : ⟪tmul v x, X⟫_ℝ = ⟪v, evalAt X x⟫_ℝ := by
  simp [evalAt_apply, PiLp.inner_apply, inner_sum, real_inner_smul_left, real_inner_smul_right]

theorem inner_tmul_right (X : Tens F ι) (v : F) (x : EuclideanSpace ℝ ι) : ⟪X, tmul v x⟫_ℝ = ⟪evalAt X x, v⟫_ℝ := by
  rw [real_inner_comm, inner_tmul_left, real_inner_comm]

theorem norm_evalAt_le (X : Tens F ι) (ζ : EuclideanSpace ℝ ι) : ‖evalAt X ζ‖ ≤ ‖ζ‖ * ‖X‖ :=
  norm_le_of_inner_self_le (by positivity) <| by
    grw [← inner_tmul_left, real_inner_le_norm, norm_tmul, mul_assoc, mul_comm]

theorem inner_tmul_single [DecidableEq ι] (v : F) (l : ι) (X : Tens F ι) :
    ⟪tmul v (EuclideanSpace.single l 1), X⟫_ℝ = ⟪v, X l⟫_ℝ := by
  simp [inner_tmul_left, evalAt_apply]

theorem norm_tmul_single [DecidableEq ι] (v : F) (l : ι) : ‖tmul v (EuclideanSpace.single l (1 : ℝ))‖ = ‖v‖ := by
  simp [norm_tmul]

theorem evalAt_mem {W : Submodule ℝ F} {X : Tens F ι} (hX : X ∈ subTensor W ι) (ζ : EuclideanSpace ℝ ι) :
    evalAt X ζ ∈ W :=
  W.sum_mem fun l _ => W.smul_mem _ (hX l trivial)

theorem mem_subTensor_iff_evalAt {W : Submodule ℝ F} {X : Tens F ι} : X ∈ subTensor W ι ↔ ∀ ζ, evalAt X ζ ∈ W := by
  classical
  exact ⟨evalAt_mem, fun h l _ => by simpa [evalAt_apply] using h (EuclideanSpace.single l 1)⟩

theorem starProjection_subTensor [FiniteDimensional ℝ F] {W : Submodule ℝ F} (X : Tens F ι) (l : ι) :
    (subTensor W ι).starProjection X l = W.starProjection (X l) := by
  have : (subTensor W ι).starProjection X = WithLp.toLp 2 fun l => W.starProjection (X l) := by
    refine eq_starProjection_of_mem_of_inner_eq_zero (fun l _ => W.starProjection_apply_mem _) fun Z hZ => ?_
    rw [PiLp.inner_apply]
    exact Finset.sum_eq_zero fun l _ => by simpa using W.starProjection_inner_eq_zero (X l) _ (hZ l trivial)
  rw [this]

theorem starProjection_subTensor_orthogonal [FiniteDimensional ℝ F] {W : Submodule ℝ F} (X : Tens F ι) (l : ι) :
    (subTensor W ι)ᗮ.starProjection X l = Wᗮ.starProjection (X l) := by
  simp [starProjection_orthogonal_val, starProjection_subTensor]

/-- The vector `Xᵀ v`. -/
@[expose] noncomputable def Tens.transp (X : Tens F ι) (v : F) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (dualCoords (innerₗ F) X v)

theorem inner_tmul_eq_transp (v : F) (ζ : EuclideanSpace ℝ ι) (X : Tens F ι) : ⟪tmul v ζ, X⟫_ℝ = ⟪X.transp v, ζ⟫_ℝ := by
  simp [Tens.transp, PiLp.inner_apply, real_inner_smul_left, real_inner_comm v]

/-- `⟨v ⊗ ζ, π X⟩ = ⟨Xᵀ v', ζ⟩`, where `π` projects along `W ⊗ E` and `v' = v - π_W v`. -/
theorem inner_tmul_starProjection [FiniteDimensional ℝ F] (W : Submodule ℝ F) (v : F) (ζ : EuclideanSpace ℝ ι)
    (X : Tens F ι) :
    ⟪tmul v ζ, (subTensor W ι)ᗮ.starProjection X⟫_ℝ = ⟪X.transp (Wᗮ.starProjection v), ζ⟫_ℝ := by
  simp only [inner_tmul_eq_transp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Tens.transp,
    dualCoords_apply, innerₗ_apply_apply, starProjection_subTensor_orthogonal, inner_starProjection_left_eq_right,
    star_trivial]

theorem norm_transp_sq (X : Tens F ι) (v : F) : ‖X.transp v‖ ^ 2 = ∑ l, ⟪v, X l⟫_ℝ ^ 2 := by
  simp [Tens.transp, EuclideanSpace.real_norm_sq_eq, real_inner_comm v]

theorem norm_transp_le (X : Tens F ι) (v : F) : ‖X.transp v‖ ≤ ‖v‖ * ‖X‖ :=
  norm_le_of_inner_self_le (by positivity) <| by
    grw [← inner_tmul_eq_transp, real_inner_le_norm, norm_tmul, mul_right_comm]

/-! ## Any Euclidean space in the place of `ℝ^ι` -/

variable {V E : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The linear map from `E` to `V` with the columns of `X` in the orthonormal basis `u` of `E`. -/
@[expose] noncomputable def tensMap (u : OrthonormalBasis ι ℝ E) : Tens V ι ≃ₗ[ℝ] E →ₗ[ℝ] V :=
  (WithLp.linearEquiv 2 ℝ _).trans (u.toBasis.constr ℝ)

omit [FiniteDimensional ℝ E] in
theorem tensMap_apply (u : OrthonormalBasis ι ℝ E) (X : Tens V ι) (ζ) : tensMap u X ζ = evalAt X (u.repr ζ) := by
  simp [tensMap, evalAt_apply, Basis.constr_apply_fintype]

/-- P02 Section 2.1: in an orthonormal basis of the Euclidean space `E`, `Tens V ι` is the space `V ⊗ E` of the linear
maps from `E` to `V` with the inner product `tr (Yᵀ Y')`, and `tmul` is `v ⊗ x = v xᵀ`. -/
theorem tensMap_spec [FiniteDimensional ℝ V] (u : OrthonormalBasis ι ℝ E) :
    (∀ (X : Tens V ι) ζ, tensMap u X ζ = evalAt X (u.repr ζ)) ∧
      (∀ X X' : Tens V ι, ⟪X, X'⟫_ℝ = ((tensMap u X).adjoint ∘ₗ tensMap u X').trace ℝ E) ∧
      ∀ (v : V) x ζ, tensMap u (tmul v (u.repr x)) ζ = ⟪x, ζ⟫_ℝ • v := by
  refine ⟨tensMap_apply u, fun X X' => ?_, fun v x ζ => by rw [tensMap_apply, evalAt_tmul, u.repr.inner_map_map]⟩
  have column (X : Tens V ι) (i) : tensMap u X (u i) = X i := u.toBasis.constr_basis ℝ X.ofLp i
  simp only [LinearMap.trace_eq_sum_inner _ u, LinearMap.comp_apply, LinearMap.adjoint_inner_right, column,
    PiLp.inner_apply]

/-- PAPER. P02 Section 2.1: the space `V ⊗ E` of the linear maps from `E` to `V` with the inner product `tr (Yᵀ Y')`
exists, and `v xᵀ` is a model of `⊗` in it. -/
theorem exists_tensMap (F F' : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup F']
    [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F] [FiniteDimensional ℝ F'] :
    ∃ (φ : Tens F (Fin (finrank ℝ F')) ≃ₗ[ℝ] F' →ₗ[ℝ] F) (t : F →ₗ[ℝ] F' →ₗ[ℝ] Tens F _),
    (∀ Y Y', ⟪Y, Y'⟫_ℝ = ((φ Y).adjoint ∘ₗ φ Y').trace ℝ F') ∧ IsTensor t ∧ ∀ v x ζ, φ (t v x) ζ = ⟪x, ζ⟫_ℝ • v :=
  have u := stdOrthonormalBasis ℝ F'
  ⟨_, tmul.compl₂ u.repr.toLinearMap, (tensMap_spec u).2.1,
    fun v x w y => (inner_tmul ..).trans (by rw [← u.repr.inner_map_map x y]; rfl), (tensMap_spec u).2.2⟩

end QL.Euclid
