/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Continuous.Line
public import QL.LinAlg.Field.Proj
public import QLStatement.P02.Smoothing
import QL.Lattice.Smoothing.Smooth
public import QL.Lattice.Euclid.Tensor
import QL.Analysis.Matrix.OpNorm
public import QLStatement.Base.Routines.Lists
import QL.Lattice.Euclid.Flag.Basic

/-! # Paper 2, Sections 1.1 and 2: lattices, bases, tensor products, Gaussians, matrices as points

Lattices are `Submodule ℤ F` with `IsDiscreteLattice`. Algorithms hold a basis in `ℚ^(n × k)` as the list of its
columns. -/

public section

namespace QL.P02

open Euclid Module InnerProductSpace Real Submodule MeasureTheory Matrix
open scoped Pointwise

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k : ℕ}

/-- PAPER. P02, after Definition 1.2: at least `i` of the `v_j` have norm at most `γ λ_i`, because the vectors of norm
at most `λ_i` span a space of dimension at least `i`. -/
theorem ApproxMinima.le_card {X : Submodule ℤ F} [FiniteDimensional ℝ F] {γ : ℝ} {v : Fin k → F}
    (h : IsDiscreteLattice X) (hγ : 0 ≤ γ) (hv : ApproxMinima X γ v) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ k) :
    i ≤ (Finset.univ.filter fun j => ‖v j‖ ≤ γ * successiveMinimum X i).card :=
  calc i ≤ finrank ℝ (span ℝ {x | x ∈ X ∧ ‖x‖ ≤ successiveMinimum X i}) := (isLeast_lam h hi (hv.card ▸ hi')).1
    _ ≤ finrank ℝ (spanOfShort v (γ * successiveMinimum X i)) := finrank_mono (Submodule.span_le.2 fun x hx =>
        span_mono (Set.image_mono fun _ hj => le_trans hj (mul_le_mul_of_nonneg_left hx.2 hγ)) (hv.span_le x hx.1))
    _ ≤ _ := by
        classical
        rw [spanOfShort, ← Finset.coe_filter_univ, ← Finset.coe_image]
        exact (finrank_span_finset_le_card _).trans Finset.card_image_le

/-- PAPER. P02, after Definition 1.2: vectors that approximate the filtration by minima, ordered by norm, solve SMP
(hence SIVP and SVP). -/
theorem ApproxMinima.norm_le {X : Submodule ℤ F} [FiniteDimensional ℝ F] {γ : ℝ} {v : Fin k → F}
    (h : IsDiscreteLattice X) (hγ : 0 ≤ γ) (hv : ApproxMinima X γ v) (ord : Monotone fun i => ‖v i‖) (i : Fin k) :
    ‖v i‖ ≤ γ * successiveMinimum X (i + 1) := by
  by_contra! lt
  have earlier : (Finset.univ.filter fun j => ‖v j‖ ≤ γ * successiveMinimum X (i + 1)) ⊆ Finset.Iio i := fun j hj =>
    Finset.mem_Iio.2 (not_le.1 fun le => lt.not_ge ((ord le).trans (Finset.mem_filter.1 hj).2))
  have count := (hv.le_card h hγ (Nat.le_add_left 1 i) i.2).trans (Finset.card_le_card earlier)
  simp at count

/-- PAPER. P02, after Definition 1.2: they solve SAP. -/
theorem ApproxMinima.avoid {X : Submodule ℤ F} {γ : ℝ} {v : Fin k → F} (hv : ApproxMinima X γ v) {S : Submodule ℝ F}
    {x : F} (hx : x ∈ X) (hS : x ∉ S) : ∃ i, v i ∉ S ∧ ‖v i‖ ≤ γ * ‖x‖ := by
  by_contra! e
  refine hS (Submodule.span_le.2 ?_ (hv.span_le x hx))
  rintro _ ⟨i, hi, rfl⟩
  exact not_not.1 fun n => (e i n).not_ge hi

section
variable {Λ : Submodule ℤ F} {s a ε : ℝ} {c : F}

/-- Fact 2.3 (a)(i), the bounds. -/
theorem rhoCoset_mem [FiniteDimensional ℝ F] (h : IsDiscreteLattice Λ) (hs : 0 < s) (hc : c ∈ linearSpan Λ)
    (le : gaussianMass s⁻¹ ((dual Λ : Set F) \ {0}) ≤ ε) :
    rhoCoset s Λ c ∈ Set.Icc (s ^ latticeRank Λ / covolume Λ * (1 - ε)) (s ^ latticeRank Λ / covolume Λ * (1 + ε)) := by
  simpa only [mul_comm] using rhoCoset_mem_Icc h hs (flatness_eq Λ s ▸ le) hc

/-- The dual of `a⁻¹ Λ` is `a Λ^*`: masses of the dual of a scaled lattice. -/
theorem gaussianMass_dual_inv_smul (ha : 0 < a) (s : ℝ) :
    gaussianMass s ((dual (a⁻¹ • Λ) : Set F) \ {0}) = gaussianMass (s / a) ((dual Λ : Set F) \ {0}) := by
  have scaled := flatness_smul (inv_pos.2 ha) Λ (a / s)
  rwa [flatness_eq, flatness_eq, inv_div, div_eq_mul_inv, inv_mul_cancel_left₀ ha.ne', inv_inv] at scaled

end

/-! ## Norms from inner products with unit vectors -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {c : ℝ}

theorem norm_le_of_inner {v : F} (hc : 0 ≤ c) (h : ∀ u, ‖u‖ = 1 → ⟪v, u⟫_ℝ ≤ c) : ‖v‖ ≤ c := by
  rcases eq_or_ne v 0 with rfl | hv
  · simpa
  have unit : ⟪v, ‖v‖⁻¹ • v⟫_ℝ ≤ c := h _ (norm_smul_inv_norm (𝕜 := ℝ) hv)
  rwa [real_inner_smul_right, real_inner_self_eq_norm_mul_norm, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hv)] at unit

theorem norm_map_le_of_inner (L : E →ₗ[ℝ] F) {W : Submodule ℝ E} (hc : 0 ≤ c)
    (h : ∀ x ∈ W, ‖x‖ = 1 → ∀ u, ‖u‖ = 1 → ⟪L x, u⟫_ℝ ≤ c) {w : E} (hw : w ∈ W) : ‖L w‖ ≤ c * ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | ne
  · simp
  have unit := norm_le_of_inner hc (h _ (W.smul_mem ‖w‖⁻¹ hw) (norm_smul_inv_norm ne))
  rwa [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀' (norm_pos_iff.2 ne)] at unit

end QL.P02

/-! ## Matrices as points of a Euclidean space -/

namespace QL.P02

open Euclid InnerProductSpace MeasureTheory Matrix

variable {k ι : Type}

@[simp] theorem mat_ofMat (A : Matrix k ι ℝ) : (ofMat A).mat = A := rfl
@[simp] theorem ofMat_mat (U : Tens (Vec k) ι) : ofMat U.mat = U := rfl
theorem ofMat_add (A B : Matrix k ι ℝ) : ofMat (A + B) = ofMat A + ofMat B := rfl
theorem ofMat_sub (A B : Matrix k ι ℝ) : ofMat (A - B) = ofMat A - ofMat B := rfl
theorem ofMat_smul (c : ℝ) (A : Matrix k ι ℝ) : ofMat (c • A) = c • ofMat A := rfl
@[simp] theorem ofMat_apply (A : Matrix k ι ℝ) (j i) : ofMat A j i = A i j := rfl
theorem ofMat_zero : ofMat (0 : Matrix k ι ℝ) = 0 := rfl
theorem ofMat_injective : Function.Injective (ofMat : Matrix k ι ℝ → _) := fun _ _ h => congrArg Tens.mat h

@[fun_prop] theorem continuous_ofMat : Continuous (ofMat : Matrix k ι ℝ → _) := by
  unfold ofMat
  fun_prop

theorem finrank_tens {n m : ℕ} : Module.finrank ℝ (Tens (Vec (Fin n)) (Fin m)) = n * m := by
  simp [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_pi_fintype, mul_comm]

theorem rk_tens_le {n m : ℕ} {Γ : Submodule ℤ (Tens (Vec (Fin n)) (Fin m))} (h : IsDiscreteLattice Γ) :
    latticeRank Γ ≤ n * m :=
  h.rk_eq_finrank_linearSpan.trans_le ((Submodule.finrank_le _).trans_eq finrank_tens)

variable [Fintype k] [Fintype ι]

theorem ofMat_vecMulVec {ι : Type} (u : Vec k) (v : Vec ι) : ofMat (vecMulVec u.ofLp v.ofLp) = tmul u v := by
  ext j i
  simp [vecMulVec_apply, mul_comm]

/-- `X Yᵀ = ∑_l X e_l ⊗ Y e_l` -/
theorem ofMat_mul_transpose (X Y : Tens (Vec k) ι) : ofMat (X.mat * Y.matᵀ) = ∑ l, tmul (X l) (Y l) := by
  ext j i
  simp [mul_apply, Tens.mat, mul_comm]

theorem norm_ofMat (A : Matrix k ι ℝ) : ‖ofMat A‖ = frob A := by
  rw [PiLp.norm_eq_of_L2, frob_eq_sqrt, Finset.sum_comm]
  simp [EuclideanSpace.real_norm_sq_eq]

theorem dist_ofMat (A B : Matrix k ι ℝ) : dist (ofMat A) (ofMat B) = frob (A - B) :=
  (dist_eq_norm ..).trans (norm_ofMat (A - B))

theorem abs_apply_le_norm_ofMat (A : Matrix k ι ℝ) (i j) : |A i j| ≤ ‖ofMat A‖ :=
  (PiLp.norm_apply_le (ofMat A j) i).trans (PiLp.norm_apply_le (ofMat A) j)

/-- `‖X Xᵀ‖_F ≤ ‖X‖_F²` -/
theorem norm_ofMat_mul_transpose_le (X : Tens (Vec k) ι) : ‖ofMat (X.mat * X.matᵀ)‖ ≤ ‖X‖ ^ 2 := by
  rw [ofMat_mul_transpose, PiLp.norm_sq_eq_of_L2]
  refine (norm_sum_le ..).trans_eq ?_
  simp only [norm_tmul, sq]

theorem inner_ofMat (A B : Matrix k ι ℝ) : ⟪ofMat A, ofMat B⟫_ℝ = (Aᵀ * B).trace := by
  simp [PiLp.inner_apply, trace, Matrix.mul_apply, mul_comm]

theorem integrable_ofMat {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {R : Ω → Matrix k ι ℝ}
    (h : ∀ i j, Integrable (R · i j) μ) : Integrable (fun w => ofMat (R w)) μ :=
  .of_eval_piLp fun j => .of_eval_piLp fun i => h i j

/-- The expectation of a random matrix is an integral in the Euclidean space of matrices. -/
theorem ofMat_meanMat {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {R : Ω → Matrix k ι ℝ}
    (h : Integrable (fun w => ofMat (R w)) μ) : ofMat (meanMat μ R) = ∫ w, ofMat (R w) ∂μ := by
  ext j i
  exact ((EuclideanSpace.proj i).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ => Vec k) j)).integral_comp_comm h

/-- A linear map commutes with the expectation of a random matrix. -/
theorem map_meanMat {Ω F : Type} [MeasurableSpace Ω] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure Ω} {R : Ω → Matrix k ι ℝ} (h : Integrable (fun w => ofMat (R w)) μ) (L : Matrix k ι ℝ →ₗ[ℝ] F) :
    Integrable (fun w => L (R w)) μ ∧ L (meanMat μ R) = ∫ w, L (R w) ∂μ := by
  let mat : Tens (Vec k) ι →ₗ[ℝ] Matrix k ι ℝ := ⟨⟨Tens.mat, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have comm := (L ∘ₗ mat).toContinuousLinearMap.integral_comp_comm h
  rw [← ofMat_meanMat h] at comm
  exact ⟨(L ∘ₗ mat).toContinuousLinearMap.integrable_comp h, comm.symm⟩

theorem transp_ofMat {ι : Type} [DecidableEq k] (A : Matrix k ι ℝ) (w : Vec k) : (ofMat A).transp w = lin Aᵀ w := by
  ext j
  simp [Tens.transp, PiLp.inner_apply, mulVec, dotProduct, mul_comm]

variable [DecidableEq ι]

theorem evalAt_ofMat (A : Matrix k ι ℝ) (y : Vec ι) : evalAt (ofMat A) y = lin A y := by
  ext i
  simp [evalAt_apply, mulVec, dotProduct, mul_comm]

theorem evalAt_eq_lin (U : Tens (Vec k) ι) (y : Vec ι) : evalAt U y = lin U.mat y := evalAt_ofMat U.mat y

theorem inner_ofMat_one (A : Matrix ι ι ℝ) : ⟪ofMat 1, ofMat A⟫_ℝ = A.trace := by
  simp [inner_ofMat]

theorem norm_ofMat_one : ‖ofMat (1 : Matrix ι ι ℝ)‖ = √(Fintype.card ι) := by
  rw [norm_eq_sqrt_real_inner, inner_ofMat_one, trace_one]

end QL.P02
