/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import PaperDetails.Common.DiscreteGaussian

/-! TRUSTED. The space `K_ℝ = K ⊗ ℝ = ∏_v K_v` as an algebra with the norm of the canonical embedding; Gaussians on
ideals with a center. Here `d_v` is `1` at a real place and `2` at a complex one. -/

@[expose] public section

namespace QL.NumberFields

open NumberField MeasureTheory Module
open scoped ComplexConjugate

variable (K : Type) [Field K] [NumberField K]

/-- The tuples `(x_v)` of complex numbers, one for each archimedean place, with `x_v` real at the real places. -/
def realAt : Subalgebra ℝ (InfinitePlace K → ℂ) where
  carrier := {x | ∀ v : InfinitePlace K, v.IsReal → (x v).im = 0}
  mul_mem' hx hy v hv := by simp [hx v hv, hy v hv]
  add_mem' hx hy v hv := by simp [hx v hv, hy v hv]
  algebraMap_mem' r v _ := by simp

/-- `K_ℝ = ∏_v K_v`. -/
def RealAlgebra : Type := realAt K

/-! It is a commutative real algebra of finite dimension. -/

noncomputable instance : CommRing (RealAlgebra K) := inferInstanceAs (CommRing (realAt K))
noncomputable instance : Algebra ℝ (RealAlgebra K) := inferInstanceAs (Algebra ℝ (realAt K))
instance : FiniteDimensional ℝ (RealAlgebra K) := inferInstanceAs (FiniteDimensional ℝ (realAt K).toSubmodule)

variable {K}

/-- The component `x_v`. -/
def RealAlgebra.at (x : RealAlgebra K) (v : InfinitePlace K) : ℂ := x.1 v

/-- `⟨x, y⟩ = ∑_v d_v Re(x_v conj y_v) = Tr(x ȳ)`. -/
noncomputable def RealAlgebra.inner (x y : RealAlgebra K) :
    ℝ := ∑ v : InfinitePlace K, v.mult * (x.at v * conj (y.at v)).re

@[instance_reducible, inherit_doc RealAlgebra.inner]
noncomputable def RealAlgebra.core : InnerProductSpace.Core ℝ (RealAlgebra K) where
  inner := RealAlgebra.inner
  conj_inner_symm x y := Finset.sum_congr rfl fun v _ => by simp [mul_comm]
  re_inner_nonneg x := Finset.sum_nonneg fun v _ => by
    rw [Complex.mul_conj]
    exact mul_nonneg v.mult.cast_nonneg (Complex.normSq_nonneg _)
  add_left x y z := by
    rw [RealAlgebra.inner, RealAlgebra.inner, RealAlgebra.inner, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by
      rw [show (x + y).at v = x.at v + y.at v from rfl]
      simp; ring
  smul_left x y r := by
    rw [RealAlgebra.inner, RealAlgebra.inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by
      rw [show (r • x).at v = r • x.at v from rfl]
      simp; ring
  definite x h := Subtype.ext <| funext fun v => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => by
      rw [Complex.mul_conj]; exact mul_nonneg v.mult.cast_nonneg (Complex.normSq_nonneg _)).1 h v (Finset.mem_univ v)
    rw [Complex.mul_conj] at this
    exact show x.at v = 0 by simpa [v.mult_pos.ne'] using this

/-! It is a Euclidean space with its Borel sets. -/

noncomputable instance : NormedAddCommGroup (RealAlgebra K) := RealAlgebra.core.toNormedAddCommGroup
noncomputable instance : InnerProductSpace ℝ (RealAlgebra K) := .ofCore RealAlgebra.core.toCore

/-- The canonical embedding `K → K_ℝ`. -/
noncomputable instance : Algebra K (RealAlgebra K) := RingHom.toAlgebra
  ((RingHom.pi fun v : InfinitePlace K => v.embedding).codRestrict (realAt K) fun x _ hv =>
    Complex.conj_eq_iff_im.1 (RingHom.congr_fun (InfinitePlace.isReal_iff.1 hv) x))

@[inherit_doc] scoped notation "ι₀" => algebraMap _ (RealAlgebra _)

/-- The trace `Tr x = ∑_v d_v Re x_v`. -/
noncomputable def realTrace : RealAlgebra K →ₗ[ℝ] ℝ where
  toFun x := ∑ v : InfinitePlace K, v.mult * (x.at v).re
  map_add' x y := by simp [show ∀ v, (x + y).at v = x.at v + y.at v from fun _ => rfl, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [show ∀ v, (r • x).at v = r * x.at v from fun _ => rfl, Finset.mul_sum, mul_left_comm]

/-- `D_{I,r}` with the center `w`: probabilities proportional to `ρ_r(x - w)`, `x ∈ I`. -/
noncomputable def idealAt (I : FractionalIdealOf K) (r : ℝ) (w : RealAlgebra K) : PMF K :=
  (gaussianLaw fun x : (I : Submodule (𝓞 K) K) => ‖ι₀ (x : K) - w‖ ^ 2 / r ^ 2).map (↑)

/-- The dual basis with respect to the trace form. -/
noncomputable def traceDualBasis {n : ℕ} (b : Fin n → K) (i : Fin n) : K := ∑ j, (Algebra.traceMatrix ℚ b)⁻¹ i j • b j

open scoped TensorProduct in
/-- The embedding `σ`, extended to `K ⊗ ℝ`. -/
noncomputable def extendEmb (σ : K →+* ℂ) : K ⊗[ℚ] ℝ →ₐ[ℚ] ℂ :=
  Algebra.TensorProduct.productMap σ.toRatAlgHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)

end QL.NumberFields
