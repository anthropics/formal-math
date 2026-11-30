/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Basic
public import QL.Lattice.Hermitian.Euclid.Basic
import QL.NumberField.Ideal.Basic
import QL.LinAlg.Matrix.Select
import QL.LinAlg.Span.Image

/-! # Free lattices, coordinates, quotients, duals (P01 Definition 10.3) -/

public section

namespace QL.HermitianLattice

open NumberField Matrix

variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] {ι κ : Type} (M : HermitianLattice E ι 𝕜)

variable [Fintype ι] [Fintype κ]

theorem mem_free {h : Metric E ι 𝕜} {x : ι → E} : x ∈ (free h).carrierModule ↔ ∀ i, IsIntegral ℤ (x i) := by
  simp only [isIntegral_iff_mem_one]; exact mem_directSumOfIdeals

instance (h : Metric E ι 𝕜) : (free h).Full := full_ofIdeals (fun _ => one_ne_zero) h

/-- `M ∩ range A` in the coordinates given by the columns of `A`. -/
@[expose] def pull (A : Matrix ι κ E) (hA : Function.Injective A.mulVec) : HermitianLattice E κ 𝕜 :=
  ⟨preimageUnder A M.carrierModule, fg_preimageUnder hA M.finitelyGenerated, M.metric.pullBack A hA⟩

theorem imageUnder_pull {A : Matrix ι κ E} (hA : Function.Injective A.mulVec) :
    imageUnder A (M.pull A hA).carrierModule = M.intersection (LinearMap.range A.mulVecLin) :=
  le_antisymm (fun _ ⟨x, hx, e⟩ => ⟨e ▸ hx, x, e⟩) fun _ ⟨hx, z, e⟩ => ⟨z, (congrArg (· ∈ M.carrierModule) e).mpr hx, e⟩

theorem rk_pull {A : Matrix ι κ E} (hA : Function.Injective A.mulVec) :
    (M.pull A hA).rank = QL.moduleRank (M.intersection (LinearMap.range A.mulVecLin)) := by
  rw [← M.imageUnder_pull hA, rk_imageUnder fun x _ e => hA (e.trans (mulVec_zero A).symm)]

theorem full_pull {A : Matrix ι κ E} (hA : Function.Injective A.mulVec) (h : LinearMap.range A.mulVecLin ≤ M.span) :
    (M.pull A hA).Full := by
  refine ⟨eq_top_iff.2 fun y _ => ?_⟩
  obtain ⟨d, hd, hy⟩ := exists_nsmul_mem (h ⟨y, rfl⟩)
  exact mem_linearSpan_of_smul_mem (Nat.cast_ne_zero.2 hd) (mem_preimageUnder.2 (by rwa [mulVec_smul]))

instance [M.Full] {A : Matrix ι κ E} (hA : Function.Injective A.mulVec) : (M.pull A hA).Full :=
  M.full_pull hA (Full.span_eq (M := M) ▸ le_top)

/-- `M` in chosen coordinates of `M_E`. -/
@[expose] noncomputable def coords : HermitianLattice E (Fin M.rank) 𝕜 := M.pull (subMat M.span) (subMat_injective _)

instance : M.coords.Full := M.full_pull _ (range_subMat _).le

/-- The underlying Euclidean lattice. -/
noncomputable abbrev euclid : Submodule ℤ (EuclideanSpace 𝕜 (Place E 𝕜 × ι)) := M.metric.euclid M.carrierModule

variable [DecidableEq ι] [DecidableEq κ]

instance [M.Full] {B : Matrix κ ι E} (hB : Function.Surjective B.mulVec) : (M.pushForward B hB).Full := by
  refine ⟨eq_top_iff.2 fun y _ => ?_⟩
  obtain ⟨x, rfl⟩ := hB y
  obtain ⟨d, hd, hx⟩ := exists_nsmul_mem (M.mem_span x)
  exact mem_linearSpan_of_smul_mem (Nat.cast_ne_zero.2 hd) (mem_imageUnder.2 ⟨_, hx, mulVec_smul ..⟩)

instance [M.Full] (W : M.Saturated) : (M.quotient W).Full := inferInstanceAs (M.pushForward _ _).Full

omit [DecidableEq ι] in
theorem fg_dualModule [M.Full] : (dualModule M.carrierModule).FG := by
  classical
  choose d hd hM using fun i => exists_nsmul_mem (M.mem_span (Pi.single i 1))
  refine (ofIdeals (fun i => FractionalIdeal.spanSingleton _ (d i : E)⁻¹) M.metric).fg_of_le fun u hu =>
    mem_directSumOfIdeals.2 fun i => (FractionalIdeal.mem_spanSingleton _).2 ⟨⟨_, hu _ (hM i)⟩, ?_⟩
  change u ⬝ᵥ ((d i : E) • Pi.single i 1) * _ = _
  simp [-nsmul_eq_mul, mul_comm (d i : E), hd i]

/-- The dual lattice `M^∨` (P01 Definition 10.3), for `M` of full rank. -/
@[expose] noncomputable def dual [M.Full] : HermitianLattice E ι 𝕜 :=
  ⟨dualModule M.carrierModule, M.fg_dualModule, M.metric.dualMetric⟩

instance [M.Full] : M.dual.Full := full_of_single _ fun i => by
  obtain ⟨a, ha, h⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors (𝓞 E))
    (M.finitelyGenerated.map (LinearMap.proj (R := 𝓞 E) i))
  refine ⟨a, by simpa using nonZeroDivisors.ne_zero ha, fun x hx => ?_⟩
  obtain ⟨z, hz⟩ := h _ ⟨x, hx, rfl⟩
  rw [single_dotProduct, ← show algebraMap _ E z = a * x i from hz]
  exact z.2

/-- `W^⊥`: the integral functionals that vanish on `W`. -/
@[expose] noncomputable def perp [M.Full] (W : M.Saturated) : M.dual.Saturated :=
  ⟨M.dual.carrierModule ⊓ ⨅ x ∈ W.1, (LinearMap.ker (dotProductBilin E E x)).restrictScalars (𝓞 E), inf_le_left,
    fun _ hu h => ⟨hu, (Submodule.mem_iInf _).2 fun x => (Submodule.mem_iInf _).2 fun hx =>
      (Submodule.span_le.2 fun _ hy => (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hy.2 x) hx :
        Submodule.span E _ ≤ LinearMap.ker (dotProductBilin E E x)) h⟩⟩

theorem mem_perp [M.Full] {W : M.Saturated} {u : ι → E} :
    u ∈ (M.perp W).1 ↔ u ∈ dualModule M.carrierModule ∧ ∀ x ∈ W.1, u ⬝ᵥ x = 0 := by
  simp [perp, dual, dotProduct_comm u]

/-- The same lattice with the coordinates renamed. -/
@[expose] def reindex (e : ι ≃ κ) : HermitianLattice E κ 𝕜 :=
  ⟨M.carrierModule.map (LinearEquiv.funCongrLeft (𝓞 E) E e.symm).toLinearMap, M.finitelyGenerated.map _,
    M.metric.reindex e⟩

omit [DecidableEq ι] [DecidableEq κ] [NumberField E] [Fintype ι] [Fintype κ] in
theorem mem_reindex {e : ι ≃ κ} {y : κ → E} : y ∈ (M.reindex e).carrierModule ↔ y ∘ e ∈ M.carrierModule :=
  ⟨fun ⟨x, hx, h⟩ => (show x = y ∘ e by ext; simp [← h]) ▸ hx, fun h => ⟨_, h, by ext; simp⟩⟩

omit [DecidableEq κ] [NumberField E] [Fintype κ] in
theorem imageUnder_reindex (e : ι ≃ κ) :
    imageUnder ((1 : Matrix ι ι E).submatrix e.symm id) M.carrierModule = (M.reindex e).carrierModule := by
  ext y
  simp only [mem_reindex, mem_imageUnder, submatrix_one_mulVec]
  exact ⟨fun ⟨x, hx, e⟩ => by simpa [← e, Function.comp_assoc] using hx, fun hy => ⟨_, hy, by ext; simp⟩⟩

theorem reindex_eq_pull (e : ι ≃ κ) : ∃ hA, M.reindex e = M.pull ((1 : Matrix κ κ E).submatrix e id) hA := by
  refine ⟨fun x y hxy => e.surjective.injective_comp_right (by simpa only [submatrix_one_mulVec] using hxy),
    HermitianLattice.ext ?_ (Metric.ext ?_)⟩
  · ext y
    rw [mem_reindex, ← submatrix_one_mulVec]
    rfl
  · ext v i j
    simp [reindex, pull, Metric.reindex, Metric.pullBack, Matrix.mul_apply, one_apply, apply_ite v, apply_ite star,
      ← e.eq_symm_apply]

instance [M.Full] (e : ι ≃ κ) : (M.reindex e).Full := by
  obtain ⟨hA, h⟩ := M.reindex_eq_pull e
  rw [h]
  infer_instance

end QL.HermitianLattice
