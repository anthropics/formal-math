/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Data.Integral
public import QLStatement.P01.Text.Five.Integers
public import QL.P01.Pair.Basic
public import QLStatement.P01.Text.One.Group
import QL.LinAlg.Form.Integer
import QL.LinAlg.Matrix.Inverse

/-! # The pair `J ⊆ J^♯` of an integral lattice

Sublattices of `J = ι → ℤ` as lattices in `J_ℚ`; the summands of `J^♯` that lie in `J` are the unimodular summands of
`J`. -/

public section

namespace QL.Pair

open Matrix LinearMap.BilinForm

variable {ι : Type}

/-! ## Sublattices of `J` in `J_ℚ` -/

variable {P Q : Submodule ℤ (ι → ℤ)} {G : Matrix ι ι ℤ}

theorem mem_ratL {y : ι → ℚ} : y ∈ ratL P ↔ ∃ u ∈ P, ratV u = y := Iff.rfl

theorem ratV_mem_ratL {u : ι → ℤ} : ratV u ∈ ratL P ↔ u ∈ P :=
  ⟨fun ⟨_, h, e⟩ => ratV_injective e ▸ h, fun h => ⟨u, h, rfl⟩⟩

private theorem injective_compLeft : Function.Injective ((Algebra.linearMap ℤ ℚ).compLeft ι) := ratV_injective

theorem ratL_injective : Function.Injective (ratL (ι := ι)) := Submodule.map_injective_of_injective injective_compLeft

theorem ratL_le_ratL : ratL P ≤ ratL Q ↔ P ≤ Q := Submodule.map_le_map_iff_of_injective injective_compLeft ..

theorem ratL_bot : ratL (⊥ : Submodule ℤ (ι → ℤ)) = ⊥ := Submodule.map_bot _

theorem ratL_eq_bot : ratL P = ⊥ ↔ P = ⊥ := by rw [← ratL_bot, ratL_injective.eq_iff]

theorem ratL_inf : ratL (P ⊓ Q) = ratL P ⊓ ratL Q := Submodule.map_inf _ injective_compLeft

theorem ratV_mem_std (u : ι → ℤ) : ratV u ∈ integerVectors ι := mem_integerVectors_iff_ratV.2 ⟨u, rfl⟩

theorem ratL_top : ratL ⊤ = integerVectors ι := by
  ext; simp [mem_ratL, mem_integerVectors_iff_ratV, eq_comm]

theorem ratL_le_std : ratL P ≤ integerVectors ι := ratL_top ▸ ratL_le_ratL.2 le_top

theorem exists_ratL_eq {M : Submodule ℤ (ι → ℚ)} (h : M ≤ integerVectors ι) : ∃ P, ratL P = M :=
  ⟨_, Submodule.map_comap_eq_self (h.trans (ratL_top.ge.trans (Submodule.map_top _).le))⟩

variable [Fintype ι]

private theorem orth_iff (x y : ι → ℤ) : (ratM G).bilin (ratV x) (ratV y) = 0 ↔ G.bilin x y = 0 := by
  rw [bilin_map, eq_intCast, Int.cast_eq_zero]

theorem ratL_le_perp : ratL Q ≤ (ratM G).bilin.perp (ratL P) ↔ Q ≤ G.bilin.perp P :=
  Submodule.map_le_iff_le_comap.trans (forall₂_congr fun _ _ => map_mem_perp orth_iff)

theorem isSummand_ratL : (ratM G).bilin.IsSummand (ratL P) (ratL Q) ↔ G.bilin.IsSummand P Q :=
  isSummand_map_iff orth_iff injective_compLeft

theorem isIndecomposable_ratL : (ratM G).bilin.IsIndecomposable (ratL P) ↔ G.bilin.IsIndecomposable P :=
  isIndecomposable_map_iff orth_iff injective_compLeft

theorem isIntegralOn_ratL : (ratM G).bilin.IsIntegralOn (ratL P) := by
  rintro _ ⟨u, -, rfl⟩ _ ⟨v, -, rfl⟩
  exact ⟨_, bilin_map _ G u v⟩

theorem mem_sharp_ratL [DecidableEq ι] {y : ι → ℚ} :
    y ∈ sharp (ratM G) (ratL P) ↔ ∀ u ∈ P, ∃ n : ℤ, (ratM G).bilin y (ratV u) = n :=
  mem_sharp.trans ⟨fun h u hu => h _ ⟨u, hu, rfl⟩, fun h _ ⟨u, hu, e⟩ => e ▸ h u hu⟩

/-- A sublattice of `J` lies in its dual; it is unimodular if it contains it. -/
theorem isUnimodular_ratL : IntLat.IsSelfDual G P ↔ ∀ y ∈ Submodule.span ℚ (ratV '' (P : Set (ι → ℤ))),
    (∀ u ∈ P, ∃ n : ℤ, (ratM G).bilin y (ratV u) = n) → y ∈ ratL P :=
  ⟨fun h _ mem dual => h.ge (mem_dualLattice.2 ⟨mem, fun _ ⟨u, hu, e⟩ => e ▸ dual u hu⟩), fun h =>
    isIntegralOn_ratL.le_dualLattice.antisymm fun y hy => h y hy.1 fun u hu =>
      (mem_dualLattice.1 hy).2 _ ⟨u, hu, rfl⟩⟩

/-! ## The dual lattice `J^♯` -/

variable [DecidableEq ι]

theorem mem_sharp_std {y : ι → ℚ} : y ∈ dualLat G ↔ ∀ u, ∃ n : ℤ, (ratM G).bilin y (ratV u) = n := by
  simp [dualLat, ← ratL_top, mem_sharp_ratL]

/-- `J ⊆ J^♯` -/
theorem std_le_sharp : integerVectors ι ≤ dualLat G := fun y hy => by
  obtain ⟨u, rfl⟩ := mem_integerVectors_iff_ratV.1 hy
  exact mem_sharp_std.2 fun v => ⟨_, bilin_map _ G u v⟩

theorem mem_dualLat (hG : G.PosDef) {y : ι → ℚ} : y ∈ dualLat G ↔ ∃ n : ι → ℤ, y = (ratM G)⁻¹ *ᵥ ratV n := by
  simp only [sharp_std hG.map_intCast, mem_act, mem_integerVectors_iff_ratV, exists_exists_eq_and, eq_comm (a := y)]

theorem dualRows_mem (hG : G.PosDef) {κ : Type} (W : Matrix κ ι ℤ) (i : κ) : dualRows G W i ∈ dualLat G :=
  (mem_dualLat hG).2 ⟨_, rfl⟩

theorem gram_dualRows (hG : G.PosDef) {κ : Type} (W : Matrix κ ι ℤ) :
    gramOn (ratM G).bilin (dualRows G W) = ratM W * (ratM G)⁻¹ * (ratM W)ᵀ := by
  ext i j
  exact (gramOn_apply ..).trans ((hG.bilin_ofDual ..).trans (conj_apply (ratM W) _ i j).symm)

theorem mem_dualLat_iff_den (hG : G.PosDef) {y : ι → ℚ} : y ∈ dualLat G ↔ ∀ i, ((ratM G *ᵥ y) i).den = 1 := by
  refine (mem_dualLat hG).trans ⟨?_, fun h => ⟨fun i => ((ratM G *ᵥ y) i).num, ?_⟩⟩
  · rintro ⟨n, rfl⟩
    simp [mul_nonsing_inv _ hG.map_intCast.isUnit_det]
  · have integral : ratV (fun i => ((ratM G *ᵥ y) i).num) = ratM G *ᵥ y :=
      funext fun i => Rat.coe_int_num_of_den_eq_one (h i)
    rw [integral, inv_mulVec_cancel _ hG.map_intCast.isUnit_det]

theorem nested_dualLat (hG : G.PosDef) : Nested (ratM G) (integerVectors ι) (dualLat G) :=
  ⟨hG.map_intCast, isLattice_sharp hG.map_intCast, std_le_sharp⟩

/-- `J ⊆ J^♯` is a pair. -/
theorem isPair_dualLat (hG : G.PosDef) [Nonempty ι] : IsPair (ratM G) (integerVectors ι) (dualLat G) :=
  ⟨hG.map_intCast, inferInstance, isLattice_sharp hG.map_intCast, std_le_sharp, inferInstance⟩

/-! ## Summands of `J^♯` in `J` -/

open IntLat (IsUnimodularSummand)

/-- Proof of 2.3 (d): if `J^♯ = P ⊥ B` with `P ⊆ J`, then `P` is unimodular, and a summand of `J`. -/
private theorem isUnimodularSummand_of_isSummand (hG : G.PosDef)
    (h : (ratM G).bilin.IsSummand (ratL P) (dualLat G)) : IsUnimodularSummand G P := by
  have := isLattice_sharp (L := integerVectors ι) hG.map_intCast
  have aniso := hG.map_intCast.isInner.isAnisotropic
  set B := (ratM G).bilin
  have orth : dualLat G ⊓ B.perp (ratL P) ≤ B.perp (ratL P) := inf_le_right
  have dual_sum : integerVectors ι = B.dualLattice (ratL P) ⊔ B.dualLattice (dualLat G ⊓ B.perp (ratL P)) := by
    rw [← dualLattice_sup aniso orth, h, dualLattice_eq]
    exact (sharp_sharp hG.map_intCast).symm
  have dual_le : B.dualLattice (ratL P) ≤ ratL P :=
    calc B.dualLattice (ratL P) = integerVectors ι ⊓ (linearSpan (ratL P) ℚ).restrictScalars ℤ := by
          rw [dual_sum, sup_inf_span aniso orth dualLattice_le dualLattice_le]
      _ ≤ dualLat G ⊓ (linearSpan (ratL P) ℚ).restrictScalars ℤ := inf_le_inf_right _ std_le_sharp
      _ = ratL P := by
          rw [← h, sup_inf_span aniso orth Submodule.subset_span Submodule.subset_span]
  have unimodular : B.IsUnimodular (ratL P) := isIntegralOn_ratL.le_dualLattice.antisymm dual_le
  refine ⟨isSummand_ratL.1 ?_, unimodular⟩
  rw [ratL_top, dual_sum, ← unimodular]
  exact isSummand_sup orth dualLattice_le

omit [DecidableEq ι] in
/-- Conversely, if `J = P ⊥ P'` with `P` unimodular, then `J^♯ = P ⊥ P'^♯`. -/
private theorem isSummand_of_isUnimodularSummand (hG : G.PosDef) (h : IsUnimodularSummand G P) :
    (ratM G).bilin.IsSummand (ratL P) (dualLat G) := by
  obtain ⟨summand, unimodular : (ratM G).bilin.IsUnimodular (ratL P)⟩ := h
  have orth : integerVectors ι ⊓ (ratM G).bilin.perp (ratL P) ≤ (ratM G).bilin.perp (ratL P) := inf_le_right
  have sum : (ratM G).bilin.IsSummand (ratL P) (integerVectors ι) := ratL_top ▸ isSummand_ratL.2 summand
  rw [dualLat, sharp, ← dualLattice_eq, ← sum, dualLattice_sup hG.map_intCast.isInner.isAnisotropic orth,
    ← unimodular]
  exact isSummand_sup orth dualLattice_le

/-- The summands of `J^♯` that lie in `J` are the unimodular summands of `J`. -/
theorem isSummand_sharp_iff (hG : G.PosDef) :
    (ratM G).bilin.IsSummand (ratL P) (dualLat G) ↔ IsUnimodularSummand G P :=
  ⟨isUnimodularSummand_of_isSummand hG, isSummand_of_isUnimodularSummand hG⟩

end QL.Pair
