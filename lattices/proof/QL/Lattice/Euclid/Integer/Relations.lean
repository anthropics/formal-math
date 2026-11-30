/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Integer.Points
public import QL.Algebra.Circle.Characters
import Mathlib.Algebra.Category.Grp.Injective
public import QLStatement.Base.Lattice.Codes

/-! # Kernels of homomorphisms from a lattice to a finite group

The dual of the kernel of `φ` is described by the characters of the target. For the relations among elements `a j` of a
finite group: full rank, the determinant is the order of the subgroup that the `a j` generate, and the dual consists of
the lifts of the vectors `(χ (a j))_j`. -/

public section

namespace QL.Euclid

open scoped InnerProductSpace

/-- The products of `w` with the kernel of `φ` are integers if and only if `⟨w, ·⟩ mod 1` is a character after `φ`. -/
theorem mem_dual_map_ker {M G F : Type} [AddCommGroup M] [AddCommGroup G] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {w : F} (e : M →ₗ[ℤ] F) (φ : M →ₗ[ℤ] G) :
    w ∈ dual ((LinearMap.ker φ).map e) ↔
      w ∈ linearSpan ((LinearMap.ker φ).map e) ∧ ∃ χ : G →+ UnitAddCircle,
      ∀ x, (⟪w, e x⟫_ℝ : UnitAddCircle) = χ (φ x) := by
  refine mem_dual.trans (and_congr_right' ⟨fun h => ?_, ?_⟩)
  · let form : M →+ UnitAddCircle := (QuotientAddGroup.mk' _).comp ((innerₗ F w).toAddMonoidHom.comp e.toAddMonoidHom)
    obtain ⟨χ, hχ⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom
      (QuotientAddGroup.kerLift φ.toAddMonoidHom) (QuotientAddGroup.kerLift_injective _)
      (QuotientAddGroup.lift _ form fun x hx => coe_unitAddCircle_eq_zero.2 (h _ ⟨x, hx, rfl⟩))
    exact ⟨χ, fun x => (DFunLike.congr_fun hχ (QuotientAddGroup.mk x)).symm⟩
  · rintro ⟨χ, hχ⟩ _ ⟨x, hx, rfl⟩
    rw [← coe_unitAddCircle_eq_zero, hχ, LinearMap.mem_ker.1 hx, map_zero]

variable {ι G : Type} [Fintype ι] [AddCommGroup G] {a : ι → G}

theorem mem_relations {z : ι → ℤ} : z ∈ relations a ↔ ∑ j, z j • a j = 0 := Iff.rfl

theorem mem_relationLattice {x : EuclideanSpace ℝ ι} :
    x ∈ relationLattice a ↔ ∃ z : ι → ℤ, ∑ j, z j • a j = 0 ∧ integerPoint z = x := Iff.rfl

theorem integerPoint_mem_relationLattice {z : ι → ℤ} : integerPoint z ∈ relationLattice a ↔ ∑ j, z j • a j = 0 :=
  integerPoint_injective.mem_set_image

theorem smul_mem_relations {q : ℕ} (killed : ∀ j, q • a j = 0) (z : ι → ℤ) : (q : ℤ) • z ∈ relations a :=
  Finset.sum_eq_zero fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm, mul_smul, natCast_zsmul, killed, smul_zero]

variable (a)

theorem relationLattice_le_integerLattice :
    relationLattice a ≤ integerLattice ι := fun _ ⟨z, _, e⟩ => mem_integerLattice.2 ⟨z, e.symm⟩

theorem isLat_relationLattice : IsDiscreteLattice (relationLattice a) := isLat_map_integerPoint _

theorem index_relations : (relations a).toAddSubgroup.index = Nat.card (Submodule.span ℤ (Set.range a)) := by
  rw [← Fintype.range_linearCombination]
  exact AddSubgroup.index_ker (Fintype.linearCombination ℤ a).toAddMonoidHom

theorem relIndex_relationLattice :
    (relationLattice a).toAddSubgroup.relIndex (integerLattice ι).toAddSubgroup = (relations a).toAddSubgroup.index :=
  relIndex_map_integerPoint _

variable [Finite G]

theorem isFullRankLattice_relationLattice : IsFullRankLattice (relationLattice a) :=
  (isFullRankLattice_map_integerPoint (index_relations a ▸ Nat.card_pos.ne')).1

theorem rk_relationLattice : latticeRank (relationLattice a) = Fintype.card ι :=
  (isFullRankLattice_relationLattice a).rk_eq_card

theorem finrank_relations : Module.finrank ℤ (relations a) = Fintype.card ι :=
  ((relations a).equivMapOfInjective integerPoint integerPoint_injective).finrank_eq.trans
  (rk_relationLattice a)

/-- The determinant is the order of the group that the `a j` generate. -/
theorem covol_relationLattice : covolume (relationLattice a) = Nat.card (Submodule.span ℤ (Set.range a)) :=
  index_relations a ▸ (isFullRankLattice_map_integerPoint (index_relations a ▸ Nat.card_pos.ne')).2

variable {a} in
/-- The dual consists of the `w` with `w ≡ (χ (a j))_j` modulo `ℤ^ι` for a character `χ`. -/
theorem mem_dual_relationLattice {w : EuclideanSpace ℝ ι} :
    w ∈ dual (relationLattice a) ↔ ∃ χ : G →+ UnitAddCircle, ∀ j, (w j : UnitAddCircle) = χ (a j) := by
  classical
  have form (z : ι → ℤ) : (⟪w, integerPoint z⟫_ℝ : UnitAddCircle) = ∑ j, z j • (w j : UnitAddCircle) := by
    simp only [PiLp.inner_apply, ← AddCircle.coe_zsmul, ← QuotientAddGroup.mk_sum]
    simp
  refine (mem_dual_map_ker ..).trans ((and_iff_right ((isFullRankLattice_relationLattice a).top.ge trivial)).trans
    (exists_congr fun χ => ⟨fun h j => ?_, fun h z => ?_⟩))
  · simpa [form, Pi.single_apply] using h (Pi.single j 1)
  · simp [form, h, Fintype.linearCombination_apply]

end QL.Euclid
