/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Codes
public import QL.Lattice.Euclid.Integer.Points
import QL.LinAlg.Integer.Codes

/-! # Construction A lattices

P01 Definition 42.5, and Step 1 of the proof of Corollary 42.6 (a): rank, determinant and dual of `C + qℤ^m`, the
equality `|C| |C^⊥| = q^m`, and `(ℤ/q)^m = C ⊕ C^⊥` for a code with trivial hull. -/

public section

namespace QL.Codes

open Euclid
open scoped Pointwise

variable {q m : ℕ}

variable (C : Code q m)

theorem isLat_consA : IsDiscreteLattice (consA C) := isLat_map_integerPoint _

private theorem card_fun_zmod : Nat.card (Fin m → ZMod q) = q ^ m := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

variable [NeZero q]

private theorem spans_consA : IsFullRankLattice (consA C) ∧ covolume (consA C) = C.index :=
  index_preimage C ▸ isFullRankLattice_map_integerPoint (index_preimage C ▸ C.index_ne_zero_of_finite)

theorem linearSpan_consA : linearSpan (consA C) = ⊤ := (spans_consA C).1.top

theorem rk_consA : latticeRank (consA C) = m := (spans_consA C).1.rk_eq_fin

theorem covol_consA : covolume (consA C) = q ^ m / Nat.card C := by
  rw [(spans_consA C).2, eq_div_iff (Nat.cast_ne_zero.2 Nat.card_pos.ne'), mul_comm]
  exact_mod_cast C.card_mul_index.trans card_fun_zmod

/-- `q L₀^♯ = C^⊥ + qℤ^m`. -/
theorem mem_dual_consA {y : EuclideanSpace ℝ (Fin m)} : y ∈ dual (consA C) ↔ (q : ℝ) • y ∈ consA (dualCode C) := by
  have inner_eq (x) : inner ℝ y (integerPoint x) = y.ofLp ⬝ᵥ fun i => (x i : ℝ) := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  refine (mem_dual.trans ((and_iff_right ((linearSpan_consA C).ge trivial)).trans Set.forall_mem_image)).trans ?_
  simp only [inner_eq]
  refine integral_iff.trans (exists_congr fun z => and_congr_right' ?_)
  exact ⟨congrArg (WithLp.toLp 2), congrArg WithLp.ofLp⟩

theorem consA_dualCode : consA (dualCode C) = (q : ℝ) • dual (consA C) := by
  ext y
  rw [mem_smul_iff (NeZero.natCast_ne q ℝ), mem_dual_consA, smul_inv_smul₀ (NeZero.natCast_ne q ℝ)]

theorem covol_consA_dualCode : covolume (consA (dualCode C)) = q ^ m * covolume (dual (consA C)) := by
  have lat := isLat_consA C
  rw [consA_dualCode, lat.isLat_dual.covol_smul (Nat.cast_pos.2 (NeZero.pos q)), lat.rk_dual, rk_consA]

/-- `det L₀ = q^m / |C|` and `det L₀^♯ = 1 / |C^⊥|` have product `1`. -/
theorem card_mul_card_dualCode : Nat.card C * Nat.card (dualCode C) = q ^ m := by
  have q_pos : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have card_pos (D : Code q m) : (0 : ℝ) < Nat.card D := Nat.cast_pos.2 Nat.card_pos
  have covol_dual : covolume (dual (consA C)) = 1 / Nat.card (dualCode C) := by
    refine mul_left_cancel₀ (pow_pos q_pos m).ne' ?_
    rw [← covol_consA_dualCode, covol_consA, mul_one_div]
  have product : 1 / (Nat.card (dualCode C) : ℝ) * (q ^ m / Nat.card C) = 1 := by
    rw [← covol_dual, ← covol_consA, (isLat_consA C).covol_dual]
  rw [div_mul_div_comm, one_mul, div_eq_one_iff_eq (mul_pos (card_pos _) (card_pos _)).ne', mul_comm] at product
  exact_mod_cast product.symm

/-- `(ℤ/q)^m = C ⊕ C^⊥` for a code with trivial hull. -/
theorem isCompl_dualCode (h : hull C = ⊥) : IsCompl C (dualCode C) := by
  have disjoint : Disjoint C (dualCode C) := disjoint_iff.2 h
  have card_eq : Nat.card (C × dualCode C) = Nat.card (Fin m → ZMod q) := by
    rw [Nat.card_prod, card_mul_card_dualCode, card_fun_zmod]
  have add_bijective : Function.Bijective fun y : C × dualCode C => (y.1 : Fin m → ZMod q) + y.2 :=
    (Nat.bijective_iff_injective_and_card _).2 ⟨AddSubgroup.add_injective_of_disjoint disjoint, card_eq⟩
  refine ⟨disjoint, codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
  obtain ⟨y, rfl⟩ := add_bijective.2 x
  exact AddSubgroup.add_mem_sup y.1.2 y.2.2

end QL.Codes
