/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Matrix.Basic
import QL.Data.Matrix.Linear
import QL.LinAlg.Form.Rational
public import QL.LinAlg.Gram.Sylvester

/-! # Polynomial time: definiteness of rational forms -/

public section

namespace QL

variable {Γ : Ctx} {ι : Γ.ι → Type}
  [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)]
  {G : ∀ i, Matrix (ι i) (ι i) ℚ}

namespace Poly

section
omit [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]

/-- The leading principal minors. -/
theorem minors (hG : Poly Γ G) (hι : Known hG.enum_of_matrix := by poly) :
    Poly Γ fun i (j : Fin (Enumeration.card (ι i))) =>
      (lead ((G i).submatrix (Enumeration.equiv _) (Enumeration.equiv _)) j.is_lt).det := by
  replace hι : PolyEnum Γ ι := hι
  have cells := card_sq_bd hι hG
  have hn := PolyEnum.fin_of_sq hι.enumCard cells
  have hB : Poly Γ fun i => (G i).submatrix (Enumeration.equiv _) (Enumeration.equiv _) :=
    submatrix_equiv hn hn hG (enumEquiv hι.weaken var) (enumEquiv hι.weaken var)
  have hk : PolyEnum (Γ.all fun i => Fin (Enumeration.card (ι i))) fun p => Fin (p.2.1.1 + 1) :=
    .fin_of_sq (un_succ (un_fin_val var hι.enumCard.bd.weaken))
      (cells.weaken.of_le fun p => Nat.mul_le_mul p.2.1.is_lt p.2.1.is_lt)
  exact lam hn (det_of_ht (const 1) hk (submatrix_inj hk hk hB.weaken (fin_castLE var) (fin_castLE var)
    (fun _ => Fin.castLE_injective _) fun _ => Fin.castLE_injective _) hG.leafCount.weaken
    fun p => (Ht.of_leafCount (G p.1)).sub fun _ _ => ⟨_, _, rfl⟩)

@[poly] theorem posDef (hG : Poly Γ G) (hι : Known hG.enum_of_matrix := by poly) : Poly Γ fun i => (G i).PosDef := by
  refine (hG.isSymm.and' (let_ (f := fun _ minors => ∀ j, 0 < minors j) (minors hG hι) ?_)).congr_iff
    fun _ => posDef_iff_minors.symm
  poly

end

/-- The leading principal minors on a complement of the kernel. -/
@[poly] theorem posSemidef (hG : Poly Γ G) (hι : Known hG.enum_of_matrix := by poly) :
    Poly Γ fun i => (G i).PosSemidef := by
  have hS : PolyEnum Γ fun i => QL.indepRows ℚ (G i).row := (indepRows (const 1) hG.rows hι).share fun rows =>
    PolyEnum.subtype (weaken hι) (finset_mem var rows.weaken)
  have definite : Poly Γ fun i => ((G i).submatrix (Subtype.val : QL.indepRows ℚ (G i).row → _) Subtype.val).PosDef :=
    hS.share fun hS => (submatrix_inj hS hS hG.weaken var.val var.val
    (fun _ => Subtype.val_injective) fun _ => Subtype.val_injective).share fun block => block.posDef hS.weaken
  exact (hG.isSymm.and' definite).congr_iff fun _ => posSemidef_iff_submatrix.symm

@[poly high] theorem posSemidef_map_ratCast (hG : Poly Γ G) :
    Poly Γ fun i => ((G i).map (Rat.cast : ℚ → ℝ)).PosSemidef :=
  hG.posSemidef.congr fun _ => propext Matrix.posSemidef_map_ratCast_iff.symm

omit [∀ i, DecidableEq (ι i)] [∀ i, Enc.Injective (ι i)] in
theorem linearIndependent_int {κ : Γ.ι → Type} [∀ i, Fintype (κ i)] [∀ i, Enumeration (κ i)]
    [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)] {v : ∀ i, κ i → ι i → ℤ} (hv : Poly Γ v) :
    Poly Γ fun i => LinearIndependent ℤ (v i) := by
  refine (linearIndependent (const (1 : ℚ)) (matrix_of hv).matrix_intCast).congr_iff fun i => ?_
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).symm.trans (((Algebra.linearMap ℤ ℚ).compLeft (ι i))
    |>.linearIndependent_iff_of_injOn (v := v i) Int.cast_injective.comp_left.injOn)

@[poly] theorem int_ringInverse {z : Γ.ι → ℤ} (hz : Poly Γ z) : Poly Γ fun i => Ring.inverse (z i) := by
  refine (ite' ((hz.ring_mul hz).eq (const 1)) hz (const 0)).congr fun i => ?_
  split_ifs with h
  · exact ((Ring.eq_mul_inverse_iff_mul_eq _ 1 _ (.of_mul_eq_one _ h)).2 h).trans (one_mul _)
  · exact (Ring.inverse_non_unit _ fun e => h (Int.isUnit_mul_self e)).symm

end Poly

end QL
