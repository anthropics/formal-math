/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Canonical.Basic
import QL.Comb.Sums
import QL.LinAlg.Gram.Hadamard
import QL.LinAlg.Hermite.Entries
import QL.LinAlg.Saturated.Integer

/-! # The entries of the canonical basis of a subgroup of a rational vector space

A denominator and short vectors that span the same space bound the entries of the HNF basis, by P01 Lemma C.1 (a). -/

public section

namespace QL

open Module Matrix

variable {V : Type} [AddCommGroup V] [Module ℚ V] [QCoord V] {X : Submodule ℤ V}

/-- The entries of the HNF basis of a group with a denominator of `b` bits whose space is spanned by vectors of the
group with coordinates of `c` bits: the numerators of independent ones bound the determinant. -/
theorem abs_zBasis_le_of_span (hX : X.FG) {b c : ℕ} (hb : zDen X ≤ 2 ^ b) {s : Set V} (hs : s ⊆ X)
    (h : (X : Set V) ⊆ Submodule.span ℚ s) (hc : ∀ x ∈ s, ∀ j, |qcoord x j| ≤ 2 ^ c) (j l) :
    |qcoord (zBasis X j) l| ≤ 2 ^ (QCoord.dim V + b * (2 * QCoord.dim V) + QCoord.dim V * (QCoord.dim V + 2 * c)) := by
  obtain ⟨hnf, span⟩ := hnfBasis_spec (finrank_zInt hX)
  obtain ⟨e, mem, indep⟩ := exists_linearIndependent_of_span_eq hX
    ((Submodule.span_mono hs).antisymm (Submodule.span_le.2 h))
  have back (i) : zDiv V (zDen X) (zNum (zDen X) (e i)) = e i := zDiv_zNum hX (hs (mem i))
  let N := of fun i => zNum (zDen X) (e i)
  have rows : LinearIndependent ℤ N.row :=
    .of_comp (zDiv V (zDen X)) ((funext back : _ ∘ N.row = e) ▸ indep.restrict_scalars' ℤ)
  have le : rowSpan N ≤ zInt (zDen X) X :=
    spannedLattice_le.2 fun i => show zDiv V _ (zNum _ _) ∈ X from (back i).symm ▸ hs (mem i)
  have dim : (QCoord.dim V : ℤ) ≤ 2 ^ QCoord.dim V := mod_cast Nat.lt_two_pow_self.le
  have entry := calc
    _ ≤ _ := hnf.abs_apply_le j l
    _ ≤ finrank ℤ X * ∏ i, ∑ k, N i k ^ 2 := by
        gcongr
        exact int_det_mul_transpose_le_prod rows (le.trans span.ge)
    _ ≤ 2 ^ QCoord.dim V * ∏ _ : Fin (finrank ℤ X), 2 ^ QCoord.dim V * (2 ^ (b + c)) ^ 2 := by
        gcongr with i
        · exact (Int.ofNat_le.2 (finrank_le_qdim X)).trans dim
        · exact (Fin.sum_sq_le_mul fun k => abs_zNum_le hX (hs (mem i)) hb (hc _ (mem i) k)).trans (by gcongr)
    _ ≤ 2 ^ QCoord.dim V * (2 ^ QCoord.dim V * (2 ^ (b + c)) ^ 2) ^ QCoord.dim V := by
        rw [Fin.prod_const]
        gcongr
        exacts [one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ (one_le_pow₀ one_le_two)),
          finrank_le_qdim X]
  calc _ ≤ |zDen X * qcoord (zBasis X j) l| := by
        rw [abs_mul, Nat.abs_cast]
        exact le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.2 (zDen_pos hX))
    _ ≤ _ := by
        rw [mul_qcoord_zBasis hX]
        exact_mod_cast entry.trans_eq (by push_cast; ring)

/-- If `X` contains `m ℤ^n`, the entries of the HNF basis are at most `m`. -/
theorem abs_zBasis_le_of_mul_mem (hX : X.FG) {m : ℕ} (pos : 0 < m)
    (h : ∀ v, qcoord v ∈ integerVectors _ → m • v ∈ X) (j l) : |qcoord (zBasis X j) l| ≤ m := by
  have den : (0 : ℚ) < zDen X := mod_cast zDen_pos hX
  obtain ⟨hnf, span⟩ := hnfBasis_spec (finrank_zInt hX)
  have whole (z) : ((m * zDen X : ℕ) : ℤ) • z ∈ zInt (zDen X) X := by
    convert h (zDiv V 1 z) fun j => ⟨z j, by simp [zDiv_apply]⟩ using 1
    rw [zInt, Submodule.mem_comap, zDiv_apply, zDiv_apply, castVec_smul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ]
    simp [smul_smul, mul_left_comm _ (m : ℚ), den.ne']
  have entry := hnf.entry_mem (mod_cast mul_pos pos (zDen_pos hX)) (fun z => span.ge (whole z)) j l
  refine le_of_mul_le_mul_left ?_ den
  rw [← abs_of_pos den, ← abs_mul, mul_qcoord_zBasis hX, abs_of_pos den, abs_of_nonneg (mod_cast entry.1), mul_comm]
  exact_mod_cast entry.2

end QL
