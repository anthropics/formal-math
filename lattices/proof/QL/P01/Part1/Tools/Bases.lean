/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Algo.Lattice.Rat.Chol
import QL.Data.Matrix.F2
import QL.Lattice.Reduce.Gram.FullRank
import QL.Algo.Lattice.Rat.Frame
import QL.LinAlg.Integer.Flag
public import QLStatement.P01.Lemmas.Basis
public import QL.Close.Short.FP
public import PaperDefs.Common.Lattices

/-! # Bases from full-rank sets (Lemma A.1) -/

public section

namespace QL.Part1

open InnerProductSpace (gramSchmidt)
open Matrix Module Submodule Real Sieve F2 Euclid

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} {u : Fin n → F}
  {G : Matrix (Fin n) (Fin n) ℚ} {V : Matrix (Fin n) (Fin n) ℤ}

/-- A triangular change multiplies the Gram-Schmidt vectors by the diagonal entries. -/
private theorem gs_comb_lower {T : Matrix (Fin n) (Fin n) ℤ} (lower : ∀ a l, a < l → T a l = 0)
    (new : LinearIndependent ℝ (comb T u)) (i : Fin n) :
    gramSchmidt ℝ (comb T u) i = (T i i : ℝ) • gramSchmidt ℝ u i := by
  refine gramSchmidtVector_eq_smul
    ((linearSpan_flag _ i).symm.trans ((linearSpan_flag_comb lower new i).trans (linearSpan_flag _ i))) ?_
  simp only [comb_apply, ← Int.cast_smul_eq_zsmul ℝ]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
  refine sum_mem fun a ha => ?_
  rcases (Finset.ne_of_mem_erase ha).lt_or_gt with lt | gt
  · exact smul_mem _ _ (subset_span ⟨a, lt, rfl⟩)
  · simp [lower i a gt]

/-- Proof of Lemma A.1, on the vectors: modulo `ℚ v₁ + ⋯ + ℚ vᵢ₋₁` the vector `vᵢ` is a nonzero integral multiple of
`eᵢ` (`exists_lower_mul_flagBasis`); so `ṽᵢ` is the same multiple of `ẽᵢ`. Size reduction does not change the
`ẽᵢ`. -/
private theorem gs_multiple (given : IsGram G u) (full : V.det ≠ 0) (i : Fin n) :
    ∃ c : ℤ, c ≠ 0 ∧ gramSchmidt ℝ (comb V u) i = (c : ℝ) • gramSchmidt ℝ (comb (basisOfFullRank G V) u) i := by
  obtain ⟨T, product, lower, ne⟩ := exists_lower_mul_flagBasis full
  have first : comb V u = comb T (comb (flagBasis V) u) := (congrArg (comb · u) product).trans (Matrix.mul_comb ..)
  have multiple : gramSchmidt ℝ (comb V u) i = (T i i : ℝ) • gramSchmidt ℝ (comb (flagBasis V) u) i := by
    rw [first, gs_comb_lower lower (first ▸ (given.comb full).linearIndependent)]
  have second : comb (basisOfFullRank G V) u = comb (sizeRed _) (comb (flagBasis V) u) := Matrix.mul_comb ..
  have unchanged : gramSchmidt ℝ (comb (basisOfFullRank G V) u) i = gramSchmidt ℝ (comb (flagBasis V) u) i := by
    have reduced := (given.comb (isUnit_det_basisOfFullRank G full).ne_zero).linearIndependent
    rw [second, gs_comb_lower (fun _ _ => sizeRed_lower _) (second ▸ reduced), sizeRed_diag, Int.cast_one, one_smul]
  exact ⟨_, ne i, unchanged ▸ multiple⟩

end

open Machine in
/-- Lemma A.1. The Gram matrix has polynomially many bits because it is computed in polynomial time; that the basis is
size-reduced enters there (`feas_basisOfFullRankText`, by `abs_gram_basisOfFullRank_le`). -/
theorem _root_.QL.lem_basis : ∃ᵈ (s : Source) (C : ℕ), LemBasis s.plain C := by
  have input := Poly.given (x := fun x : FullRank => (x.G, x.V))
  obtain ⟨s, C, runs⟩ := (feas_basisOfFullRankText input.fst input.snd (·.pos) (·.full)).exists_fp
    fun _ => sure_basisOfFullRankText
  have gram_bits := (input.fst.rowsGram (input.fst.basisOfFullRank input.snd (·.pos) (·.full))).leafCount
  obtain ⟨d, bits⟩ := gram_bits.exists_le
  have ⟨time, executes⟩ := runs (C + d) (Nat.le_add_right ..)
  refine ⟨s, C + d, _, time, fun x => ⟨executes x, _,
    (bits x).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left ..)), fun F _ _ L u basis hu => ?_⟩⟩
  have given : IsGram x.G u := ⟨hu, basis.indep⟩
  have unit := isUnit_det_basisOfFullRank x.G x.full
  have new := given.comb unit.ne_zero
  have short (i) : ‖gramSchmidt ℝ (comb (basisOfFullRank x.G x.V) u) i‖ ≤ ‖gramSchmidt ℝ (comb x.V u) i‖ := by
    obtain ⟨c, ne, multiple⟩ := gs_multiple given x.full i
    rw [multiple, norm_smul, Real.norm_eq_abs]
    exact le_mul_of_one_le_left (norm_nonneg _) (mod_cast Int.one_le_abs ne)
  simp only [← comb_apply]
  exact ⟨basis.comb unit, short, new.sizeReduced_iff.2 (isSizeReduced_basisOfFullRank x.pos x.full), new.gram_eq⟩

end QL.Part1
