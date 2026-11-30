/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Field.Order.TablePoly
import QL.Algo.Lattice.Rat.Reduce
import QL.Analysis.Matrix.Spectral
import QL.LinAlg.Integer.Flag
import QL.LinAlg.Matrix.Inverse
import QL.Analysis.Operator.Form
import QL.Comb.Sequence

/-! # Reduced bases of integral lattices

Short vectors are combinations of the short vectors of an LLL-reduced basis. -/

public section

namespace QL.LS

open Matrix

variable {n : ℕ}

open Classical in
/-- An LLL-reduced basis, as rows, if `G` is positive definite. -/
@[expose] noncomputable def lll (G : Mat n n) : Mat n n := if Matrix.PosDef G then lllBasis G else 1

variable {G : Mat n n}

/-! ## The Gram-Schmidt data of the reduced basis -/

/-- The Gram matrix of the reduced basis. -/
private noncomputable abbrev lllGram (G : Mat n n) : Matrix (Fin n) (Fin n) ℚ := rowsGram (ratM G) (lllBasis G)

private theorem lll_eq (hG : Matrix.PosDef G) : lll G = lllBasis G := ite_eq_left hG

private theorem isUnit_lllBasis (hG : Matrix.PosDef G) : IsUnit (lllBasis G).det := (lllBasis_spec hG.map_intCast).1

private theorem isLLL_lllGram (hG : Matrix.PosDef G) : IsLLL (lllGram G) := (lllBasis_spec hG.map_intCast).2

private theorem posDef_lllGram (hG : Matrix.PosDef G) : (lllGram G).PosDef :=
  posDef_rowsGram hG.map_intCast (isUnit_lllBasis hG).ne_zero

private theorem quad_lllGram (c : Vec n) : quadZ (lllGram G) c = (quad G (c ᵥ* lllBasis G) : ℤ) :=
  (quadZ_rowsGram ..).trans (quad_map ..)

private theorem exists_coord (hG : Matrix.PosDef G) (w : Vec n) : ∃ c, c ᵥ* lllBasis G = w :=
  ⟨w ᵥ* (lllBasis G)⁻¹, by rw [inv_vecMul_cancel _ (isUnit_lllBasis hG)]⟩

/-! ## Bounds for the reduced basis -/

/-- The basis vectors up to `k` are not much longer than the Gram-Schmidt vector number `k`. -/
private theorem quad_row_le (hG : Matrix.PosDef G) {j k : Fin n} (hj : j ≤ k) {X : ℤ} (hk : gsSq (lllGram G) k ≤ X) :
    quad G (lllBasis G j) ≤ n * 2 ^ n * X := by
  have pos := posDef_lllGram hG
  have X_nonneg : (0 : ℚ) ≤ X := (gsSq_pos pos k).le.trans hk
  have rank_pos : (1 : ℚ) ≤ n := mod_cast k.pos
  have : ((quad G (lllBasis G j) : ℤ) : ℚ) ≤ n * 2 ^ n * X :=
    calc ((quad G (lllBasis G j) : ℤ) : ℚ) = lllGram G j j := ((rowsGram_apply_self ..).trans (quad_map ..)).symm
      _ ≤ 2 ^ (j : ℕ) * gsSq (lllGram G) j := (isLLL_lllGram hG).diag_le pos j
      _ ≤ 2 ^ (j : ℕ) * (2 ^ ((k : ℕ) - j) * X) := by grw [(isLLL_lllGram hG).gsSq_le pos hj, hk]
      _ = 1 * 2 ^ (k : ℕ) * X := by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj, one_mul]
      _ ≤ n * 2 ^ n * X := by gcongr; exacts [one_le_two, k.2.le]
  exact_mod_cast this

/-- A short vector is a combination of the short vectors of a reduced basis. -/
theorem mem_span_short_rows (hG : Matrix.PosDef G) {w : Vec n} {X : ℤ} (short : w ⬝ᵥ G *ᵥ w ≤ X) :
    w ∈ Submodule.span ℤ {v | ∃ j, v = lll G j ∧ v ⬝ᵥ G *ᵥ v ≤ n * 2 ^ n * X} := by
  obtain ⟨c, rfl⟩ := exists_coord hG w
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  obtain ⟨k, -, hk, later⟩ := Fin.exists_last_ne_zero hi
  have last_le : gsSq (lllGram G) k ≤ X :=
    calc gsSq (lllGram G) k ≤ quad (lllGram G) (ratV c) := gsSq_le_quad (posDef_lllGram hG) hk later
      _ = (quad G (c ᵥ* lllBasis G) : ℤ) := quad_lllGram c
      _ ≤ X := mod_cast short
  rw [vecMul_eq_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases le_or_gt j k with hj | hj
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, by rw [lll_eq hG], quad_row_le hG hj last_le⟩)
  · simp [later j hj]

/-- The coordinates of a vector of an integral lattice. -/
theorem sq_le_of_isForm (hG : Matrix.PosDef G) (x : Vec n) (i) : x i ^ 2 ≤ G.trace ^ n * (x ⬝ᵥ G *ᵥ x) := by
  have definite : (realM G).PosDef := by
    convert posDef_map_ratCast_iff.2 hG.map_intCast using 1
    ext
    simp
  have one_le_det : 1 ≤ (realM G).det := by
    rw [det_map_ringHom, eq_intCast]
    exact_mod_cast hG.det_pos
  have trace_eq : (realM G).trace = (G.trace : ℤ) := by simp [trace]
  have one_le_trace : (1 : ℝ) ≤ (G.trace : ℤ) := by
    have : Nonempty (Fin n) := ⟨i⟩
    exact_mod_cast Int.cast_pos.1 (trace_eq ▸ definite.trace_pos)
  have least := quad_mono (definite.smul_one_le_of_det one_le_trace trace_eq.le one_le_det)
    (castVec (Int.castRingHom ℝ) x)
  rw [map_smul, Pi.smul_apply, quad_one, castVec_dotProduct, quad_map, smul_eq_mul, one_div,
    inv_mul_le_iff₀ (by positivity), Fintype.card_fin, eq_intCast, eq_intCast] at least
  refine (sq (x i) ▸ Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)).trans ?_
  exact_mod_cast least

/-! ## Polynomial time -/

variable {Γ : Ctx} {n : Γ.ι → ℕ} {G : ∀ i, Mat (n i) (n i)}

private theorem poly_isForm (hG : Poly Γ G) : Poly Γ fun i => Matrix.PosDef (G i) :=
  hG.matrix_intCast.posDef.congr_iff fun _ => posDef_map_intCast_iff

@[poly] theorem poly_lll (hG : Poly Γ G) : Poly Γ fun i => lll (G i) := by
  classical
  unfold lll
  exact (poly_isForm hG).ite (hG.weakenSub.lllBasis fun p => PosDef.map_intCast p.2)
    ((Poly.const (1 : ℤ)).matrix_one hG.weakenSub.enum_of_matrix)

end QL.LS
