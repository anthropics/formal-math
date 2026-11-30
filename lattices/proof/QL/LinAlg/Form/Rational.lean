/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Form.Definite
public import Mathlib.Data.Rat.Star
import QL.LinAlg.Matrix.Denominator

/-! # Definiteness over `ℤ`, `ℚ` and `ℝ` -/

public section

variable {ι : Type*} [Fintype ι]

namespace QL

open Matrix

/-- Up to a positive factor, the value at a rational vector is the value at an integer vector. -/
private theorem exists_quad_intCast_eq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (A : Matrix ι ι K)
    (q : ι → ℚ) : ∃ (z : ι → ℤ) (c : K), 0 < c ∧ (z = 0 → q = 0) ∧
      quad A (castVec (Int.castRingHom K) z) = c * quad A (castVec (Rat.castHom K) q) := by
  obtain ⟨d, z, pos, hz⟩ := Rat.exists_clear_den q
  have scaled : castVec (Int.castRingHom K) z = (d : K) • castVec (Rat.castHom K) q :=
    funext fun i => by simpa using congrArg (Rat.cast (K := K)) (hz i)
  refine ⟨z, d ^ 2, by positivity, fun zero => funext fun i => ?_, by rw [scaled, quad_smul_vec]⟩
  simpa [zero, pos.ne'] using hz i

/-- A real quadratic form that is `≥ 0` on the rational vectors is `≥ 0`. -/
theorem posSemidef_of_forall_rat {A : Matrix ι ι ℝ} (hs : A.IsSymm)
    (h : ∀ q, 0 ≤ quad A (castVec (Rat.castHom ℝ) q)) : A.PosSemidef := by
  have dense : DenseRange (castVec (ι := ι) (Rat.castHom ℝ)) := .piMap fun _ => Rat.denseRange_cast
  refine posSemidef_iff_quad.2 ⟨hs, fun x => dense.induction_on x (isClosed_le continuous_const ?_) h⟩
  change Continuous fun x => x ⬝ᵥ A *ᵥ x
  fun_prop

end QL

namespace Matrix

open QL

theorem posDef_map_intCast_iff {G : Matrix ι ι ℤ} : (G.map (Int.castRingHom ℚ)).PosDef ↔ G.PosDef := by
  refine ⟨.of_map Int.cast_strictMono, fun h => posDef_iff_quad.2 ⟨h.isSymm.map _, fun q ne => ?_⟩⟩
  obtain ⟨z, c, pos, zero, value⟩ := exists_quad_intCast_eq (G.map (Int.castRingHom ℚ)) q
  exact (mul_pos_iff_of_pos_left pos).1
    (((Int.cast_pos (R := ℚ)).2 (h.quad_pos (mt zero ne))).trans_eq ((quad_map _ G z).symm.trans value))

alias ⟨_, PosDef.map_intCast⟩ := posDef_map_intCast_iff

variable {G : Matrix ι ι ℚ}

theorem posSemidef_map_ratCast_iff : (G.map (Rat.castHom ℝ)).PosSemidef ↔ G.PosSemidef :=
  ⟨.of_map Rat.cast_strictMono, fun h => posSemidef_of_forall_rat (h.isSymm.map _) fun q =>
    (Rat.cast_nonneg.2 (h.quad_nonneg q)).trans_eq (quad_map (Rat.castHom ℝ) G q).symm⟩

theorem posDef_map_ratCast_iff : (G.map (Rat.castHom ℝ)).PosDef ↔ G.PosDef := by
  classical
  exact ⟨.of_map Rat.cast_strictMono, fun h => (posSemidef_map_ratCast_iff.2 h.posSemidef).posDef_of_det_ne_zero
    ((det_map_ne_zero Rat.cast_injective).2 h.isUnit_det.ne_zero)⟩

end Matrix
