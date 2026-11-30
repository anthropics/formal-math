/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Euclid.Schmidt
import QL.LinAlg.Field.Greedy
import QL.Comb.Segments

/-! # Gram-Schmidt vectors of finite sequences: initial segments, one more vector, subsequences -/

public section

namespace QL.Euclid

open Module InnerProductSpace Submodule

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k l : ℕ} {b : Fin k → F}

theorem gramSchmidtVector_comp_cast (b : Fin k → F) (e : l = k) (i) :
    gramSchmidt ℝ (b ∘ Fin.cast e) i = gramSchmidt ℝ b (i.cast e) := by
  subst e
  rfl

theorem gramSchmidtVector_castLE (b : Fin k → F) (h : l ≤ k) (i) :
    gramSchmidt ℝ (b ∘ Fin.castLE h) i = gramSchmidt ℝ b (.castLE h i) :=
  gramSchmidtVector_comp b (Fin.image_castLE_Iio ..)

theorem gramSchmidtVector_snoc_castSucc (b : Fin k → F) (y : F) (i : Fin k) :
    gramSchmidt ℝ (Fin.snoc b y : Fin (k + 1) → F) i.castSucc = gramSchmidt ℝ b i :=
  (gramSchmidtVector_castLE (Fin.snoc b y) k.le_succ i).symm.trans
    (congrArg (gramSchmidt ℝ · i) Fin.snoc_comp_castSucc)

theorem gramSchmidtVector_snoc_last [FiniteDimensional ℝ F] (b : Fin k → F) (y : F) :
    gramSchmidt ℝ (Fin.snoc b y : Fin (k + 1) → F) (.last k) = projAlong (Set.range b) y := by
  rw [gramSchmidtVector_eq_projAlong, Fin.image_Iio_last, Fin.snoc_last]
  exact congrArg (fun c => projAlong (Set.range c) y) Fin.snoc_comp_castSucc

/-- The members of a family that are not in the span of their predecessors. -/
theorem exists_independent_subfamily (v : Fin k → F) : ∃ (m : ℕ) (e : Fin m ↪o Fin k), LinearIndependent ℝ (v ∘ e) ∧
    span ℝ (Set.range (v ∘ e)) = span ℝ (Set.range v) ∧
      ∀ j, gramSchmidt ℝ (v ∘ e) j = gramSchmidt ℝ v (e j) := by
  let e := OrderEmbedding.ofStrictMono _ (strictMono_indepIdx (K := ℝ) v)
  refine ⟨_, e, linearIndependent_indepIdx v, span_indepIdx v, fun j => ?_⟩
  refine gramSchmidtVector_congr (.trans (congrArg _ ?_) (span_indepRows_inter_Iio v _)) (by simp)
  rw [Set.image_comp, ← range_indepIdx, ← Set.image_preimage_eq_range_inter]
  exact congrArg _ (congrArg _ (Set.ext fun _ => e.lt_iff_lt.symm))

end QL.Euclid
