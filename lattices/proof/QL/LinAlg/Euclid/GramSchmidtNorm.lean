/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Euclid.Segments

/-! # The largest Gram-Schmidt norm -/

public section

namespace QL.Euclid

open Module InnerProductSpace Submodule

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k l : ℕ} {b : Fin k → F} {r : ℝ}

theorem norm_gramSchmidtVector_le_maxGramSchmidtNorm (b : Fin k → F) (i) :
    ‖gramSchmidt ℝ b i‖ ≤ maxGramSchmidtNorm b :=
  le_ciSup (f := fun i => ‖gramSchmidt ℝ b i‖) (Finite.bddAbove_range _) i

theorem prod_norm_gramSchmidtVector_le (b : Fin k → F) : ∏ i, ‖gramSchmidt ℝ b i‖ ≤ maxGramSchmidtNorm b ^ k := by
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => norm_nonneg _) fun i _ => norm_gramSchmidtVector_le_maxGramSchmidtNorm b i

theorem maxGramSchmidtNorm_le (hr : 0 ≤ r) (h : ∀ i, ‖gramSchmidt ℝ b i‖ ≤ r) : maxGramSchmidtNorm b ≤ r :=
  Real.iSup_le h hr

@[sign] theorem maxGramSchmidtNorm_nonneg (b : Fin k → F) : 0 ≤ maxGramSchmidtNorm b :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem maxGramSchmidtNorm_le_iff (hr : 0 ≤ r) : maxGramSchmidtNorm b ≤ r ↔ ∀ i, ‖gramSchmidt ℝ b i‖ ≤ r :=
  ⟨fun h i => (norm_gramSchmidtVector_le_maxGramSchmidtNorm b i).trans h, maxGramSchmidtNorm_le hr⟩

theorem maxGramSchmidtNorm_pos (hb : LinearIndependent ℝ b) (hk : 1 ≤ k) : 0 < maxGramSchmidtNorm b :=
  (norm_pos_iff.2 (gramSchmidt_ne_zero ⟨0, hk⟩ hb)).trans_le (norm_gramSchmidtVector_le_maxGramSchmidtNorm b _)

theorem maxGramSchmidtNorm_comp_cast (b : Fin k → F) (e : l = k) :
    maxGramSchmidtNorm (b ∘ Fin.cast e) = maxGramSchmidtNorm b := by
  subst e
  rfl

theorem maxGramSchmidtNorm_le_of_norm_le (hr : 0 ≤ r) (le : ∀ i, ‖b i‖ ≤ r) : maxGramSchmidtNorm b ≤ r :=
  maxGramSchmidtNorm_le hr fun i => (norm_gramSchmidtVector_le b i).trans (le i)

theorem maxGramSchmidtNorm_comp_castLE (b : Fin k → F) (h : l ≤ k) :
    maxGramSchmidtNorm (b ∘ Fin.castLE h) ≤ maxGramSchmidtNorm b :=
  maxGramSchmidtNorm_le (maxGramSchmidtNorm_nonneg b) fun i =>
    gramSchmidtVector_castLE b h i ▸ norm_gramSchmidtVector_le_maxGramSchmidtNorm b _

theorem maxGramSchmidtNorm_snoc [FiniteDimensional ℝ F] (b : Fin k → F) (y : F) :
    maxGramSchmidtNorm (Fin.snoc b y : Fin (k + 1) → F) = max (maxGramSchmidtNorm b) ‖projAlong (Set.range b) y‖ := by
  rw [← gramSchmidtVector_snoc_last]
  refine le_antisymm (maxGramSchmidtNorm_le (le_max_of_le_left (maxGramSchmidtNorm_nonneg b)) fun i => ?_)
    (max_le ?_ (norm_gramSchmidtVector_le_maxGramSchmidtNorm ..))
  · induction i using Fin.lastCases with
    | last => exact le_max_right ..
    | cast i =>
      exact gramSchmidtVector_snoc_castSucc b y i ▸
        le_max_of_le_left (norm_gramSchmidtVector_le_maxGramSchmidtNorm b i)
  · exact maxGramSchmidtNorm_le (maxGramSchmidtNorm_nonneg _) fun i =>
      gramSchmidtVector_snoc_castSucc b y i ▸ norm_gramSchmidtVector_le_maxGramSchmidtNorm _ _

end QL.Euclid
