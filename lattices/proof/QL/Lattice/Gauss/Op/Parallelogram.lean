/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Gauss.Op.Basic
import QL.Algebra.Group.Residues

/-! # The parallelogram inequality for the Gaussian masses of cosets -/

public section

namespace QL

open Real Operator Euclid

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {L : Submodule ℤ V}
  {T : Op V}

/-- The parallelogram law; `ρ_{T/2}(z)` is the square root of `ρ_T(2z)`. -/
private theorem rhoOp_mul_rhoOp (hT : IsPositiveDefinite T) (z z' : V) :
    rhoOp T (z + z') * rhoOp T (z - z') = rhoOp ((1 / 2 : ℝ) • T) z * rhoOp ((1 / 2 : ℝ) • T) z' := by
  simp only [rhoOp, ← exp_add, inv_smul hT.isUnit (c := 1 / 2) (by norm_num), qf_smul]
  simp only [qf_eq, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  congr 1
  ring

/-- The product of two series with nonnegative terms. -/
private theorem hasSum_mul {ι κ : Type} {f : ι → ℝ} {g : κ → ℝ} {a b : ℝ} (hf : HasSum f a) (hg : HasSum g b)
    (hf' : 0 ≤ f) (hg' : 0 ≤ g) : HasSum (fun p : ι × κ => f p.1 * g p.2) (a * b) :=
  hf.mul hg (hf.summable.mul_of_nonneg hg.summable hf' hg')

private theorem hasSum_rhoOp_mul (h : IsDiscreteLattice L) (hT : IsPositiveDefinite T) (x y : V) :
    HasSum (fun p : L × L => rhoOp T (p.1 + x) * rhoOp T (p.2 + y)) (rhoOpCoset T L x * rhoOpCoset T L y) := by
  have sum (z : V) : HasSum (fun v : L => rhoOp T (v + z)) (rhoOpCoset T L z) := (summable_rhoOp h hT z).hasSum
  have nonneg (z : V) : 0 ≤ fun v : L => rhoOp T (v + z) := fun _ => (rhoOp_pos ..).le
  exact (hasSum_mul (sum x) (sum y) (nonneg x) (nonneg y) :)

/-- The sum of `√ρ_T(v + z)` over the class `q` of `L` modulo `2L`. -/
private noncomputable def classSum (T : Op V) (z : V) (q : ModN L 2) : ℝ :=
  rhoOpCoset ((1 / 2 : ℝ) • T) L ((1 / 2 : ℝ) • ((q.out : L) + z))

/-- The map `(v, w) ↦ (v + w, v - w)` is a bijection onto the pairs of points in one class modulo `2L`. -/
private theorem hasSum_classSum (h : IsDiscreteLattice L) (hT : IsPositiveDefinite T) (x y : V) :
    HasSum (fun q : ModN L 2 => classSum T (x + y) q * classSum T (x - y) q)
      (rhoOpCoset T L x * rhoOpCoset T L y) := by
  have : IsAddTorsionFree L := .of_isTorsionFree ℤ L
  have change_of_variables : Function.Bijective fun p : ModN L 2 × L × L =>
      (p.2.1 + p.2.2 + p.1.out, p.2.1 - p.2.2) := repsMod_out.sum_diff
  refine ((Equiv.ofBijective _ change_of_variables).hasSum_iff.2 (hasSum_rhoOp_mul h hT x y)).prod_fiberwise fun q => ?_
  refine (hasSum_rhoOp_mul h (hT.smul one_half_pos) _ _).congr_fun fun ⟨s, t⟩ => ?_
  rw [← rhoOp_mul_rhoOp hT]
  simp only [Function.comp_apply, Equiv.ofBijective_apply, Submodule.coe_add, Submodule.coe_sub]
  congr 2 <;> module

/-- [LRR26, Lemma 3.1], the inequality of Regev and Stephens-Davidowitz for an operator in place of the width; the
lattice has any rank. -/
theorem rhoOpCoset_sq_mul_sq_le (h : IsDiscreteLattice L) (hT : IsPositiveDefinite T) (x y : V) :
    rhoOpCoset T L x ^ 2 * rhoOpCoset T L y ^ 2 ≤
      rhoOpCoset T L 0 ^ 2 * rhoOpCoset T L (x + y) * rhoOpCoset T L (x - y) := by
  have : Fintype (ModN L 2) := .ofFinite _
  have product (x y : V) : rhoOpCoset T L x * rhoOpCoset T L y =
      ∑ q : ModN L 2, classSum T (x + y) q * classSum T (x - y) q :=
    (hasSum_classSum h hT x y).unique (hasSum_fintype _)
  have squares (z : V) : ∑ q : ModN L 2, classSum T z q ^ 2 = rhoOpCoset T L z * rhoOpCoset T L 0 := by
    simp only [product, add_zero, sub_zero, sq]
  calc rhoOpCoset T L x ^ 2 * rhoOpCoset T L y ^ 2
      = (∑ q : ModN L 2, classSum T (x + y) q * classSum T (x - y) q) ^ 2 := by rw [← mul_pow, product]
    _ ≤ (∑ q : ModN L 2, classSum T (x + y) q ^ 2) * ∑ q : ModN L 2, classSum T (x - y) q ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq ..
    _ = _ := by
        rw [squares, squares]
        ring

end QL
