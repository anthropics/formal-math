/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Cyclotomic
public import Mathlib.RingTheory.Trace.Defs
import QL.Algebra.Negacyclic.Embed
import QL.Algebra.Basis.Eigenvalue
public import QLStatement.Base.Lattice.Modules
public import QL.Algebra.RootsOfUnity

/-! # The embeddings of `K = ℚ[X]/(Xⁿ + 1)` into `ℂ`, the canonical embedding of `K_ℝ` -/

public section

namespace QL

open Negacyclic

variable {n : ℕ} {S : Type} [CommRing S] [Algebra S ℂ]

private theorem exists_primitive (hn : n ≠ 0) :
    ∃ ω : ℂ, IsPrimitiveRoot ω (2 * n) ∧ ∀ j, cycRoot n j = ω ^ (2 * j.1 + 1) :=
  ⟨_, Complex.isPrimitiveRoot_exp _ (by omega), fun j => by
    rw [cycRoot, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp⟩

theorem cycRoot_pow (j : Fin n) : cycRoot n j ^ n = -1 :=
  have ⟨_, hω, e⟩ := exists_primitive j.pos.ne'
  e j ▸ hω.odd_pow_pow j.pos j

/-- The `n` embeddings into `ℂ`. -/
noncomputable abbrev cycEmb (S : Type) [CommRing S] [Algebra S ℂ] (j : Fin n) : Negacyclic S n →ₐ[S] ℂ :=
  eval S (cycRoot_pow j)

theorem conj_cycRoot (j : Fin n) : starRingEnd ℂ (cycRoot n j) = (cycRoot n j)⁻¹ := by
  simp [cycRoot, ← Complex.exp_conj, ← Complex.exp_neg, neg_div, map_ofNat]

variable [NeZero n]

theorem cycRoot_injective : Function.Injective (cycRoot n) :=
  have ⟨_, hω, e⟩ := exists_primitive (NeZero.ne n)
  funext e ▸ hω.odd_pow_injective

theorem exists_cycRoot {z : ℂ} (hz : z ^ n = -1) : ∃ j, cycRoot n j = z := by
  obtain ⟨ω, hω, e⟩ := exists_primitive (NeZero.ne n)
  obtain ⟨i, hi, rfl⟩ := hω.eq_pow_of_pow_eq_one (ξ := z) (by rw [mul_comm, pow_mul, hz, neg_one_sq])
  obtain ⟨j, rfl | rfl⟩ := i.even_or_odd'
  · rw [← pow_mul, mul_right_comm, pow_mul, hω.pow_eq_one] at hz
    norm_num at hz
  · exact ⟨⟨j, by omega⟩, e _⟩

theorem sum_cycRoot (i l : Fin n) :
    ∑ j, cycRoot n j ^ (i : ℕ) * starRingEnd ℂ (cycRoot n j) ^ (l : ℕ) = if i = l then (n : ℂ) else 0 := by
  obtain ⟨ω, hω, e⟩ := exists_primitive (NeZero.ne n)
  simp only [conj_cycRoot]
  simpa only [e, Finset.sum_range, Fin.ext_iff] using hω.sum_odd_pow i.2 l.2

theorem cycEmb_conj (j : Fin n) (x : Negacyclic ℤ n) : cycEmb ℤ j (conjugate x) = starRingEnd ℂ (cycEmb ℤ j x) := by
  have inverse := congrArg (cycEmb ℤ j) (conjugate_zeta_mul (N := n))
  rw [map_mul, map_one, eval_zeta] at inverse
  rw [eq_sum x]
  simp [eq_inv_of_mul_eq_one_left inverse, conj_cycRoot]

/-- PAPER. For P01 Definition 13.4: `canon` extends the canonical embedding of `R`; its coordinate `j` is the embedding
that sends `ζ` to the root `cycRoot n j` of `X^n + 1`. -/
theorem exists_hom_canon_embed {n : ℕ} [NeZero n] (j : Fin n) :
    ∃ σ : Negacyclic ℤ n →+* ℂ, σ (zeta ℤ n) = cycRoot n j ∧ ∀ x, canon (embed x) j = σ x :=
  ⟨cycEmb ℤ j, eval_zeta (cycRoot_pow j), fun x => by simp [canon, eval_eq]⟩

/-- The norm induced by the canonical embedding is `√n` times the Euclidean norm of the vector of coefficients. -/
theorem norm_canon {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) : ‖canon x‖ = √n * ‖x‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (Complex.ofReal_injective ?_)
  rw [mul_pow, Real.sq_sqrt n.cast_nonneg, EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  push_cast
  simp only [← Complex.mul_conj', canon, map_sum, Finset.sum_mul_sum, map_mul, map_pow, Complex.conj_ofReal]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_congr rfl fun l _ => by
    rw [Finset.sum_congr rfl fun j _ => mul_mul_mul_comm .., ← Finset.mul_sum, sum_cycRoot]]
  simp [sq, mul_comm]

/-- PAPER. P01 Section 13.5, first lines: on vectors `y` over `R` the norm induced by the canonical embedding is
`√n ‖y‖`. -/
theorem sqrt_sum_norm_canon_sq {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] (y : ι → Negacyclic ℤ n) :
    √(∑ i, ‖canon (embed (y i))‖ ^ 2) = √n * ‖embedVec 1 y‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (embedVec 1 y)), ← Real.sqrt_mul n.cast_nonneg]
  simp [norm_canon, norm_embedVec_sq, mul_pow, Finset.mul_sum]

/-- The norm `Nm` is the product of the images under the `n` embeddings. -/
theorem norm_eq_prod_cycEmb (x : Negacyclic S n) : algebraMap S ℂ (Algebra.norm S x) = ∏ j, cycEmb S j x := by
  refine norm_eq_prod_of_indep (basis S n) rfl ?_ x
  simpa only [basis_apply, map_pow, eval_zeta] using!
    Matrix.linearIndependent_cols_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.2 cycRoot_injective)

/-- The `cycEmb ℚ j` are the embeddings of `K` into `ℂ`. -/
theorem bijective_cycEmb : Function.Bijective fun j : Fin n => (cycEmb ℚ j : Negacyclic ℚ n →+* ℂ) := by
  refine ⟨fun j l h => cycRoot_injective (by simpa using DFunLike.congr_fun h (zeta ℚ n)), fun φ => ?_⟩
  obtain ⟨j, e⟩ := exists_cycRoot (z := φ (zeta ℚ n)) (by rw [← map_pow, zeta_pow_card, map_neg, map_one])
  exact ⟨j, AdjoinRoot.ringHom_ext (Subsingleton.elim _ _) ((eval_zeta (cycRoot_pow _)).trans e)⟩

theorem card_embeddings : Nat.card (Negacyclic ℚ n →+* ℂ) = n :=
  (Nat.card_eq_of_bijective _ bijective_cycEmb).symm.trans (by simp)

/-- The canonical norm of `x ∈ K` is `√n` times the norm of the vector of coefficients. -/
theorem finsum_norm_sq (x : Negacyclic ℚ n) :
    ∑ᶠ φ : Negacyclic ℚ n →+* ℂ, ‖φ x‖ ^ 2 = n * ∑ j, (x.coefficients j : ℝ) ^ 2 := by
  have h := congrArg (· ^ 2) (norm_canon (WithLp.toLp 2 fun j => (x.coefficients j : ℝ)))
  simp only [mul_pow, Real.sq_sqrt n.cast_nonneg, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at h
  rw [← h, ← finsum_eq_of_bijective _ bijective_cycEmb fun _ => rfl, finsum_eq_sum_of_fintype]
  simp [canon, Negacyclic.eval_eq, Rat.smul_def (K := ℂ)]

end QL
