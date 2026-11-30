/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.LinAlg.Tensor.Two
import QL.P01.Form.Orbit
import QL.Tactic.Num.Sign
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import QLStatement.P01.Lemmas.Descent.Chart

/-! # Norms of tensors and Lemma 21.8

A tensor is a vector `σ : ι × κ → ℂ`, read as the matrix `Matrix.ofPairs σ`. Its rank, trace norm and operator norm
come from Mathlib's singular values of that matrix, and its Frobenius norm is the length `len σ`. -/

public section

/-! ## Norms of tensors (Section 21.2, up to (21.1); proof of Proposition 21.7, Step 2) -/

namespace QL.Square

open Matrix
open scoped Kronecker

variable {ι κ P : Type} [Fintype ι] [Fintype κ] [DecidableEq P]

@[sign] theorem len_nonneg (x : ι → ℂ) : 0 ≤ len x := norm_nonneg _

theorem len_sq (x : ι → ℂ) : len x ^ 2 = ∑ i, ‖x i‖ ^ 2 := EuclideanSpace.norm_sq_eq _

theorem inn_eq_inner (x y : ι → ℂ) :
    inn x y = inner ℂ (WithLp.toLp 2 y : EuclideanSpace ℂ ι) (WithLp.toLp 2 x) :=
  (EuclideanSpace.inner_toLp_toLp y x).symm

theorem inn_self (x : ι → ℂ) : inn x x = ((len x ^ 2 : ℝ) : ℂ) := by
  rw [inn_eq_inner, inner_self_eq_norm_sq_to_K, len]; norm_cast

theorem len_eq_of_inn {x : ι → ℂ} {y : κ → ℂ} (h : inn x x = inn y y) : len x = len y :=
  (pow_left_inj₀ (len_nonneg x) (len_nonneg y) two_ne_zero).1 (by rwa [inn_self, inn_self, Complex.ofReal_inj] at h)

@[simp] theorem len_zero : len (0 : ι → ℂ) = 0 := by simp [len]

@[simp] theorem len_eq_zero {x : ι → ℂ} : len x = 0 ↔ x = 0 := by simp [len]

@[simp] theorem len_star (x : ι → ℂ) : len (star x) = len x := len_eq_of_inn (by simp [inn, dotProduct_comm])

@[simp] theorem len_smul (c : ℂ) (x : ι → ℂ) : len (c • x) = ‖c‖ * len x := by
  simp [len, norm_smul]

theorem inn_tensorOfTwo (x x' : ι → ℂ) (y y' : κ → ℂ) : inn (tensorOfTwo x y) (tensorOfTwo x' y') = inn x x' * inn y
    y' := by
  rw [inn, show star (tensorOfTwo x' y') = tensorOfTwo (star x') (star y') from funext fun _ => star_mul' ..,
    tensorOfTwo_dotProduct]
  rfl

theorem star_inn (x y : ι → ℂ) : star (inn x y) = inn y x := by
  simp [inn, dotProduct, mul_comm]

theorem inn_add_right (x y y' : ι → ℂ) : inn x (y + y') = inn x y + inn x y' := by simp [inn]

theorem inn_smul_left (c : ℂ) (x y : ι → ℂ) : inn (c • x) y = c * inn x y := by simp [inn]

theorem inn_smul_right (c : ℂ) (x y : ι → ℂ) : inn x (c • y) = star c * inn x y := by simp [inn]

theorem inn_sum_left {α : Type*} (s : Finset α) (x : α → ι → ℂ) (y : ι → ℂ) :
    inn (∑ a ∈ s, x a) y = ∑ a ∈ s, inn (x a) y := sum_dotProduct ..

theorem inn_sum_right {α : Type*} (s : Finset α) (x : ι → ℂ) (y : α → ι → ℂ) :
    inn x (∑ a ∈ s, y a) = ∑ a ∈ s, inn x (y a) := by
  rw [inn, star_sum, dotProduct_sum]; rfl

theorem inn_mulVec (A : Matrix ι κ ℂ) (x : κ → ℂ) (y : ι → ℂ) : inn (A *ᵥ x) y = inn x (Aᴴ *ᵥ y) := by
  rw [inn, inn, star_mulVec, conjTranspose_conjTranspose, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]

/-- A unitary matrix keeps inner products. -/
theorem inn_mulVec_unitary [DecidableEq ι] {γ : Matrix ι ι ℂ} (hγ : γ ∈ unitaryGroup ι ℂ) (x y : ι → ℂ) :
    inn (γ *ᵥ x) (γ *ᵥ y) = inn x y := by
  rw [inn_mulVec, mulVec_mulVec, ← star_eq_conjTranspose, (mem_unitaryGroup_iff').1 hγ, one_mulVec]

/-- An orthogonal projection does not increase lengths. -/
theorem len_mulVec_le_of_proj {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hAA : A * A = A) (x : ι → ℂ) :
    len (A *ᵥ x) ≤ len x := by
  have h : ‖inn x (A *ᵥ x)‖ ≤ len (A *ᵥ x) * len x := inn_eq_inner x _ ▸ norm_inner_le_norm _ _
  have e := inn_mulVec A x (A *ᵥ x)
  rw [hA.eq, mulVec_mulVec, hAA, inn_self] at e
  rw [← e, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h
  nlinarith [len_nonneg x, len_nonneg (A *ᵥ x)]

variable {σ : ι × κ → ℂ} {s : P → ℝ} {a : P → ι → ℂ} {b : P → κ → ℂ}

theorem Orthon.len_eq (h : Orthon a) (i : P) : len (a i) = 1 :=
  (pow_eq_one_iff_of_nonneg (len_nonneg _) two_ne_zero).1 <| by
    simpa only [inn_self, ite_true, Complex.ofReal_eq_one] using h i i

variable [Fintype P]

/-- Pythagoras' theorem for an orthonormal family. -/
theorem Orthon.len_sq_sum (h : Orthon a) (c : P → ℂ) : len (∑ i, c i • a i) ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp [← inn_self, inn_sum_left, inn_sum_right, inn_smul_left, inn_smul_right, h _ _, Complex.conj_mul',
    -Complex.ofReal_pow]
  norm_cast

/-- Bessel's inequality. -/
theorem Orthon.sum_norm_inn_sq_le (h : Orthon a) (x : ι → ℂ) : ∑ i, ‖inn x (a i)‖ ^ 2 ≤ len x ^ 2 := by
  simp only [inn_eq_inner]
  exact (orthonormal_iff_ite.2 fun i j => by rw [← inn_eq_inner, h]; simp only [eq_comm]).sum_inner_products_le _

attribute [sign] IsSVD

namespace IsSVD

variable (h : IsSVD σ s a b)
include h

theorem swap : IsSVD (σ ∘ Prod.swap) s b a :=
  ⟨h.pos, h.right, h.left, funext fun p => by simp [h.eq, tensorOfTwo_apply, mul_comm]⟩

theorem mulVec (y : κ → ℂ) : Matrix.ofPairs σ *ᵥ y = ∑ i, (s i * inn (b i) (star y)) • a i := by
  ext k
  simp [h.eq, Matrix.mulVec, dotProduct, tensorOfTwo_apply, inn, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_comm (γ := κ), mul_assoc, mul_comm (a _ k)]

theorem mulVec_star (i : P) : Matrix.ofPairs σ *ᵥ star (b i) = (s i : ℂ) • a i := by
  simp [h.mulVec, h.right _ _, ite_smul]

/-- The square of the Frobenius norm is the sum of the squares of the numbers of a decomposition. -/
theorem len_sq : len σ ^ 2 = ∑ i, s i ^ 2 := by
  rw [h.eq, Orthon.len_sq_sum fun i j => by rw [inn_tensorOfTwo, h.left, h.right]; split_ifs <;> simp]
  simp

variable {X : Submodule ℂ (ι → ℂ)} {Y : Submodule ℂ (κ → ℂ)}

theorem left_mem (hσ : σ ∈ tensorSpan X Y) (i : P) : a i ∈ X := by
  rw [← X.smul_mem_iff (s := (s i : ℂ)) (mod_cast (h.pos i).ne'), ← h.mulVec_star]
  exact ofPairs_mulVec_mem hσ _

theorem right_mem (hσ : σ ∈ tensorSpan X Y) (i : P) : b i ∈ Y := h.swap.left_mem (swap_mem_tensorSpan hσ) i

/-- The matrix of `σ` stretches lengths by at most `c` exactly if `c` bounds the numbers of a decomposition. -/
theorem len_mulVec_le_iff {c : ℝ} (hc : 0 ≤ c) : (∀ y, len (Matrix.ofPairs σ *ᵥ y) ≤ c * len y) ↔ ∀ i, s i ≤ c := by
  refine ⟨fun hσ i => ?_, fun hσ y => ?_⟩
  · simpa [h.mulVec_star, h.left.len_eq, h.right.len_eq, abs_of_pos (h.pos i), -Complex.coe_smul] using hσ (star (b i))
  refine (pow_le_pow_iff_left₀ (len_nonneg _) (mul_nonneg hc (len_nonneg _)) two_ne_zero).1 ?_
  rw [h.mulVec, h.left.len_sq_sum, mul_pow, ← len_star y]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.right.sum_norm_inn_sq_le _) (sq_nonneg c))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, mul_pow, ← star_inn, norm_star, Complex.norm_real, Real.norm_of_nonneg (h.pos i).le]
  gcongr
  exact hσ i

end IsSVD

variable [DecidableEq κ]

theorem sing_nonneg (σ : ι × κ → ℂ) (i : ℕ) : 0 ≤ sing σ i := LinearMap.singularValues_nonneg _ i

theorem sing_antitone (σ : ι × κ → ℂ) : Antitone (sing σ) := LinearMap.singularValues_antitone _

private theorem finrank_range (σ : ι × κ → ℂ) :
    Module.finrank ℂ (LinearMap.range (toEuclideanLin (Matrix.ofPairs σ))) = (Matrix.ofPairs σ).rank := by
  rw [toEuclideanLin_eq_toLin_orthonormal, ← rank_eq_finrank_range_toLin]

theorem sing_pos_iff {σ : ι × κ → ℂ} {i : ℕ} : 0 < sing σ i ↔ i < (Matrix.ofPairs σ).rank := by
  rw [← finrank_range]; exact LinearMap.singularValues_pos_iff_lt_finrank_range _

theorem sing_eq_zero_iff {σ : ι × κ → ℂ} {i : ℕ} : sing σ i = 0 ↔ (Matrix.ofPairs σ).rank ≤ i := by
  rw [← finrank_range]; exact LinearMap.singularValues_eq_zero_iff_le_finrank_range _

theorem opNorm_nonneg (σ : ι × κ → ℂ) : 0 ≤ opNorm σ := sing_nonneg σ 0

/-- An orthonormal basis of the right factor whose images are orthogonal, with the singular values as lengths. -/
private theorem exists_basis (σ : ι × κ → ℂ) : ∃ e : Fin (Fintype.card κ) → κ → ℂ,
    Orthon e ∧ (∀ y, y = ∑ i, inn y (e i) • e i) ∧
    ∀ i j, inn (Matrix.ofPairs σ *ᵥ e i) (Matrix.ofPairs σ *ᵥ e j) = if i = j then (sing σ i : ℂ) ^ 2 else 0 := by
  set T := toEuclideanLin (Matrix.ofPairs σ)
  have hn : Module.finrank ℂ (EuclideanSpace ℂ κ) = Fintype.card κ := finrank_euclideanSpace
  set e := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  have he : ∀ i j, inner ℂ (e j) (e i) = if i = j then 1 else 0 := fun i j => by
    rw [orthonormal_iff_ite.1 e.orthonormal]; simp only [eq_comm]
  refine ⟨fun i => (e i).ofLp, fun i j => by rw [inn_eq_inner]; exact he i j, fun y => ?_, fun i j => ?_⟩
  · have := congrArg WithLp.ofLp (e.sum_repr' (WithLp.toLp 2 y))
    simpa [inn_eq_inner] using this.symm
  · have h1 : (LinearMap.adjoint T) (T (e i)) = ((sing σ i : ℂ) ^ 2) • e i := by
      have := T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn i
      rw [← T.sq_singularValues_fin hn i] at this
      exact this.trans (by simp [sing, e, T])
    rw [inn_eq_inner]
    change inner ℂ (T (e j)) (T (e i)) = _
    rw [← LinearMap.adjoint_inner_right, h1, inner_smul_right, he]
    simp

/-- PAPER. Section 21.2: every tensor has a singular value decomposition. Its numbers are the singular values of the
matrix of the tensor, and the number of terms is the rank. -/
theorem exists_svd (σ : ι × κ → ℂ) :
    ∃ (a : Fin (Matrix.ofPairs σ).rank → ι → ℂ) (b : Fin (Matrix.ofPairs σ).rank → κ → ℂ),
    IsSVD σ (fun i => sing σ i.1) a b := by
  obtain ⟨e, he, hrepr, hT⟩ := exists_basis σ
  have hr : (Matrix.ofPairs σ).rank ≤ Fintype.card κ := rank_le_card_width _
  have hs : ∀ i : Fin (Matrix.ofPairs σ).rank, (sing σ i : ℂ) ≠ 0 := fun i => mod_cast (sing_pos_iff.2 i.2).ne'
  have h0 : ∀ i : Fin (Fintype.card κ), (Matrix.ofPairs σ).rank ≤ i → Matrix.ofPairs σ *ᵥ e i = 0 := fun i hi => by
    have := hT i i
    rw [inn_self, sing_eq_zero_iff.2 hi] at this
    simpa using this
  refine ⟨fun i => (sing σ i : ℂ)⁻¹ • Matrix.ofPairs σ *ᵥ e (i.castLE hr), fun i => star (e (i.castLE hr)),
    fun i => sing_pos_iff.2 i.2, fun i j => ?_, fun i j => ?_, funext fun p => ?_⟩
  · rw [inn_smul_left, inn_smul_right, hT]
    by_cases hij : i = j
    · subst hij
      have := hs i
      simp
      field_simp
    · simp [hij]
  · have := he (j.castLE hr) (i.castLE hr)
    simp only [Fin.castLE_inj, eq_comm (a := j)] at this
    rw [← this, inn, inn, star_star, dotProduct_comm]
  · have h1 : σ p = ∑ i, (Matrix.ofPairs σ *ᵥ e i) p.1 * star (e i p.2) := by
      have := congrArg (fun y => (Matrix.ofPairs σ *ᵥ y) p.1) (hrepr (Pi.single p.2 1))
      simpa [mulVec_sum, mulVec_smul, inn, ofPairs_apply, mul_comm] using this
    rw [h1, Finset.sum_apply]
    symm
    refine Finset.sum_of_injOn (Fin.castLE hr) (Fin.castLE_injective hr).injOn (by simp) (fun i _ hi => ?_)
      fun i _ => ?_
    · rw [h0 i (not_lt.1 fun h => hi ⟨⟨i, h⟩, by simp, rfl⟩)]; simp
    · have := hs i
      simp [tensorOfTwo_apply]
      field_simp

theorem nucNorm_eq_sum (σ : ι × κ → ℂ) : nucNorm σ = ∑ i : Fin (Matrix.ofPairs σ).rank, sing σ i := by
  rw [Fin.sum_univ_eq_sum_range (sing σ), ← finrank_range, ← LinearMap.support_singularValues]; rfl

@[sign] theorem nucNorm_nonneg (σ : ι × κ → ℂ) : 0 ≤ nucNorm σ :=
  Finset.sum_nonneg fun i _ => sing_nonneg σ i

/-- The operator norm is the largest number of any singular value decomposition. -/
theorem IsSVD.opNorm_le_iff (h : IsSVD σ s a b) {c : ℝ} (hc : 0 ≤ c) : opNorm σ ≤ c ↔ ∀ i, s i ≤ c := by
  obtain ⟨a', b', h'⟩ := exists_svd σ
  rw [← h.len_mulVec_le_iff hc, h'.len_mulVec_le_iff hc]
  refine ⟨fun hσ i => (sing_antitone σ (Nat.zero_le _)).trans hσ, fun hσ => ?_⟩
  obtain hr | hr := (Matrix.ofPairs σ).rank.eq_zero_or_pos
  exacts [(sing_eq_zero_iff.2 hr.le).trans_le hc, hσ ⟨0, hr⟩]

/-- The operator norm is at most `c` exactly if the matrix of `σ` stretches lengths by at most `c`. -/
theorem opNorm_le_iff {c : ℝ} (hc : 0 ≤ c) : opNorm σ ≤ c ↔ ∀ y, len (Matrix.ofPairs σ *ᵥ y) ≤ c * len y :=
  let ⟨_, _, h⟩ := exists_svd σ
  (h.opNorm_le_iff hc).trans (h.len_mulVec_le_iff hc).symm

/-- PAPER. (21.1). -/
theorem tensor_norms (σ : ι × κ → ℂ) :
    nucNorm σ ^ 2 ≤ (Matrix.ofPairs σ).rank * len σ ^ 2 ∧ len σ ^ 2 ≤ (Matrix.ofPairs σ).rank * opNorm σ ^ 2 := by
  obtain ⟨a, b, h⟩ := exists_svd σ
  rw [h.len_sq, nucNorm_eq_sum]
  constructor
  · simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin (Matrix.ofPairs σ).rank => sing σ i)
  · simpa using Finset.sum_le_card_nsmul Finset.univ (fun i : Fin (Matrix.ofPairs σ).rank =>
      sing σ i ^ 2) (opNorm σ ^ 2)
      fun i _ => pow_le_pow_left₀ (sing_nonneg σ i) (sing_antitone σ (Nat.zero_le _)) 2

/-- Proof of 21.7, Step 2: a nonempty sum `∑ ± a_p ⊗ b_p` with two orthonormal families has operator norm one. -/
theorem opNorm_sum_sign [Nonempty P] {ε : P → ℤ} (hε : ∀ p, ε p ^ 2 = 1) (ha : Orthon a) (hb : Orthon b) :
    opNorm (∑ p, (ε p : ℂ) • tensorOfTwo (a p) (b p)) = 1 := by
  have h : IsSVD (∑ p, (ε p : ℂ) • tensorOfTwo (a p) (b p)) 1 (fun p => (ε p : ℂ) • a p) b := by
    refine ⟨fun _ => one_pos, fun p q => ?_, hb, funext fun x => by simp [tensorOfTwo_apply]⟩
    rw [inn_smul_left, inn_smul_right, ha]
    split_ifs with e
    · rw [e, mul_one, star_intCast, ← Int.cast_mul, ← sq, hε, Int.cast_one]
    · simp
  exact le_antisymm ((h.opNorm_le_iff zero_le_one).2 fun _ => le_rfl)
    ((h.opNorm_le_iff (opNorm_nonneg _)).1 le_rfl (Classical.arbitrary P))

/-- Proof of 21.7, Step 2: the operator norm is multiplicative for tensor products. The bases of the two factors of
the product are numbered by `e` and `e'`. -/
theorem opNorm_prod {I : Type} [Fintype I] [DecidableEq I] {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (Y i)] (e : (∀ i, X i) ≃ ι) (e' : (∀ i, Y i) ≃ κ) (τ : ∀ i, X i × Y i → ℂ) :
    opNorm (fun x : ι × κ => ∏ i, τ i (e.symm x.1 i, e'.symm x.2 i)) = ∏ i, opNorm (τ i) := by
  choose a b h using fun i => exists_svd (τ i)
  have on {Z : I → Type} [∀ i, Fintype (Z i)] {ζ : Type} [Fintype ζ] (e : (∀ i, Z i) ≃ ζ)
      {a : ∀ i, Fin (Matrix.ofPairs (τ i)).rank → Z i → ℂ} (ha : ∀ i, Orthon (a i)) :
      Orthon fun (p : ∀ i, Fin (Matrix.ofPairs (τ i)).rank) x => ∏ i, a i (p i) (e.symm x i) := fun p q => by
    have : ∏ i, inn (a i (p i)) (a i (q i)) = if p = q then 1 else 0 := by
      simp [ha _ _ _, Finset.prod_ite_zero, funext_iff]
    rw [← this]
    simp only [inn, dotProduct, ← e.sum_comp, Equiv.symm_apply_apply, Fintype.prod_sum, Finset.prod_mul_distrib,
      Pi.star_apply, star_prod]
  have H : IsSVD (fun x : ι × κ => ∏ i, τ i (e.symm x.1 i, e'.symm x.2 i))
      (fun p : ∀ i, Fin (Matrix.ofPairs (τ i)).rank => ∏ i, sing (τ i) (p i)) _ _ :=
    ⟨fun p => Finset.prod_pos fun i _ => (h i).pos _, on e fun i => (h i).left, on e' fun i => (h i).right,
      funext fun x => by
        rw [Finset.prod_congr rfl fun i _ => congrFun (h i).eq _]
        simp [tensorOfTwo_apply, Fintype.prod_sum, Finset.prod_mul_distrib]⟩
  refine le_antisymm ((H.opNorm_le_iff (Finset.prod_nonneg fun i _ => opNorm_nonneg _)).2 fun p =>
    Finset.prod_le_prod₀ (fun i _ => sing_nonneg _ _) fun i _ => sing_antitone _ (Nat.zero_le _)) ?_
  by_cases h0 : ∀ i, 0 < (Matrix.ofPairs (τ i)).rank
  · exact (H.opNorm_le_iff (opNorm_nonneg _)).1 le_rfl fun i => ⟨0, h0 i⟩
  · obtain ⟨i, hi⟩ := not_forall.1 h0
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (sing_eq_zero_iff.2 (not_lt.1 hi))).trans_le (opNorm_nonneg _)

/-- Proof of 21.7, Step 2: a tensor product of two orthogonal projections does not increase the operator norm. -/
theorem opNorm_kronecker_mulVec_le {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.IsHermitian) (hAA : A * A = A)
    (hB : B.IsHermitian) (hBB : B * B = B) (σ : ι × κ → ℂ) : opNorm ((A ⊗ₖ B) *ᵥ σ) ≤ opNorm σ :=
  (opNorm_le_iff (opNorm_nonneg σ)).2 fun y => by
    rw [ofPairs_kronecker_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact (len_mulVec_le_of_proj hA hAA _).trans
      (((opNorm_le_iff (opNorm_nonneg σ)).1 le_rfl _).trans (mul_le_mul_of_nonneg_left
      (len_mulVec_le_of_proj hB.transpose (by rw [← transpose_mul, hBB]) y) (opNorm_nonneg σ)))

end QL.Square

/-! ## Finite subsets of an orbit (Lemma 21.8) -/

namespace QL.Square

open Matrix Module MeasureTheory
open scoped Matrix.Norms.Elementwise

section Caratheodory

variable {G W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Carathéodory's theorem for the values of a function in a subspace `S`. -/
private theorem exists_comb_of_mem_convexHull {f : G → W} {S : Submodule ℝ W} (hS : ∀ γ, f γ ∈ S) {m : W}
    (hm : m ∈ convexHull ℝ (Set.range f)) :
    ∃ n ≤ finrank ℝ S + 1, ∃ (x : Fin n → ℝ) (g : Fin n → G), (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1 ∧
      ∑ k, x k • f (g k) = m := by
  obtain ⟨ι, _, z, w, hz, hind, hw, hw1, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hm
  choose g hg using fun i => hz ⟨i, rfl⟩
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, hind.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_mono ?_)), w ∘ e, g ∘ e,
    fun k => (hw _).le, (e.sum_comp w).trans hw1, ?_⟩
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact S.sub_mem (hg i ▸ hS _) (hg j ▸ hS _)
  · simpa [hg] using e.sum_comp fun i => w i • z i

/-- The convex hull of a compact set in a space of finite dimension is compact. -/
private theorem isCompact_convexHull_range [TopologicalSpace G] [CompactSpace G] {f : G → W} (hf : Continuous f) :
    IsCompact (convexHull ℝ (Set.range f)) := by
  have h : convexHull ℝ (Set.range f) = ⋃ n ∈ Set.Iic (finrank ℝ (⊤ : Submodule ℝ W) + 1),
      (fun q : (Fin n → ℝ) × (Fin n → G) => ∑ k, q.1 k • f (q.2 k)) ''
        ((Set.Icc 0 1 ∩ {x | ∑ k, x k = 1}) ×ˢ Set.univ) := by
    ext m
    simp only [Set.mem_iUnion]
    constructor
    · intro hm
      obtain ⟨n, hn, x, g, hx, hx1, h⟩ := exists_comb_of_mem_convexHull (S := ⊤) (fun _ => trivial) hm
      refine ⟨n, hn, (x, g), ⟨⟨⟨hx, fun k => ?_⟩, hx1⟩, trivial⟩, h⟩
      exact (Finset.single_le_sum (fun k _ => hx k) (Finset.mem_univ k)).trans hx1.le
    · rintro ⟨n, -, q, ⟨⟨⟨hx, -⟩, hx1⟩, -⟩, rfl⟩
      exact mem_convexHull_of_exists_fintype q.1 _ hx hx1 (fun k => ⟨_, rfl⟩) rfl
  rw [h]
  refine (Set.finite_Iic _).isCompact_biUnion fun n _ => IsCompact.image ?_ (by fun_prop)
  exact (isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)).prod isCompact_univ

/-- The mean of `f` is a convex combination of at most `dim S + 1` values of `f`. -/
private theorem exists_comb_eq_integral [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] {f : G → W} (hf : Continuous f) {S : Submodule ℝ W} (hS : ∀ γ, f γ ∈ S) :
    ∃ n ≤ finrank ℝ S + 1, ∃ (x : Fin n → ℝ) (g : Fin n → G), (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1 ∧
      ∑ k, x k • f (g k) = ∫ γ, f γ ∂μ :=
  exists_comb_of_mem_convexHull hS <| (convex_convexHull ℝ _).integral_mem (isCompact_convexHull_range hf).isClosed
    (.of_forall fun γ => subset_convexHull ℝ _ ⟨γ, rfl⟩) (hf.integrable_of_hasCompactSupport (.of_compactSpace f))

end Caratheodory

variable {G : Type} [Group G] [TopologicalSpace G] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {ρ : G →* Matrix ι ι ℂ} {ρ' : G →* Matrix κ κ ℂ} {X : Submodule ℂ (ι → ℂ)} {X' : Submodule ℂ (κ → ℂ)}

/-- The Hermitian operator `⟨·, x⟩ x`. -/
private def proj (x : ι → ℂ) : Matrix ι ι ℂ := vecMulVec x (star x)

omit [DecidableEq ι] in
private theorem proj_mulVec (x y : ι → ℂ) : proj x *ᵥ y = inn y x • x := by
  simp [proj, inn, vecMulVec_mulVec, dotProduct_comm]

omit [DecidableEq ι] in
/-- The Hermitian operators on `X` form a real space of dimension at most `(dim X)²`. -/
private theorem exists_herm (X : Submodule ℂ (ι → ℂ)) :
    ∃ S : Submodule ℝ (Matrix ι ι ℂ), finrank ℝ S ≤ finrank ℂ X ^ 2 ∧ ∀ x ∈ X, proj x ∈ S := by
  let b := finBasis ℂ X
  let E : Fin (finrank ℂ X) × Fin (finrank ℂ X) → Matrix ι ι ℂ := fun q => vecMulVec (b q.1).1 (star (b q.2).1)
  refine ⟨.span ℝ (.range fun q => (1 + Complex.I) • E q + (1 - Complex.I) • E q.swap),
    (finrank_range_le_card _).trans (by simp [sq]), fun x hx => ?_⟩
  let c := b.repr ⟨x, hx⟩
  let r := fun q : Fin (finrank ℂ X) × Fin (finrank ℂ X) =>
    ((c q.1 * star (c q.2)).re + (c q.1 * star (c q.2)).im) / 2
  have hx' : x = ∑ k, c k • (b k).1 := by
    simpa [-Basis.sum_repr] using congrArg Subtype.val (b.sum_repr ⟨x, hx⟩).symm
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨r, ?_⟩
  simp only [smul_add, Finset.sum_add_distrib]
  rw [← (Equiv.prodComm _ _).sum_comp fun q => r q • (1 - Complex.I) • E q.swap, ← Finset.sum_add_distrib]
  calc _ = ∑ q, (c q.1 * star (c q.2)) • E q := Finset.sum_congr rfl fun q _ => by
        rw [← smul_assoc, ← smul_assoc, Equiv.prodComm_apply, Prod.swap_swap, ← add_smul]
        congr 1
        apply Complex.ext <;> simp [r] <;> ring
    _ = _ := by
      ext i j
      conv_rhs => rw [hx']
      simp [proj, E, Matrix.sum_apply, vecMulVec_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [IsTopologicalGroup G] [CompactSpace G]

/-- By Schur's lemma the mean of the operators `∑ s_i ⟨·, γ c_i⟩ γ c_i` is a scalar, found from the trace. -/
private theorem integral_proj [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (hX : IsIrredUnitary ρ X) {I : Type} [Fintype I] (s : I → ℝ) {c : I → ι → ℂ}
    (hc : ∀ i, c i ∈ X) (hc1 : ∀ i, len (c i) = 1) {y : ι → ℂ} (hy : y ∈ X) :
    (∫ γ, ∑ i, s i • proj (ρ γ *ᵥ c i) ∂μ) *ᵥ y = ((∑ i, s i : ℝ) / finrank ℂ X : ℂ) • y := by
  have inv (γ) : ρ γ⁻¹ = (ρ γ)ᴴ := left_inv_eq_right_inv (by simp [← map_mul]) (hX.unitary γ).2
  have one (i) : c i ⬝ᵥ star (c i) = 1 := (inn_self _).trans (by simp [hc1])
  convert hX.integral_conj_mulVec μ (M := ∑ i, s i • proj (c i)) (fun v => ?_) hy using 4 with γ
  · simp [proj, inv, Matrix.mul_sum, Matrix.sum_mul, mul_vecMulVec, vecMulVec_mul, star_mulVec]
  · simp [proj, trace_sum, trace_vecMulVec, one]
  · simp only [sum_mulVec, smul_mulVec, proj_mulVec]
    exact X.sum_mem fun i _ => X.smul_of_tower_mem _ (X.smul_mem _ (hc i))

/-- The first half of the proof of Lemma 21.8: the three means are a convex combination over few elements. -/
private theorem exists_comb (hX : IsIrredUnitary ρ X) (hX' : IsIrredUnitary ρ' X') {p : κ → ℂ} (hp : p ∈ X')
    (hp1 : len p = 1) {I : Type} [Fintype I] (s : I → ℝ) {a b : I → ι → ℂ} (ha : ∀ i, a i ∈ X) (hb : ∀ i, b i ∈ X)
    (ha1 : ∀ i, len (a i) = 1) (hb1 : ∀ i, len (b i) = 1) :
    ∃ n ≤ finrank ℂ X' ^ 2 + 2 * finrank ℂ X ^ 2 + 1, ∃ (x : Fin n → ℝ) (g : Fin n → G), (∀ k, 0 ≤ x k) ∧
      ∑ k, x k = 1 ∧
      (∀ z ∈ X', ∑ k, (x k * inn z (ρ' (g k) *ᵥ p)) • ρ' (g k) *ᵥ p = (1 / finrank ℂ X' : ℂ) • z) ∧
      ∀ c ∈ [a, b], ∀ y ∈ X, ∑ q : Fin n × I, x q.1 * s q.2 * ‖inn y (ρ (g q.1) *ᵥ c q.2)‖ ^ 2 =
        (∑ i, s i) / finrank ℂ X * len y ^ 2 := by
  borelize G
  obtain ⟨μ, _, _⟩ := exists_invariant_prob G
  obtain ⟨S, hS, hpS⟩ := exists_herm X
  obtain ⟨S', hS', hpS'⟩ := exists_herm X'
  have hm (γ) {c : I → ι → ℂ} (hc : ∀ i, c i ∈ X) : ∑ i, s i • proj (ρ γ *ᵥ c i) ∈ S :=
    S.sum_mem fun i _ => S.smul_mem _ (hpS _ (hX.invariant γ _ (hc i)))
  have := hX.continuous
  have := hX'.continuous
  let f (γ : G) := (proj (ρ' γ *ᵥ p), ∑ i, s i • proj (ρ γ *ᵥ a i), ∑ i, s i • proj (ρ γ *ᵥ b i))
  have hf : Continuous f := by unfold f proj; fun_prop
  have : FiniteDimensional ℝ (Matrix κ κ ℂ) := inferInstance
  have : FiniteDimensional ℝ (Matrix ι ι ℂ) := inferInstance
  obtain ⟨n, hn, x, g, hx, hx1, h⟩ := exists_comb_eq_integral μ hf (S := S'.prod (S.prod S))
    fun γ => ⟨hpS' _ (hX'.invariant γ _ hp), hm γ ha, hm γ hb⟩
  have key {c : I → ι → ℂ} (hc : ∀ i, c i ∈ X) (hc1 : ∀ i, len (c i) = 1) (L : _ →ₗ[ℝ] Matrix ι ι ℂ)
      (hL : ∀ γ, L (f γ) = ∑ i, s i • proj (ρ γ *ᵥ c i)) (y) (hy : y ∈ X) :
      ∑ q : Fin n × I, x q.1 * s q.2 * ‖inn y (ρ (g q.1) *ᵥ c q.2)‖ ^ 2 = (∑ i, s i) / finrank ℂ X * len y ^ 2 := by
    have e := congrArg (inn · y) (integral_proj μ hX s hc hc1 hy)
    simp only [← hL, ← map_mean μ L hf, ← h, map_sum, map_smul] at e
    have sq (v) : inn y v * inn v y = (‖inn y v‖ ^ 2 : ℝ) := by simp [← star_inn y v, Complex.mul_conj']
    simp only [hL, sum_mulVec, smul_mulVec, proj_mulVec, ← Complex.coe_smul, inn_sum_left, inn_smul_left, sq,
      inn_self] at e
    simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
    exact_mod_cast e
  refine ⟨n, hn.trans ?_, x, g, hx, hx1, fun z hz => ?_, List.forall_mem_cons.2 ⟨key ha ha1 (.fst .. ∘ₗ .snd ..)
    fun _ => rfl, List.forall_mem_singleton.2 (key hb hb1 (.snd .. ∘ₗ .snd ..) fun _ => rfl)⟩⟩
  · rw [(Submodule.prodEquiv _ _).finrank_eq, finrank_prod, (Submodule.prodEquiv _ _).finrank_eq, finrank_prod]
    omega
  · have e := (congrArg Prod.fst h).trans (map_mean μ (.fst ℝ _ _) hf)
    simpa [f, Prod.fst_sum, ← show _ = ∫ γ, proj (ρ' γ *ᵥ p) ∂μ from e, sum_mulVec, smul_mulVec, proj_mulVec, mul_smul]
      using integral_proj μ hX' (fun _ : Unit => 1) (fun _ => hp) (fun _ => hp1) hz

/-- The second half of the proof of Lemma 21.8; `b` bounds the `|u(γ p)|`, `γ ∈ 𝒩`. -/
private theorem exists_finset_orbit (hX : IsIrredUnitary ρ X) (hX' : IsIrredUnitary ρ' X') (A : Matrix κ (ι × ι) ℂ)
    (hA : ∀ x ∈ X, ∀ y ∈ X, A *ᵥ tensorOfTwo x y ∈ X')
    (hAρ : ∀ γ, ∀ x ∈ X, ∀ y ∈ X, A *ᵥ tensorOfTwo (ρ γ *ᵥ x) (ρ γ *ᵥ y) = ρ' γ *ᵥ A *ᵥ tensorOfTwo x y)
    {p : κ → ℂ} (hp : p ∈ X') (hp1 : len p = 1) {σ : ι × ι → ℂ} (hσX : σ ∈ tensorSpan X X)
    (hσ : ∀ x ∈ X, ∀ y ∈ X, inn (A *ᵥ tensorOfTwo x y) p = inn (tensorOfTwo x y) σ) :
    ∃ 𝒩 : Finset G, 𝒩.Nonempty ∧ 𝒩.card ≤ finrank ℂ X' ^ 2 + 2 * finrank ℂ X ^ 2 + 1 ∧
      ∀ (u : κ → ℂ) (b : ℝ), (∀ γ ∈ 𝒩, ‖u ⬝ᵥ ρ' γ *ᵥ p‖ ≤ b) → ∀ y ∈ X, ∀ y' ∈ X,
        ‖u ⬝ᵥ A *ᵥ tensorOfTwo y y'‖ ≤ (finrank ℂ X' : ℝ) / finrank ℂ X * nucNorm σ * b * (len y * len y') := by
  classical
  obtain ⟨a, b, hs⟩ := exists_svd σ
  obtain ⟨n, hn, x, g, hx, hx1, h₁, h₂⟩ := exists_comb hX hX' hp hp1 (fun i => sing σ i.1)
    (hs.left_mem hσX) (hs.right_mem hσX) hs.left.len_eq hs.right.len_eq
  rw [← nucNorm_eq_sum] at h₂
  obtain ⟨k₀, -⟩ := Finset.nonempty_of_sum_ne_zero (hx1.trans_ne one_ne_zero)
  refine ⟨Finset.univ.image g, ⟨g k₀, by simp⟩, Finset.card_image_le.trans (by simpa using hn),
    fun u c hc y hy y' hy' => ?_⟩
  have hc' : ∀ k, ‖u ⬝ᵥ ρ' (g k) *ᵥ p‖ ≤ c := fun k => hc _ (by simp)
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc' k₀)
  set z := A *ᵥ tensorOfTwo y y' with hz
  have hinn (γ) : inn z (ρ' γ *ᵥ p) =
      ∑ i : Fin (Matrix.ofPairs σ).rank, sing σ i * (inn y (ρ γ *ᵥ a i) * inn y' (ρ γ *ᵥ b i)) := by
    have e (v) : v = ρ γ *ᵥ ρ γ⁻¹ *ᵥ v := by simp [← map_mul]
    have m := hX.invariant γ⁻¹ y hy
    have m' := hX.invariant γ⁻¹ y' hy'
    rw [hz, e y, e y', hAρ γ _ m _ m', inn_mulVec_unitary (hX'.unitary γ), hσ _ m _ m']
    conv_lhs => rw [hs.eq]
    simp [inn_mulVec_unitary (hX.unitary γ), inn_sum_right, inn_smul_right, inn_tensorOfTwo, -Complex.coe_smul,
      -mulVec_mulVec]
  have hcs : ∑ k, x k * ‖inn z (ρ' (g k) *ᵥ p)‖ ≤ nucNorm σ / finrank ℂ X * (len y * len y') := by
    have h0 : ∀ q : Fin n × Fin (Matrix.ofPairs σ).rank, 0 ≤ x q.1 * sing σ q.2 :=
      fun q => mul_nonneg (hx _) (hs.pos _).le
    calc _ ≤ ∑ q : Fin n × Fin (Matrix.ofPairs σ).rank, x q.1 * sing σ q.2 *
          (‖inn y (ρ (g q.1) *ᵥ a q.2)‖ * ‖inn y' (ρ (g q.1) *ᵥ b q.2)‖) := by
          simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, hinn]
          gcongr with k
          · exact hx k
          · exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => by simp [abs_of_pos (hs.pos i)])
      _ ≤ _ := by
          refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun q _ => mul_nonneg (h0 q) (by positivity))
            (by positivity) two_ne_zero).1 ((Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
            (fun q _ => mul_nonneg (h0 q) (sq_nonneg _)) (fun q _ => mul_nonneg (h0 q) (sq_nonneg _))
            fun q _ => le_of_eq ?_).trans_eq
              ((congrArg₂ (· * ·) (h₂ a (by simp) y hy) (h₂ b (by simp) y' hy')).trans (by ring)))
          ring
  have hd := hX'.finrank_ne_zero
  have hu : u ⬝ᵥ z = finrank ℂ X' * ∑ k, x k * inn z (ρ' (g k) *ᵥ p) * (u ⬝ᵥ ρ' (g k) *ᵥ p) := by
    have := congrArg (u ⬝ᵥ ·) (h₁ z (hA y hy y' hy'))
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul] at this
    rw [this]
    field_simp
  calc ‖u ⬝ᵥ z‖ ≤ finrank ℂ X' * ((∑ k, x k * ‖inn z (ρ' (g k) *ᵥ p)‖) * c) := by
        rw [hu, norm_mul, Complex.norm_natCast, Finset.sum_mul]
        gcongr
        refine norm_sum_le_of_le _ fun k _ => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hx k)]
        exact mul_le_mul_of_nonneg_left (hc' k) (mul_nonneg (hx k) (norm_nonneg _))
    _ ≤ finrank ℂ X' * (nucNorm σ / finrank ℂ X * (len y * len y') * c) := by gcongr
    _ = _ := by ring

/-- PAPER. Lemma 21.8. The map `A : X ⊗ X → X'` is a matrix, and `σ = A* p` is the tensor in `X ⊗ X` with
`⟨A z, p⟩ = ⟨z, σ⟩`. -/
theorem finite_orbit {G ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ρ : G →* Matrix ι ι ℂ} {ρ' : G →* Matrix κ κ ℂ}
    {X : Submodule ℂ (ι → ℂ)} {X' : Submodule ℂ (κ → ℂ)} (hX : IsIrredUnitary ρ X) (hX' : IsIrredUnitary ρ' X')
    (A : Matrix κ (ι × ι) ℂ) (maps : ∀ x ∈ X, ∀ y ∈ X, A *ᵥ tensorOfTwo x y ∈ X')
    (equivariant : ∀ γ, ∀ x ∈ X, ∀ y ∈ X, A *ᵥ tensorOfTwo (ρ γ *ᵥ x) (ρ γ *ᵥ y) = ρ' γ *ᵥ A *ᵥ tensorOfTwo x y)
    {p : κ → ℂ} (hp : p ∈ X') (unit : len p = 1) {σ : ι × ι → ℂ} (hσ : σ ∈ tensorSpan X X)
    (adjoint : ∀ x ∈ X, ∀ y ∈ X, inn (A *ᵥ tensorOfTwo x y) p = inn (tensorOfTwo x y) σ) :
    ∃ (𝒩 : Finset G) (ne : 𝒩.Nonempty), 𝒩.card ≤ finrank ℂ X' ^ 2 + 2 * finrank ℂ X ^ 2 + 1 ∧
      ∀ u, ∀ y ∈ X, ∀ y' ∈ X, ‖u ⬝ᵥ A *ᵥ tensorOfTwo y y'‖ ≤
        (finrank ℂ X' : ℝ) / finrank ℂ X * nucNorm σ * (𝒩.sup' ne fun γ => ‖u ⬝ᵥ ρ' γ *ᵥ p‖) * (len y * len y') := by
  obtain ⟨𝒩, ne, card, bound⟩ := exists_finset_orbit hX hX' A maps equivariant hp unit hσ adjoint
  exact ⟨𝒩, ne, card, fun u => bound u _ fun _ => Finset.le_sup' fun γ => ‖u ⬝ᵥ ρ' γ *ᵥ p‖⟩

end QL.Square
