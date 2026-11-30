/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.LinAlg.Det.Entries
import QL.Algo.Lattice.Given.Basic
import QL.Data.Matrix.Basic
public import QLStatement.Base.Lattice.Realized
public import QLStatement.Base.Lattice.Basic
public import QL.Data.Height.Matrix
import QL.LinAlg.Form.Rational
import QL.LinAlg.Positive.Spectral
import QL.LinAlg.Hermite.Entries
import QL.LinAlg.Gram.Hadamard
import QL.Lattice.Euclid.Dual.Duality
import QL.LinAlg.Field.Greedy
public import PaperDetails.Common.Saturated

/-! # Sizes of HNF bases: the proofs of Lemma C.1 and of Lemma C.6 (e) of paper 1 -/

public section

namespace QL

open Module Matrix Euclid

/-! ## The least eigenvalue -/

section Eigen

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℚ}

/-- Proof of P01 Lemma C.1 (b): the bound `det Q / (Tr Q)^(r-1)` for the least eigenvalue, for a rational matrix. -/
theorem det_div_mul_le (hQ : Q.PosDef) (x : ι → ℝ) :
    (Q.det / Q.trace ^ (Fintype.card ι - 1) : ℚ) * (x ⬝ᵥ x) ≤ quad (matR Q) x := by
  have := quad_mono (posDef_map_ratCast_iff.2 hQ).det_div_trace_pow_smul_one_le x
  rw [det_map_ringHom] at this
  simpa [Matrix.trace, quad_one, matR] using this

/-- Proof of P01 Lemma C.1 (b): a positive rational number is at least the inverse of its denominator. -/
theorem inv_den_le {q : ℚ} (h : 0 < q) : (q.den : ℚ)⁻¹ ≤ q := by
  rw [inv_le_iff_one_le_mul₀ (mod_cast q.pos), Rat.mul_den_eq_num]
  exact_mod_cast Rat.num_pos.2 h

/-- Proof of P01 Lemma C.1 (b): the bound in terms of the denominator of `det Q` and of the trace. -/
theorem inv_le_det_div (hQ : Q.PosDef) {a b : ℕ} (ha : Q.det.den ≤ 2 ^ a) (hb : Q.trace ≤ 2 ^ b) :
    (2 ^ (a + b * Fintype.card ι))⁻¹ ≤ Q.det / Q.trace ^ (Fintype.card ι - 1) := by
  have det : (2 ^ a : ℚ)⁻¹ ≤ Q.det := (inv_anti₀ (mod_cast Q.det.pos) (mod_cast ha)).trans (inv_den_le hQ.det_pos)
  have power : Q.trace ^ (Fintype.card ι - 1) ≤ 2 ^ (b * Fintype.card ι) :=
    (pow_le_pow_left₀ hQ.posSemidef.trace_nonneg hb _).trans
      ((pow_le_pow_right₀ (one_le_pow₀ one_le_two) (Nat.sub_le ..)).trans_eq (pow_mul ..).symm)
  have pos : 0 < Q.trace ^ (Fintype.card ι - 1) := by
    cases isEmpty_or_nonempty ι
    exacts [by simp, pow_pos hQ.trace_pos _]
  rw [pow_add, mul_inv, ← div_eq_mul_inv]
  exact div_le_div₀ hQ.det_pos.le det pos power

/-- Proof of Lemma C.1 (b): the denominator of `det Q` and the trace are bounded by the height of `Q`. -/
theorem Ht.le_det_div {m : ℕ} (ht : Ht m Q) (hQ : Q.PosDef) :
    (2 ^ (2 * (Fintype.card ι * (m + Fintype.card ι))))⁻¹ ≤ Q.det / Q.trace ^ (Fintype.card ι - 1) := by
  have den : Q.det.den ≤ 2 ^ (Fintype.card ι * (m + Fintype.card ι)) := by
    obtain ⟨d, pos, le, int⟩ := ht_rat.1 ht.det
    obtain ⟨z, hz⟩ := (int () ()).1
    exact (Rat.den_le_of_mul_eq pos hz).trans le
  have trace : Q.trace ≤ 2 ^ (m + Fintype.card ι) := by
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ m) fun j _ => (le_abs_self _).trans (ht.abs_le j j)).trans ?_
    rw [nsmul_eq_mul, pow_add, mul_comm]
    gcongr
    exact_mod_cast Nat.lt_two_pow_self.le
  simpa only [two_mul, mul_comm (m + _)] using inv_le_det_div hQ den trace

/-- Lemma C.1 (b), for a matrix of height `m`. -/
theorem Ht.eigen_ge {m : ℕ} (ht : Ht m Q) (hQ : Q.PosDef) (x : ι → ℝ) :
    (2 ^ (2 * (Fintype.card ι * (m + Fintype.card ι))))⁻¹ * (x ⬝ᵥ x) ≤ quad (matR Q) x := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (dotProduct_self_star_nonneg x)) (det_div_mul_le hQ x)
  simpa only [Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 (ht.le_det_div hQ)

end Eigen

section
variable {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)]
  [∀ i, Enc (ι i)] {Q : ∀ i, Matrix (ι i) (ι i) ℚ} (hQ : Poly Γ Q)
include hQ

omit [∀ i, DecidableEq (ι i)] in
private theorem eigenBits : PBd Γ fun i => 2 * (Fintype.card (ι i) * (leafCount (Q i) + Fintype.card (ι i))) := by poly

/-- Lemma C.1 (b), for families: the least eigenvalue of `Q` is at least `2^(-poly β)`. -/
theorem exists_eigen_ge (pos : ∀ i, (Q i).PosDef) :
    Γ.Bdd fun i m => ∀ (x : ι i → ℝ), (2 ^ m)⁻¹ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q i).map (↑) *ᵥ x :=
  ⟨_, eigenBits hQ, fun i => (Ht.of_leafCount _).eigen_ge (pos i)⟩

end

/-! ## Sublattices -/

section Sub

variable {F F₀ : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F₀]
  [InnerProductSpace ℝ F₀] [FiniteDimensional ℝ F₀] {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℚ} {b : Fin r → F}
  {b₀ : Fin r → F₀} (hb : IsGram Q b) (hb₀ : IsGram 1 b₀) (W : Submodule ℤ (Fin r → ℤ))

theorem finrank_le_dim : finrank ℤ W ≤ r := W.finrank_le.trans_eq (by simp)

include hb₀

private theorem covol_sq_eq_det : covolume (latOf b₀ W) ^ 2 = ((hnfOf W * (hnfOf W)ᵀ).det : ℤ) := by
  have e : (gramOf 1 W).det = ((hnfOf W * (hnfOf W)ᵀ).det : ℤ) := by
    rw [Int.cast_det]
    congr 1
    ext
    simp [gramOf, rowsGram_eq, mul_apply]
  rw [hb₀.covol_sq, e, Rat.cast_intCast]

/-- P01 Lemma C.1 (a), for any orthonormal basis `b₀` in the place of the unit vectors. -/
theorem sizes_hermite (i j) : (|hnfOf W i j| : ℝ) ≤ finrank ℤ W * covolume (latOf b₀ W) ^ 2 :=
  IsHNF.abs_cast_le (hnfBasis_spec (P := W) rfl).1 (hb₀.isLat W).covol_pos.le (covol_sq_eq_det hb₀ W) i j

/-- The determinant of a subgroup of `ℤ^r` is at least one. -/
theorem one_le_covol_sq : 1 ≤ covolume (latOf b₀ W) ^ 2 := by
  have := pow_pos (hb₀.isLat W).covol_pos 2
  rw [covol_sq_eq_det hb₀] at this ⊢
  exact_mod_cast this

/-- The form in which C.1 (a) is used: for a squared determinant of `n` bits. -/
theorem abs_hnfOf_le_of_unit {n : ℕ} (h : covolume (latOf b₀ W) ^ 2 ≤ 2 ^ n) (i j) : |hnfOf W i j| ≤ 2 ^ (r + n) := by
  refine (Int.cast_le (R := ℝ)).1 ?_
  push_cast
  rw [pow_add]
  have rank : (finrank ℤ W : ℝ) ≤ 2 ^ r := mod_cast (finrank_le_dim W).trans r.lt_two_pow_self.le
  exact (sizes_hermite hb₀ W i j).trans (mul_le_mul rank h (sq_nonneg _) (by positivity))

include hb

/-- Proof of P01 Lemma C.1 (c), first sentence: the determinant of `W` as a sublattice of `ℤ^r`, by a lower bound `τ`
for the eigenvalues of `Q`. -/
theorem pow_mul_covol_sq_le {τ : ℝ} (h0 : 0 ≤ τ) (hτ : ∀ x : Fin r → ℝ, τ * (x ⬝ᵥ x) ≤ quad (matR Q) x) :
    τ ^ finrank ℤ W * covolume (latOf b₀ W) ^ 2 ≤ covolume (latOf b W) ^ 2 := by
  have e (G : Matrix (Fin r) (Fin r) ℚ) (x) : quad (matR (gramOf G W)) x = quad (matR G) (x ᵥ* realM (hnfOf W)) := by
    rw [← quad_mul_mul, gramOf, rowsGram_eq, matR, Matrix.map_mul, Matrix.map_mul]
    rfl
  have standard := posDef_map_ratCast_iff.2 (hb₀.basisOf W).posDef
  have given := posDef_map_ratCast_iff.2 (hb.basisOf W).posDef
  have forms (x : _ → ℝ) : quad (τ • matR (gramOf 1 W)) x ≤ quad (matR (gramOf Q W)) x := by
    rw [map_smul, Pi.smul_apply, e, e]
    simpa [quad_one] using hτ (x ᵥ* realM (hnfOf W))
  have dets := (standard.posSemidef.smul h0).det_mono
    (le_iff.1 (le_of_quad (standard.isSymm.smul τ) given.isSymm forms))
  rwa [det_smul, Fintype.card_fin, det_map_ringHom, det_map_ringHom, Rat.coe_castHom, ← hb.covol_sq,
    ← hb₀.covol_sq] at dets

omit hb₀ in
/-- Proof of P01 Lemma C.1 (c), first sentence: for eigenvalues at least `2^(-m)` and `(covol W)² ≤ 2^n`, the squared
determinant of `W` in `ℤ^r` is at most `2^(m r + n)`, and (a) applies. -/
theorem abs_hnfOf_le_of_covol {m n : ℕ} (hτ : ∀ x : Fin r → ℝ, (2 ^ m)⁻¹ * (x ⬝ᵥ x) ≤ quad (matR Q) x)
    (hW : covolume (latOf b W) ^ 2 ≤ 2 ^ n) (i j) : |hnfOf W i j| ≤ 2 ^ (r + (m * r + n)) := by
  have hb₀ := isGram_vecsOf (PosDef.one : (1 : Matrix (Fin r) (Fin r) ℚ).PosDef)
  have h := (pow_mul_covol_sq_le hb hb₀ W (by positivity) hτ).trans hW
  rw [inv_pow, inv_mul_le_iff₀ (by positivity), ← pow_mul, ← pow_add] at h
  refine abs_hnfOf_le_of_unit hb₀ W (h.trans ?_) i j
  gcongr
  exacts [one_le_two, finrank_le_dim W]

end Sub

/-! ## Kernels of integer matrices -/

section Kernel

variable {F ρ : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {l g : ℕ} {b : Fin l → F}
  (hb : IsGram 1 b) (A : Matrix ρ (Fin l) ℤ)
include hb

private theorem inner_latPoint (x y : Fin l → ℤ) : inner ℝ (latticePoint b x) (latticePoint b y) = (x ⬝ᵥ y : ℤ) := by
  rw [← pt_intCast, ← pt_intCast, hb.inner_pt]; simp [dotProduct]

/-- The kernel of `A` consists of the vectors of `ℤ^l` that are orthogonal to the rows. -/
private theorem latOf_ker : latOf b (LinearMap.ker A.mulVecLin) =
    latOf b ⊤ ⊓ (Submodule.span ℝ (Set.range fun p => latticePoint b (A p)))ᗮ.restrictScalars ℤ := by
  have key (z) : latticePoint b z ∈ (Submodule.span ℝ (Set.range fun p => latticePoint b (A p)))ᗮ ↔ A *ᵥ z = 0 := by
    refine ⟨fun h => funext fun p => Int.cast_injective (α := ℝ) ((inner_latPoint hb ..).symm.trans
      ((h _ (Submodule.subset_span ⟨p, rfl⟩)).trans Int.cast_zero.symm)), fun h => ?_⟩
    refine Submodule.isOrtho_iff_le.1 (Submodule.isOrtho_span.2 ?_ :
      Submodule.span ℝ {latticePoint b z} ⟂ _) (Submodule.mem_span_singleton_self _)
    rintro _ rfl _ ⟨p, rfl⟩
    rw [inner_latPoint hb, dotProduct_comm, show A p ⬝ᵥ z = 0 from congrFun h p, Int.cast_zero]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, trivial, rfl⟩, (key z).2 hz⟩
  · rintro _ ⟨⟨z, -, rfl⟩, hz⟩
    exact ⟨z, (key z).1 hz, rfl⟩

/-- Proof of P01 Lemma C.6 (e): the kernel of an integer matrix is saturated. -/
theorem isSat_ker : IsSaturated (latOf b (LinearMap.ker A.mulVecLin)) (latOf b ⊤) := latOf_ker hb A ▸ isSaturated_inf ..

/-- Proof of P01 Lemma C.6 (e): therefore its determinant is at most the product of the norms of a maximal linearly
independent family of rows. -/
theorem covol_ker_le [FiniteDimensional ℝ F] {s : Fin g → ρ}
    (hs : LinearIndependent ℝ fun i => latticePoint b (A (s i)))
    (max : ∀ p, latticePoint b (A p) ∈ Submodule.span ℝ (Set.range fun i => latticePoint b (A (s i)))) :
    covolume (latOf b (LinearMap.ker A.mulVecLin)) ≤ ∏ i, ‖latticePoint b (A (s i))‖ := by
  have hΛ := hb.isLat ⊤
  have unimodular : dual (latOf b ⊤) = latOf b ⊤ := by
    rw [latOf_top]
    refine dual_span_of_orthonormal (orthonormal_iff_ite.2 fun i j => ?_)
    simpa [one_apply, apply_ite] using congrFun₂ hb.gram_eq i j
  set v := fun i => latticePoint b (A (s i))
  have rows : Submodule.span ℝ (Set.range fun p => latticePoint b (A p)) = Submodule.span ℝ (Set.range v) :=
    le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 max))
      (Submodule.span_mono (Set.range_comp_subset_range s fun p => latticePoint b (A p)))
  set S := latOf b ⊤ ⊓ (Submodule.span ℝ (Set.range v)).restrictScalars ℤ
  have hS : IsSaturated S (latOf b ⊤) := isSaturated_inf ..
  have spanned : Submodule.span ℤ (Set.range v) ≤ S := Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
    ⟨⟨_, trivial, rfl⟩, Submodule.subset_span ⟨i, rfl⟩⟩)
  have space : linearSpan S = Submodule.span ℝ (Set.range v) := le_antisymm (Submodule.span_le.2 fun _ h => h.2)
    (Submodule.span_mono fun _ h => spanned (Submodule.subset_span h))
  have rank : latticeRank (Submodule.span ℤ (Set.range v)) = latticeRank S := by
    rw [(isBasis_spannedLattice hs).latticeRank_eq, (hΛ.mono hS.le).rk_eq_finrank_linearSpan, space,
      finrank_span_eq_card hs, Fintype.card_fin]
  have complement := hS.ann_ann hΛ
  rw [ann, hΛ.dual_dual, ann, unimodular, space, ← rows, ← latOf_ker hb] at complement
  calc _ = covolume S := by rw [← (isSat_ker hb A).covol_inf_orthogonal hΛ unimodular, complement]
    _ ≤ covolume (Submodule.span ℤ (Set.range v)) := (hΛ.mono hS.le).covol_le_of_le spanned rank
    _ ≤ _ := by
      refine (sq_le_sq₀ (isLat_span hs).covol_pos.le (by positivity)).1 ?_
      rw [covol_sq_span hs, ← Finset.prod_pow]
      simpa using Matrix.PosSemidef.det_le_prod_diag (posSemidef_gram ℝ v)

omit hb

/-- Proof of P01 Lemma C.6 (e): Lemma C.1 (a) applies to the kernel of an integer matrix with entries of `a` bits. -/
theorem abs_hnfOf_ker_le [Enumeration ρ] {a : ℕ} (hA : ∀ p q, |A p q| ≤ 2 ^ a) (i j) :
    |hnfOf (LinearMap.ker A.mulVecLin) i j| ≤ 2 ^ (l + (l + 2 * a) * min l (Enumeration.card ρ)) := by
  classical
  have hb := isGram_vecsOf (PosDef.one : (1 : Matrix (Fin l) (Fin l) ℚ).PosDef)
  set v := fun p => latticePoint (vecsOf 1) (A p)
  have det := covol_ker_le hb A (linearIndependent_indepIdx v) fun p =>
    (span_indepIdx v).ge (Submodule.subset_span ⟨p, rfl⟩)
  have norm (p) : ‖v p‖ ^ 2 ≤ 2 ^ (l + 2 * a) := by
    have entry (q) : A p q * A p q ≤ (2 ^ a) ^ 2 :=
      (sq _).symm.trans_le (sq_le_sq' (abs_le.1 (hA p q)).1 (abs_le.1 (hA p q)).2)
    have square : A p ⬝ᵥ A p ≤ 2 ^ l * (2 ^ a) ^ 2 :=
      calc _ ≤ (l : ℤ) * (2 ^ a) ^ 2 := by
            simpa [dotProduct] using Finset.sum_le_card_nsmul .univ _ _ fun q _ => entry q
        _ ≤ _ := by gcongr; exact_mod_cast l.lt_two_pow_self.le
    rw [← real_inner_self_eq_norm_sq, inner_latPoint hb, pow_add, pow_mul']
    exact_mod_cast square
  have := Fintype.ofEquiv _ (Enumeration.equiv ρ)
  have rank : finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ min l (Enumeration.card ρ) :=
    le_min ((Submodule.finrank_le _).trans_eq (by simp))
      ((finrank_range_le_card v).trans_eq (Enumeration.card_eq ρ).symm)
  refine abs_hnfOf_le_of_unit hb _ ((pow_le_pow_left₀ (hb.isLat _).covol_pos.le det 2).trans ?_) i j
  rw [← Finset.prod_pow, pow_mul]
  refine (Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ => norm _).trans ?_
  rw [Finset.prod_const, Finset.card_fin]
  exact pow_le_pow_right₀ (one_le_pow₀ one_le_two) rank

end Kernel

end QL
