/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Descent.Square
import QL.P01.Square.Alpha
public import QL.P01.Square.Exchange
import QL.P01.Square.Components
public import QL.P01.Weyl.Corner
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import QL.P01.Shape.Basic
import QL.LinAlg.Tensor.Exterior
import QL.Comb.Fun
import QL.P01.Weyl.Tab
import QL.P01.Weyl.Decomp
import QL.P01.Weyl.Irreducible
public import QL.P01.Weyl.Word
import QL.LinAlg.Tensor.Two

/-! # The maps `R_α`, the tensors `σ_α` and the affine chart (Definitions 21.1, 21.3; Lemma 21.4) -/

public section

/-! ## The maps `π_α`, `R_α` (Definition 21.1) and the tensors `σ_α` (Definition 21.3) -/

namespace QL.Square

open Matrix Shape
open scoped Kronecker

variable {δ g l m : ℕ} {K : Type*} [CommRing K] {F : Type} [Field F] [CharZero F]

/-- PAPER. Definition 21.1: `π_c : ∧^g ⊗ ∧^g → ∧^(g-c) ⊗ ∧^(g+c)` is an elementary natural map. -/
theorem isElementary_piC {c : ℕ} (hc : c ≤ g) :
    IsElementary δ (Sum.elim (oneDeg g) (oneDeg g)) (Sum.elim (oneDeg (g - c)) (oneDeg (g + c)))
      (of fun B D => piC δ g c (B (.inl ()), B (.inr ())) (D (.inl ()), D (.inr ()))) := by
  have h := ((ElemIn.one (Word.oneEquiv δ (g - c))).kron (ElemIn.wedge (add_comm g c))).mul ((ElemIn.assoc _ _ _).mul
    ((ElemIn.wedge (Nat.sub_add_cancel hc).symm).transpose.kron (.one (Word.oneEquiv δ g))))
  have e : piC δ g c =
      (-1 : ℤ) ^ (c * (g - c)) •
        ((1 : Matrix (IndexSubset δ (g - c)) (IndexSubset δ (g - c)) ℤ) ⊗ₖ wedgeMat δ c g (g + c) *
      ((1 : Matrix (IndexSubset δ (g - c) × IndexSubset δ c × IndexSubset δ g) _ ℤ).submatrix
        id (Equiv.prodAssoc (IndexSubset δ (g - c)) (IndexSubset δ c) (IndexSubset δ g)) *
        (wedgeMat δ (g - c) c g)ᵀ ⊗ₖ (1 : Matrix (IndexSubset δ g) (IndexSubset δ g) ℤ))) := by
    ext q p
    simp [piC, mul_apply, Fintype.sum_prod_type, one_apply, wedgeMat, mul_comm, ite_and]
  rw [e]
  exact h.smul (neg_one_pow_eq_or ℤ _)

namespace Alpha

variable {hg : g ∈ Set.Ioo 0 δ} (α : Alpha hg m)

/-- PAPER. Definition 21.1: `π_α` is an elementary natural map. -/
theorem isElementary_pi {hg : g ∈ Set.Ioo 0 δ} (α : Alpha hg m) :
    IsElementary δ (Sum.elim (m • ω δ g).len (m • ω δ g).len) α.nu.len
    (α.pi.submatrix id (Word.sumEquiv _ _)) := by
  have b : Function.Bijective fun p : Σ _ : Fin m, Unit ⊕ Unit =>
      (Sum.map (fun _ => p.1) (fun _ => p.1) p.2 : Fin m ⊕ Fin m) :=
    (Fintype.bijective_iff_surjective_and_card _).2
      ⟨Sum.rec (fun i => ⟨⟨i, .inl ()⟩, rfl⟩) fun i => ⟨⟨i, .inr ()⟩, rfl⟩, by simp [mul_two]⟩
  have h : ElemIn (Word.sumEquiv (fun _ : Fin m => g) fun _ : Fin m => g) (.refl (Word δ α.lens)) (of fun B p =>
      ∏ i : Fin m, piC δ g (α.sh.colLen i) (B (.inl i), B (.inr i)) (p.1 i, p.2 i)) :=
    (IsElementary.pi fun i : Fin m => isElementary_piC (δ := δ) ((α.colLen_le i).trans (min_le_left ..))).of_bijective
      b b (by rintro ⟨_, _ | _⟩ <;> rfl) (by rintro ⟨_, _ | _⟩ <;> rfl) fun _ _ => rfl
  have q := (ElemIn.perm (δ := δ) ((m • ω δ g).matching _ (card_const_eq hg m))).transpose
  change ElemIn (Word.sumEquiv _ _) (.refl _) _
  convert (ElemIn.perm (α.nu.matching _ α.card_lens_eq)).mul (h.mul (q.kron q)) using 1
  · rfl
  ext B D
  simp [Alpha.pi, tabEquiv, powEquiv, Matching.mat, mul_apply, one_apply, Fintype.sum_prod_type, ← Equiv.symm_apply_eq]
  simp [← Equiv.eq_symm_apply]

/-- PAPER. Definition 21.1: `R_α` is an equivariant map from `V_m ⊗ V_m` to `V_ν(α)`. -/
theorem R_mem {hg : g ∈ Set.Ioo 0 δ} (α : Alpha hg m) :
    α.R ∈ HomTo (pairRep (m • ω δ g) (m • ω δ g)) (VV (m • ω δ g) (m • ω δ g) ℚ) α.nu :=
  α.isElementary_pi.restrictProj_mem

/-! ## The tensors `σ_α` in the affine chart: Lemma 21.4 (a) and what precedes it -/

/-- PAPER. Definition 21.3: `σ_α ∈ V_m ⊗ V_m`. -/
theorem sigma_mem {hg : g ∈ Set.Ioo 0 δ} (α : Alpha hg m) :
    α.sigma F ∈ VV (m • ω δ g) (m • ω δ g) F := sigmaOf_mem α.R_mem

/-- The tensor `π_α* 𝗉_ν(α) = ⨂_i π_(c_i)* (e_[g-c_i] ⊗ e_[g+c_i])` of the proof of Lemma 21.4 (a), as a matrix. -/
@[expose] noncomputable def tau : Matrix (Tab (m • ω δ g)) (Tab (m • ω δ g)) ℤ :=
  of fun A B => ∏ i : Fin m, tauC (g := g) (c := α.sh.colLen i) (by have := α.colLen_le i; have : g < δ := hg.2; omega)
    ((powEquiv hg m).symm A i) ((powEquiv hg m).symm B i)

private theorem pi_top (p : Tab (m • ω δ g) × Tab (m • ω δ g)) : α.pi (top α.nu) p = α.tau p.1 p.2 := by
  have h (i) : α.lens i ≤ δ := by
    have : g < δ := hg.2
    rcases i with i | i <;> have := α.colLen_le i <;> simp only [lens, Sum.elim_inl, Sum.elim_inr] <;> omega
  have e : α.tabEquiv.symm (top α.nu) = headWord h := (Equiv.symm_apply_eq _).2 (Matching.word_headWord _ h _).symm
  rw [pi, of_apply, e]
  rfl

/-- By definition `σ_α` is the orthogonal projection of `π_α* 𝗉_ν(α)` onto `V_m ⊗ V_m`. -/
theorem tmat_sigma : Matrix.ofPairs (α.sigma ℚ) = pr (m • ω δ g) * α.tau.map Int.cast * pr (m • ω δ g) := by
  change Matrix.ofPairs (α.Rᵀ *ᵥ hw α.nu ℚ) = _
  rw [R, transpose_mul, transpose_mul, ← mulVec_mulVec, ← mulVec_mulVec, pr_transpose, pr_mulVec_hw, hw,
    mulVec_single_one, ← kroneckerMap_transpose, pr_transpose, ofPairs_kronecker_mulVec, pr_transpose,
    show Matrix.ofPairs _ = α.tau.map Int.cast from Matrix.ext fun A B => by simp [ofPairs_apply, pi_top]]

end Alpha

variable {hg : g ∈ Set.Ioo 0 (g + l)}

/-- PAPER. Definition 21.3: `γ_u = 1 + ∑ u_ba ε_ba`, and `ξ(u)` is the exterior product of the vectors
`e_a + ∑_b u_ba e_b`. -/
theorem gam_eq_and_xi_eq {R : Type} [CommRing R] (u : Matrix (Fin l) (Fin g) R) :
    gam u = 1 + ∑ b, ∑ a, single (Fin.natAdd g b) (Fin.castAdd l a) (u b a) ∧
      xi u = wedge fun a => Pi.single (Fin.castAdd l a) 1 + ∑ b, u b a • Pi.single (Fin.natAdd g b) 1 := by
  constructor
  · ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp [gam, Matrix.sum_apply, single, one_apply, Fin.castAdd_ne_natAdd, (Fin.castAdd_ne_natAdd _ _).symm, ite_and]
  · refine (wedge_col_castLE (Nat.le_add_right g l) (gam u)).symm.trans (congrArg wedge (funext₂ fun a i => ?_))
    change gam u i (Fin.castAdd l a) = _
    induction i using Fin.addCases <;>
      simp [gam, Pi.single_apply, one_apply, Fin.castAdd_ne_natAdd, (Fin.castAdd_ne_natAdd _ _).symm]

/-- PAPER. After Definition 21.3: the polynomial `D_λ` is homogeneous of degree `|λ|`. -/
theorem isHomogeneous_Dsh {F : Type} [Field F] {lam : Shape δ} (parts : lam.row (min g l) = 0) :
    (Dsh lam (mvPolynomialX (Fin l) (Fin g) F)).IsHomogeneous lam.size := by
  rw [Dsh_eq_prod parts le_rfl, lam.size_eq_sum_colLen le_rfl, Finset.sum_range]
  refine .prod _ _ _ fun i _ => ?_
  obtain ⟨hg, hl⟩ := le_min_iff.1 (lam.colLen_le_iff.2 (parts.trans_le i.1.zero_le) : lam.colLen i ≤ min g l)
  rw [D_eq hg hl]
  exact isHomogeneous_det (F := F) (τ := Fin l × Fin g) fun r s : Fin (lam.colLen i) =>
    (r.castLE hl, ⟨g - lam.colLen i + s, by omega⟩)

theorem xiPow_eq_wordVal (u : Matrix (Fin l) (Fin g) K) : xiPow hg m u = wordVal (m • ω (g + l) g).len (gam u) := by
  ext A
  obtain ⟨B, rfl⟩ := (powEquiv hg m).surjective A
  rw [xiPow, Equiv.symm_apply_apply, powEquiv, Matching.wordVal_word, wordVal_apply fun _ => Nat.le_add_right g l]
  rfl

theorem xiPow_mem (u : Matrix (Fin l) (Fin g) F) : xiPow hg m u ∈ V (m • ω (g + l) g) F := by
  rw [xiPow_eq_wordVal]
  exact wordVal_mem_VW _

theorem xiPow_map {R' : Type*} [CommRing R'] (f : K →+* R') (u : Matrix (Fin l) (Fin g) K)
    (A : Tab (m • ω (g + l) g)) : xiPow hg m (u.map f) A = f (xiPow hg m u A) := by
  simp [xiPow, xi_map]

/-- A product of matrices, one for each factor, pairs the powers factor by factor. -/
private theorem xiPow_dotProduct_mulVec (T : Fin m → Matrix (IndexSubset (g + l) g) (IndexSubset (g + l) g) K)
    (u w : Matrix (Fin l) (Fin g) K) :
    xiPow hg m u ⬝ᵥ (of fun A B => ∏ i, T i ((powEquiv hg m).symm A i) ((powEquiv hg m).symm B i)) *ᵥ xiPow hg m w =
      ∏ i, xi u ⬝ᵥ T i *ᵥ xi w := by
  simp only [dotProduct, mulVec, of_apply, xiPow, ← (powEquiv hg m).sum_comp, Equiv.symm_apply_apply,
    Fintype.prod_sum, Finset.prod_mul_distrib]

/-- `⟨ξ(u)^m, ξ(w)^m⟩ = det (1 + wᵀ u)^m` for the bilinear pairing. -/
theorem xiPow_dotProduct (u w : Matrix (Fin l) (Fin g) K) :
    xiPow hg m w ⬝ᵥ xiPow hg m u = (1 + wᵀ * u).det ^ m := by
  rw [← xi_dotProduct, ← Fin.prod_const]
  simp only [dotProduct, xiPow, ← (powEquiv hg m).sum_comp, Equiv.symm_apply_apply, Fintype.prod_sum,
    Finset.prod_mul_distrib]

theorem blk_mul_gam (A : Matrix (Fin g) (Fin g) K) (B : Matrix (Fin l) (Fin l) K) (u : Matrix (Fin l) (Fin g) K) :
    blk A B * gam (u * A) = gam (B * u) * blk A B := by
  simp [blk, gam, fromBlocks_multiply, Matrix.mul_assoc]

/-- On the right, `diag(γ₁, γ₂)` multiplies a flag vector of shape `m ω_g` by `det(γ₁)^m`. -/
theorem wordVal_mul_blk (hg : g ∈ Set.Ioo 0 (g + l)) (y : Matrix _ _ K) (A : Matrix (Fin g) (Fin g) K)
    (B : Matrix (Fin l) (Fin l) K) :
    wordVal (m • ω (g + l) g).len (y * blk A B) = A.det ^ m • wordVal (m • ω (g + l) g).len y := by
  rw [wordVal_mul_block (len_le _) _ fun i a b ha hb => ?_]
  · congr 1
    rw [wordVal_apply (len_le _)]
    refine (Finset.prod_congr rfl fun i _ => ?_).trans ((Fin.prod_const _ A.det).trans (by simp [cols_ω hg.1 hg.2.le]))
    rw [headWord, ← head_cast (len_smul_ω hg.2.le i).symm hg.2.le, compound_cast, compound_apply, increasingList_head]
    exact congrArg det (show (blk A B).submatrix (Fin.castAdd l) (Fin.castAdd l) = A by ext; simp [blk])
  · rw [len_smul_ω hg.2.le] at ha hb
    induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp [blk] at ha hb ⊢
    omega

/-- `diag(γ₁, γ₂) ξ(u γ₁)^m = det(γ₁)^m ξ(γ₂ u)^m`. -/
theorem wordMat_blk_mulVec (A : Matrix (Fin g) (Fin g) K) (B : Matrix (Fin l) (Fin l) K)
    (u : Matrix (Fin l) (Fin g) K) : wordMat _ (blk A B) *ᵥ xiPow hg m (u * A) = A.det ^ m • xiPow hg m (B * u) := by
  rw [xiPow_eq_wordVal, ← wordVal_mul, blk_mul_gam, wordVal_mul_blk hg, xiPow_eq_wordVal]

/-- If the upper left block of `x` is invertible, then `x = γ_u t` with `t` block upper triangular; so the flag vector
of `x` lies in the span of the `ξ(u)^m`. -/
private theorem wordVal_mem_span {F : Type} [Field F] {x : Matrix (Fin (g + l)) (Fin (g + l)) F}
    (hx : (x.submatrix (Fin.castAdd l) (Fin.castAdd l)).det ≠ 0) :
    wordVal (m • ω (g + l) g).len x ∈ Submodule.span F (Set.range (xiPow (R := F) hg m)) := by
  let u := x.submatrix (Fin.natAdd g) (Fin.castAdd l) * (x.submatrix (Fin.castAdd l) (Fin.castAdd l))⁻¹
  rw [← Matrix.one_mul x, ← gam_zero, ← add_neg_cancel u, gam_add, Matrix.mul_assoc, wordVal_mul_block (len_le _),
    ← xiPow_eq_wordVal (hg := hg)]
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  intro i a b ha hb
  rw [len_smul_ω hg.2.le] at ha hb
  obtain ⟨a, rfl⟩ : ∃ a', a = Fin.natAdd g a' := ⟨⟨a - g, by omega⟩, Fin.ext (by simp; omega)⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = Fin.castAdd l b' := ⟨⟨b, hb⟩, rfl⟩
  have e := congrFun₂ (nonsing_inv_mul_cancel_right _ (x.submatrix (Fin.natAdd g) (Fin.castAdd l)) hx.isUnit) a b
  rw [mul_apply] at e ⊢
  simpa [Fin.sum_univ_add, gam, one_apply, neg_add_eq_zero] using e

/-- PAPER. After Definition 21.3: the `ξ(u)^m` span `V_m`, by (Irreducibility) of Fact 20.2. -/
theorem span_xiPow {hg : g ∈ Set.Ioo 0 (g + l)} :
    Submodule.span F (Set.range (xiPow (R := F) hg m)) = V (m • ω (g + l) g) F := by
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 xiPow_mem))
    (span_wordVal_lowerUni.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨x, lower, rfl⟩
  refine wordVal_mem_span ?_
  rw [det_of_isLowerTriangular (x.submatrix _ _) fun i j h => lower.2 _ _ h]
  simp [lower.1]

private theorem dotProduct_eq_zero_of_xiPow {x y : Tab (m • ω (g + l) g) → F} (h : ∀ u, xiPow hg m u ⬝ᵥ y = 0)
    (hx : x ∈ V (m • ω (g + l) g) F) : x ⬝ᵥ y = 0 :=
  (Submodule.span_le (p := LinearMap.ker ((dotProductBilin F F).flip y))).2 (Set.range_subset_iff.2 h)
    (span_xiPow.ge hx)

/-- PAPER. After Definition 21.3: a vector of `V_m` is determined by the polynomial `⟨ξ(u)^m, y⟩`. -/
theorem eq_zero_of_xiPow {hg : g ∈ Set.Ioo 0 (g + l)} {y : Tab (m • ω (g + l) g) → F} (hy : y ∈ V (m • ω (g + l) g) F)
    (h : ∀ u, xiPow hg m u ⬝ᵥ y = 0) : y = 0 :=
  eq_zero_of_extQ (extQ_VW.ge hy) fun _ hx => dotProduct_eq_zero_of_xiPow h (extQ_VW.le hx)

/-- A vector of `V_m ⊗ V_m` is determined by the polynomial `⟨ξ(u)^m ⊗ ξ(u')^m, σ⟩`. -/
theorem eq_zero_of_xiPow₂ {σ : Tab (m • ω (g + l) g) × Tab (m • ω (g + l) g) → F}
    (hσ : σ ∈ VV (m • ω (g + l) g) (m • ω (g + l) g) F)
    (h : ∀ u u', tensorOfTwo (xiPow hg m u) (xiPow hg m u') ⬝ᵥ σ = 0) : σ = 0 := by
  refine eq_zero_of_extQ (extQ_VV.ge hσ) fun z hz =>
    apply_mem_of_mem_tensorBy ((dotProductBilin F F).flip σ) (W := ⊥) (fun x hx y hy => ?_) (extQ_VV.le hz)
  refine (tensorOfTwo_dotProduct_eq x y σ).trans (dotProduct_eq_zero_of_xiPow (hg := hg) (fun u => ?_) hx)
  rw [dotProduct_mulVec, dotProduct_comm]
  refine dotProduct_eq_zero_of_xiPow (hg := hg) (fun u' => ?_) hy
  rw [dotProduct_comm, ← dotProduct_mulVec, ← tensorOfTwo_dotProduct_eq, h]

/-- PAPER. Lemma 21.4 (a). -/
theorem chart_exchange {hg : g ∈ Set.Ioo 0 (g + l)} (α : Alpha hg m) (u u' : Matrix (Fin l) (Fin g) F) :
    tensorOfTwo (xiPow hg m u) (xiPow hg m u') ⬝ᵥ α.sigma F = Dsh α.sh (u' - u) := by
  have e : Matrix.ofPairs (α.sigma F) = (Matrix.ofPairs (α.sigma ℚ)).map (Rat.castHom F) := rfl
  rw [tensorOfTwo_dotProduct_eq, e, α.tmat_sigma, Matrix.map_mul, Matrix.map_mul, Matrix.map_map, Rat.coe_castHom,
    ← mulVec_mulVec, ← mulVec_mulVec, mem_V_iff.1 (xiPow_mem u'), dotProduct_mulVec, ← mulVec_transpose,
    ← transpose_map, pr_transpose, mem_V_iff.1 (xiPow_mem u), Dsh_eq_prod (by simpa using α.row_min) α.cols_le,
    ← Finset.prod_congr rfl fun (i : Fin m) _ => xi_tau_xi ((α.colLen_le i).trans (min_le_left _ _))
      (by have := α.colLen_le i; omega) u u', ← xiPow_dotProduct_mulVec (hg := hg)]
  congr 2
  ext
  simp [Alpha.tau]

theorem Alpha.sigma_ne_zero {hg : g ∈ Set.Ioo 0 δ} (α : Alpha hg m) : α.sigma ℚ ≠ 0 := fun h => by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hg.2.le
  have e := chart_exchange (F := ℚ) α 0 (of fun b a => if b.1 + a.1 + 1 = g then 1 else 0)
  rw [h, dotProduct_zero, sub_zero, eq_comm, Dsh, Finset.prod_eq_zero_iff] at e
  obtain ⟨c, hc, h0⟩ := e
  simpa [eq_zero_of_pow_eq_zero h0] using D_anti (R := ℚ) (Finset.mem_Icc.1 hc).2

/-- The interchange of the factors multiplies `σ_α` by `(-1)^|α|`. -/
theorem Alpha.sigma_swap {hg : g ∈ Set.Ioo 0 δ} (α : Alpha hg m) :
    α.sigma ℚ ∘ Prod.swap = (-1 : ℚ) ^ α.size • α.sigma ℚ := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hg.2.le
  refine sub_eq_zero.1 (eq_zero_of_xiPow₂ (hg := hg)
    (sub_mem (swap_mem_tensorSpan α.sigma_mem) (Submodule.smul_mem _ _ α.sigma_mem)) fun u u' => ?_)
  have e : tensorOfTwo (xiPow hg m u) (xiPow hg m u') ⬝ᵥ α.sigma ℚ ∘ Prod.swap =
      tensorOfTwo (xiPow hg m u') (xiPow hg m u) ⬝ᵥ α.sigma ℚ :=
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => congrArg (· * _) (mul_comm ..)
  rw [dotProduct_sub, dotProduct_smul, e, chart_exchange, chart_exchange,
    ← neg_sub u', ← neg_one_smul ℚ, Dsh_smul (by simpa using α.row_min)]
  exact sub_self _

end QL.Square

/-! ## The highest weight vectors of `V_m ⊗ V_m`: Lemma 21.4 (b) -/

namespace QL.Square

open Matrix MvPolynomial Shape

variable {δ g l m : ℕ} {F : Type} [Field F]

private theorem lowerUni_blk {A : Matrix (Fin g) (Fin g) F} {B : Matrix (Fin l) (Fin l) F} (hA : LowerUni A)
    (hB : LowerUni B) : LowerUni (blk A B) := by
  refine ⟨fun i => ?_, fun i j h => ?_⟩
  · induction i using Fin.addCases <;> simp [blk, hA.1, hB.1]
  · induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [blk]
    exacts [hA.2 _ _ h, hB.2 _ _ (Nat.lt_of_add_lt_add_left h)]

variable {hg : g ∈ Set.Ioo 0 (g + l)} {χ : Fin (g + l) → ℕ}
  {σ : Tab (m • ω (g + l) g) × Tab (m • ω (g + l) g) → F}

variable (hg σ) in
/-- `Q(u, u') = ⟨ξ(u)^m ⊗ ξ(u')^m, σ⟩`. -/
private noncomputable def Q (u u' : Matrix (Fin l) (Fin g) F) : F := tensorOfTwo (xiPow hg m u) (xiPow hg m u') ⬝ᵥ σ

/-- `⟨γ x, σ⟩ = ⟨x, γᵀ σ⟩` for products `x` of two flag vectors. -/
private theorem tensorOfTwo_wordVal_mul {ν : Shape δ} (γ x y : Matrix (Fin δ) (Fin δ) F) (σ : Tab ν × Tab ν → F) :
    tensorOfTwo (wordVal ν.len (γ * x)) (wordVal ν.len (γ * y)) ⬝ᵥ σ =
      tensorOfTwo (wordVal ν.len x) (wordVal ν.len y) ⬝ᵥ (pairRep ν ν).mat γᵀ *ᵥ σ := by
  rw [wordVal_mul, wordVal_mul, ← kronecker_mulVec_tensorOfTwo, Rep.mat_transpose, Rep.mat_kron, mat_wordRep,
    dotProduct_mulVec, vecMul_transpose]

/-- The effect of `γ ξ(u γ₁) = det(γ₁) ξ(γ₂ u)` on `Q(0, ·)`. -/
private theorem Q_blk (A : Matrix (Fin g) (Fin g) F) (B : Matrix (Fin l) (Fin l) F) (u : Matrix (Fin l) (Fin g) F) :
    Q hg ((pairRep _ _).mat (blk A B)ᵀ *ᵥ σ) 0 (u * A) = (A.det ^ m) ^ 2 * Q hg σ 0 (B * u) := by
  have e₀ := wordMat_blk_mulVec (hg := hg) (m := m) A B 0
  rw [Matrix.zero_mul, Matrix.mul_zero] at e₀
  rw [Q, xiPow_eq_wordVal, xiPow_eq_wordVal, ← tensorOfTwo_wordVal_mul, wordVal_mul, wordVal_mul,
    ← xiPow_eq_wordVal (hg := hg), ← xiPow_eq_wordVal (hg := hg), wordMat_blk_mulVec, e₀]
  simp only [Q, dotProduct, tensorOfTwo_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable (hg σ) in
/-- The polynomial `Q₀`, with the columns in the reverse order. -/
private noncomputable def P : MvPolynomial (Fin l × Fin g) F :=
  tensorOfTwo (xiPow hg m 0) (xiPow hg m (of fun b a => X (b, a.rev))) ⬝ᵥ fun p => C (σ p)

private theorem ev_P (u : Matrix (Fin l) (Fin g) F) : ev u (P hg σ) = Q hg σ 0 (u.submatrix id Fin.rev) := by
  have e : (of fun b a => X (b, a.rev)).map (ev u) = u.submatrix id Fin.rev := by
    ext b a
    simp [ev]
  simp only [P, Q, dotProduct, tensorOfTwo_apply, map_sum, map_mul, ev_C, ← xiPow_map, e,
    Matrix.map_zero _ (map_zero _)]

/-- After the reversal of the columns the corner minors are the `± D_c`. -/
private theorem ev_corner_rev {c : ℕ} (hc : c ≤ min l g) (w : Matrix (Fin l) (Fin g) F) :
    ev (w.submatrix id Fin.rev) (corner F l g c) = Equiv.Perm.sign (Fin.revPerm (n := c)) * D c w := by
  obtain ⟨hl, hg⟩ := le_min_iff.1 hc
  rw [ev_corner, D_eq hg hl, ← det_permute']
  congr 1
  ext i j
  rw [cornerMat, of_apply, dite_eq_left ⟨i.2.trans_le hl, j.2.trans_le hg⟩]
  exact congrArg (w _) (Fin.ext (by simp only [Fin.val_rev, Fin.revPerm_apply]; omega))

/-- A minor `ξ(u)_S` of `γ_u` has degree at most `k` in a variable that occurs only in one column of `u`, with degrees
at most `k`. -/
private theorem degreeOf_xi_le {τ : Type} {x : τ} {k : ℕ} {a₀ : Fin g} {u : Matrix (Fin l) (Fin g) (MvPolynomial τ F)}
    (hu : ∀ b a, degreeOf x (u b a) ≤ if a = a₀ then k else 0) (S : IndexSubset (g + l) g) :
    degreeOf x (xi u S) ≤ k := by
  have hγ (r : Fin (g + l)) (a : Fin g) : degreeOf x (gam u r (Fin.castAdd l a)) ≤ if a = a₀ then k else 0 := by
    induction r using Fin.addCases with
    | left r => by_cases h : r = a <;> simp [gam, one_apply, h]
    | right r => simpa [gam] using hu r a
  rw [xi, compound, of_apply, increasingList_head, det_apply']
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun π _ => ?_)
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [← map_intCast (C : F →+* MvPolynomial τ F), degreeOf_C, zero_add]
  exact (degreeOf_prod_le _ _ _).trans ((Finset.sum_le_sum fun a _ => hγ _ a).trans (by simp))

/-- Proof of 21.4 (b): `Q(u, u')` is a polynomial of degree at most `m` in each entry. A variable `x` that is an entry
of `u` has `k = 1`, `k' = 0`; an entry of `u'` has `k = 0`, `k' = 1`. -/
private theorem degreeOf_Q_le {τ : Type} {x : τ} {k k' : ℕ} {a₀ : Fin g}
    {u u' : Matrix (Fin l) (Fin g) (MvPolynomial τ F)} (hu : ∀ b a, degreeOf x (u b a) ≤ if a = a₀ then k else 0)
    (hu' : ∀ b a, degreeOf x (u' b a) ≤ if a = a₀ then k' else 0) :
    degreeOf x (tensorOfTwo (xiPow hg m u) (xiPow hg m u') ⬝ᵥ fun p => C (σ p)) ≤ m * (k + k') := by
  have e {k} {u : Matrix (Fin l) (Fin g) (MvPolynomial τ F)}
      (hu : ∀ b a, degreeOf x (u b a) ≤ if a = a₀ then k else 0) (A) : degreeOf x (xiPow hg m u A) ≤ m * k :=
    (degreeOf_prod_le _ _ _).trans ((Finset.sum_le_sum fun i _ => degreeOf_xi_le hu _).trans (by simp))
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun p _ => (degreeOf_mul_le _ _ _).trans ?_)
  rw [degreeOf_C, add_zero, mul_add]
  exact (degreeOf_mul_le _ _ _).trans (add_le_add (e hu _) (e hu' _))

/-- Proof of 21.4 (b): `Q₀ = Q(0, ·)` has degree at most `m` in each entry. -/
private theorem degreeOf_P_le (x : Fin l × Fin g) : degreeOf x (P hg σ) ≤ m := by
  refine (degreeOf_Q_le (k := 0) (k' := 1) (a₀ := x.2.rev) (by simp) fun b a => ?_).trans (by simp)
  rw [of_apply, degreeOf_X]
  by_cases h : x = (b, a.rev) <;> simp [h]

section Highest

variable (h : (pairRep (m • ω (g + l) g) (m • ω (g + l) g)).IsHighest χ σ)

include h

/-- `Q(u, u') = Q₀(u' - u)`. -/
private theorem Q_eq (u u' : Matrix (Fin l) (Fin g) F) : Q hg σ u u' = Q hg σ 0 (u' - u) := by
  have e := tensorOfTwo_wordVal_mul (gam u) (gam 0) (gam (u' - u)) σ
  rw [h.fix (gam u)ᵀ ⟨gam_apply_self u, fun _ _ => gam_apply_of_lt u⟩, ← gam_add, ← gam_add, add_zero,
    add_sub_cancel] at e
  simpa only [Q, xiPow_eq_wordVal] using e

/-- `Q₀` is invariant under the row and column operations. -/
private theorem Q_lowerUni {A : Matrix (Fin g) (Fin g) F} {B : Matrix (Fin l) (Fin l) F} (hA : LowerUni A)
    (hB : LowerUni B) (u : Matrix (Fin l) (Fin g) F) : Q hg σ 0 (u * A) = Q hg σ 0 (B * u) := by
  have e := Q_blk (hg := hg) (σ := σ) A B u
  rw [h.fix (blk A B)ᵀ (lowerUni_blk hA hB), det_of_isLowerTriangular A fun i j => hA.2 i j] at e
  simpa [hA.1] using e

/-- Diagonal matrices multiply `Q₀` by a character. -/
private theorem Q_diagonal [CharZero F] {s : Fin l → F} {t : Fin g → F} (hs : ∀ b, s b ≠ 0) (ht : ∀ a, t a ≠ 0)
    (u : Matrix (Fin l) (Fin g) F) :
    (∏ a, t a ^ χ (Fin.castAdd l a)) * (∏ b, s b ^ χ (Fin.natAdd g b)) * Q hg σ 0 (u * diagonal t) =
      (∏ a, t a ^ (2 * m)) * Q hg σ 0 (diagonal s * u) := by
  have e := Q_blk (hg := hg) (σ := σ) (diagonal t) (diagonal s) u
  rw [blk_diagonal, diagonal_transpose, (Rep.mem_weightSpace_iff _).1 h.mem _ (Fin.addCases (by simpa) (by simpa)), Q,
    dotProduct_smul, det_diagonal] at e
  simpa [Q, Fin.prod_univ_add, ← Finset.prod_pow, ← pow_mul, mul_comm m] using e

/-- The two invariances of `Q₀`, with the columns in the reverse order. -/
private theorem semiInv_P [CharZero F] : SemiInv (P hg σ) fun b => χ (Fin.natAdd g b) where
  left a u ha := by
    rw [ev_P, ev_P, submatrix_mul _ _ id id Fin.rev Function.bijective_id, submatrix_id_id,
      ← Q_lowerUni h .one ha, Matrix.mul_one]
  right b u hb := by
    rw [ev_P, ev_P, submatrix_mul _ _ id Fin.rev Fin.rev Fin.rev_bijective,
      Q_lowerUni h (A := b.submatrix Fin.rev Fin.rev)
      ⟨fun _ => hb.1 _, fun i j hij => hb.2 j.rev i.rev (Fin.rev_lt_rev.2 hij)⟩ .one, Matrix.one_mul]
  tor s u hs := by
    rw [ev_P, ev_P, submatrix_mul _ _ id id Fin.rev Function.bijective_id, submatrix_id_id]
    simpa using (Q_diagonal (hg := hg) h hs (t := 1) (by simp) (u.submatrix id Fin.rev)).symm

end Highest

/-- PAPER. Lemma 21.4 (b), over every field of characteristic zero. -/
theorem chart_highest [CharZero F] (hg : g ∈ Set.Ioo 0 δ) {χ : Fin δ → ℕ} {σ : Tab (m • ω δ g) × Tab (m • ω δ g) → F}
    (hσ : σ ∈ VV (m • ω δ g) (m • ω δ g) F) (h : (pairRep (m • ω δ g) (m • ω δ g)).IsHighest χ σ) :
    ∃ (α : Alpha hg m) (z : F), σ = z • α.sigma F := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hg.2.le
  obtain ⟨u₀, hu₀⟩ : ∃ u, Q hg σ 0 u ≠ 0 := by
    by_contra! h0
    exact h.ne_zero (eq_zero_of_xiPow₂ hσ fun u u' => (Q_eq h u u').trans (h0 _))
  have hP : P hg σ ≠ 0 := fun h0 => hu₀ (by simpa [h0, Fin.rev_involutive.comp_self] using
    (ev_P (hg := hg) (σ := σ) (u₀.submatrix id Fin.rev)).symm)
  obtain ⟨-, he⟩ := (semiInv_P (hg := hg) h).eq_cornerMon hP
  generalize ev _ (P hg σ) = x, pivExp g _ = a at he
  set colCount : ℕ → ℕ := fun c => a c - a (c + 1)
  have cols_le : ∑ k ∈ Finset.range (min l g), colCount k ≤ m := by
    have hl : 0 < l := by have := hg.2; omega
    have hx : x ≠ 0 := fun h0 => hP (by rw [he, h0, C_0, zero_mul])
    have corner_degree_le := degreeOf_P_le (hg := hg) (σ := σ) (⟨0, hl⟩, ⟨0, hg.1⟩)
    rwa [he, degreeOf_C_mul _ _ (mem_nonZeroDivisors_of_ne_zero hx), degreeOf_cornerMon] at corner_degree_le
  let lam : Shape (g + l) := ∑ k ∈ Finset.range (min l g), colCount k • ω (g + l) (k + 1)
  have hk {k : ℕ} (hk : k ∈ Finset.range (min l g)) : k + 1 ≤ g + l := by have := Finset.mem_range.1 hk; omega
  have hlam : lam ∈ Aset (g + l) g m := by
    refine mem_Aset.2 ⟨le_trans (le_of_eq ?_) cols_le, ?_⟩
    · rw [cols_sum]
      exact Finset.sum_congr rfl fun k h => by rw [cols_smul, cols_ω k.succ_pos (hk h), mul_one]
    · rw [row_sum]
      exact Finset.sum_eq_zero fun k h => by
        rw [row_smul, row_ω (hk h), ite_eq_right (by have := Finset.mem_range.1 h; omega), mul_zero]
  have hD (w : Matrix (Fin l) (Fin g) F) :
      Dsh lam w = ∏ k ∈ Finset.range (min l g), D (k + 1) w ^ colCount k := by
    rw [Dsh, min_comm, ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
    refine Finset.prod_congr rfl fun k h => ?_
    rw [add_comm 1, mult_sum, Finset.sum_eq_single k (fun j hj hjk => ?_) (fun h' => absurd h h'), mult_smul,
      mult_ω k.succ_pos (hk h), ite_eq_left rfl, mul_one]
    rw [mult_smul, mult_ω j.succ_pos (hk hj), ite_eq_right (by omega), mul_zero]
  refine ⟨⟨lam, hlam⟩, x * ∏ k ∈ Finset.range (min l g),
    (Equiv.Perm.sign (Fin.revPerm (n := k + 1)) : F) ^ colCount k,
    sub_eq_zero.1 (eq_zero_of_xiPow₂ (hg := hg) (sub_mem hσ (Submodule.smul_mem _ _ (Alpha.sigma_mem _)))
      fun u u' => ?_)⟩
  have e₁ := ev_P (hg := hg) (σ := σ) ((u' - u).submatrix id Fin.rev)
  rw [he, map_mul, ev_C, cornerMon, map_prod, Finset.prod_congr rfl fun k h => by
    rw [map_pow, ev_corner_rev (Finset.mem_range.1 h), mul_pow], Finset.prod_mul_distrib, ← hD, submatrix_submatrix,
    Fin.rev_involutive.comp_self] at e₁
  rw [dotProduct_sub, dotProduct_smul, chart_exchange ⟨lam, hlam⟩, ← Q, Q_eq h, smul_eq_mul, mul_assoc]
  exact sub_eq_zero.2 e₁.symm

end QL.Square
