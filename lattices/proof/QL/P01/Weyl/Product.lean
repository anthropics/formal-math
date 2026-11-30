/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Weyl.PieriNorm
import QL.P01.Shape.Basic
import QL.LinAlg.Tensor.Two
import QL.P01.Shape.Dominance
import QL.P01.Weyl.Standard
public import QL.P01.Weyl.Pieri
import QL.P01.Weyl.Irreducible

/-! # The tensor product of two Weyl modules (Lemma 20.15, Theorem 20.16) -/

public section

namespace QL

open Matrix Finset

open scoped Kronecker

variable {δ l : ℕ} {ν ν' lam : Shape δ}

private theorem chain_conj {c : Fin (l + 1) → ℕ}
    (f : ∀ (μ μ' : Shape δ) (c : ℕ) (_ : IndexSubset δ c), Matrix (Tab μ') (Tab μ × IndexSubset δ c) ℚ) (P : Word δ c)
    (N : Matrix (Tab ν) (Tab ν) ℚ) : chain f lam ν P * (N ⊗ₖ 1) * (chain f lam ν P)ᵀ =
      chain f lam (c := Fin.tail c) (ν.addVec (indicatorVector (P 0).1)) (fun j => P j.succ) *
        ((f ν _ _ (P 0) * (N ⊗ₖ 1) * (f ν _ _ (P 0))ᵀ) ⊗ₖ 1) *
        (chain f lam (c := Fin.tail c) (ν.addVec (indicatorVector (P 0).1)) fun j => P j.succ)ᵀ := by
  have e : N ⊗ₖ (1 : Matrix (Word δ c) (Word δ c) ℚ) = (N ⊗ₖ 1 ⊗ₖ 1).submatrix (splitEquiv ν c) (splitEquiv ν c) := by
    ext p q
    have : p.2 = q.2 ↔ (splitEquiv ν c p).1.2 = (splitEquiv ν c q).1.2 ∧ (splitEquiv ν c p).2 = (splitEquiv ν c q).2 :=
      (Word.consEquiv c).apply_eq_iff_eq.symm.trans Prod.ext_iff
    simp only [submatrix_apply, kroneckerMap_apply, one_apply, this, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl
  rw [chain_succ, e, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, Equiv.coe_refl, submatrix_id_id,
    transpose_mul, ← kroneckerMap_transpose, transpose_one]
  simp only [← Matrix.mul_assoc]
  congr 1
  simp only [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]

/-- Proof of 20.15 (c): as the `W_(μ,S) W_(μ,S)*` are scalars, `W̌ W̌*` is their product `Π(P)`. -/
theorem pathW_mul_transpose {c : Fin l → ℕ} {P : Word δ c} (h : P.Dominant ν) (hl : ⇑lam = ⇑ν + P.wt) :
    pathW ν lam P * (pathW ν lam P)ᵀ = ν.pathNorm P • pr lam := by
  rw [pathW, transpose_mul, ← kroneckerMap_transpose, pr_transpose, transpose_one, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ _ (pr ν ⊗ₖ 1), ← mul_kronecker_mul, pr_mul_self, Matrix.mul_one]
  induction l generalizing ν with
  | zero =>
    obtain rfl : lam = ν := DFunLike.coe_injective (by simpa [Word.wt] using hl)
    have e (B p) : chain (fun μ μ' _ => pieriW μ μ') lam lam P B p = if B = p.1 then 1 else 0 := dite_eq_left rfl
    ext B B'
    simp [e, mul_apply, Fintype.sum_prod_type, Shape.pathNorm]
  | succ l ih =>
    have h0 := Shape.coe_addVec h.tail.1
    rw [chain_conj, ← projOf_VCol, (pieriW_mem h0).2.1, pieriW_mul_transpose h0, smul_kronecker, Matrix.mul_smul,
      Matrix.smul_mul, ih h.tail.2, smul_smul, Shape.pathNorm_succ h]
    rw [hl, h0, add_assoc, Word.wt, Fin.sum_univ_succ]
    rfl

/-- `τ_A(b_Q)` as a linear function of `A`. -/
private noncomputable def tauLin (Q : Tab ν') : Matrix (Tab lam) (Tab ν × Tab ν') ℚ →ₗ[ℚ] ℚ where
  toFun A := tauB A Q
  map_add' A B := by simp [tauB, tauTop, add_mulVec]
  map_smul' z A := by simp [tauB, tauTop, smul_mulVec]

private theorem tauB_sub (A B : Matrix (Tab lam) (Tab ν × Tab ν') ℚ) (Q : Tab ν') :
    tauB (A - B) Q = tauB A Q - tauB B Q := (tauLin Q).map_sub A B

/-- Proof of 20.15 (a): for the largest `P₀` with `z_(P₀) ≠ 0`, the map `A = ∑ z_P R̃_P` has `τ_A(b_(P₀)) = z_(P₀) ≠ 0`.
-/
private theorem exists_tauB_eq {z : {α : Path ν ν' // α.shape = lam} → ℚ} {β} (hz : z β ≠ 0) :
    ∃ α : {α : Path ν ν' // α.shape = lam}, β.1.tab.key ≤ α.1.tab.key ∧
      tauB (∑ α', z α' • pathTilde ν lam α'.1.tab) α.1.tab ≠ 0 := by
  obtain ⟨α, hα, hmax⟩ := Set.exists_max_image {α | z α ≠ 0} (·.1.tab.key) (Set.toFinite _) ⟨β, hz⟩
  have hl (α : {α : Path ν ν' // α.shape = lam}) : ⇑lam = ⇑ν + α.1.tab.wt := (congrArg DFunLike.coe α.2).symm
  refine ⟨α, hmax β hz, ne_of_eq_of_ne ((map_sum (tauLin α.1.tab) ..).trans ?_) hα⟩
  simp only [map_smul, smul_eq_mul]
  refine (sum_eq_single α (fun α' _ hne => mul_eq_zero.2 (or_iff_not_imp_left.2 fun h0 => ?_)) (by simp)).trans
    ((congrArg _ (tauB_pathTilde_self α.1.dominant (hl α))).trans (mul_one _))
  exact tauB_pathTilde_of_lt α'.1.dominant (hl α') α.1.dominant.1 ((hmax α' h0).lt_of_ne fun e =>
      hne (Subtype.ext (Path.tab_injective (Word.key_injective e))))

/-- Lemma 20.15 (a): the `R̃_P'` are linearly independent, as the matrix of the `τ_A(b_P'')` is unitriangular. -/
theorem linearIndependent_pathTilde (ν ν' lam : Shape δ) :
    LinearIndependent ℚ fun α : {α : Path ν ν' // α.shape = lam} => pathTilde ν lam α.1.tab := by
  refine Fintype.linearIndependent_iff.2 fun z hz β => by_contra fun h0 => ?_
  obtain ⟨α, -, h⟩ := exists_tauB_eq h0
  exact h (hz ▸ (tauLin α.1.tab).map_zero)

/-- (Multiplicities), for the set `𝒜(ν,ν')`. -/
private theorem finrank_pairHom_eq_card (ν ν' lam : Shape δ) :
    Module.finrank ℚ (PairHom ν ν' lam) = #{α : Path ν ν' | α.shape = lam} := by
  rw [finrank_pairHom, eq_comm]
  refine card_bij (fun α _ => α.tab) (fun α hα => ?_) (fun _ _ _ _ e => Path.tab_injective e) fun P hP => ?_
  · exact mem_filter.2 ⟨mem_univ _, α.dominant, congrArg DFunLike.coe (mem_filter.1 hα).2⟩
  · exact ⟨⟨P, (mem_filter.1 hP).2.1⟩, mem_filter.2 ⟨mem_univ _, DFunLike.coe_injective (mem_filter.1 hP).2.2⟩, rfl⟩

/-- Lemma 20.15 (a): with `linearIndependent_pathTilde`, the `R̃_P'` form a basis of `𝓜_λ`. -/
theorem span_pathTilde (ν ν' lam : Shape δ) :
    Submodule.span ℚ ((fun α : Path ν ν' => pathTilde ν lam α.tab) '' {α | α.shape = lam}) = PairHom ν ν' lam := by
  refine Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.2 (Set.forall_mem_image.2 fun α hα => pathTilde_mem α.dominant (hα ▸ α.coe_shape))) ?_
  rw [finrank_pairHom_eq_card, ← Fintype.card_subtype, Set.image_eq_range]
  exact finrank_span_eq_card (linearIndependent_pathTilde ν ν' lam)

/-- Lemma 20.15 (a): those with `P' ⊏ P` span `𝓜_(⊏P)`; `A ⊏ B` is `A.key < B.key`. -/
theorem span_pathTilde_below (α : Path ν ν') : Submodule.span ℚ ((fun α' : Path ν ν' => pathTilde ν α.shape α'.tab) ''
    {α' | α'.shape = α.shape ∧ α'.tab.key < α.tab.key}) = homBelow ν α.shape α.tab := by
  refine le_antisymm (Submodule.span_le.2 (Set.forall_mem_image.2 fun α' h =>
    ⟨pathTilde_mem α'.dominant (h.1 ▸ α'.coe_shape), fun Q hQ _ hle =>
      tauB_pathTilde_of_lt α'.dominant (h.1 ▸ α'.coe_shape) hQ (h.2.trans_le hle)⟩)) fun A hA => ?_
  have h := hA.1
  rw [← span_pathTilde, Set.image_eq_range, Submodule.mem_span_range_iff_exists_fun] at h
  obtain ⟨z, rfl⟩ := h
  refine sum_mem fun β _ => ?_
  by_cases h0 : z β = 0
  · rw [h0, zero_smul]
    exact zero_mem _
  obtain ⟨α', hle, h⟩ := exists_tauB_eq h0
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β.1, ⟨β.2, hle.trans_lt (not_le.1 fun h' =>
    h (hA.2 _ α'.1.dominant.1 (congrArg DFunLike.coe α'.2) h'))⟩, rfl⟩)

private theorem Path.tauB_R_self (α : Path ν ν') : tauB α.R α.tab = 1 := by
  have h := (pathR_spec ν α.shape α.tab).1.2 _ α.dominant.1 rfl le_rfl
  rwa [tauB_sub, tauB_pathTilde_self α.dominant rfl, sub_eq_zero, eq_comm] at h

private theorem Path.tauB_R_of_lt (α : Path ν ν') {Q : Tab ν'} (hQ : Word.Semistandard Q) (hw : ⇑ν + Q.wt = α.shape)
    (hlt : α.tab.key < Q.key) : tauB α.R Q = 0 := by
  have h := (pathR_spec ν α.shape α.tab).1.2 _ hQ hw hlt.le
  rwa [tauB_sub, tauB_pathTilde_of_lt α.dominant rfl hQ hlt, zero_sub, neg_eq_zero] at h

/-- A map with the values of (20.4) differs from `R_α` by an element of `𝓜_(⊏P)`. -/
private theorem Path.sub_R_mem (α : Path ν ν') {A : Matrix (Tab α.shape) (Tab ν × Tab ν') ℚ}
    (hA : A ∈ PairHom ν ν' α.shape) (h1 : tauB A α.tab = 1)
    (h0 : ∀ Q : Tab ν', Word.Semistandard Q → Q.wt = α.tab.wt → α.tab.key < Q.key → tauB A Q = 0) :
    A - α.R ∈ homBelow ν α.shape α.tab := by
  refine ⟨sub_mem hA α.R_mem, fun Q hQ hw hle => ?_⟩
  rw [tauB_sub, sub_eq_zero]
  obtain e | hlt := hle.eq_or_lt
  · rw [← Word.key_injective e, h1, α.tauB_R_self]
  · rw [h0 Q hQ (add_left_cancel hw) hlt, α.tauB_R_of_lt hQ hw hlt]

/-- Lemma 20.15 (b). -/
theorem Path.eq_R_iff (α : Path ν ν') {A : Matrix (Tab α.shape) (Tab ν × Tab ν') ℚ} : A = α.R ↔
    A ∈ PairHom ν ν' α.shape ∧ (∀ B ∈ homBelow ν α.shape α.tab, homInner A B = 0) ∧ tauB A α.tab = 1 ∧
      ∀ Q : Tab ν', Word.Semistandard Q → Q.wt = α.tab.wt → α.tab.key < Q.key → tauB A Q = 0 := by
  refine ⟨?_, fun ⟨hA, ho, h1, h0⟩ => sub_eq_zero.1 (by_contra fun hne => ?_)⟩
  · rintro rfl
    exact ⟨α.R_mem, (pathR_spec ..).2, α.tauB_R_self, fun Q hQ hw =>
      α.tauB_R_of_lt hQ (congrArg (⇑ν + ·) hw)⟩
  · have h := α.sub_R_mem hA h1 h0
    refine (HomTo.homInner_self_pos h.1 hne).ne' ?_
    rw [homInner, Matrix.sub_mul, Matrix.sub_apply, sub_eq_zero]
    exact (ho _ h).trans ((pathR_spec ..).2 _ h).symm

/-- The restriction `W` of `W̌` to `V_ν ⊗ V_ν'` (proof of 20.15). -/
private noncomputable def Path.W (α : Path ν ν') : Matrix (Tab α.shape) (Tab ν × Tab ν') ℚ :=
  pathW ν α.shape α.tab * projOf (VV ν ν' ℚ)

private theorem Path.W_mem (α : Path ν ν') : α.W ∈ PairHom ν ν' α.shape :=
  have hW := pathW_mem (lam := α.shape) α.dominant
  ⟨hW.1.mul invariant_VV.isEquivariant_projOf, by rw [W, Matrix.mul_assoc, projOf_mul_self],
    by rw [W, ← Matrix.mul_assoc, hW.2.2]⟩

private theorem Path.W_eq (α : Path ν ν') :
    α.W = chain (fun μ μ' _ => pieriW μ μ') α.shape ν α.tab * (pr ν ⊗ₖ pr ν') := by
  rw [W, pathW, projOf_VV, Matrix.mul_assoc, ← mul_kronecker_mul, pr_mul_self, Matrix.one_mul]

/-- (20.4) for `W`. -/
private theorem Path.tauB_W (α : Path ν ν') {Q : Tab ν'} (hQ : Word.Semistandard Q) :
    (Q = α.tab → tauB α.W Q = 1) ∧ (α.tab.key < Q.key → tauB α.W Q = 0) := by
  rw [show tauB α.W Q = tauB (pathW ν α.shape α.tab) Q by
    rw [tauB, tauTop, W, ← mulVec_mulVec, projOf_mulVec, tauB, tauTop]
    exact mem_tensorBy hw_mem_V (bVec_mem_VW Q)]
  exact tauB_of_prec (pathW_top_self α.dominant rfl) (fun _ => prec_of_pathW_ne_zero α.dominant rfl) hQ

/-- PAPER. (20.4), in the proof of Lemma 20.15: for `A = R̃_P` and for `A = W`, the restriction to `V_ν ⊗ V_ν'` of the
composition of the Pieri maps, `τ_A(b_P) = 1`, and `τ_A(b_Q) = 0` unless `Q ⊑ P`. -/
theorem Path.tau (α : Path ν ν') {A : Matrix (Tab α.shape) (Tab ν × Tab ν') ℚ} (hA : A = pathTilde ν α.shape α.tab ∨
    A = chain (fun μ μ' _ => pieriW μ μ') α.shape ν α.tab * (pr ν ⊗ₖ pr ν')) :
    tauB A α.tab = 1 ∧ ∀ Q : SST ν', ¬Q.1.key ≤ α.tab.key → tauB A Q.1 = 0 := by
  obtain rfl | rfl := hA
  · exact ⟨tauB_pathTilde_self α.dominant rfl, fun Q h => tauB_pathTilde_of_lt α.dominant rfl Q.2 (not_le.1 h)⟩
  · rw [← α.W_eq]
    exact ⟨(α.tauB_W α.dominant.1).1 rfl, fun Q h => (α.tauB_W Q.2).2 (not_le.1 h)⟩

/-- Proof of 20.15 (c): `W - R̃_P ∈ 𝓜_(⊏P)`, by (20.4). -/
private theorem Path.W_sub_mem (α : Path ν ν') : α.W - pathTilde ν α.shape α.tab ∈ homBelow ν α.shape α.tab := by
  refine ⟨sub_mem α.W_mem (pathTilde_mem α.dominant rfl), fun Q hQ _ hle => ?_⟩
  rw [tauB_sub, sub_eq_zero]
  obtain e | hlt := hle.eq_or_lt
  · rw [← Word.key_injective e, (α.tau (.inr α.W_eq)).1, (α.tau (.inl rfl)).1]
  · rw [(α.tau (.inr α.W_eq)).2 ⟨Q, hQ⟩ hlt.not_ge, (α.tau (.inl rfl)).2 ⟨Q, hQ⟩ hlt.not_ge]

/-- Proof of 20.15 (c): `R_α` is also the component of `W` orthogonal to `𝓜_(⊏P)`, so `⟨R_α, R_α⟩ ≤ ⟨W, W⟩`. -/
private theorem Path.homInner_R_le_W (α : Path ν ν') : homInner α.R α.R ≤ homInner α.W α.W := by
  have h : α.W - α.R ∈ homBelow ν α.shape α.tab := by
    simpa only [sub_add_sub_cancel, R] using add_mem α.W_sub_mem (pathR_spec ν α.shape α.tab).1
  have orthogonal : α.R (top _) ⬝ᵥ (α.W (top _) - α.R (top _)) = 0 := (pathR_spec ..).2 _ h
  have nonneg : 0 ≤ (α.W (top _) - α.R (top _)) ⬝ᵥ (α.W (top _) - α.R (top _)) :=
    sum_nonneg fun _ _ => mul_self_nonneg _
  rw [sub_dotProduct, orthogonal, dotProduct_sub, dotProduct_comm _ (α.R _)] at nonneg
  rw [dotProduct_sub] at orthogonal
  change α.R (top _) ⬝ᵥ α.R (top _) ≤ α.W (top _) ⬝ᵥ α.W (top _)
  linarith

/-- Proof of 20.15 (c): `W W^* = W̌ (1 ⊗ pr_ν') W̌^*`. -/
private theorem Path.W_mul_transpose (α : Path ν ν') :
    α.W * α.Wᵀ = pathW ν α.shape α.tab * (1 ⊗ₖ pr ν') * (pathW ν α.shape α.tab)ᵀ := by
  have e : α.W = pathW ν α.shape α.tab * (1 ⊗ₖ pr ν') := by
    rw [W, VV, projOf_tensorSpan, pathW, Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← pr, pr_mul_self, Matrix.mul_one, pr, pr]
  rw [e, transpose_mul, ← kroneckerMap_transpose, transpose_one, pr_transpose, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ _ (1 ⊗ₖ _), ← mul_kronecker_mul, pr_mul_self, Matrix.mul_one]

/-- Proof of 20.15 (c): `A P A^* ≤ A A^*` for an orthogonal projection `P`. -/
private theorem conj_proj_le {ι κ : Type} [Fintype ι] [Fintype κ] {P : Matrix κ κ ℚ} (hP : P * P = P) (hP' : Pᵀ = P)
    (A : Matrix ι κ ℚ) (y : ι → ℚ) : y ⬝ᵥ (A * P * Aᵀ) *ᵥ y ≤ y ⬝ᵥ (A * Aᵀ) *ᵥ y := by
  simp only [← mulVec_mulVec, dotProduct_mulVec y A, ← mulVec_transpose]
  generalize Aᵀ *ᵥ y = u
  have h : P *ᵥ u ⬝ᵥ P *ᵥ u = u ⬝ᵥ P *ᵥ u := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hP', mulVec_mulVec, hP, dotProduct_comm]
  have h0 : 0 ≤ (u - P *ᵥ u) ⬝ᵥ (u - P *ᵥ u) := sum_nonneg fun _ _ => mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h, dotProduct_comm (P *ᵥ u) u] at h0
  linarith

/-- Lemma 20.15 (c). -/
theorem Path.homInner_R_le (α : Path ν ν') : homInner α.R α.R ≤ ν.pathNorm α.tab := by
  have h := conj_proj_le (P := (1 : Matrix (Tab ν) (Tab ν) ℚ) ⊗ₖ pr ν')
    (by rw [← mul_kronecker_mul, pr_mul_self, Matrix.mul_one])
    (by rw [← kroneckerMap_transpose, transpose_one, pr_transpose]) (pathW ν α.shape α.tab) (Pi.single (top _) 1)
  rw [← α.W_mul_transpose, pathW_mul_transpose α.dominant rfl] at h
  exact α.homInner_R_le_W.trans (by simpa [homInner, pr_top_top] using h)

/-- The Gram-Schmidt process: `R̃_P` is a combination of the `R_P'` with `P' ⊑ P`. -/
private theorem pathTilde_mem_of_pathR {S : Submodule ℚ (Matrix (Tab lam) (Tab ν × Tab ν') ℚ)} {α : Path ν ν'}
    (hα : α.shape = lam) (h : ∀ β : Path ν ν', β.shape = lam → α ≤ β → pathR ν lam β.tab ∈ S) :
    pathTilde ν lam α.tab ∈ S := by
  induction α using WellFoundedGT.induction with | ind α ih =>
  subst hα
  refine (sub_add_cancel _ α.R).subst (motive := (· ∈ S)) (add_mem ?_ (h α rfl le_rfl))
  refine (span_pathTilde_below α).symm.trans_le (Submodule.span_le.2 (Set.forall_mem_image.2 fun β hβ => ?_))
    (pathR_spec ..).1
  have hlt : α < β := Path.lt_iff.2 (.inr ⟨hβ.1.symm, hβ.2⟩)
  exact ih β hlt hβ.1 fun γ hγ hle => h γ hγ (hlt.le.trans hle)

/-- Proof of 20.16, hypothesis (i): the `R_α` with `λ(α) = λ` arise from the basis `(R̃_P)`, in increasing order with
respect to `⊏`, by the Gram-Schmidt process. -/
private theorem gramSchmidt {α : Path ν ν'} (hα : α.shape = lam) :
    let S := Submodule.span ℚ
      ((fun β : Path ν ν' => pathTilde ν lam β.tab) '' {β | β.shape = lam ∧ β.tab.key < α.tab.key})
    pathTilde ν lam α.tab - pathR ν lam α.tab ∈ S ∧ ∀ B ∈ S, homInner (pathR ν lam α.tab) B = 0 := by
  subst hα
  rw [span_pathTilde_below]
  exact pathR_spec ..

/-- Hence none is zero. -/
private theorem Path.R_ne_zero (α : Path ν ν') : α.R ≠ 0 := fun h0 => by
  have h := (gramSchmidt (α := α) rfl).1
  rw [← R, h0, sub_zero] at h
  refine (linearIndependent_pathTilde ν ν' α.shape).notMem_span_image (s := {β | β.1.tab.key < α.tab.key})
    (x := ⟨α, rfl⟩) (lt_irrefl α.tab.key) (Submodule.span_mono ?_ h)
  rintro _ ⟨β, hβ, rfl⟩
  exact ⟨⟨β, hβ.1⟩, hβ.2, rfl⟩

private theorem Path.R_mul_transpose {α β : Path ν ν'} (h : α < β) : α.R * β.Rᵀ = 0 := by
  by_cases e : β.shape = α.shape
  · have hlt : β.tab.key < α.tab.key := ((lt_iff.1 h).resolve_left (e ▸ lt_irrefl _)).2
    have hβ := (gramSchmidt (α := α) rfl).2 _ (sub_mem (Submodule.subset_span ⟨β, ⟨e, hlt⟩, rfl⟩)
      (Submodule.span_mono (Set.image_mono fun γ hγ => And.intro hγ.1 (hγ.2.trans hlt)) (gramSchmidt e).1))
    rw [sub_sub_cancel] at hβ
    have hβ' := pathR_mem β.dominant (e ▸ β.coe_shape)
    unfold R
    generalize β.shape = μ at e
    subst e
    rw [HomTo.mul_transpose (pathR_mem α.dominant rfl) hβ', hβ, zero_smul]
  · exact HomTo.mul_transpose_of_ne α.R_mem β.R_mem e

/-- Theorem 20.16: the triples of Definition 20.14 satisfy the hypotheses of Proposition 20.6. -/
theorem decompHyp_path (ν ν' : Shape δ) : DecompHyp ν ν' Path.shape Path.R Path.π where
  hom α := α.R_mem
  ne_zero := Path.R_ne_zero
  elementary := Path.isElementary_π
  orth α β hne := hne.lt_or_gt.elim Path.R_mul_transpose fun h => transpose_eq_zero.1 <| by
    rw [transpose_mul, transpose_transpose, Path.R_mul_transpose h]
  eq_zero x hx h0 := by
    refine eq_zero_of_forall_hom invariant_VV (fun α : Path ν ν' => α.R_mem.1) (fun lam A hA y hy => ?_) hx h0
    refine (span_pathTilde ν ν' lam).symm.trans_le (Submodule.span_le (p := LinearMap.ker ((mulVecBilin ℚ ℚ).flip y)).2
      (Set.forall_mem_image.2 fun α hα => pathTilde_mem_of_pathR hα fun β hβ _ => ?_)) hA
    subst hβ
    exact hy β
  lt_of_lt α β h := Path.lt_iff.2 (.inl ((Dom.toLex_le h.le).lt_of_ne fun e => h.ne (DFunLike.coe_injective e)))
  triangular α := by
    refine (span_pathTilde_below α).symm.trans_le (Submodule.span_le.2 (Set.forall_mem_image.2 fun β hβ =>
      pathTilde_mem_of_pathR hβ.1 fun γ hγ hle => Submodule.subset_span ?_)) (pathR_spec ..).1
    refine ⟨γ, (Path.lt_iff.2 (.inr ⟨hβ.1.symm, hβ.2⟩)).trans_le hle, hγ.symm, ?_⟩
    generalize α.shape = μ at hγ
    subst hγ
    rfl

/-- Theorem 20.16, first sentence: the triples form a weak Weyl filtration of `V_ν ⊗ V_ν'`. -/
theorem isWeylFil_path (ν ν' : Shape δ) :
    IsWeylFil (pairRep ν ν') (Word.sumEquiv ν.len ν'.len) (VV ν ν' ℚ) Path.shape Path.R Path.π :=
  (decompHyp_path ν ν').isWeylFil

/-- Theorem 20.16 (a): `λ(α) ≤ ν + ν'`, as `λ(α)` is a weight of `𝒯_ν ⊗ 𝒯_ν'`. -/
theorem Path.shape_le (α : Path ν ν') : α.shape ≤ ν + ν' :=
  (congrArg (fun σ => Dom (σ + α.tab.wt) ⇑(ν + ν')) (wt_top ν)).mp (dom_wt_pairRep (top ν, α.tab))

/-- Theorem 20.16 (a): `λ(α)_1 ≤ ν_1 + ν'_1`. -/
theorem Path.cols_shape_le (α : Path ν ν') : α.shape.cols ≤ ν.cols + ν'.cols :=
  (Shape.cols_le_of_le α.shape_le).trans_eq (Shape.cols_add _ _)

/-- Theorem 20.16 (a): `𝒜(ν,ν')` has at most `dim V_ν'` elements. -/
theorem Path.card_le (ν ν' : Shape δ) : Fintype.card (Path ν ν') ≤ dimV ν' := by
  rw [dimV_eq_card]
  exact Fintype.card_le_of_injective (fun α => ⟨α.tab, α.dominant.1⟩) fun _ _ h =>
    tab_injective (congrArg Subtype.val h)

/-- Theorem 20.16 (b): `Π_α ≤ Π(α)`. By `DecompHyp.stdNorm_eq`, `‖R_α‖² = Π_α`. -/
theorem Path.pieceNorm_le (α : Path ν ν') : pieceNorm Path.R α ≤ ν.pathNorm α.tab := α.homInner_R_le

/-- Theorem 20.16 (b): `‖R_α‖² ≤ 𝖽(ν)`. -/
theorem Path.pieceNorm_le_ddProd (α : Path ν ν') : pieceNorm Path.R α ≤ ν.ddProd :=
  α.pieceNorm_le.trans (Shape.potential α.dominant).1

end QL
