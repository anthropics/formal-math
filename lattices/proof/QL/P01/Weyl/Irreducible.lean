/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Weyl.Tab
import QL.P01.Weyl.Corner
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Algebra.MvPolynomial.Funext
import QL.LinAlg.Tensor.Two
public import QL.P01.Weyl.Word

/-! # The irreducible representations and the isotypic components (Fact 20.2) -/

public section

namespace QL

/-! ## Irreducibility of `V_ν`, Schur's lemma, highest weight vectors (Fact 20.2) -/

section Irreducible

open Matrix

variable {δ : ℕ} {F : Type*} [Field F] [CharZero F] {ι : Type} [Fintype ι] [DecidableEq ι]
  {ρ : Rep δ ι} {ν ν' lam lam' : Shape δ}

theorem pr_mulVec_mem_V (x : Tab ν → F) : (pr ν).map Rat.cast *ᵥ x ∈ V ν F := by
  rw [V, ← extQ_VW]
  exact projOf_mulVec_mem_extQ _ x

/-- The coordinate of `γᵀ w` at the top tableau is the inner product of `w` with `γ 𝗉_ν`. -/
theorem mat_transpose_mulVec_top {F : Type*} [Field F] (γ : Matrix (Fin δ) (Fin δ) F) (w : Tab ν → F) :
    ((tabRep ν).mat γᵀ *ᵥ w) (top ν) = w ⬝ᵥ wordVal ν.len γ := by
  rw [Rep.mat_transpose, mat_wordRep, dotProduct_comm]
  exact Finset.sum_congr rfl fun A _ => by rw [wordVal_apply ν.len_le]; rfl

/-- A subrepresentation that contains `𝗉_ν` contains `V_ν`. -/
theorem V_le_of_hw_mem {W : Submodule F (Tab ν → F)} (hW : (tabRep ν).Invariant W) (h : hw ν F ∈ W) : V ν F ≤ W := by
  rw [V, VW_eq_span, Submodule.span_le]
  rintro _ ⟨γ, rfl⟩
  rw [wordVal_eq_mulVec_hw, ← mat_wordRep]
  exact hW.mulVec_mem γ h

/-- A space that contains `γ 𝗉_ν` for all `γ` at which a polynomial `Q ≠ 0` does not vanish contains `V_ν`. -/
theorem V_le_of_ev_ne_zero {W : Submodule F (Tab ν → F)} {Q : MvPolynomial (Fin δ × Fin δ) F} (hQ : Q ≠ 0)
    (h : ∀ γ, ev γ Q ≠ 0 → wordVal ν.len γ ∈ W) : V ν F ≤ W := by
  rw [V, VW_eq_span, Submodule.span_le, Set.range_subset_iff]
  simp only [wordVal_eq_mulVec_hw, ← mat_wordRep] at h ⊢
  exact Rep.mulVec_mem_of_ev_ne_zero hQ h

/-- The standard bilinear form is nondegenerate on `V_ν(F)`. -/
theorem eq_zero_of_forall_dotProduct_wordVal {y : Tab ν → F} (hy : y ∈ V ν F)
    (h : ∀ γ : Matrix (Fin δ) (Fin δ) F, IsUnit γ → y ⬝ᵥ wordVal ν.len γ = 0) : y = 0 := by
  refine eq_zero_of_extQ (extQ_VW.ge hy) fun x hx => (dotProduct_comm ..).trans ?_
  refine (Submodule.span_le (p := LinearMap.ker (dotProductBilin F F y))).2 ?_ (extQ_VW.le hx)
  rintro _ ⟨z, γ, hγ, rfl⟩
  exact (dotProduct_smul ..).trans (smul_eq_zero_of_right _ (h γ hγ))

/-- Fact 20.2 (Irreducibility): `V_ν(F)` is irreducible; its highest weight is `ν` by `isHighest_hw`. -/
theorem irreducibleOn_V (ν : Shape δ) : (tabRep ν).IrreducibleOn (V ν F) := by
  refine ⟨invariant_VW, fun h => isHighest_hw.ne_zero (h ▸ hw_mem_V :), fun W hWV hW => ?_⟩
  refine or_iff_not_imp_left.2 fun h0 => hWV.antisymm (V_le_of_hw_mem hW ?_)
  obtain ⟨w, hw, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨γ, hγ⟩ : ∃ γ, w ⬝ᵥ wordVal ν.len γ ≠ 0 :=
    by_contra fun h => h0 (eq_zero_of_forall_dotProduct_wordVal (hWV hw) fun γ _ => by_contra fun h' => h ⟨γ, h'⟩)
  have h₁ := hW.part_mem (hW.mulVec_mem γᵀ hw) ν
  rw [eq_smul_hw (x := Rep.part _ _ _) fun A hA => ite_eq_right hA, Submodule.smul_mem_iff] at h₁
  · exact h₁
  · rwa [Rep.part, ite_eq_left (by exact wt_top ν), mat_transpose_mulVec_top]

/-- Where the corner minors do not vanish, a matrix is lower unitriangular times upper triangular. -/
private theorem V_le_of_lowerUni {W : Submodule F (Tab ν → F)}
    (h : ∀ γ : Matrix (Fin δ) (Fin δ) F, LowerUni γ → wordVal ν.len γ ∈ W) : V ν F ≤ W := by
  refine V_le_of_ev_ne_zero (cornerMon_ne_zero 1) fun γ hγ => ?_
  obtain ⟨a, b, d, ha, hb, -, rfl⟩ := exists_pivMat γ fun c hc =>
    (ev_corner γ c).symm.trans_ne (ev_corner_ne_zero hγ hc)
  have upper (r s : Fin δ) (hsr : s < r) : (pivMat δ δ d * b) r s = 0 := by
    simp [mul_apply, pivMat, ← Fin.ext_iff, show b r s = 0 from hb.2 s r hsr]
  rw [Matrix.mul_assoc, wordVal_mul_block ν.len_le a fun i r s hr hs => upper r s (hs.trans_le hr)]
  exact W.smul_mem _ (h a ha)

/-- Fact 20.2 (Irreducibility): `V_ν` is spanned by the `γ 𝗉_ν` with `γ` in any Zariski dense subset of the lower
unitriangular matrices (`wordVal_eq_mulVec_hw`). -/
theorem span_wordVal_of_dense {Γ : Set (Matrix (Fin δ) (Fin δ) F)} (h : DenseInLower Γ) :
    Submodule.span F (wordVal ν.len '' Γ) = V ν F := by
  refine le_antisymm (Submodule.span_le.2 (Set.forall_mem_image.2 fun γ _ => wordVal_mem_VW γ))
    (V_le_of_lowerUni fun γ hγ => ?_)
  simp only [wordVal_eq_mulVec_hw, ← mat_wordRep]
  exact Rep.mulVec_mem_of_dense (fun _ hγ' => Submodule.subset_span (Set.mem_image_of_mem _ hγ'))
    fun Q hQ => h.2 Q hQ γ hγ

theorem span_wordVal_lowerUni : Submodule.span F (wordVal ν.len '' {γ | LowerUni γ}) = V ν F :=
  span_wordVal_of_dense ⟨fun _ h => h, fun _ h => h⟩

/-- Two equivariant maps that agree at `𝗉_ν` agree on `V_ν`. -/
theorem IsEquivariant.eq_on_V {A B : Matrix ι (Tab ν) F} (hA : IsEquivariant (tabRep ν) ρ A)
    (hB : IsEquivariant (tabRep ν) ρ B) (h : A *ᵥ hw ν F = B *ᵥ hw ν F) {x : Tab ν → F} (hx : x ∈ V ν F) :
    A *ᵥ x = B *ᵥ x := by
  have h' := V_le_of_hw_mem (hA.sub hB).invariant_ker (by simpa [sub_mulVec, sub_eq_zero] using h) hx
  simpa [sub_mulVec, sub_eq_zero] using h'

/-- An equivariant map from `𝒯_ν` to itself acts on `V_ν` as a scalar. -/
theorem IsEquivariant.mulVec_eq_smul {A : Matrix (Tab ν) (Tab ν) F} (hA : IsEquivariant (tabRep ν) (tabRep ν) A)
    {x : Tab ν → F} (hx : x ∈ V ν F) : A *ᵥ x = A (top ν) (top ν) • x := by
  rw [← one_mulVec x, ← smul_mulVec, one_mulVec]
  refine hA.eq_on_V (IsEquivariant.one.smul _) ?_ hx
  rw [eq_smul_hw (hA.mulVec_mem_weightSpace isHighest_hw.mem), smul_mulVec, one_mulVec, hw, mulVec_single_one]
  rfl

/-- An equivariant map from `𝒯_ν` to `𝒯_ν'` vanishes on `V_ν` unless `ν ≤ ν'`. -/
theorem IsEquivariant.mulVec_eq_zero_of_not_le {A : Matrix (Tab ν') (Tab ν) F}
    (hA : IsEquivariant (tabRep ν) (tabRep ν') A) (h : ¬ν ≤ ν') {x : Tab ν → F} (hx : x ∈ V ν F) : A *ᵥ x = 0 := by
  rw [← zero_mulVec x]
  refine hA.eq_on_V .zero (funext fun B => ?_) hx
  rw [zero_mulVec]
  exact hA.mulVec_mem_weightSpace isHighest_hw.mem B fun e => h ((congrArg (Dom · ν') e).mp (Tab.dom_wt B))

/-- An equivariant map from `V_μ'` to `𝒯_μ` has its values in `V_μ` unless `μ' < μ`. -/
theorem IsEquivariant.mulVec_mem_V {μ μ' : Shape δ} {A : Matrix (Tab μ) (Tab μ') F}
    (hA : IsEquivariant (tabRep μ') (tabRep μ) A) (h : ¬μ' < μ) {x : Tab μ' → F} (hx : x ∈ V μ' F) :
    A *ᵥ x ∈ V μ F := by
  by_cases hle : μ' ≤ μ
  · obtain rfl := hle.eq_of_not_lt h
    exact hA.mulVec_eq_smul hx ▸ Submodule.smul_mem _ _ hx
  · exact hA.mulVec_eq_zero_of_not_le hle hx ▸ Submodule.zero_mem _

/-- An equivariant map from `𝒯_ν` to `𝒯_ν'` maps `V_ν` to the orthogonal complement of `V_ν'`, for `ν ≠ ν'`. -/
theorem IsEquivariant.dotProduct_mulVec_eq_zero {A : Matrix (Tab ν') (Tab ν) F}
    (hA : IsEquivariant (tabRep ν) (tabRep ν') A) (hne : ν ≠ ν') {x : Tab ν → F} {y : Tab ν' → F} (hx : x ∈ V ν F)
    (hy : y ∈ V ν' F) : y ⬝ᵥ A *ᵥ x = 0 := by
  by_cases hle : ν ≤ ν'
  · rw [dotProduct_mulVec, ← mulVec_transpose,
      hA.transpose.mulVec_eq_zero_of_not_le (fun h => hne (hle.antisymm h)) hy, zero_dotProduct]
  · rw [hA.mulVec_eq_zero_of_not_le hle hx, dotProduct_zero]

/-- An equivariant map is injective or zero on `V_ν`. -/
theorem IsEquivariant.injOn_or {B : Matrix ι (Tab ν) F} (h : IsEquivariant (tabRep ν) ρ B) :
    Set.InjOn B.mulVec (V ν F) ∨ ∀ v ∈ V ν F, B *ᵥ v = 0 := by
  have hker : (tabRep ν).Invariant (V ν F ⊓ LinearMap.ker B.mulVecLin) := invariant_VW.inf h.invariant_ker
  refine ((irreducibleOn_V ν).eq_bot_or_eq _ inf_le_left hker).imp (fun e x hx y hy hxy => ?_) fun e v hv => (e.ge hv).2
  exact sub_eq_zero.1 (e.le ⟨sub_mem hx hy, LinearMap.sub_mem_ker_iff.2 hxy⟩)

/-- Fact 20.2 (Isotypic components): the equivariant maps from `V_λ(𝔽)` to itself are scalars. -/
theorem exists_eq_smul_of_equivariant (f : V lam F →ₗ[F] V lam F) (hf : ∀ γ (hγ : IsUnit γ) (x : V lam F),
    (f ⟨(tabRep lam).mat γ *ᵥ x, invariant_VW (d := lam.len) γ hγ x.1 x.2⟩ : Tab lam → F) = (tabRep lam).mat γ *ᵥ f x) :
    ∃ z : F, f = z • LinearMap.id := by
  obtain ⟨A, hA, -, e⟩ := exists_isEquivariant (ρ' := tabRep lam) invariant_VW
    ((V lam F).subtype ∘ₗ f ∘ₗ (LinearEquiv.ofEq _ _ extQ_VW).toLinearMap) fun γ hγ x => hf γ hγ ⟨x, extQ_VW.le x.2⟩
  exact ⟨_, LinearMap.ext fun x => Subtype.ext ((e ⟨x, extQ_VW.ge x.2⟩).symm.trans (hA.mulVec_eq_smul x.2))⟩

/-- Fact 20.2 (Isotypic components): the equivariant maps from `V_λ` to itself are scalars. -/
theorem Hom.eq_smul_pr {A : Matrix (Tab lam) (Tab lam) ℚ} (h : A ∈ HomTo (tabRep lam) (V lam ℚ) lam) :
    A = A (top lam) (top lam) • pr lam := by
  conv_lhs => rw [← h.2.1]
  refine ext_iff_mulVec.2 fun x => ?_
  rw [← mulVec_mulVec, h.1.mulVec_eq_smul (projOf_mulVec_mem _ x), smul_mulVec, pr]

/-- Fact 20.2 (Isotypic components): there is no equivariant map between `V_λ` and `V_λ'` for `λ ≠ λ'`. -/
theorem Hom.eq_zero_of_ne {A : Matrix (Tab lam') (Tab lam) ℚ} (h : A ∈ HomTo (tabRep lam) (V lam ℚ) lam')
    (hne : lam ≠ lam') : A = 0 := by
  refine ext_iff_mulVec.2 fun x => (dotProduct_self_eq_zero.1 ?_).trans (zero_mulVec x).symm
  have := h.1.dotProduct_mulVec_eq_zero hne (projOf_mulVec_mem _ x) (projOf_mul_eq_iff.1 h.2.2 x)
  rwa [mulVec_mulVec, h.2.1] at this

variable {X : Submodule ℚ (ι → ℚ)}

/-- Definition 20.14: `A A'*` is the scalar `⟨A, A'⟩` on `V_λ`. -/
theorem HomTo.mul_transpose {A A' : Matrix (Tab lam) ι ℚ} (h : A ∈ HomTo ρ X lam) (h' : A' ∈ HomTo ρ X lam) :
    A * A'ᵀ = homInner A A' • pr lam := Hom.eq_smul_pr (Hom.mul h (Hom.transpose h'))

theorem HomTo.mul_transpose_of_ne {A : Matrix (Tab lam) ι ℚ} {A' : Matrix (Tab lam') ι ℚ} (h : A ∈ HomTo ρ X lam)
    (h' : A' ∈ HomTo ρ X lam') (hne : lam' ≠ lam) : A * A'ᵀ = 0 := Hom.eq_zero_of_ne (Hom.mul h (Hom.transpose h')) hne

theorem HomTo.trace_mul_transpose {A A' : Matrix (Tab lam) ι ℚ} (h : A ∈ HomTo ρ X lam) (h' : A' ∈ HomTo ρ X lam) :
    (A * A'ᵀ).trace = homInner A A' * dimV lam := by
  rw [HomTo.mul_transpose h h', trace_smul, pr, trace_projOf, smul_eq_mul, dimV]

/-- An equivariant map to `V_λ` is determined by the vector `A* 𝗉_λ`. -/
theorem HomTo.ext_top {A A' : Matrix (Tab lam) ι ℚ} (h : A ∈ HomTo ρ X lam) (h' : A' ∈ HomTo ρ X lam)
    (e : A (top lam) = A' (top lam)) : A = A' := by
  refine transpose_injective ?_
  rw [← (Hom.transpose h).2.1, ← (Hom.transpose h').2.1]
  refine mul_projOf_eq_iff.2 fun x => h.1.transpose.eq_on_V h'.1.transpose ?_
  rwa [hw, mulVec_single_one, mulVec_single_one]

theorem HomTo.homInner_self_pos {A : Matrix (Tab lam) ι ℚ} (h : A ∈ HomTo ρ X lam) (h0 : A ≠ 0) :
    0 < homInner A A := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun e => h0 ?_
  exact HomTo.ext_top h (Submodule.zero_mem _) (dotProduct_self_eq_zero.1 e.symm)

/-! ## Highest weight vectors -/

open Polynomial in
/-- A nonzero subrepresentation contains a highest weight vector: the matrix units `ε_ab` with `a < b` keep the
subrepresentation and lower the number `∑ a σ_a` of a weight `σ`. -/
theorem Rep.Invariant.exists_isHighest {W : Submodule F (ι → F)} (h : ρ.Invariant W) (h0 : W ≠ ⊥) :
    ∃ σ, ∃ x ∈ W, ρ.IsHighest σ x := by
  have hmem {y : ι → F} (hy : y ∈ W) {i : ι} (hi : y i ≠ 0) :
      i ∈ {i | ∃ x ∈ W, x ≠ 0 ∧ x ∈ ρ.weightSpace F (ρ.wt i)} :=
    ⟨ρ.part (ρ.wt i) y, h.part_mem hy _, fun e => hi (by simpa [Rep.part] using congrFun e i),
      fun _ hj => ite_eq_right hj⟩
  obtain ⟨y, hy, hy0⟩ := W.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hy0
  obtain ⟨j, ⟨x, hx, hx0, hxj⟩, hmin⟩ :=
    Set.exists_min_image _ (fun i => ∑ a, a.1 * ρ.wt i a) (Set.toFinite _) ⟨_, hmem hy hi₀⟩
  refine ⟨_, x, hx, isHighest_iff_deriv.2 ⟨hx0, hxj, fun a b hab => funext fun i => by_contra fun hi => ?_⟩⟩
  have mem : (ρ.deriv a b).map Int.cast *ᵥ x ∈ W := Submodule.mem_of_forall_mem_perp fun f hf => by
    have zero : ∑ k, (ρ.mat (1 + single a b X) *ᵥ castVec (C : F →+* _) x) k * C (f k) = 0 := by
      refine Polynomial.funext fun t => ?_
      simpa [eval_finsetSum, ρ.eval_mulVec] using! hf _ (h.mulVec_mem (1 + single a b t) hx)
    rw [dotProduct_comm]
    simpa [finsetSum_coeff, ← ρ.deriv_mulVec] using! congrArg (coeff · 1) zero
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have e := congrArg (fun σ => ∑ c, c.1 * σ c)
    (wt_of_deriv_ne_zero hab.ne (Int.cast_ne_zero.1 (left_ne_zero_of_mul hk)))
  rw [show ρ.wt k = ρ.wt j from by_contra fun e => right_ne_zero_of_mul hk (hxj k e)] at e
  have := hmin i (hmem mem hi)
  simp [mul_add, Finset.sum_add_distrib, Pi.single_apply] at e
  omega

/-- The polynomial `γ ↦ y ⬝ᵥ γ x`. -/
private noncomputable def Rep.form (ρ : Rep δ ι) (y x : ι → F) : MvPolynomial (Fin δ × Fin δ) F :=
  (fun i => MvPolynomial.C (y i)) ⬝ᵥ ρ.mat (genMat δ F) *ᵥ fun i => MvPolynomial.C (x i)

omit [CharZero F] in
private theorem ev_form (y x : ι → F) (γ : Matrix (Fin δ) (Fin δ) F) : ev γ (ρ.form y x) = y ⬝ᵥ ρ.mat γ *ᵥ x := by
  simp [Rep.form, dotProduct, ← ρ.ev_mulVec γ x]

theorem Rep.dotProduct_mat_mulVec {F : Type*} [Field F] (γ : Matrix (Fin δ) (Fin δ) F) (y x : ι → F) :
    y ⬝ᵥ ρ.mat γ *ᵥ x = ρ.mat γᵀ *ᵥ y ⬝ᵥ x := by
  rw [ρ.mat_transpose, mulVec_transpose, dotProduct_mulVec]

private theorem Rep.IsHighest.semiInv {σ σ' : Fin δ → ℕ} {x y : ι → F} (hx : ρ.IsHighest σ x)
    (hy : ρ.IsHighest σ' y) : SemiInv (ρ.form y x) σ' where
  left a γ ha := by
    rw [ev_form, ev_form, ρ.mat_mul, ← mulVec_mulVec, Rep.dotProduct_mat_mulVec a, hy.fix aᵀ ha]
  right b γ hb := by rw [ev_form, ev_form, ρ.mat_mul, ← mulVec_mulVec, hx.fix b hb]
  tor s γ hs := by
    rw [ev_form, ev_form, ρ.mat_mul, ← mulVec_mulVec, Rep.dotProduct_mat_mulVec (diagonal s), diagonal_transpose,
      ρ.mem_weightSpace_iff.1 hy.mem s hs, smul_dotProduct, smul_eq_mul]

/-- The matrix coefficient of two highest weight vectors vanishes unless they have the same weight, a shape `λ`; then it
is a multiple of that of `𝗉_λ`. -/
theorem Rep.IsHighest.dotProduct_mat {σ σ' : Fin δ → ℕ} {x y : ι → F} (hx : ρ.IsHighest σ x) (hy : ρ.IsHighest σ' y) :
    (∀ γ, y ⬝ᵥ ρ.mat γ *ᵥ x = 0) ∨ ∃ lam : Shape δ, σ = lam ∧ σ' = lam ∧
      ∀ γ, y ⬝ᵥ ρ.mat γ *ᵥ x = (y ⬝ᵥ x) * wordVal lam.len γ (top lam) := by
  by_cases h0 : ρ.form y x = 0
  · exact .inl fun γ => by rw [← ev_form, h0, map_zero]
  have one : pivMat δ δ 1 = (1 : Matrix _ _ F) := Matrix.ext fun _ _ => if_congr Fin.ext_iff.symm rfl rfl
  obtain ⟨h₁, he⟩ := (hx.semiInv hy).eq_cornerMon h0
  rw [one, ev_form, ρ.mat_one, one_mulVec] at he
  let lam : Shape δ := ⟨σ', fun a b hab => by simpa [pivExp] using h₁ (Fin.le_def.1 hab)⟩
  have hv (γ) : ev γ ((tabRep lam).form (hw lam F) (hw lam F)) = wordVal lam.len γ (top lam) := by
    rw [ev_form, mat_wordRep, ← wordVal_eq_mulVec_hw, hw, single_one_dotProduct]
  have h1 : wordVal lam.len (1 : Matrix (Fin δ) (Fin δ) F) (top lam) = 1 := by simp [wordVal_one_eq_hw, hw]
  obtain ⟨-, he'⟩ := ((isHighest_hw (F := F) (ν := lam)).semiInv isHighest_hw).eq_cornerMon
    fun h => by simpa [h, h1] using hv 1
  rw [one, hv, h1, MvPolynomial.C_1, one_mul] at he'
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun h : y ⬝ᵥ x = 0 => h0 (by simp [he, h])
  have wt_x : ρ.wt i = σ := by_contra fun h => right_ne_zero_of_mul hi (hx.mem i h)
  have wt_y : ρ.wt i = σ' := by_contra fun h => left_ne_zero_of_mul hi (hy.mem i h)
  refine .inr ⟨lam, wt_x.symm.trans wt_y, rfl, fun γ => ?_⟩
  rw [← ev_form, ← hv, he, he', _root_.map_mul, ev_C]
  rfl

/-- A rational component of a highest weight vector is a highest weight vector, unless it is zero. -/
theorem Rep.IsHighest.comp_dual {σ : Fin δ → ℕ} {x : ι → F} (hx : ρ.IsHighest σ x) (φ : Module.Dual ℚ F)
    (h0 : φ ∘ x ≠ 0) : ρ.IsHighest σ (φ ∘ x) := by
  refine ⟨h0, fun j hj => by simp [hx.mem j hj], fun n hn => ?_⟩
  have hn' : UpperUni (n.map (Rat.castHom F)) := ⟨fun a => by simp [show n a a = 1 from hn.1 a],
    fun a b hab => by simp [show n b a = 0 from hn.2 a b hab]⟩
  rw [← map_ratCast_self (ρ.mat n), ← comp_ratCast_mulVec, ← Rat.coe_castHom, ← ρ.mat_map, hx.fix _ hn']

/-- The weight of a highest weight vector is a shape. -/
theorem Rep.IsHighest.antitone {σ : Fin δ → ℕ} {x : ι → F} (hx : ρ.IsHighest σ x) : Antitone σ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx.ne_zero
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℚ (x i)).1 hi)
  have hx' := hx.comp_dual φ fun e => hφ (congrFun e i)
  obtain h | ⟨lam, rfl, -⟩ := hx'.dotProduct_mat hx'
  · exact absurd (by simpa [ρ.mat_one] using h 1) hx'.ne_zero
  · exact lam.antitone

/-- A linear map factors through a linear map with a smaller kernel. -/
theorem exists_comp_eq_of_ker_le {K M N P : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup P] [Module K P] (p : M →ₗ[K] N) (q : M →ₗ[K] P) (h : ∀ c, p c = 0 → q c = 0) :
    ∃ g : N →ₗ[K] P, ∀ c, g (p c) = q c := by
  obtain ⟨g, hg⟩ := (((LinearMap.ker p).liftQ q h) ∘ₗ p.quotKerEquivRange.symm.toLinearMap).exists_extend
  exact ⟨g, fun c => (LinearMap.congr_fun hg ⟨_, c, rfl⟩).trans
    (congrArg ((LinearMap.ker p).liftQ q h) (p.quotKerEquivRange_symm_apply_image c ⟨c, rfl⟩))⟩

omit [Fintype ι] [DecidableEq ι] [CharZero F] in
theorem transpose_mulVec_hw (A : Matrix (Tab lam) ι F) : Aᵀ *ᵥ hw lam F = A (top lam) := mulVec_single_one _ _

/-- A highest weight vector of `X` of weight `λ` is `A* 𝗉_λ` for an equivariant map `A` from `X` to `V_λ`. -/
theorem Rep.IsHighest.exists_hom {x : ι → ℚ} (hx : ρ.IsHighest lam x) (hX : ρ.Invariant X) (hxX : x ∈ X) :
    ∃ A ∈ HomTo ρ X lam, A (top lam) = x := by
  obtain h | ⟨_, hl, -, h⟩ := hx.dotProduct_mat hx
  · exact absurd (by simpa [ρ.mat_one] using h 1) hx.ne_zero
  obtain rfl := DFunLike.coe_injective hl
  have key (γ γ' : Matrix (Fin δ) (Fin δ) ℚ) :
      ρ.mat γ *ᵥ x ⬝ᵥ ρ.mat γ' *ᵥ x = (x ⬝ᵥ x) * (wordVal lam.len γ ⬝ᵥ wordVal lam.len γ') := by
    have := wordVal_dotProduct lam.len_le 1 γ γ'
    rw [wordMat_one, one_mulVec, Matrix.mul_one] at this
    rw [this, ← transpose_transpose γ, ← Rep.dotProduct_mat_mulVec, mulVec_mulVec, ← ρ.mat_mul, h]
    rfl
  obtain ⟨g, hg⟩ := exists_comp_eq_of_ker_le (Finsupp.linearCombination ℚ (wordVal lam.len))
    (Finsupp.linearCombination ℚ fun γ => ρ.mat γ *ᵥ x) fun c hc => dotProduct_self_eq_zero.1 <| by
      rw [← mul_zero (x ⬝ᵥ x), ← dotProduct_self_eq_zero.2 hc]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_dotProduct, dotProduct_sum, smul_dotProduct,
        dotProduct_smul, key, Finset.mul_sum, smul_eq_mul, mul_left_comm (x ⬝ᵥ x)]
  have hg' (γ) : LinearMap.toMatrix' g *ᵥ wordVal lam.len γ = ρ.mat γ *ᵥ x := by simpa using hg (Finsupp.single γ 1)
  have hB : LinearMap.toMatrix' g * pr lam ∈ Hom (tabRep lam) ρ (V lam ℚ) X := by
    refine ⟨fun γ hγ => ?_, by rw [Matrix.mul_assoc, ← pr, pr_mul_self], projOf_mul_eq_iff.2 fun z => ?_⟩
    · rw [Matrix.mul_assoc, isEquivariant_pr lam γ hγ, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      refine mul_projOf_eq_iff.2 fun v hv => ?_
      rw [V, VW_eq_span] at hv
      refine (Submodule.span_le (p := LinearMap.eqLocus (mulVecLin _) (mulVecLin _))).2 ?_ hv
      rintro _ ⟨γ', rfl⟩
      change _ *ᵥ _ = _ *ᵥ _
      rw [← mulVec_mulVec, ← mulVec_mulVec, mat_wordRep, ← wordVal_mul, hg', hg', ρ.mat_mul, mulVec_mulVec]
    · have hv := projOf_mulVec_mem (V lam ℚ) z
      rw [V, VW_eq_span] at hv
      rw [← mulVec_mulVec, pr, V, VW_eq_span]
      refine (Submodule.span_le (p := X.comap (mulVecLin _))).2 ?_ hv
      rintro _ ⟨γ, rfl⟩
      exact Submodule.mem_comap.2 ((hg' γ).symm ▸ hX.mulVec_mem γ hxX : _ *ᵥ _ ∈ X)
  refine ⟨_, Hom.transpose hB, (transpose_mulVec_hw _).symm.trans ?_⟩
  rw [transpose_transpose, ← mulVec_mulVec, pr_mulVec_hw, ← wordVal_one_eq_hw, hg', ρ.mat_one, one_mulVec]

/-- If `A ∈ HomTo ρ X λ` is not zero, `A* 𝗉_λ` is a highest weight vector of `X`. -/
theorem HomTo.isHighest_top {A : Matrix (Tab lam) ι ℚ} (h : A ∈ HomTo ρ X lam) (h0 : A ≠ 0) :
    ρ.IsHighest lam (A (top lam)) ∧ A (top lam) ∈ X := by
  rw [← transpose_mulVec_hw A]
  refine ⟨h.1.transpose.isHighest isHighest_hw fun e => h0 ?_, projOf_mul_eq_iff.1 (Hom.transpose h).2.2 _⟩
  exact HomTo.ext_top h (zero_mem _) ((transpose_mulVec_hw A).symm.trans e)

/-- A subrepresentation on which all equivariant maps to the spaces `V_λ` vanish is zero. -/
theorem eq_bot_of_forall_hom (hX : ρ.Invariant X) {W : Submodule ℚ (ι → ℚ)} (hW : ρ.Invariant W) (hWX : W ≤ X)
    (h : ∀ lam : Shape δ, ∀ A ∈ HomTo ρ X lam, ∀ x ∈ W, A *ᵥ x = 0) : W = ⊥ := by
  by_contra h0
  obtain ⟨σ, x, hxW, hx⟩ := hW.exists_isHighest h0
  obtain ⟨A, hA, e⟩ := Rep.IsHighest.exists_hom (lam := ⟨σ, hx.antitone⟩) hx hX (hWX hxW)
  exact hx.ne_zero (dotProduct_self_eq_zero.1 (by simpa [mulVec, e] using congrFun (h _ A hA x hxW) (top _)))

/-- A vector of `V_ν ⊗ Y` that the upper unitriangular matrices fix is determined by its component in `𝗉_ν ⊗ Y`. -/
theorem eq_zero_of_fix_of_top {w : Tab ν × ι → F} (hV : ∀ i, (fun A => w (A, i)) ∈ V ν F)
    (hfix : ∀ n : Matrix (Fin δ) (Fin δ) F, UpperUni n → ((tabRep ν).kron ρ).mat n *ᵥ w = w)
    (h0 : ∀ i, w (top ν, i) = 0) : w = 0 := by
  ext ⟨A, i⟩
  refine congrFun (eq_zero_of_forall_dotProduct_wordVal (hV i) fun γ _ => ?_) A
  have hγ := wordVal_mem_VW (d := ν.len) γ
  rw [← V, ← span_wordVal_lowerUni] at hγ
  refine (Submodule.span_le (p := LinearMap.ker (dotProductBilin F F fun A => w (A, i)))).2 ?_ hγ
  rintro _ ⟨l, hl, rfl⟩
  have hu : IsUnit l.det := by
    rw [det_of_isLowerTriangular l fun a b hab => hl.2 a b hab, Finset.prod_eq_one fun a _ => hl.1 a]
    exact isUnit_one
  have e := Rep.dotProduct_mat_mulVec (ρ := (tabRep ν).kron ρ) lᵀ (tensorOfTwo (hw ν F) (ρ.mat l⁻¹ *ᵥ Pi.single i 1)) w
  rw [hfix lᵀ hl, transpose_transpose, Rep.mat_kron, kronecker_mulVec_tensorOfTwo, mulVec_mulVec, ← ρ.mat_mul,
    mul_nonsing_inv l hu, ρ.mat_one, one_mulVec, mat_wordRep, ← wordVal_eq_mulVec_hw] at e
  simpa [dotProduct, tensorOfTwo, Fintype.sum_prod_type, hw, Pi.single_apply, h0, mul_comm] using e.symm

/-- No vector of `X` other than 0 is annihilated by equivariant maps `W i` that annihilate together what all equivariant
maps to the spaces `V_λ` do. -/
theorem eq_zero_of_forall_hom (hX : ρ.Invariant X) {α : Type*} {sh : α → Shape δ} {W : ∀ i, Matrix (Tab (sh i)) ι ℚ}
    (hW : ∀ i, IsEquivariant ρ (tabRep (sh i)) (W i))
    (h : ∀ lam : Shape δ, ∀ A ∈ HomTo ρ X lam, ∀ x, (∀ i, W i *ᵥ x = 0) → A *ᵥ x = 0) {x : ι → ℚ} (hx : x ∈ X)
    (h0 : ∀ i, W i *ᵥ x = 0) : x = 0 :=
  (eq_bot_of_forall_hom hX (hX.inf (.iInf fun i => (hW i).invariant_ker)) inf_le_left
    fun lam A hA y hy => h lam A hA y ((Submodule.mem_iInf _).1 hy.2)).le ⟨hx, (Submodule.mem_iInf _).2 h0⟩

/-- An equivariant map into `X` that fixes all equivariant maps from `X` to the spaces `V_λ` is the projection. -/
theorem eq_projOf_of_forall_hom (hX : ρ.Invariant X) {P : Matrix ι ι ℚ} (hP : IsEquivariant ρ ρ P)
    (hPX : ∀ x, P *ᵥ x ∈ X) (h : ∀ lam : Shape δ, ∀ A ∈ HomTo ρ X lam, A * P = A) : P = projOf X := by
  have e := eq_bot_of_forall_hom hX ((hP.sub hX.isEquivariant_projOf).invariant_map Rep.invariant_top) ?_ ?_
  · exact ext_iff_mulVec.2 fun x => sub_eq_zero.1 ((sub_mulVec ..).symm.trans
      ((Submodule.eq_bot_iff _).1 e _ ⟨x, trivial, rfl⟩))
  · rintro _ ⟨x, -, rfl⟩
    rw [mulVecLin_apply, sub_mulVec]
    exact X.sub_mem (hPX x) (projOf_mulVec_mem X x)
  · rintro lam A hA _ ⟨x, -, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_sub, h lam A hA, hA.2.1, sub_self, zero_mulVec]

/-- Only finitely many shapes occur: those that are weights of the representation. -/
theorem exists_finset_homTo_eq_bot (ρ : Rep δ ι) (X : Submodule ℚ (ι → ℚ)) :
    ∃ s : Finset (Shape δ), (∀ lam : Shape δ, (∃ i, ρ.wt i = lam) → lam ∈ s) ∧ ∀ lam ∉ s, HomTo ρ X lam = ⊥ := by
  refine ⟨((Set.finite_range ρ.wt).preimage (DFunLike.coe_injective (F := Shape δ)).injOn).toFinset,
    fun lam h => by simpa using h, fun lam hl => (Submodule.eq_bot_iff _).2 fun A hA => by_contra fun h0 => hl ?_⟩
  have htop := (HomTo.isHighest_top hA h0).1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 htop.ne_zero
  simpa using ⟨i, by_contra fun e => hi (htop.mem i e)⟩

end Irreducible

/-! ## Isotypic components (Fact 20.2), over every field of characteristic zero -/

section Isotypic

open Matrix

variable {δ : ℕ} {F : Type*} [Field F] [CharZero F] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {ρ : Rep δ ι} {ρ' : Rep δ κ} {ν lam lam' : Shape δ} {W W' : Submodule F (ι → F)}
  {X : Submodule ℚ (ι → ℚ)} {Y : Submodule ℚ (κ → ℚ)}

/-! ### Orthogonal complements and adjoints, for an embedding `φ` of `𝔽` into `ℂ` -/

/-- A subrepresentation over `𝔽` spans a subrepresentation over every larger field. -/
theorem Rep.Invariant.span_map {K : Type*} [Field K] (φ : F →+* K) {W : Submodule F (ι → F)} (h : ρ.Invariant W) :
    ρ.Invariant (Submodule.span K ((φ ∘ ·) '' W)) := by
  refine fun γ _ y hy => Submodule.mem_comap.1 ((Submodule.span_le (p := .comap (ρ.mat γ).mulVecLin _)).2 ?_ hy)
  rintro _ ⟨x, hx, rfl⟩
  refine Submodule.mem_comap.2 (Rep.mulVec_mem_of_dense (Γ := Set.range (Matrix.map · φ)) ?_ fun Q hQ => ?_)
  · rintro _ ⟨γ', rfl⟩
    exact Submodule.subset_span ⟨_, h.mulVec_mem γ' hx, ρ.mat_map φ γ' ▸ funext (φ.map_mulVec _ x)⟩
  · rw [MvPolynomial.funext_set (p := Q) (q := 0) (fun _ => Set.range φ)
      (fun _ => Set.infinite_range_of_injective φ.injective) fun z hz => ?_, map_zero]
    choose w hw using fun p => hz p trivial
    obtain rfl : φ ∘ w = z := funext hw
    exact (hQ _ ⟨of w.curry, rfl⟩).trans (map_zero _).symm

/-- Fact 20.2 (Isotypic components), first assertion: the orthogonal complement of a subrepresentation, for the standard
Hermitian inner product, is preserved by `GL_δ(𝔽)`. -/
theorem Rep.Invariant.orthogonal (φ : F →+* ℂ) {W : Submodule F (ι → F)} (h : ρ.Invariant W)
    {γ : Matrix (Fin δ) (Fin δ) F} (hγ : IsUnit γ) {x : ι → F} (hx : ∀ w ∈ W, star (φ ∘ w) ⬝ᵥ φ ∘ x = 0) :
    ∀ w ∈ W, star (φ ∘ w) ⬝ᵥ φ ∘ (ρ.mat γ *ᵥ x) = 0 := fun w hw => by
  let ψ := (starRingEnd ℂ).comp φ
  have span_le : Submodule.span ℂ ((ψ ∘ ·) '' W) ≤ LinearMap.ker ((dotProductBilin ℂ ℂ).flip (φ ∘ x)) :=
    Submodule.span_le.2 (Set.forall_mem_image.2 hx)
  have moved : ρ.mat (γ.map φ)ᵀ *ᵥ (ψ ∘ w) ∈ Submodule.span ℂ ((ψ ∘ ·) '' W) :=
    h.span_map ψ _ ((isUnit_transpose _).2 (hγ.map φ.mapMatrix)) _ (Submodule.subset_span ⟨w, hw, rfl⟩)
  rw [show φ ∘ (ρ.mat γ *ᵥ x) = ρ.mat (γ.map φ) *ᵥ (φ ∘ x) from ρ.mat_map φ γ ▸ funext (φ.map_mulVec _ x),
    Rep.dotProduct_mat_mulVec]
  exact span_le moved

/-- Fact 20.2 (Isotypic components): adjoints of equivariant maps are equivariant. -/
theorem IsEquivariant.adjoint (φ : F →+* ℂ) {A : Matrix κ ι F} (h : IsEquivariant ρ ρ' A) :
    IsEquivariant ρ' ρ (A.map φ)ᴴ := (h.map φ).conjTranspose

/-! ### The components -/

omit [CharZero F] in
theorem isotypic_le_of_isCopy {S : Type*} [SetLike S (ι → F)] [AddSubmonoidClass S (ι → F)] {P : S}
    (h : ∀ B, IsCopy ρ W lam B → ∀ v ∈ V lam F, B *ᵥ v ∈ P) {x : ι → F} (hx : x ∈ isotypic ρ W lam) : x ∈ P := by
  have hle : (isotypic ρ W lam).toAddSubmonoid ≤ .ofClass P := by
    simp only [isotypic, Submodule.iSup_toAddSubmonoid, iSup_le_iff]
    rintro B hB _ ⟨v, hv, rfl⟩
    exact h B hB v hv
  exact hle hx

omit [CharZero F] in
theorem isotypic_le : isotypic ρ W lam ≤ W := fun _ => isotypic_le_of_isCopy fun _ hB => hB.mem

theorem invariant_isotypic {F : Type*} [Field F] {W : Submodule F (ι → F)} : ρ.Invariant (isotypic ρ W lam) :=
  .iSup fun _ => .iSup fun hB => hB.equivariant.invariant_map invariant_VW

theorem IsEquivariant.mulVec_mem_isotypic {B : Matrix ι (Tab lam) F} (h : IsEquivariant (tabRep lam) ρ B)
    (hW : ∀ v ∈ V lam F, B *ᵥ v ∈ W) {v : Tab lam → F} (hv : v ∈ V lam F) : B *ᵥ v ∈ isotypic ρ W lam := by
  obtain hi | h0 := h.injOn_or
  · exact Submodule.mem_iSup_of_mem B (Submodule.mem_iSup_of_mem ⟨h, hi, hW⟩ ⟨v, hv, rfl⟩)
  · exact (h0 v hv).symm ▸ zero_mem _

/-- Fact 20.2 (Isotypic components): equivariant maps map `λ`-isotypic components to `λ`-isotypic components. -/
theorem IsEquivariant.map_isotypic_le {W' : Submodule F (κ → F)} {A : Matrix κ ι F} (hA : IsEquivariant ρ ρ' A)
    (h : ∀ x ∈ W, A *ᵥ x ∈ W') : (isotypic ρ W lam).map A.mulVecLin ≤ isotypic ρ' W' lam := by
  refine Submodule.map_le_iff_le_comap.2 fun _ => isotypic_le_of_isCopy fun B hB v hv => ?_
  rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec]
  exact (hA.mul hB.equivariant).mulVec_mem_isotypic (fun v hv => mulVec_mulVec v A B ▸ h _ (hB.mem v hv)) hv

/-- The isotypic components are orthogonal to one another for the standard bilinear form. -/
theorem dotProduct_eq_zero_of_isotypic (hne : lam ≠ lam') {x y : ι → F} (hx : x ∈ isotypic ρ W lam)
    (hy : y ∈ isotypic ρ W' lam') : x ⬝ᵥ y = 0 := by
  refine isotypic_le_of_isCopy (P := LinearMap.ker ((dotProductBilin F F).flip y)) (fun B hB v hv => ?_) hx
  refine isotypic_le_of_isCopy (P := LinearMap.ker (dotProductBilin F F (B *ᵥ v))) (fun B' hB' v' hv' => ?_) hy
  change B *ᵥ v ⬝ᵥ B' *ᵥ v' = 0
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec]
  exact (hB.equivariant.transpose.mul hB'.equivariant).dotProduct_mulVec_eq_zero hne.symm hv' hv

theorem comp_mem_isotypic {K : Type*} [Field K] [CharZero K] (φ : F →+* K) {x : ι → F} (hx : x ∈ isotypic ρ W lam) :
    φ ∘ x ∈ isotypic ρ (⊤ : Submodule K (ι → K)) lam := by
  refine isotypic_le_of_isCopy (P := (isotypic ρ ⊤ lam).toAddSubmonoid.comap (φ.toAddMonoidHom.compLeft ι))
    (fun B hB v hv => ?_) hx
  change φ ∘ (B *ᵥ v) ∈ isotypic ρ ⊤ lam
  rw [show φ ∘ (B *ᵥ v) = B.map φ *ᵥ (φ ∘ v) from funext (φ.map_mulVec B v)]
  exact (hB.equivariant.map φ).mulVec_mem_isotypic (W := ⊤) (fun _ _ => trivial) (comp_mem_V φ hv)

/-- Fact 20.2 (Isotypic components): the isotypic components are orthogonal to one another. -/
theorem isotypic_orthogonal (φ : F →+* ℂ) (hne : lam ≠ lam') {x y : ι → F} (hx : x ∈ isotypic ρ W lam)
    (hy : y ∈ isotypic ρ W lam') : star (φ ∘ y) ⬝ᵥ φ ∘ x = 0 :=
  dotProduct_eq_zero_of_isotypic hne.symm (comp_mem_isotypic ((starRingEnd ℂ).comp φ) hy) (comp_mem_isotypic φ hx)

/-- PAPER. After Fact 20.2: a nonzero `λ`-isotypic component contains nonzero vectors of weight `λ`. -/
theorem exists_weight_mem_isotypic (h : isotypic ρ W lam ≠ ⊥) :
    ∃ x ∈ isotypic ρ W lam, x ≠ 0 ∧ x ∈ ρ.weightSpace F lam := by
  obtain ⟨B, hB⟩ : ∃ B, IsCopy ρ W lam B := by_contra fun h0 => h (by simp [isotypic, not_exists.1 h0])
  refine ⟨_, hB.equivariant.mulVec_mem_isotypic hB.mem hw_mem_V, fun e => ?_,
    hB.equivariant.mulVec_mem_weightSpace isHighest_hw.mem⟩
  exact isHighest_hw.ne_zero (hB.injOn hw_mem_V (zero_mem _) (e.trans (mulVec_zero _).symm))

theorem isotypic_tabRep_eq_bot (h : ¬lam ≤ ν) : isotypic (tabRep ν) (⊤ : Submodule F _) lam = ⊥ :=
  eq_bot_iff.2 fun _ => isotypic_le_of_isCopy fun _ hB _ => hB.equivariant.mulVec_eq_zero_of_not_le h

/-! ### The components of a tensor representation are defined over `ℚ` -/

theorem HomTo.transpose_mulVec_mem {A : Matrix (Tab lam) ι ℚ} (h : A ∈ HomTo ρ X lam) (v : Tab lam → ℚ) :
    Aᵀ *ᵥ v ∈ isotypic ρ X lam := by
  rw [← (Hom.transpose h).2.1, ← mulVec_mulVec]
  exact h.1.transpose.mulVec_mem_isotypic (fun v _ => projOf_mul_eq_iff.1 (Hom.transpose h).2.2 v)
    (projOf_mulVec_mem _ v)

theorem HomTo.mul_projOf_isotypic {A : Matrix (Tab lam) ι ℚ} (h : A ∈ HomTo ρ X lam) :
    A * projOf (isotypic ρ X lam) = A := transpose_injective <| by
  rw [transpose_mul, transpose_projOf]
  exact projOf_mul_eq_iff.2 (HomTo.transpose_mulVec_mem h)

theorem projOf_isotypic_mul (hne : lam ≠ lam') : projOf (isotypic ρ X lam) * projOf (isotypic ρ X lam') = 0 := by
  ext i j
  rw [← transpose_projOf (isotypic ρ X lam)]
  exact dotProduct_eq_zero_of_isotypic hne (projOf_col_mem _ i) (projOf_col_mem _ j)

/-- The equivariant maps to `V_λ` vanish on the other isotypic components. -/
theorem HomTo.mul_projOf_isotypic_of_ne {A : Matrix (Tab lam) ι ℚ} (h : A ∈ HomTo ρ X lam) (hne : lam ≠ lam') :
    A * projOf (isotypic ρ X lam') = 0 := by
  rw [← HomTo.mul_projOf_isotypic h, Matrix.mul_assoc, projOf_isotypic_mul hne, Matrix.mul_zero]

/-- The isotypic components are defined over `ℚ`: the rational components of a highest weight vector of `X(𝔽)` are
highest weight vectors of `X`. -/
theorem isotypic_extQ (hX : ρ.Invariant X) : isotypic ρ (extQ F X) lam = extQ F (isotypic ρ X lam) := by
  refine le_antisymm (fun _ => isotypic_le_of_isCopy fun B hB v hv => ?_) (extQ_le_iff.2 fun x hx => ?_)
  · refine V_le_of_hw_mem (hB.equivariant.invariant_comap invariant_isotypic.extQ) (mem_extQ_iff_dual.2 fun φ => ?_) hv
    obtain h0 | h0 := eq_or_ne (φ ∘ (B *ᵥ hw lam F)) 0
    · exact h0 ▸ zero_mem _
    have htop := hB.equivariant.isHighest isHighest_hw fun e => h0 (by simp [e])
    obtain ⟨A, hA, e⟩ := (htop.comp_dual φ h0).exists_hom hX (mem_extQ_iff_dual.1 (hB.mem _ hw_mem_V) φ)
    exact e ▸ transpose_mulVec_hw A ▸ HomTo.transpose_mulVec_mem hA _
  · refine isotypic_le_of_isCopy (P := ((isotypic ρ (extQ F X) lam).restrictScalars ℚ).comap
      ((Algebra.linearMap ℚ F).compLeft ι)) (fun B hB v hv => ?_) hx
    change castVec (Rat.castHom F) (B *ᵥ v) ∈ isotypic ρ (extQ F X) lam
    rw [castVec_mulVec]
    refine hB.equivariant.map_ratCast.mulVec_mem_isotypic (fun w hw => ?_) (comp_mem_V (Rat.castHom F) hv)
    exact (extQ_mono (Submodule.map_le_iff_le_comap.2 hB.mem)) ((extQ_map B _).ge ⟨w, extQ_VW.ge hw, rfl⟩)

/-- The projections onto the isotypic components add up to the projection onto `X`. -/
theorem sum_projOf_isotypic (hX : ρ.Invariant X) {s : Finset (Shape δ)} (hs : ∀ lam ∉ s, HomTo ρ X lam = ⊥) :
    ∑ lam ∈ s, projOf (isotypic ρ X lam) = projOf X := by
  refine eq_projOf_of_forall_hom hX (Finset.sum_induction _ _ (fun _ _ => .add) .zero fun _ _ =>
    invariant_isotypic.isEquivariant_projOf) (fun x => ?_) fun lam A hA => ?_
  · rw [sum_mulVec]
    exact sum_mem fun _ _ => isotypic_le (projOf_mulVec_mem ..)
  · by_cases hl : lam ∈ s
    · rw [Matrix.mul_sum, Finset.sum_eq_single_of_mem lam hl fun _ _ hne => HomTo.mul_projOf_isotypic_of_ne hA hne.symm,
        HomTo.mul_projOf_isotypic hA]
    · rw [(Submodule.eq_bot_iff _).1 (hs lam hl) A hA, Matrix.zero_mul]

variable (ρ lam X) in
/-- The projection onto the `λ`-isotypic component, through an orthogonal basis of the equivariant maps to `V_λ`. -/
theorem exists_projOf_isotypic_eq : ∃ b : Fin (Module.finrank ℚ (HomTo ρ X lam)) → HomTo ρ X lam,
    (∀ i, homInner (b i).1 (b i).1 ≠ 0) ∧
      projOf (isotypic ρ X lam) = ∑ i, (homInner (b i).1 (b i).1)⁻¹ • ((b i).1ᵀ * (b i).1) := by
  let row : HomTo ρ X lam →ₗ[ℚ] ι → ℚ := LinearMap.proj (top lam) ∘ₗ (HomTo ρ X lam).subtype
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (hK := invertibleOfNonzero two_ne_zero)
    (B := (dotProductBilin ℚ ℚ).compl₁₂ row row) ⟨fun _ _ => dotProduct_comm _ _⟩
  have h0 (i) : homInner (b i).1 (b i).1 ≠ 0 :=
    (HomTo.homInner_self_pos (b i).2 fun e => b.ne_zero i (Subtype.ext e)).ne'
  let P := ∑ i, (homInner (b i).1 (b i).1)⁻¹ • ((b i).1ᵀ * (b i).1)
  have hsymm : Pᵀ = P := by simp [P, transpose_sum]
  have hfix (A) (hA : A ∈ HomTo ρ X lam) : A * P = A := by
    refine LinearMap.congr_fun (b.ext (f₁ := mulRightLinearMap _ ℚ _ ∘ₗ (HomTo ρ X lam).subtype)
      (f₂ := (HomTo ρ X lam).subtype) fun j => ?_) ⟨A, hA⟩
    change (b j).1 * _ = (b j).1
    simp only [Matrix.mul_sum, Matrix.mul_smul, ← Matrix.mul_assoc, HomTo.mul_transpose (b _).2 (b _).2,
      Matrix.smul_mul, smul_smul, show ∀ i, pr lam * (b i).1 = (b i).1 from fun i => (b i).2.2.2]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hi => by
      rw [show homInner (b j).1 (b i).1 = 0 from hb hi.symm, mul_zero, zero_smul], inv_mul_cancel₀ (h0 j), one_smul]
  refine ⟨b, h0, IsProj.projOf_eq ⟨⟨fun x => ?_, fun x => ?_⟩, hsymm⟩⟩
  · simp only [mulVecLin_apply, sum_mulVec, smul_mulVec, ← mulVec_mulVec]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (HomTo.transpose_mulVec_mem (b i).2 _)
  · refine isotypic_le_of_isCopy (P := LinearMap.eqLocus P.mulVecLin .id) fun B hB v hv => ?_
    have hA : B * pr lam ∈ Hom (tabRep lam) ρ (V lam ℚ) X := ⟨hB.equivariant.mul (isEquivariant_pr lam),
      by rw [Matrix.mul_assoc, ← pr, pr_mul_self], projOf_mul_eq_iff.2 fun z => mulVec_mulVec z B _ ▸ hB.mem _
        (projOf_mulVec_mem _ z)⟩
    have e := congrArg (·ᵀ *ᵥ v) (hfix _ (Hom.transpose hA))
    simp only [transpose_mul _ P, hsymm, transpose_transpose, ← mulVec_mulVec, pr, projOf_mulVec hv] at e
    exact e

theorem isoPart_mem (hX : ρ.Invariant X) (x : ι → F) : isoPart ρ X lam x ∈ isotypic ρ (extQ F X) lam :=
  (isotypic_extQ hX).ge (projOf_mulVec_mem_extQ _ x)

theorem HomTo.mulVec_isoPart {A : Matrix (Tab lam) ι ℚ} (hA : A ∈ HomTo ρ X lam) (x : ι → F) :
    A.map Rat.cast *ᵥ isoPart ρ X lam x = A.map Rat.cast *ᵥ x := by
  rw [isoPart, mulVec_mulVec, ← Rat.coe_castHom, ← Matrix.map_mul, HomTo.mul_projOf_isotypic hA]

theorem HomTo.mulVec_isoPart_of_ne {A : Matrix (Tab lam) ι ℚ} (hA : A ∈ HomTo ρ X lam) (hne : lam ≠ lam') (x : ι → F) :
    A.map Rat.cast *ᵥ isoPart ρ X lam' x = 0 := by
  rw [isoPart, mulVec_mulVec, ← Rat.coe_castHom, ← Matrix.map_mul, HomTo.mul_projOf_isotypic_of_ne hA hne,
    Matrix.map_zero _ (map_zero _), zero_mulVec]

/-- The `λ`-isotypic component of `x` is zero if and only if all equivariant maps from `X` to `V_λ` vanish at `x`. -/
theorem isoPart_eq_zero_iff {x : ι → F} :
    isoPart ρ X lam x = 0 ↔ ∀ A ∈ HomTo ρ X lam, A.map Rat.cast *ᵥ x = 0 := by
  refine ⟨fun h A hA => by rw [← HomTo.mulVec_isoPart hA, h, mulVec_zero], fun h => ?_⟩
  obtain ⟨b, -, e⟩ := exists_projOf_isotypic_eq ρ lam X
  rw [isoPart, e, map_ratCast_sum, sum_mulVec]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Matrix.smul_mul, ← Rat.coe_castHom, Matrix.map_mul, Rat.coe_castHom, ← mulVec_mulVec, h _ (b i).2, mulVec_zero]

theorem isoPart_of_mem (hX : ρ.Invariant X) {x : ι → F} (hx : x ∈ isotypic ρ (extQ F X) lam') :
    isoPart ρ X lam x = if lam' = lam then x else 0 := by
  rw [isotypic_extQ hX, mem_extQ_iff] at hx
  split_ifs with h
  · exact h ▸ hx
  · rw [← hx, isoPart, mulVec_mulVec, ← Rat.coe_castHom, ← Matrix.map_mul, projOf_isotypic_mul (Ne.symm h),
      Matrix.map_zero _ (map_zero _), zero_mulVec]

/-- A vector is the sum of its isotypic components. -/
theorem exists_sum_isoPart (hX : ρ.Invariant X) :
    ∃ s : Finset (Shape δ), (∀ lam ∉ s, HomTo ρ X lam = ⊥) ∧ ∀ x ∈ extQ F X, ∑ lam ∈ s, isoPart ρ X lam x = x := by
  obtain ⟨s, -, hs⟩ := exists_finset_homTo_eq_bot ρ X
  refine ⟨s, hs, fun x hx => ?_⟩
  simp only [isoPart, ← sum_mulVec, ← map_ratCast_sum, sum_projOf_isotypic hX hs, mem_extQ_iff.1 hx]

/-- Fact 20.2 (Isotypic components): every tensor representation is the sum of its isotypic components. -/
theorem iSup_isotypic (hX : ρ.Invariant X) : ⨆ lam : Shape δ, isotypic ρ (extQ F X) lam = extQ F X := by
  obtain ⟨s, -, hs⟩ := exists_sum_isoPart (F := F) hX
  refine (iSup_le fun _ => isotypic_le).antisymm fun x hx => hs x hx ▸ sum_mem fun lam _ => ?_
  exact Submodule.mem_iSup_of_mem lam (isoPart_mem hX x)

/-- An equivariant map commutes with the passage to the `λ`-isotypic component. -/
theorem IsEquivariant.mulVec_isoPart {A : Matrix κ ι F} (h : IsEquivariant ρ ρ' A) (hX : ρ.Invariant X)
    (hY : ρ'.Invariant Y) (hXY : ∀ x ∈ extQ F X, A *ᵥ x ∈ extQ F Y) {x : ι → F} (hx : x ∈ extQ F X) :
    A *ᵥ isoPart ρ X lam x = isoPart ρ' Y lam (A *ᵥ x) := by
  rw [← iSup_isotypic hX] at hx
  refine (iSup_le fun μ x hx => ?_ : _ ≤ LinearMap.eqLocus
    (A.mulVecLin ∘ₗ ((projOf (isotypic ρ X lam)).map Rat.cast).mulVecLin)
    (((projOf (isotypic ρ' Y lam)).map Rat.cast).mulVecLin ∘ₗ A.mulVecLin)) hx
  change A *ᵥ isoPart _ _ _ x = isoPart _ _ _ (A *ᵥ x)
  rw [isoPart_of_mem hX hx, isoPart_of_mem hY (x := A *ᵥ x) (h.map_isotypic_le hXY ⟨x, hx, rfl⟩), apply_ite (A *ᵥ ·),
    mulVec_zero]

/-- After Fact 20.2: `𝒯_ν` is the sum of `V_ν`, which is its `ν`-isotypic component, and of `λ`-isotypic components with
`λ < ν` (the sum is orthogonal by `isotypic_orthogonal`). -/
theorem isotypic_tabRep (ν : Shape δ) : isotypic (tabRep ν) ⊤ ν = V ν F ∧
    V ν F ⊔ ⨆ lam < ν, isotypic (tabRep ν) ⊤ lam = ⊤ := by
  have h : isotypic (tabRep ν) ⊤ ν = V ν F := le_antisymm
    (fun _ => isotypic_le_of_isCopy fun _ hB _ => hB.equivariant.mulVec_mem_V (lt_irrefl ν))
    fun x hx => one_mulVec x ▸ IsEquivariant.one.mulVec_mem_isotypic (W := ⊤) (fun _ _ => trivial) hx
  have hsum := iSup_isotypic (F := F) (ρ := tabRep ν) Rep.invariant_top
  rw [extQ_top] at hsum
  refine ⟨h, top_unique (hsum.ge.trans (iSup_le fun lam => ?_))⟩
  by_cases hle : lam ≤ ν
  · obtain rfl | hlt := hle.eq_or_lt
    exacts [h.le.trans le_sup_left, le_sup_of_le_right (le_iSup₂_of_le lam hlt le_rfl)]
  · exact (isotypic_tabRep_eq_bot hle).trans_le bot_le

end Isotypic

end QL
