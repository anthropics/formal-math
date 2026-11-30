/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Major.Weyl
import QL.P01.Form.Integral
import QL.P01.WeylLattice.Duality
public import QL.P01.Weyl.Full
import QL.P01.Weyl.Tab
import QL.LinAlg.Tensor.Exterior
import QL.LinAlg.Tensor.Two
import QL.LinAlg.Tensor.Family
import QL.P01.Shape.Basic
import QL.P01.Shape.Dominance
public import QL.P01.Data.Weyl
import QL.NumberField.Ideal.Basic
import QL.LinAlg.Field.RowOperations

/-! # The Weyl modules of special shapes -/

public section

namespace QL

open Matrix NumberField Shape

variable {δ : ℕ}

/-! ## The shapes `0`, `k ω_δ` and `ω_1`; the forms `φ_ν` of Construction 17.15, part 1 -/

private instance : IsEmpty (Fin (0 : Shape δ).cols) := ⟨fun i => by simpa using i.2⟩

section AllSemistandard

variable {R : Type*} [CommRing R] {ν : Shape δ} (h : ∀ A : Tab ν, Word.Semistandard A)
include h

/-- If all tableaux are semistandard, then `y_Q = e_Q`. -/
private theorem yM_eq : yM ν R = (1 : Matrix (Tab ν) (Tab ν) R).submatrix id Subtype.val := by
  ext A Q
  have entry : yMat ν A Q = (1 : Matrix (SST ν) (SST ν) ℤ) ⟨A, h A⟩ Q := by
    simpa [mul_apply, ssCoord] using congrFun₂ (ssCoord_mul_yMat ν) ⟨A, h A⟩ Q
  simp [entry, one_apply, Subtype.ext_iff]

private theorem ssForm_eq (H : Matrix (Fin δ) (Fin δ) R) :
    ssForm ν H = (wordMat ν.len H).submatrix Subtype.val Subtype.val := by
  ext Q Q'
  simp [ssForm, yM_eq h, mul_apply, one_apply]

end AllSemistandard

theorem ssForm_zero {R : Type*} [CommRing R] (H : Matrix (Fin δ) (Fin δ) R) : ssForm 0 H = 1 := by
  rw [ssForm_eq fun _ => isEmptyElim]
  ext Q Q'
  obtain rfl := Subsingleton.elim Q Q'
  simp [wordMat]

theorem ssForm_ω_one {R : Type*} [CommRing R] (hδ : 0 < δ) (H : Matrix (Fin δ) (Fin δ) R) :
    ssForm (ω δ 1) H = H.submatrix (SST.oneEquiv hδ) (SST.oneEquiv hδ) := by
  rw [ssForm_eq semistandard_ω_one, wordMat_ω_one hδ]
  rfl

section

variable {E : Type} [Field E] [NumberField E] (U : LatData E (Fin δ))

/-- On L_0 = 𝒪 the form 1 is an integral form. -/
theorem LatData.isIntegralForm_one : (U.weyl 0).lat.IsIntegralForm 1 := by
  have integral {x} (hx : x ∈ (U.weyl 0).lat.carrierModule) (Q) : IsIntegral ℤ (x Q) :=
    isIntegral_iff_mem_one.2 (by simpa [idealPow, prod_pow_wt] using mem_directSumOfIdeals.1 hx Q)
  refine ⟨isSymm_one, fun x hx y hy => ?_, fun v x _ h0 => ?_⟩
  · simpa [dotProduct] using (integral hx default).mul (integral hy default)
  · simpa using dotProduct_self_star_pos_iff.2 h0

/-- An integral form on L_{ω_1} = U is one on U, in the coordinates of U. -/
theorem LatData.isIntegralForm_of_weyl_one (hδ : 0 < δ) {F : Matrix (SST (ω δ 1)) (SST (ω δ 1)) E}
    (h : (U.weyl (ω δ 1)).lat.IsIntegralForm F) :
    U.lat.IsIntegralForm (F.submatrix (SST.oneEquiv hδ).symm (SST.oneEquiv hδ).symm) := by
  let e := SST.oneEquiv hδ
  let A : Matrix (SST (ω δ 1)) (Fin δ) E := (1 : Matrix _ _ E).submatrix id e.symm
  have mulVec_eq (x : Fin δ → E) : A *ᵥ x = x ∘ e := by
    ext
    simp [A, mulVec, dotProduct, one_apply, Equiv.eq_symm_apply]
  have injective : Function.Injective (A *ᵥ ·) := fun x y hxy =>
    e.surjective.injective_comp_right (by simpa only [mulVec_eq] using hxy)
  convert h.pull (M' := U.lat) (A := A) injective fun x hx => ?_
  · ext
    simp [A, e, mul_apply, one_apply]
  · rw [← reindex_weylLattice_ω_one (U := U.lat) hδ, HermitianLattice.mem_reindex] at hx
    rw [lat_weyl, mulVec_eq]
    refine mem_preimageUnder.2 (Eq.subst (funext fun B => ?_) hx)
    exact (yMat_mulVec_apply (x ∘ e) ⟨B, semistandard_ω_one B⟩).symm

/-- L_{k ω_δ} = (∧^δ U)^{⊗ k} has degree k deg U. -/
theorem LatData.deg_weyl_top [IsTotallyReal E] (k : ℕ) : (U.weyl (k • ω δ δ)).lat.deg = k * U.lat.deg := by
  have hr : moduleRank (⊤ : U.lat.Saturated).1 = δ := U.lat.rk_fin
  have hW : IsFlagFor (k • ω δ δ) fun _ => (⊤ : U.lat.Saturated) := isFlagFor_const k hr
  have mod_eq : (weylFull (k • ω δ δ) U.lat).carrierModule = flagLineFull (k • ω δ δ) fun _ => (⊤ : U.lat.Saturated) :=
    le_antisymm (fun _ hx => hx.1) hW.flagLineFull_le
  rw [lat_weyl, HermitianLattice.deg, mod_eq, hW.deg_flagLineFull, ← hW.deg_flagLine]
  exact deg_flagLine_const k hr

/-- For a shape with one column, of length c, the form is ∧^c φ (Lemma 15.9 (b), exterior powers). -/
private theorem LatData.isIntegralForm_column {φ : Matrix (Fin δ) (Fin δ) E} (h : U.lat.IsIntegralForm φ) {ν : Shape δ}
    (one : ν.cols = 1) : (U.weyl ν).lat.IsIntegralForm (ssForm ν φ) := by
  let _ : Unique (Fin ν.cols) := one ▸ inferInstance
  let e : IndexSubset δ (ν.len default) ≃ Tab ν := (Equiv.piUnique fun i => IndexSubset δ (ν.len i)).symm
  have word : compound (ν.len default) φ = (wordMat ν.len φ).submatrix e e := by
    ext A B
    exact (Fintype.prod_unique fun i => compound (ν.len i) φ (e A i) (e B i)).symm
  convert (h.wedge (ν.len default)).pull (M' := (U.weyl ν).lat) (A := (yM ν E).submatrix e id)
    (fun x y hxy => yMat_injective (e.surjective.injective_comp_right hxy)) fun x hx => ?_
  · rw [word, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id, ssForm]
  · rw [lat_weyl] at hx
    refine apply_mem_of_mem_multiSpan (LinearMap.funLeft _ E e) (fun z hz => ?_) hx.1
    exact Set.mem_of_eq_of_mem (funext fun S => (tensorOfFamily_apply z (e S)).trans (Fintype.prod_unique _))
      (hz default)

/-- The restriction of ⨂_i ∧^{c_i} φ to L_ν is an integral form, by Lemma 15.9 (b): exterior powers, tensor products
and restrictions. -/
theorem LatData.isIntegralForm_ssForm {φ : Matrix (Fin δ) (Fin δ) E} (h : U.lat.IsIntegralForm φ) (ν : Shape δ) :
    (U.weyl ν).lat.IsIntegralForm (ssForm ν φ) := by
  let Integral (μ : Shape δ) := (U.weyl μ).lat.IsIntegralForm (ssForm μ φ)
  have zero : Integral 0 := by simpa only [Integral, ssForm_zero] using U.isIntegralForm_one
  have add (μ μ') (hμ : Integral μ) (hμ' : Integral μ') : Integral (μ + μ') := by
    simpa only [← ssForm_add] using
      (hμ.tensor hμ').pull ssAdd_injective fun _ hx => (U.comapMat_ssAdd μ μ').ge hx
  refine ν.sum_mult_smul_ω ▸ Finset.sum_induction _ Integral add zero fun g hg => ?_
  induction ν.mult g with
  | zero => exact zero_smul ℕ (ω δ g) ▸ zero
  | succ n ih =>
    have ⟨pos, le⟩ := Finset.mem_Icc.1 hg
    exact succ_nsmul (ω δ g) n ▸ add _ _ ih (U.isIntegralForm_column h (cols_ω pos le))

open scoped MatrixOrder Kronecker in
/-- Bounds ∧^g φ ≤ exp(u(g)) ∧^g h on the L_{ω_g} = ∧^g U multiply over the columns of a shape with a_δ = 0, by Lemma
15.9 (b). -/
theorem LatData.ssForm_le {φ : Matrix (Fin δ) (Fin δ) E} (h : U.lat.IsIntegralForm φ) {u : ℕ → ℝ} {v : Place E}
    (column : ∀ g, 0 < g → g < δ → (ssForm (ω δ g) φ).map v ≤ Real.exp (u g) • (ssForm (ω δ g) U.T).map v)
    {ν : Shape δ} (reduced : ν.IsReduced) : (ssForm ν φ).map v ≤ Real.exp (ν.eval u) • (ssForm ν U.T).map v := by
  let Bound (μ : Shape δ) := (ssForm μ φ).map v ≤ Real.exp (μ.eval u) • (ssForm μ U.T).map v
  have leAt (μ : Shape δ) : Bound μ ↔ (U.weyl μ).lat.IsAtMostAt v ((ssForm μ φ).map v)
      (Real.exp (μ.eval u) • (U.weyl μ).lat.metric.gram v) :=
    (HermitianLattice.leAt_iff_le _ ((U.isIntegralForm_ssForm h μ).symm.map v) (((U.weyl μ).pos v).isSymm.smul _)).symm
  have zero : Bound 0 := by simp [Bound, ssForm_zero]
  have add (μ μ') (hμ : Bound μ) (hμ' : Bound μ') : Bound (μ + μ') := by
    have integral := U.isIntegralForm_ssForm h
    have tensor := (integral μ).leAt_tensor (integral μ') ((leAt μ).1 hμ) ((leAt μ').1 hμ')
    have restricted := tensor.pull_le (B := (ssAdd μ μ').map Int.cast) (((integral μ).tensor (integral μ')).symm.map v)
      ((Metric.posDef _ v).isSymm.smul _) (le_top.trans (((U.weyl μ).lat.tensor (U.weyl μ').lat).fiber_eq_top v).ge)
    have metric : ((U.weyl μ).lat.tensor (U.weyl μ').lat).metric.gram v =
        (ssForm μ U.T).map v ⊗ₖ (ssForm μ' U.T).map v := rfl
    rw [metric, kronecker_map, Matrix.mul_smul, Matrix.smul_mul, ← Real.exp_add, ← eval_add] at restricted
    simpa only [Bound, ← ssForm_map, ssForm_add] using restricted
  refine ν.sum_mult_smul_ω ▸ Finset.sum_induction _ Bound add zero fun g hg => ?_
  obtain ⟨pos, le⟩ := Finset.mem_Icc.1 hg
  obtain rfl | lt := le.eq_or_lt
  · rwa [show ν.mult g = 0 from reduced, zero_smul]
  induction ν.mult g with
  | zero => exact zero_smul ℕ (ω δ g) ▸ zero
  | succ n ih =>
    have single : Bound (ω δ g) := by simpa only [Bound, eval_ω_of_pos pos le] using column g pos lt
    exact succ_nsmul (ω δ g) n ▸ add _ _ ih single

end

/-! ## The shapes `l ω_1` (text after Definition 15.10): symmetric tensors, powers `x^(⊗ l)` -/

variable {l : ℕ} {K K' : Type*} [CommRing K] [CommRing K'] {F : Type*} [Field F] (hδ : 0 < δ)

theorem emb_letters (f : Fin l → Fin δ) (i) (r) :
    (letters hδ l f i).increasingList r = f (i.cast (cols_smul_ω_one hδ l)) :=
  emb_of_eq _ rfl _

theorem prod_pow_wt_letters {M : Type*} [CommMonoid M] (x : Fin δ → M) (f : Fin l → Fin δ) :
    ∏ a, x a ^ (letters hδ l f).wt a = ∏ i, x (f i) := by
  rw [prod_pow_wt]
  exact Fintype.prod_equiv (finCongr (cols_smul_ω_one hδ l)) _ _ fun i => Finset.prod_singleton x _

private theorem det_of_eq_one {c : ℕ} (h : c = 1) (A : Matrix (Fin c) (Fin c) K) :
    A.det = A ⟨0, h ▸ one_pos⟩ ⟨0, h ▸ one_pos⟩ := by
  subst h
  exact det_fin_one A

/-- The metric of `𝒯_(l ω_1)` is that of `U^(⊗ l)`. -/
theorem wordMat_letters (H : Matrix (Fin δ) (Fin δ) K) (f g : Fin l → Fin δ) :
    wordMat (l • ω δ 1).len H (letters hδ l f) (letters hδ l g) = ∏ i, H (f i) (g i) :=
  Fintype.prod_equiv (finCongr (cols_smul_ω_one hδ l)) _ _ fun i => by
    rw [compound_apply, det_of_eq_one (len_smul_ω hδ i), submatrix_apply, emb_letters, emb_letters]
    rfl

theorem wordVal_row (γ : Matrix (Fin δ) (Fin δ) K) (A : Tab (l • ω δ 1)) :
    wordVal (l • ω δ 1).len γ A = ∏ a, γ a ⟨0, hδ⟩ ^ A.wt a := by
  obtain ⟨f, rfl⟩ := (letters hδ l).surjective A
  rw [prod_pow_wt_letters]
  refine Fintype.prod_equiv (finCongr (cols_smul_ω_one hδ l)) _ _ fun i => ?_
  rw [wedge_apply, det_of_eq_one (len_smul_ω hδ i), submatrix_apply, emb_letters]
  rfl

/-- The flag vector `γ 𝗉` of shape `l ω_1` is the `l`-th power of the first column of `γ`. -/
theorem ssVal_row (γ : Matrix (Fin δ) (Fin δ) K) : ssVal (l • ω δ 1) γ = pw l (γ.col ⟨0, hδ⟩) :=
  funext fun Q => wordVal_row hδ γ Q.1

include hδ in
private theorem pw_eq_ssVal (x : Fin δ → K) : pw l x = ssVal _ (of fun a _ => x a) :=
  (ssVal_row hδ (of fun a _ => x a)).symm

/-- The vector with the coordinates `pw l x` is the tensor `x ⊗ ⋯ ⊗ x`. -/
theorem yM_mulVec_pw (x : Fin δ → K) (f : Fin l → Fin δ) :
    (yM (l • ω δ 1) K *ᵥ pw l x) (letters hδ l f) = ∏ i, x (f i) := by
  rw [pw_eq_ssVal hδ, yM_mulVec_ssVal, wordVal_row hδ, prod_pow_wt_letters]
  rfl

theorem pw_map (φ : K →+* K') (x : Fin δ → K) : pw l (φ ∘ x) = φ ∘ pw l x := by
  ext
  simp [pw]

include hδ

theorem pw_smul (c : K) (x : Fin δ → K) : pw l (c • x) = c ^ l • pw l x := by
  ext Q
  obtain ⟨f, e⟩ := (letters hδ l).surjective Q.1
  simp only [pw, Pi.smul_apply, smul_eq_mul, ← e]
  rw [prod_pow_wt_letters hδ fun a => c * x a, prod_pow_wt_letters, Finset.prod_mul_distrib]
  simp

/-- `T(x^(⊗ l), y^(⊗ l)) = h(x, y)^l`. -/
theorem pw_ssForm (H : Matrix (Fin δ) (Fin δ) K) (x y : Fin δ → K) :
    pw l x ⬝ᵥ ssForm (l • ω δ 1) H *ᵥ pw l y = (x ⬝ᵥ H *ᵥ y) ^ l := by
  rw [pw_eq_ssVal hδ x, pw_eq_ssVal hδ y, ssVal_ssForm, ssVal_row hδ, pw, ssTop, wt_top,
    Finset.prod_eq_single ⟨0, hδ⟩ (fun a _ ha => ?_) (by simp), Matrix.mul_assoc]
  · simp [mul_apply, dotProduct, mulVec]
  · simp [show a.1 ≠ 0 from fun h => ha (Fin.ext h)]

theorem pw_ne_zero {x : Fin δ → F} (hx : x ≠ 0) : pw l x ≠ 0 := fun h => by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
  have := yM_mulVec_pw hδ x fun _ : Fin l => a
  rw [h, mulVec_zero] at this
  exact Finset.prod_ne_zero_iff.2 (fun _ _ => ha) this.symm

theorem herm_pw {H : Matrix (Fin δ) (Fin δ) ℝ} (hH : H.IsSymm) (x : Fin δ → ℂ) :
    hermitianProduct (ssForm (l • ω δ 1) H) (pw l x) = hermitianProduct H x ^ l := by
  rw [hermitianProduct_apply, sesq_apply, show castVec (starRingEnd ℂ) (pw l x) = pw l (castVec (starRingEnd ℂ) x)
    from (pw_map (starRingEnd ℂ) x).symm, ← ssForm_map, pw_ssForm hδ, ← sesq_apply,
    ← IsHermitian.ofReal_hermitianProduct x hH, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The flag vectors of shape `l ω_1` are the multiples of the `x^(⊗ l)`, `x ≠ 0`. -/
theorem isFlagSS_row_iff {F : Type} [Field F] {y : SST (l • ω δ 1) → F} :
    IsFlagSS (l • ω δ 1) y ↔ ∃ (z : F) (x : Fin δ → F), x ≠ 0 ∧ y = z • pw l x := by
  refine ⟨fun ⟨z, γ, hγ, e⟩ => ⟨z, _, (linearIndependent_cols_iff_isUnit.2 hγ).ne_zero _, ssVal_row hδ γ ▸ e⟩, ?_⟩
  rintro ⟨z, x, hx, rfl⟩
  obtain ⟨_, γ, hγ, e⟩ := Matrix.exists_isUnit_col (x := fun _ : Fin 1 => x) (.of_subsingleton 0 hx)
  exact ⟨z, γ, hγ, by rw [ssVal_row hδ, ← e 0]; rfl⟩

/-- The unit flag vectors of shape `l ω_1`, `l ≥ 1`, are the `x^(⊗ l)` with `h(x, x̄) = 1`. -/
theorem mem_unitFlags_row (hl : 1 ≤ l) {H : Matrix (Fin δ) (Fin δ) ℝ} (hH : H.PosDef)
    {p : SST (l • ω δ 1) → ℂ} :
    p ∈ unitFlags (l • ω δ 1) H ↔ ∃ x : Fin δ → ℂ, hermitianProduct H x = 1 ∧ p = pw l x := by
  have hs := hH.isSymm
  rw [mem_unitFlags, isFlagSS_row_iff hδ]
  constructor
  · rintro ⟨⟨z, x, -, rfl⟩, h⟩
    obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z hl
    rw [← pw_smul hδ] at h ⊢
    rw [herm_pw hδ hs] at h
    exact ⟨_, (pow_eq_one_iff_of_nonneg (hermitianProduct_nonneg hH.posSemidef _) (by omega)).1 h, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨1, x, by rintro rfl; simp [hermitianProduct_apply] at hx, (one_smul ..).symm⟩,
      by rw [herm_pw hδ hs, hx, one_pow]⟩

private theorem semistandard_letters {f : Fin l → Fin δ} (hf : Antitone f) : Word.Semistandard (letters hδ l f) :=
  fun i j h _ _ _ => by
    rw [emb_letters, emb_letters]
    exact hf (show i.1 ≤ j.1 by omega)

/-- Text after Definition 15.10: `V_(l ω_1)` is the space of the symmetric tensors. -/
theorem mem_V_row_iff [CharZero F] {y : Tab (l • ω δ 1) → F} :
    y ∈ V (l • ω δ 1) F ↔ IsSymmTensor (y ∘ letters hδ l) := by
  have key {y : Tab (l • ω δ 1) → F} (hy : y ∈ V (l • ω δ 1) F) : IsSymmTensor (y ∘ letters hδ l) := fun σ f => by
    refine (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.proj (R := F) (φ := fun _ => F) (letters hδ l (f ∘ σ)))
      (LinearMap.proj (letters hδ l f)))).2 ?_ hy
    rintro _ ⟨z, x, -, rfl⟩
    change z * _ = z * _
    rw [wordVal_row hδ, wordVal_row hδ, prod_pow_wt_letters, prod_pow_wt_letters]
    exact congrArg _ (Equiv.prod_comp σ fun i => x (f i) ⟨0, hδ⟩)
  refine ⟨key, fun h => ?_⟩
  convert yMat_mulVec_mem (F := F) fun Q : SST (l • ω δ 1) => y Q.1
  ext A
  obtain ⟨f, rfl⟩ := (letters hδ l).surjective A
  let σ := Tuple.sort (OrderDual.toDual ∘ f)
  have hs : Word.Semistandard (letters hδ l (f ∘ σ)) :=
    semistandard_letters hδ fun _ _ hij => Tuple.monotone_sort (OrderDual.toDual ∘ f) hij
  exact (h σ f).symm.trans ((yMat_mulVec_apply (fun Q => y Q.1) ⟨_, hs⟩).symm.trans (key (yMat_mulVec_mem _) σ f))

variable {E : Type} [Field E] [NumberField E]

theorem mem_wordMod_row {E : Type} [Field E] {X : Submodule (𝓞 E) (Fin δ → E)} {y : Tab (l • ω δ 1) → E} :
    y ∈ wordMod (l • ω δ 1).len (fun _ => X) ↔ y ∘ letters hδ l ∈ tensorPowerSpan X l := by
  have e (x : ∀ i, Fin ((l • ω δ 1).len i) → Fin δ → E) : (tensorOfFamily fun i => wedge (x i)) ∘ letters hδ l =
      fun f => ∏ i, x (i.cast (cols_smul_ω_one hδ l).symm) ⟨0, len_pos _ _⟩ (f i) := funext fun f =>
    (tensorOfFamily_apply ..).trans <| Fintype.prod_equiv (finCongr (cols_smul_ω_one hδ l)) _ _ fun i => by
      rw [wedge_apply, det_of_eq_one (len_smul_ω hδ i), submatrix_apply, emb_letters]
      rfl
  refine ⟨fun h => (multiSpan_le (P := (tensorPowerSpan X l).comap (LinearMap.funLeft _ E (letters hδ l)))).2
    (fun _ => tensorOfFamily_mem_of_span fun y hy => ?_) h, fun h => ?_⟩
  · choose x hx e' using hy
    obtain rfl := funext e'
    exact Submodule.subset_span ⟨_, fun _ => hx _ _, e x⟩
  · have := (Submodule.span_le (p := (wordMod (l • ω δ 1).len fun _ => X).comap
      (LinearMap.funLeft _ E (letters hδ l).symm))).2 ?_ h
    · simpa [LinearMap.funLeft, Function.comp_assoc] using this
    rintro _ ⟨x, hx, rfl⟩
    exact Eq.subst (motive := (· ∈ wordMod (l • ω δ 1).len fun _ => X))
      (((letters hδ l).comp_symm_eq _ _).2 (e fun i _ => x (i.cast (cols_smul_ω_one hδ l))).symm).symm
      (mem_multiSpan fun i => wedge_mem_exteriorPowerModule fun _ => hx _)

omit hδ in
/-- PAPER. P01, after Definition 15.10: `L_(m,1)` consists of the symmetric tensors in `U^(⊗ m)`, with the metric that
`h` induces. -/
theorem HermitianLattice.weyl_row (hδ : 0 < δ) {𝕜 : Type} [RCLike 𝕜] (U : HermitianLattice E (Fin δ) 𝕜) (m : ℕ) :
    (∀ y, y ∈ (weylLattice (m • ω δ 1) U).carrierModule ↔
      y ∘ letters hδ m ∈ tensorPowerSpan U.carrierModule m ∧ IsSymmTensor (y ∘ letters hδ m)) ∧
    ∀ v f g, (weylLattice (m • ω δ 1) U).metric.gram v (letters hδ m f) (letters hδ m g) =
      ∏ i, U.metric.gram v (f i) (g i) :=
  ⟨fun _ => and_congr (mem_wordMod_row hδ) (mem_V_row_iff hδ), fun _ => wordMat_letters hδ _⟩

omit hδ in
theorem pw_mem (U : LatData E (Fin δ)) {x : Fin δ → E} (hx : x ∈ U.lat.carrierModule) :
    pw l x ∈ (U.weyl (l • ω δ 1)).lat.carrierModule :=
      mem_directSumOfIdeals.2 fun Q => FractionalIdeal.prod_mem_prod fun a _ => by
  simpa using FractionalIdeal.prod_mem_prod (s := Finset.range (Q.1.wt a)) (𝔞 := fun _ => U.ideal a) (c := fun _ => x a)
    fun _ _ => mem_directSumOfIdeals.1 hx a

end QL
