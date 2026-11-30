/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Basic
import QL.NumberField.Ideal.Basic
import QL.LinAlg.Span.Image

/-! # Pseudo-bases -/

public section

namespace QL

open NumberField Module Matrix

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] {ι κ : Type} {X W : Submodule (𝓞 E) (ι → E)} {𝔞 : κ → FractionalIdealOf E}
  {e : κ → ι → E}

theorem IsPseudoBasis.smul_mem (b : IsPseudoBasis X 𝔞 e) {i : κ} {a : E} (ha : a ∈ 𝔞 i) : a • e i ∈ X :=
  b.eq ▸ Submodule.mem_iSup_of_mem i (smul_mem_idealLine ha _)

theorem IsPseudoBasis.mem_iff [Fintype κ] (b : IsPseudoBasis X 𝔞 e) {x : ι → E} :
    x ∈ X ↔ ∃ c : κ → E, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • e i := by
  classical
  refine ⟨fun hx => ?_, fun ⟨c, hc, hx⟩ => hx ▸ X.sum_mem fun i _ => b.smul_mem (hc i)⟩
  rw [b.eq] at hx
  induction hx using Submodule.iSup_induction' with
  | mem i x hx =>
    obtain ⟨a, ha, rfl⟩ := mem_idealLine.1 hx
    exact ⟨Pi.single i a, mem_directSumOfIdeals.1 (single_mem_directSumOfIdeals ha),
      by simp [Pi.single_apply, ite_smul]⟩
  | zero => exact ⟨0, fun _ => FractionalIdeal.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨d, hd, rfl⟩ := hy
    exact ⟨c + d, fun i => Submodule.add_mem (𝔞 i : Submodule (𝓞 E) E) (hc i) (hd i), by
      simp [add_smul, Finset.sum_add_distrib]⟩

theorem IsPseudoBasis.sum_smul_mem_iff [Fintype κ] (b : IsPseudoBasis X 𝔞 e) {c : κ → E} :
    ∑ i, c i • e i ∈ X ↔ ∀ i, c i ∈ 𝔞 i := by
  refine ⟨fun h i => ?_, fun h => b.mem_iff.2 ⟨c, h, rfl⟩⟩
  obtain ⟨d, hd, e⟩ := b.mem_iff.1 h
  exact Fintype.linearIndependent_iffₛ.1 b.indep c d e i ▸ hd i

theorem IsPseudoBasis.span_eq (b : IsPseudoBasis X 𝔞 e) :
    Submodule.span E (X : Set (ι → E)) = Submodule.span E (Set.range e) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · change X ≤ (Submodule.span E (Set.range e)).restrictScalars (𝓞 E)
    rw [b.eq]
    exact iSup_le fun i x hx => Submodule.span_mono (by simp) (idealLine_le_span _ hx)
  · rintro _ ⟨i, rfl⟩
    obtain ⟨a, ha, h0⟩ := exists_mem_ne_zero (b.ne i)
    exact mem_linearSpan_of_smul_mem h0 (b.smul_mem ha)

theorem IsPseudoBasis.rk_eq [Fintype κ] (b : IsPseudoBasis X 𝔞 e) : moduleRank X = Fintype.card κ := by
  rw [moduleRank, b.span_eq, finrank_span_eq_card b.indep]

theorem IsPseudoBasis.fg [NumberField E] [Finite κ] (b : IsPseudoBasis X 𝔞 e) : X.FG :=
  b.eq ▸ Submodule.fg_iSup _ fun _ => fg_idealLine _ _

theorem IsPseudoBasis.comp_equiv {σ : Type} (b : IsPseudoBasis X 𝔞 e) (f : σ ≃ κ) :
    IsPseudoBasis X (𝔞 ∘ f) (e ∘ f) :=
  ⟨fun _ => b.ne _, b.indep.comp f f.injective, b.eq.trans (f.iSup_comp (g := fun i => idealLine (𝔞 i) (e i))).symm⟩

/-- A pseudo-basis gives an isomorphism `∏ 𝔞_i ≃ X`, `c ↦ ∑ c_i e_i`. -/
theorem IsPseudoBasis.exists_equiv [Fintype κ] (b : IsPseudoBasis X 𝔞 e) :
    ∃ ψ : (∀ i, (𝔞 i : Submodule (𝓞 E) E)) ≃ₗ[𝓞 E] X, ∀ c, (ψ c : ι → E) = ∑ i, (c i : E) • e i := by
  let Ψ : (∀ i, (𝔞 i : Submodule (𝓞 E) E)) →ₗ[𝓞 E] X :=
    { toFun c := ⟨∑ i, (c i : E) • e i, b.sum_smul_mem_iff.2 fun i => (c i).2⟩
      map_add' c d := Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' a c := Subtype.ext (by simp [Finset.smul_sum]) }
  refine ⟨.ofBijective Ψ ⟨fun c d h => funext fun i => Subtype.ext ?_, fun x => ?_⟩, fun _ => rfl⟩
  · exact Fintype.linearIndependent_iffₛ.1 b.indep _ _ (congrArg Subtype.val h) i
  · obtain ⟨c, hc, h⟩ := b.mem_iff.1 x.2
    exact ⟨fun i => ⟨c i, hc i⟩, Subtype.ext h.symm⟩

theorem isPseudoBasis_directSumOfIdeals [Fintype ι] [DecidableEq ι] {𝔞 : ι → FractionalIdealOf E} (h : ∀ i, 𝔞 i ≠ 0) :
    IsPseudoBasis (directSumOfIdeals 𝔞) 𝔞 fun i => Pi.single i 1 := by
  have line (i) (a : E) : a • (Pi.single i 1 : ι → E) = Pi.single i a := by simp [← Pi.single_smul]
  refine ⟨h, Pi.linearIndependent_single_one ι E, le_antisymm (directSumOfIdeals_le fun i a ha => ?_)
    (iSup_le fun i => ?_)⟩
  · exact Submodule.mem_iSup_of_mem i (line i a ▸ smul_mem_idealLine ha _)
  · exact fun _ ⟨a, ha, e⟩ => Set.mem_of_eq_of_mem (e.symm.trans (line i a)) (single_mem_directSumOfIdeals ha)

theorem isPseudoBasis_idealLine {𝔞 : FractionalIdealOf E} (h : 𝔞 ≠ 0) {x : ι → E} (hx : x ≠ 0) :
    IsPseudoBasis (idealLine 𝔞 x) (fun _ : Unit => 𝔞) fun _ => x :=
  ⟨fun _ => h, .of_subsingleton () hx, iSup_const.symm⟩

/-- A subfamily of a pseudo-basis is a pseudo-basis of the module that it generates. -/
theorem IsPseudoBasis.restrict (b : IsPseudoBasis X 𝔞 e) (s : Set κ) :
    IsPseudoBasis (⨆ i ∈ s, idealLine (𝔞 i) (e i)) (fun i : s => 𝔞 i) fun i : s => e i :=
  ⟨fun _ => b.ne _, b.indep.comp _ Subtype.val_injective, iSup_subtype'⟩

/-- A pseudo-basis of `X` extended by `(𝔟, u)`, `u` outside its span, is one of `X + 𝔟 u`. -/
theorem IsPseudoBasis.snoc {g : ℕ} {𝔞 : Fin g → FractionalIdealOf E} {e : Fin g → ι → E} (b : IsPseudoBasis X 𝔞 e)
    {𝔟 : FractionalIdealOf E} {u : ι → E} (h𝔟 : 𝔟 ≠ 0) (hu : u ∉ Submodule.span E (Set.range e)) :
    IsPseudoBasis (X ⊔ idealLine 𝔟 u) (Fin.snoc 𝔞 𝔟) (Fin.snoc (α := fun _ => ι → E) e u) where
  ne i := by
    induction i using Fin.lastCases with
    | last => simpa using h𝔟
    | cast i => simpa using b.ne i
  indep := linearIndependent_finSnoc.2 ⟨b.indep, hu⟩
  eq := by
    rw [b.eq]
    refine le_antisymm (sup_le (iSup_le fun i => le_iSup_of_le i.castSucc (by simp))
      (le_iSup_of_le (Fin.last g) (by simp))) (iSup_le fun i => ?_)
    induction i using Fin.lastCases with
    | last => simp
    | cast i => exact le_sup_of_le_left (le_iSup_of_le i (by simp))

/-- Pseudo-bases of two submodules that meet in zero give a pseudo-basis of the sum. -/
theorem IsPseudoBasis.sum_elim [NumberField E] [Fintype ι] {σ : Type} {𝔟 : σ → FractionalIdealOf E} {f : σ → ι → E}
    (b : IsPseudoBasis X 𝔞 e) (b' : IsPseudoBasis W 𝔟 f) (h : X ⊓ W = ⊥) :
    IsPseudoBasis (X ⊔ W) (Sum.elim 𝔞 𝔟) (Sum.elim e f) := by
  refine ⟨Sum.forall.2 ⟨b.ne, b'.ne⟩, b.indep.sum_type b'.indep ?_, by rw [iSup_sum, b.eq, b'.eq]; rfl⟩
  rw [disjoint_iff, ← b.span_eq, ← b'.span_eq, ← span_inf_eq, h]
  simp

/-- A subfamily of a pseudo-basis spans a saturated submodule. -/
theorem IsPseudoBasis.isSat_iSup {M : HermitianLattice E ι 𝕜} [Finite κ] (b : IsPseudoBasis M.carrierModule 𝔞 e)
    (s : Set κ) : M.IsSaturated (⨆ i ∈ s, idealLine (𝔞 i) (e i)) := by
  classical
  have := Fintype.ofFinite κ
  refine ⟨iSup₂_le fun i _ => b.eq ▸ le_iSup (fun i => idealLine (𝔞 i) (e i)) i, fun x hx h => ?_⟩
  rw [linearSpan, (b.restrict s).span_eq] at h
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 h
  have padded : ∑ i : s, d i • e i = ∑ i, (if hi : i ∈ s then d ⟨i, hi⟩ else 0) • e i := by
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ s)]
    simp +contextual [Subtype.coe_prop, (show ∀ i : {i // i ∉ s}, i.1 ∉ s from fun i => i.2)]
  refine (b.restrict s).sum_smul_mem_iff.2 fun i => ?_
  have coeff_mem := b.sum_smul_mem_iff.1 (padded ▸ hx) i
  rwa [dite_eq_left i.2] at coeff_mem

theorem IsPseudoBasis.ideal_smul [NumberField E] {𝔟 : κ → FractionalIdealOf E} {e : κ → ι → E} (b : IsPseudoBasis X 𝔟 e)
    {𝔞 : Ideal (𝓞 E)} (h𝔞 : 𝔞 ≠ ⊥) : IsPseudoBasis (𝔞 • X) (fun i => 𝔞 * 𝔟 i) e :=
  ⟨fun i => mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.2 h𝔞) (b.ne i), b.indep, by
    simp only [b.eq, Submodule.smul_iSup, ideal_smul_idealLine]⟩

/-! ## Pseudo-bases and matrices -/

/-- In the coordinates of a pseudo-basis the module is `⨁ 𝔞_i e_i ⊆ E^κ`. -/
theorem IsPseudoBasis.preimageUnder_eq [Fintype κ] (b : IsPseudoBasis X 𝔞 e) :
    preimageUnder (Matrix.of e)ᵀ X = directSumOfIdeals 𝔞 := by
  ext c
  rw [mem_preimageUnder, mem_directSumOfIdeals, ← b.sum_smul_mem_iff, mulVec_transpose, vecMul_eq_sum]
  rfl

theorem IsPseudoBasis.imageUnder [Fintype ι] {σ : Type} (b : IsPseudoBasis X 𝔞 e) {A : Matrix σ ι E}
    (hA : LinearIndependent E fun i => A *ᵥ e i) : IsPseudoBasis (imageUnder A X) 𝔞 fun i => A *ᵥ e i := by
  refine ⟨b.ne, hA, ?_⟩
  rw [b.eq, QL.imageUnder, Submodule.map_iSup]
  exact iSup_congr fun i => imageUnder_idealLine A _ _

theorem IsPseudoBasis.of_imageUnder {σ : Type} [Fintype σ] {𝔞 : σ → FractionalIdealOf E} (h𝔞 : ∀ i, 𝔞 i ≠ 0)
    {A : Matrix ι σ E} (hA : Function.Injective A.mulVec) :
    IsPseudoBasis (QL.imageUnder A (directSumOfIdeals 𝔞)) 𝔞 A.col := by
  classical
  have e : (fun i => A *ᵥ Pi.single i 1) = A.col := by ext; simp
  exact e ▸ (isPseudoBasis_directSumOfIdeals h𝔞).imageUnder (e ▸ mulVec_injective_iff.1 hA)

theorem IsPseudoBasis.eq_imageUnder {σ : Type} [Fintype σ] {X : Submodule (𝓞 E) (ι → E)} {𝔞 : σ → FractionalIdealOf E}
    {e : σ → ι → E} (b : IsPseudoBasis X 𝔞 e) : X = QL.imageUnder (Matrix.of e)ᵀ (directSumOfIdeals 𝔞) := by
  ext x
  simp only [b.mem_iff, mem_imageUnder, mem_directSumOfIdeals, mulVec_transpose, vecMul_eq_sum, eq_comm]
  rfl

variable [Fintype ι]

/-- The image of a pseudo-basis whose first part spans the kernel. -/
theorem IsPseudoBasis.imageUnder_inr {a b : Type} {𝔞 : a → FractionalIdealOf E} {𝔟 : b → FractionalIdealOf E}
    {e : a → ι → E} {f : b → ι → E} (h : IsPseudoBasis X (Sum.elim 𝔞 𝔟) (Sum.elim e f)) {B : Matrix κ ι E}
    (hk : LinearMap.ker B.mulVecLin = Submodule.span E (Set.range e)) :
    IsPseudoBasis (QL.imageUnder B X) 𝔟 fun j => B *ᵥ f j where
  ne j := h.ne (.inr j)
  indep := by
    obtain ⟨-, h1, h2⟩ := linearIndependent_sum.1 h.indep
    exact h1.map (f := B.mulVecLin) (hk ▸ h2.symm)
  eq := by
    have h0 i : B *ᵥ e i = 0 := (hk.ge (Submodule.subset_span ⟨i, rfl⟩) :)
    have hz (𝔠 : FractionalIdealOf E) : idealLine 𝔠 (0 : κ → E) = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨c, -, rfl⟩
      simp
    rw [h.eq, QL.imageUnder, Submodule.map_iSup, iSup_sum]
    simp only [← QL.imageUnder.eq_1, imageUnder_idealLine, Sum.elim_inl, Sum.elim_inr, h0, hz, iSup_bot, bot_sup_eq]

/-- `⨁ 𝔞_i e_i` and its dual as images of `⨁ 𝔞_i` and `⨁ 𝔞_i⁻¹`. -/
theorem IsPseudoBasis.eq_imageUnder_dual [NumberField E] [DecidableEq ι] {X : Submodule (𝓞 E) (ι → E)}
    {𝔞 : ι → FractionalIdealOf E} {e : ι → ι → E} (hb : IsPseudoBasis X 𝔞 e) :
    IsUnit (of e)ᵀ.det ∧ X = QL.imageUnder (of e)ᵀ (directSumOfIdeals 𝔞) ∧
      dualModule X = QL.imageUnder (of e)ᵀ⁻¹ᵀ (directSumOfIdeals fun i => (𝔞 i)⁻¹) := by
  have hu : IsUnit (of e)ᵀ.det := (isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 hb.indep)
  refine ⟨hu, hb.eq_imageUnder, ?_⟩
  rw [hb.eq_imageUnder, dualModule_imageUnder, dualModule_directSumOfIdeals hb.ne, preimageUnder_eq_imageUnder]
  · rw [← transpose_mul, nonsing_inv_mul _ hu, transpose_one]
  · rw [← transpose_mul, mul_nonsing_inv _ hu, transpose_one]

end QL
