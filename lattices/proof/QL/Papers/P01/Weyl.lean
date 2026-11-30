/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartThree
public import QL.P01.Lemmas.Trusted.Forms
public import QL.P01.Main.HermitianSlopes
public import QL.Papers.P01.Slopes
public import QLStatement.P01.PartThree
import QL.P01.Zero.Trusted.Facts
import QL.LinAlg.Tensor.Family
import QL.P01.Shape.Basic

/-! # Polygons, Weyl modules and certificates of `PaperDefs.P01` in the words of the library; 15.12 and 15.14 -/

public section

namespace QL.P01

open NumberField Module Matrix Real

section Slopes

variable {E 𝕜 ι : Type} [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] [Fintype ι] {M : HermitianLattice E ι 𝕜}

/-- Up to the rank the boundary of the hull is the least concave majorant; beyond it both sides are `0`. -/
theorem polygonOf_eq_majorant {𝒲 : Set M.Saturated} (bot : ⊥ ∈ 𝒲) (top : ⊤ ∈ 𝒲) :
    polygonOf M 𝒲 = majorant (M.degree.point '' 𝒲) := by
  have plot := M.degree.isPlot_image bot top
  have above W (hW : W ∈ 𝒲) := plot.le_majorant ⟨W, hW, rfl⟩
  funext g
  obtain le | lt := le_or_gt g (M.degree.rk ⊤)
  · exact IsLeast.csInf_eq ⟨⟨_, plot.concave, above, rfl⟩,
      fun _ ⟨u, concave, hu, e⟩ => e ▸ plot.majorant_le concave (Set.forall_mem_image.2 hu) le⟩
  have free y : ∃ u : ℕ → ℝ, ConcaveUpTo (M.degree.rk ⊤) u ∧ (∀ W ∈ 𝒲, M.degree.deg W ≤ u (M.degree.rk W)) ∧ y = u g :=
    ⟨Function.update (majorant (M.degree.point '' 𝒲)) g y,
      fun j hj => by simpa (disch := omega) only [Function.update_of_ne] using plot.concave j hj,
      fun W hW => (above W hW).trans_eq (Function.update_of_ne ((M.degree.rk_le_top W).trans_lt lt).ne ..).symm,
      by simp⟩
  refine ((congrArg sInf (Set.eq_univ_of_forall free)).trans Real.sInf_univ).trans
    ((congrArg sSup (Set.eq_empty_of_forall_notMem fun y hy => ?_)).trans Real.sSup_empty).symm
  exact (Nat.cast_lt.2 lt).not_ge (plot.hull_subset plot.concave (fun _ => plot.le_majorant) hy).1.2

theorem polygonOf_coe {𝒲 : Finset M.Saturated} (bot : ⊥ ∈ 𝒲) (top : ⊤ ∈ 𝒲) :
    polygonOf M (𝒲 : Set M.Saturated) = M.polygonOf 𝒲 :=
  polygonOf_eq_majorant bot top

theorem canonicalPolygon_eq : canonicalPolygon M = M.polygon :=
  (polygonOf_eq_majorant (Set.mem_univ _) (Set.mem_univ _)).trans (congrArg majorant Set.image_univ)

theorem isTerm_iff {W : M.Saturated} :
    IsTerm M W ↔ IsVertex M.rank M.polygon (moduleRank W.1) ∧ M.metric.degree W.1 = M.polygon (moduleRank W.1) := by
  rw [IsTerm, canonicalPolygon_eq]
  exact and_comm

theorem isTerm_iff_library {W : M.Saturated} : IsTerm M W ↔ M.IsTerm W :=
  isTerm_iff.trans M.degree.isTerm_iff_isVertex.symm

end Slopes

theorem forCosineFields_of
    {statement : ∀ (k : ℕ) (E : Type) [Field E] [NumberField E], Basis (Fin (2 ^ k)) ℚ E → Prop}
    (h : ∀ k, statement k (EN k) (thetaBasis k)) : ForCosineFields statement :=
  fun k => ⟨EN k, _, _, thetaBasis k, Part3.isCosineBasis k, h k⟩

variable {δ : ℕ} (ν : Shape δ)

/-! The notions of `PaperDetails` are those of the library. -/

theorem fundamentalWeight_eq (m g : ℕ) : m • fundamentalWeight δ g = ⇑(m • Shape.ω δ g) := rfl

theorem columnCount_eq (g : ℕ) : columnCount ν g = ν.mult g := rfl

theorem weightedSum_eq (u : ℕ → ℝ) : weightedSum ν u = ∑ g ∈ .Icc 1 δ, ν.mult g * u g := rfl

theorem dimensionProduct_eq : dimensionProduct ν = ν.ddProd := rfl

/-- A basis is listed by the columns of an invertible matrix. -/
theorem statement_flagSpace : Statement_flagSpace := fun δ ν F _ => by
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨x, indep, rfl⟩
    exact ⟨1, (of fun a : Fin δ => x a)ᵀ, (isUnit_transpose _).2 (linearIndependent_rows_iff_isUnit.1 indep),
      (one_smul ..).symm⟩
  · rintro _ ⟨z, x, unit, rfl⟩
    refine (flagSpace ν F).smul_mem z (Submodule.subset_span ⟨fun n => if h : n < δ then x.col ⟨n, h⟩ else 0,
      by simpa using linearIndependent_cols_iff_isUnit.2 unit, funext fun A => Finset.prod_congr rfl fun i _ => ?_⟩)
    exact congrArg (wedge · (A i)) (funext fun r => .symm (dite_eq_left (r.2.trans_le (IndexSubset.le (A i)))))

theorem flagSpace_eq (F : Type) [Field F] : flagSpace ν F = V ν F := statement_flagSpace δ ν F

theorem tensorMatrix_eq {R : Type} [CommRing R] (γ : Matrix (Fin δ) (Fin δ) R) :
    tensorMatrix ν γ = wordMat ν.len γ := rfl

theorem isUnitFlagVector_iff {H : Matrix (Fin δ) (Fin δ) ℝ} {p : Tab ν → ℂ} :
    IsUnitFlagVector ν H p ↔ IsUnitFlag ν.len H p := .rfl

variable {ν} {E 𝕜 : Type} [Field E] [RCLike 𝕜] {U : HermitianLattice E (Fin δ) 𝕜}

theorem full_iff : U.Full ↔ U.rank = δ :=
  ⟨fun _ => U.rk_fin, fun h => ⟨Submodule.eq_top_of_finrank_eq (h.trans (finrank_fin_fun E).symm)⟩⟩

/-- The tensor product of the exterior powers is spanned by the products of decomposable vectors. -/
private theorem span_wedgeTensor (X : Submodule (𝓞 E) (Fin δ → E)) :
    .span (𝓞 E) {y | ∃ x, (∀ i r, x i r ∈ X) ∧ y = wedgeTensor ν x} = wordMod ν.len fun _ => X := by
  refine .trans (congrArg _ (Set.ext fun y => ⟨?_, ?_⟩)) (tensorSpanOfFamily_span _).symm
  · rintro ⟨x, mem, rfl⟩
    exact ⟨fun i => wedge (x i), fun i => ⟨x i, mem i, rfl⟩, rfl⟩
  · rintro ⟨w, mem, rfl⟩
    choose x mem same using mem
    exact ⟨x, mem, funext same ▸ rfl⟩

theorem isWeylModule_iff {L : HermitianLattice E (Tab ν) 𝕜} : IsWeylModule ν U L ↔ IsWeyl ν U L :=
  have same := congrArg₂ (fun X (S : Submodule E (Tableau ν → E)) => X ⊓ S.restrictScalars (𝓞 E))
    (span_wedgeTensor (ν := ν) U.carrierModule) (flagSpace_eq ν E)
  ⟨fun h => ⟨h.1.trans same, h.2⟩, fun h => ⟨h.mod.trans same.symm, h.gram⟩⟩

theorem isChainFor_iff {W : ℕ → U.Saturated} : IsChainFor ν W ↔ IsFlagFor ν W :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.rk_eq, h.total⟩⟩

theorem isCertificate_iff [NumberField E] [IsTotallyReal E] {U : HermitianLattice E (Fin δ)} {𝒲 : Finset U.Saturated}
    {η m φ} :
    IsCertificate U (𝒲 : Set U.Saturated) η m φ ↔ U.IsCertificate 𝒲 η m φ := by
  have ends (W₀ : U.Saturated) : (∃ W ∈ (𝒲 : Set U.Saturated), W.1 = W₀.1) ↔ W₀ ∈ 𝒲 :=
    ⟨fun ⟨_, mem, e⟩ => Subtype.ext e ▸ mem, fun mem => ⟨_, mem, rfl⟩⟩
  refine ⟨fun ⟨rank, _, bot, top, pos, le, exponent, forms⟩ => ?_, fun h => ?_⟩
  · rw [polygonOf_coe ((ends ⊥).1 bot) ((ends ⊤).1 top)] at forms
    exact ⟨rank, ⟨(ends ⊥).1 bot, (ends ⊤).1 top⟩, ⟨pos, le⟩, exponent,
      fun g h₀ h₁ => (forms g h₀ h₁).imp fun _ => .imp_left (isWeylModule_iff (ν := m • .ω δ g)).1⟩
  · rw [IsCertificate, polygonOf_coe h.submodules.1 h.submodules.2]
    exact ⟨h.rank, 𝒲.finite_toSet, (ends ⊥).2 h.submodules.1, (ends ⊤).2 h.submodules.2, h.error.1, h.error.2,
      h.exponent, fun g h₀ h₁ => (h.forms g h₀ h₁).imp fun _ => .imp_left (isWeylModule_iff (ν := m • .ω δ g)).2⟩

theorem theorem_15_12 : Theorem_15_12 := forCosineFields_of fun k δ U ν L φ W full shape weyl integral chain => by
  obtain rfl := isWeyl_iff.1 ((isWeylModule_iff (ν := ⟨ν, shape⟩)).1 weyl)
  have bounds := weak_duality_sum integral ((isChainFor_iff (ν := ⟨ν, shape⟩)).1 chain)
  exact ⟨fun Ω le => bounds.1 Ω fun v p _ => le v p, bounds.2⟩

theorem corollary_15_14 : Corollary_15_14 := forCosineFields_of fun k δ m U 𝒲 η φ full certificate g hg => by
  obtain ⟨𝒲, rfl⟩ := certificate.2.1.exists_finset_coe
  replace certificate := isCertificate_iff.1 certificate
  rw [canonicalPolygon_eq, polygonOf_coe certificate.submodules.1 certificate.submodules.2]
  exact HermitianLattice.integralForms.sound k δ m U 𝒲 η φ (full_iff.2 full) certificate g hg

/-- The hypotheses of 15.12 can be met, for every lattice and the shapes `m ω_g`. -/
example {k m g : ℕ} (U : HermitianLattice (EN k) (Fin δ)) [U.Full] (hm : 1 ≤ m) (g₀ : 0 < g) (g₁ : g ≤ δ) :
    ∃ L φ W, IsWeylModule (m • fundamentalWeight δ g) U L ∧ L.IsIntegralForm φ ∧
      IsChainFor (U := U) (m • fundamentalWeight δ g) W := by
  obtain ⟨W, rank⟩ := U.degree.exists_rk g (g₁.trans U.rk_fin.ge)
  have chain := isFlagFor_const m rank
  obtain ⟨L, _, weyl, ⟨⟨φ, integral, -⟩, -⟩, -⟩ :=
    HermitianLattice.integralForms.duality k δ U _ _ ‹_› (Shape.smul_ω_ne_zero hm g₀ g₁) chain
  exact ⟨L, φ, _, isWeylModule_iff.2 weyl, integral, isChainFor_iff.2 chain⟩

/-- Certificates exist, for every lattice of rank at least two. -/
example {k : ℕ} (U : HermitianLattice (EN k) (Fin δ)) [U.Full] (hδ : 2 ≤ δ) : ∃ 𝒲 m φ, IsCertificate U 𝒲 1 m φ := by
  classical
  obtain ⟨Y, s, _, chain⟩ := HermitianLattice.canonicalFiltration (EN k) ℝ δ U
  obtain ⟨φ, certificate⟩ :=
    HermitianLattice.integralForms.certificates k δ _ U ((Finset.range (s + 1)).image Y) 1 ‹_› hδ
    (fun W => by simp [chain.members, eq_comm]) one_pos le_rfl (.inr (Nat.le_ceil _))
  exact ⟨_, _, φ, isCertificate_iff.2 certificate⟩

end QL.P01
