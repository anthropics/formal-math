/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Product.Facts
public import QL.Lattice.Hermitian.Module.PseudoBasis
public import QL.Lattice.Hermitian.Metric.Real
import QL.Lattice.Hermitian.Module.Adapted
import QL.LinAlg.Tensor.Exterior
import QL.NumberField.Ideal.Basic

/-! # The exterior powers of a lattice -/

public section

namespace QL

open NumberField Matrix

variable {E K 𝕜 : Type} [Field E] [Field K] [RCLike 𝕜] {δ g : ℕ}

theorem atPlace_wedge (v : E →+* K) (x : Fin g → Fin δ → E) :
    atPlace v (wedge x) = wedge fun s => atPlace v (x s) := (wedge_castVec v x).symm

theorem wedge_mem_exteriorPowerModule {X : Submodule (𝓞 E) (Fin δ → E)} {x : Fin g → Fin δ → E} (hx : ∀ i, x i ∈ X) :
    wedge x ∈ exteriorPowerModule g X := mem_multiSpan hx

theorem exteriorPowerModule_mono {X X' : Submodule (𝓞 E) (Fin δ → E)} (h : X ≤ X') :
    exteriorPowerModule g X ≤ exteriorPowerModule g X' :=
  multiSpan_mono fun _ => h

/-- Text after Definition 15.4: the metrics of exterior powers are defined over `E`. -/
theorem Metric.Over.wedge {h : Metric E (Fin δ)} {G : Matrix (Fin δ) (Fin δ) E} (hG : h.Over G) (g : ℕ) :
    (h.wedge g).Over (compound g G) := fun v => by rw [← compound_map, ← hG v]; rfl

theorem Metric.form_wedge (h : Metric E (Fin δ) 𝕜) (v : Place E 𝕜) (x y : Fin g → Fin δ → 𝕜) :
    (h.wedge g).form v (QL.wedge x) (QL.wedge y) = (Matrix.of fun r s => h.form v (x r) (y s)).det := by
  rw [← det_transpose]
  exact (congrArg (· ⬝ᵥ _) (wedge_castVec (starRingEnd 𝕜) y).symm).trans (bilin_compound_wedge ..)

/-- The normalization `|x_1 ∧ … ∧ x_g|_v² = det (h_v(x_i, x_l))` of P01 Definition 10.3. -/
theorem Metric.bilinearAt_wedge (h : Metric E (Fin δ) 𝕜) (v : Place E 𝕜) (x y : Fin g → Fin δ → E) :
    (h.wedge g).bilinearAt v (QL.wedge x) (QL.wedge y) = (Matrix.of fun r s => h.bilinearAt v (x r) (y s)).det := by
  rw [Metric.bilinearAt, atPlace_wedge, atPlace_wedge]
  exact h.form_wedge v _ _

theorem spanAt_exteriorPowerModule (X : Submodule (𝓞 E) (Fin δ → E)) (v : E →+* K) :
    spanAt (exteriorPowerModule g X) v = wedgeSpan g (spanAt X v) := by
  rw [spanAt_eq, spanAt_eq, wedgeSpan_span_eq]
  exact span_image_multiSpan (σ := v.comp (algebraMap (𝓞 E) E))
    (f := ⟨(atPlace v).toAddHom, fun a => (atPlace v).map_smulₛₗ (a : E)⟩) (atPlace_wedge v)

theorem span_exteriorPowerModule (X : Submodule (𝓞 E) (Fin δ → E)) :
    Submodule.span E (exteriorPowerModule g X : Set (IndexSubset δ g → E)) =
      wedgeSpan g (Submodule.span E (X : Set (Fin δ → E))) := by
  simpa only [spanAt_id] using spanAt_exteriorPowerModule X (.id E)

instance (M : HermitianLattice E (Fin δ) 𝕜) [M.Full] (g : ℕ) : (M.wedge g).Full :=
  ⟨(span_exteriorPowerModule _).trans ((congrArg _ HermitianLattice.Full.span_eq).trans wedgeSpan_top)⟩

theorem exteriorPowerModule_imageUnder {r : ℕ} (A : Matrix (Fin δ) (Fin r) E) (X : Submodule (𝓞 E) (Fin r → E)) :
    exteriorPowerModule g (imageUnder A X) = imageUnder (compound g A) (exteriorPowerModule g X) :=
  wedgeSpan_map A X

theorem exteriorPowerModule_directSumOfIdeals (𝔞 : Fin δ → FractionalIdealOf E) :
    exteriorPowerModule g (directSumOfIdeals 𝔞) = directSumOfIdeals fun S : IndexSubset δ g => ∏ i ∈ S.1, 𝔞 i := by
  have e (S : IndexSubset δ g) := IndexSubset.prod_eq_prod_increasingList S 𝔞
  refine le_antisymm (Submodule.span_le.2 ?_) (directSumOfIdeals_le fun S a ha => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    refine mem_directSumOfIdeals.2 fun S => ?_
    rw [e, wedge_apply, det_apply]
    exact Submodule.sum_mem (_ : Submodule (𝓞 E) E) fun σ _ => Submodule.smul_of_tower_mem _ _
      (FractionalIdeal.prod_mem_prod fun i _ => mem_directSumOfIdeals.1 (hx _) _)
  · refine (idealLine_prod_le (x := Pi.single S 1) fun c hc => ?_) ⟨a, e S ▸ ha, by simp [← Pi.single_smul]⟩
    simpa [wedge_single, ← Pi.single_smul] using
      wedge_mem_exteriorPowerModule (g := g) fun s => single_mem_directSumOfIdeals (hc s)

theorem IsPseudoBasis.wedge [NumberField E] {r : ℕ} {X : Submodule (𝓞 E) (Fin δ → E)} {𝔞 : Fin r → FractionalIdealOf E}
    {e : Fin r → Fin δ → E} (b : IsPseudoBasis X 𝔞 e) (g : ℕ) :
    IsPseudoBasis (exteriorPowerModule g X) (fun S : IndexSubset r g => ∏ i ∈ S.1, 𝔞 i) fun S =>
      QL.wedge fun s => e (S.increasingList s) := by
  rw [b.eq_imageUnder, exteriorPowerModule_imageUnder, exteriorPowerModule_directSumOfIdeals]
  exact funext (fun S => funext (wedge_col (of e)ᵀ S)) ▸ .of_imageUnder
    (fun S => Finset.prod_ne_zero_iff.2 fun i _ => b.ne i)
    (injective_compound_mulVec (mulVec_injective_iff.2 b.indep) g)

variable [NumberField E]

/-- PAPER. Proof of P01 Lemma 10.5 (Tensor products): the rank of an exterior power. -/
theorem rk_wedgeMod {X : Submodule (𝓞 E) (Fin δ → E)} (hX : X.FG) :
    moduleRank (exteriorPowerModule g X) = (moduleRank X).choose g := by
  obtain ⟨𝔞, e, b⟩ := exists_isPseudoBasis hX
  rw [(b.wedge g).rk_eq, ← Nat.card_eq_fintype_card, Set.powersetCard.card]
  simp

theorem HermitianLattice.rk_wedge (M : HermitianLattice E (Fin δ) 𝕜) [M.Full] (g : ℕ) : (M.wedge g).rank = δ.choose g :=
  (rk_wedgeMod M.finitelyGenerated).trans (congrArg (·.choose g) M.rk_fin)

/-- PAPER. With P01 Definition 10.4: the top exterior power has rank one. -/
theorem HermitianLattice.rk_wedge_top (M : HermitianLattice E (Fin δ) 𝕜) : (M.wedge M.rank).rank = 1 :=
  (rk_wedgeMod M.finitelyGenerated).trans (Nat.choose_self _)

theorem HermitianLattice.isSat_wedge {M : HermitianLattice E (Fin δ) 𝕜} (W : M.Saturated) (g : ℕ) :
    (M.wedge g).IsSaturated (exteriorPowerModule g W.1) := by
  obtain ⟨P, hP, hP'⟩ := W.exists_proj
  refine M.wedge g |>.isSat_of_proj (P := compound g P) (exteriorPowerModule_mono W.2.le) (fun x hx => ?_) ?_
  · exact exteriorPowerModule_mono (Submodule.map_le_iff_le_comap.2 hP)
      ((exteriorPowerModule_imageUnder P M.carrierModule).ge ⟨x, hx, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩
    simp only [compound_mulVec_wedge, fun i => hP' _ (Submodule.subset_span (hx i))]

end QL
