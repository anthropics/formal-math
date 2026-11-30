/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Lines
public import QL.P01.WeylLattice.Products
import QL.P01.MaxSlope.Optimal
import QL.P01.Weyl.Dim
import QL.P01.Maps.Under
import QL.P01.Shape.Basic
import QL.LinAlg.Tensor.Family
import QL.P01.Weyl.Decomp
public import QL.P01.MaxSlope.Flag
import QL.P01.Weyl.Tab
import QL.P01.Shape.Dominance
import QL.Lattice.Hermitian.Module.Adapted

/-! # Lines of a Weyl module (Proposition 25.15) -/

public section

namespace QL

open NumberField Finset Matrix

variable {E : Type} [Field E] {δ : ℕ}

/-! ## Subspaces that are defined over `E`; Steps 1 and 2 -/

section Field

open Submodule

variable {φ : E →+* ℂ} {X : Submodule ℂ (Fin δ → ℂ)}

theorem DefinedOver.of_le (h : X ≤ span ℂ ((φ ∘ ·) '' (ratPart φ X : Set (Fin δ → E)))) : DefinedOver φ X :=
  h.antisymm (span_le.2 fun _ ⟨_, hu, e⟩ => e ▸ hu)

/-- A subspace that is defined over `E` is spanned by the image of any set that spans its vectors over `E`. -/
theorem DefinedOver.eq_span (h : DefinedOver φ X) {s : Set (Fin δ → E)} (hs : ratPart φ X = span E s) :
    X = span ℂ ((φ ∘ ·) '' s) := by
  refine le_antisymm (h.le.trans (span_le.2 ?_)) (span_le.2 ?_)
  · rintro _ ⟨u, hu, rfl⟩
    exact (span_le (p := ratPart φ (span ℂ ((φ ∘ ·) '' s)))).2
      (fun w hw => subset_span (s := (φ ∘ ·) '' s) ⟨w, hw, rfl⟩) (hs.le hu)
  · rintro _ ⟨u, hu, rfl⟩
    exact hs.ge (subset_span hu)

theorem mem_ratPart_ker {m : Type} {A : Matrix m (Fin δ) E} {u : Fin δ → E} :
    u ∈ ratPart φ (LinearMap.ker (A.map φ).mulVecLin) ↔ A *ᵥ u = 0 :=
  (Eq.congr_left (atPlace_mulVec φ A u).symm).trans (atPlace_eq_zero φ)

/-- The kernel of a matrix over `E` is defined over `E`. -/
theorem definedOver_ker {m : Type} [Fintype m] (A : Matrix m (Fin δ) E) :
    DefinedOver φ (LinearMap.ker (A.map φ).mulVecLin) := .of_le fun _ hu =>
  span_mono (Set.image_mono fun _ => mem_ratPart_ker.2)
    ((mem_spanAt_iff (W := (LinearMap.ker A.mulVecLin).restrictScalars (𝓞 E)) (span_eq _).symm).2 hu)

theorem ratPart_span (S : Submodule E (Fin δ → E)) : ratPart φ (span ℂ ((φ ∘ ·) '' (S : Set (Fin δ → E)))) = S :=
  le_antisymm (fun _ hu => (ker_quotientMatrix S).le (mem_ratPart_ker.1
      ((mem_spanAt_iff (W := S.restrictScalars (𝓞 E)) ((ker_quotientMatrix S).trans (span_eq _).symm)).1 hu)))
    fun u hu => subset_span (s := (φ ∘ ·) '' (S : Set (Fin δ → E))) ⟨u, hu, rfl⟩

theorem definedOver_top : DefinedOver φ (⊤ : Submodule ℂ (Fin δ → ℂ)) := by
  simpa using definedOver_ker (φ := φ) (0 : Matrix Unit (Fin δ) E)

theorem ratPart_span_basisVec (γ : GL (Fin δ) E) (s : Set (Fin δ)) :
    ratPart φ (span ℂ (basisVec (γ.map φ) '' s)) = span E (basisVec γ '' s) := by
  ext u
  have coord (a) : (((γ.map φ)⁻¹).1 *ᵥ φ ∘ u) a = φ (((γ⁻¹).1 *ᵥ u) a) := (φ.map_mulVec ..).symm
  change φ ∘ u ∈ span ℂ _ ↔ _
  simp only [mem_span_basisVec_iff, coord, map_eq_zero]

/-- The map `R` of the filtration of `V_ν^(⊗ j)` and the elementary natural map `π` agree at `y^(⊗ j)`, and the value
`z ≠ 0` lies in `V_λ(E)`. -/
structure PowerMap {ν lam : Shape δ} (y : Tab ν → E) (j : ℕ) (R : Matrix (Tab lam) (Fin j → Tab ν) ℚ)
    (π : Matrix (Tab lam) (Fin j → Tab ν) ℤ) : Prop where
  le : lam ≤ j • ν
  equivariant : IsEquivariant ((tabRep ν).pow j) (tabRep lam) R
  normSqLe : NormSqLe R ((ν.ddProd : ℝ) ^ (j - 1))
  elementary : IsElementary δ _ lam.len (π.submatrix id (Word.sigmaEquiv fun _ : Fin j => ν.len))
  agree : π.map Int.cast *ᵥ tensorPowerVector y j = R.map Rat.cast *ᵥ tensorPowerVector y j
  ne_zero : R.map (Rat.cast : ℚ → E) *ᵥ tensorPowerVector y j ≠ 0
  mem : R.map (Rat.cast : ℚ → E) *ᵥ tensorPowerVector y j ∈ V lam E

/-- Step 1 of the proof of Proposition 25.15: a map `R` of the filtration of `V_ν^(⊗ j)`, with the elementary natural
map `π`, carries `y^(⊗ j)` to a nonzero multiple `z` of `𝗉_λ(ξ)`, where `λ = j ξ⁺`. -/
theorem WFlag.Optimal.exists_map_eq_smul_tensor [NumberField E] {ξ : WFlag δ} {ν : Shape δ} {y : Tab ν → E}
    (h : ξ.Optimal (φ ∘ y)) (hν : ν ≠ 0) (hy : y ≠ 0) (hV : y ∈ V ν E) :
    ∃ j : ℕ, 1 ≤ j ∧ ∃ (lam : Shape δ) (R : Matrix (Tab lam) (Fin j → Tab ν) ℚ)
      (π : Matrix (Tab lam) (Fin j → Tab ν) ℤ), (∀ a, (lam a : ℝ) = j * ξ.plus a) ∧ PowerMap y j R π ∧
      ∃ p, ∃ t : ℂ, ξ.IsTensor lam p ∧ φ ∘ (R.map Rat.cast *ᵥ tensorPowerVector y j) = t • p := by
  have inj {ι : Type} : Function.Injective fun x : ι → E => φ ∘ x := φ.injective.comp_left
  have hy' : φ ∘ y ≠ 0 := (atPlace_eq_zero φ).not.2 hy
  have hV' : φ ∘ y ∈ V ν ℂ := comp_mem_V φ hV
  obtain ⟨j, hj, lam, hl, h0⟩ := h.exists_isoPart_ne_zero hν hy' hV'
  obtain ⟨𝒜, _, _, sh, R, π, hW, hR⟩ := exists_isWeylFil_pow hν hj
  have minimal := minimal_iff_forall_lt.1 (h.minimal_shape hν hy' hV' hj hl h0)
  obtain ⟨α, rfl, hπ, hz⟩ := hW.exists_of_minimal (x := tensorPowerVector (φ ∘ y) j)
    ((extQ_tensorSpanOfFamily _).ge (mem_multiSpan fun _ => extQ_VW.ge hV')) minimal.1
    fun _ lt => not_not.1 (minimal.2 lt)
  have weight_ge :
      wtDot (sh α) ξ.plus ≤ (tabRep (sh α)).hmWeight ((R α).map Rat.cast *ᵥ tensorPowerVector (φ ∘ y) j) ξ :=
    calc wtDot (sh α) ξ.plus = j * ξ.norm ^ 2 := by
          simp only [WFlag.norm_sq, wtDot, hl, dotProduct, Finset.mul_sum, mul_assoc]
      _ = j * (tabRep ν).hmWeight (φ ∘ y) ξ := by rw [h.self]
      _ ≤ _ := (hW.hom α).1.map_ratCast.mul_hmWeight_le hy' hV' hz
  have fits := WFlag.fits_of_eq hl
  obtain ⟨p, hp⟩ := fits.exists_isTensor
  obtain ⟨t, ht⟩ := hp.exists_eq_smul hz fits ((hmWeight_le_wtDot hz).antisymm weight_ge)
  have vpow_eq : tensorPowerVector (φ ∘ y) j = φ ∘ tensorPowerVector y j := (comp_tensorOfFamily φ _).symm
  have cast (F : Type) [Field F] [CharZero F] : (π α).map (Int.cast : ℤ → F) = ((π α).map Int.cast).map Rat.cast :=
    Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  rw [vpow_eq, cast, ← comp_ratCast_mulVec, ← comp_ratCast_mulVec, ← cast] at hπ
  rw [vpow_eq, ← comp_ratCast_mulVec] at ht hz
  exact ⟨j, hj, _, R α, π α, hl, ⟨(hR α).1, (hW.hom α).1, (hR α).2, hW.elementary α, inj hπ,
    fun e => hz (by simp [e, Function.comp_def, Pi.zero_def]), extQ_VW.le (Hom.mulVec_mem (hW.hom α) _)⟩, p, t, hp, ht⟩

namespace WFlag

variable {ξ : WFlag δ} {lam : Shape δ}

theorem Sorted.ratPart_eq {γ : GL (Fin δ) E} (h : ξ.Sorted (γ.map φ)) (k : ℕ) :
    ratPart φ (ξ.X k) = span E (basisVec γ '' {a | a.1 < ξ.dim k}) :=
  (congrArg _ (h k)).trans (ratPart_span_basisVec ..)

/-- Step 2 of the proof of Proposition 25.15: if `λ = q ξ⁺` and a nonzero multiple of `𝗉_λ(ξ)` is a vector `z` over
`E`, then the spaces `X_k` are defined over `E`. -/
theorem IsTensor.definedOver [NumberField E] {p : Tab lam → ℂ} (h : ξ.IsTensor lam p) {q : ℝ} (hq : 0 < q)
    (hl : ∀ a, (lam a : ℝ) = q * ξ.plus a) {z : Tab lam → E} (hz : z ≠ 0) {t : ℂ} (e : φ ∘ z = t • p) (k : ℕ) :
    DefinedOver φ (ξ.X k) := by
  rcases k.eq_zero_or_pos with rfl | pos
  · exact .of_le (ξ.X_zero.trans_le bot_le)
  rcases le_or_gt ξ.len k with hk | hk
  · exact ξ.X_top k hk ▸ definedOver_top
  obtain ⟨i, hi⟩ := (exists_len_eq_iff hq hl).2 ⟨k, Finset.mem_Icc.2 ⟨pos, hk.le⟩, (hk.ne · |>.elim), rfl⟩
  obtain ⟨B, hB⟩ := ξ.exists_sorted
  obtain ⟨c, -, rfl⟩ := h.exists_eq_smul_wordVal hB
  obtain ⟨A, hA⟩ := Function.ne_iff.1 hz
  let x (i) (r : Fin (lam.len i)) := basisVec B (r.castLE (lam.len_le i))
  let contraction (T : IndexSubset δ (lam.len i)) := z (Function.update A i T)
  have contraction_eq : φ ∘ contraction = (t * c * ∏ i' ∈ {i}ᶜ, wedge (x i') (A i')) • wedge (x i) := by
    ext T
    refine (congrFun e _).trans ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, wordVal, Fintype.prod_eq_prod_compl_mul i, Function.update_self]
    congr 3
    exact Finset.prod_congr rfl fun i' hi' => by rw [Function.update_of_ne (by simpa using hi')]
  have ne : φ ∘ contraction ≠ 0 := fun e => hA (by simpa [contraction] using congrFun e (A i))
  have columns : basisVec B '' {a | a.1 < lam.len i} = Set.range (x i) := by
    rw [← Fin.range_castLE (lam.len_le i), ← Set.range_comp]
    rfl
  rw [hB k, ← hi, columns, ← Maps.wedgeKer_wedge _ B.isUnit,
    ← Maps.wedgeKer_smul (left_ne_zero_of_smul (contraction_eq ▸ ne)), ← contraction_eq, Maps.wedgeKer]
  convert definedOver_ker
    (of fun (T : IndexSubset δ (lam.len i + 1)) a => ∑ S, (shuffle {a} S.1 T.1 : E) * contraction S)
  ext
  simp

/-- A vector over `E` that is a multiple of `𝗉_λ(ξ)` is a multiple over `E` of `γ 𝗉_λ`, for an ordered compatible basis
`γ` over `E`. -/
theorem IsTensor.exists_eq_smul_of_map {p : Tab lam → ℂ} (h : ξ.IsTensor lam p) {γ : GL (Fin δ) E}
    (hγ : ξ.Sorted (γ.map φ)) {z : Tab lam → E} {t : ℂ} (e : φ ∘ z = t • p) :
    ∃ c : E, z = c • wordVal lam.len γ.1 := by
  obtain ⟨c, -, rfl⟩ := h.exists_eq_smul_wordVal hγ
  refine ⟨_, Rep.eq_smul_wordVal γ fun A hA => (map_eq_zero φ).1 ?_⟩
  rw [← Function.comp_apply (f := φ), ← Rep.coords_map, e, Rep.coords, mulVec_smul, mulVec_smul, ← Rep.coords,
    Rep.coords_wordVal]
  simp [isHighest_hw.mem A hA]

end WFlag

end Field

private theorem extend_mul (u : ℕ → ℝ) (c : ℝ) (x : Fin δ → ℝ) : extend u (fun a => c * x a) = c * extend u x := by
  have e (g) : extendByZero (fun a => c * x a) g = c * extendByZero x g := by unfold extendByZero; split_ifs <;> simp
  simp only [extend, e, mul_sum, ← mul_sub, mul_assoc]

variable {𝕜 : Type} [RCLike 𝕜]

/-- A rational equivariant map with `‖R‖² ≤ c` has `‖R‖_v² ≤ c` at every place. -/
theorem NormSqLe.sqAt_le {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ρ : Rep δ ι}
    {ρ' : Rep δ κ} {R : Matrix κ ι ℚ} {c : ℝ} (hc : NormSqLe R c) (hR : IsEquivariant ρ ρ' R)
    (h : Metric E (Fin δ) 𝕜) (v : Place E 𝕜) (x : ι → E) :
    (h.rep ρ').squaredNormAt v (R.map Rat.cast *ᵥ x) ≤ c * (h.rep ρ).squaredNormAt v x := by
  have := (hR.form_le_iff Rep.invariant_top (h.posDef v) c).2 (fun y _ => hc y) (atPlace v x) (extQ_top.ge trivial)
  rwa [Metric.squaredNormAt, atPlace_mulVec, show (R.map Rat.cast).map v = R.map Rat.cast by ext; simp]

namespace HermitianLattice

/-! ## The intersections of `U` with the terms of a weighted flag -/

section FlagTerm

variable (U : HermitianLattice E (Fin δ) 𝕜) {φ : E →+* ℂ} {ξ : WFlag δ}

theorem monotone_flagTerm : Monotone (U.flagTerm φ ξ) := fun _ _ h _ hx => ⟨hx.1, ξ.monotone_X h hx.2⟩

theorem flagTerm_zero : U.flagTerm φ ξ 0 = ⊥ := bot_unique fun _ hx =>
  funext fun a => (map_eq_zero φ).1 (congrFun (ξ.X_zero.le hx.2 :) a)

theorem flagTerm_top {k : ℕ} (h : ξ.len ≤ k) : U.flagTerm φ ξ k = ⊤ :=
  top_unique fun _ hx => ⟨hx, (ξ.X_top k h).ge trivial⟩

variable [NumberField E] [U.Full]

theorem span_flagTerm (k : ℕ) : (U.flagTerm φ ξ k).span = ratPart φ (ξ.X k) := U.span_saturatedCut _

/-- A pseudo-basis of `U` whose first `g_k` vectors span `X_k`. -/
theorem exists_flagBasis (hξ : ∀ k, DefinedOver φ (ξ.X k)) : ∃ (𝔞 : Fin δ → FractionalIdealOf E) (γ : GL (Fin δ) E),
    IsPseudoBasis U.carrierModule 𝔞 (basisVec γ) ∧ ξ.Sorted (γ.map φ) := by
  have chain := U.exists_isPseudoBasis_chain (U.monotone_flagTerm (φ := φ) (ξ := ξ)).isChain_range
  rw [U.rk_eq_card, Fintype.card_fin] at chain
  obtain ⟨𝔞, e, b, term_eq⟩ := chain
  obtain ⟨γ : GL (Fin δ) E, hγ⟩ := (linearIndependent_cols_iff_isUnit (A := (of e)ᵀ)).1 b.indep
  obtain rfl : basisVec γ = e := congrArg Matrix.col hγ
  refine ⟨𝔞, γ, b, fun k => ?_⟩
  have ratPart_eq : ratPart φ (ξ.X k) = .span E (basisVec γ '' {a | a.1 < QL.moduleRank (U.flagTerm φ ξ k).1}) := by
    rw [← U.span_flagTerm, Sat.span, Set.image_eq_range, ← (b.restrict _).span_eq,
      ← term_eq _ ⟨k, rfl⟩]
  have X_eq : ξ.X k = .span ℂ (basisVec (γ.map φ) '' {a | a.1 < QL.moduleRank (U.flagTerm φ ξ k).1}) :=
    ((hξ k).eq_span ratPart_eq).trans (congrArg _ (Set.image_image ..))
  have dim_eq : ξ.dim k = QL.moduleRank (U.flagTerm φ ξ k).1 := by
    rw [WFlag.dim, X_eq, finrank_span_basisVec_lt _ ((moduleRank_le_card _).trans_eq (Fintype.card_fin δ))]
  rwa [dim_eq]

theorem rk_flagTerm (hξ : ∀ k, DefinedOver φ (ξ.X k)) (k : ℕ) : QL.moduleRank (U.flagTerm φ ξ k).1 = ξ.dim k := by
  obtain ⟨-, γ, -, hγ⟩ := U.exists_flagBasis hξ
  rw [flagTerm, rk_saturatedCut, hγ.ratPart_eq, finrank_span_basisVec_lt _ (ξ.dim_le k)]

end FlagTerm

/-! ## The bound for lines -/

/-- Step 4 of the proof of Proposition 25.15: `𝔠^j y^(⊗ j) ⊆ (𝔠 y)^(⊗ j)`. -/
private theorem smul_vpow_mem {ι : Type} {𝔠 : FractionalIdealOf E} (y : ι → E) {j : ℕ} {t : E} (ht : t ∈ 𝔠 ^ j) :
    t • tensorPowerVector y j ∈ tensorPowerSpan (idealLine 𝔠 y) j :=
  (tensorSpanOfFamily_idealLine ..).ge (smul_mem_idealLine (by simpa using ht) _)

variable [NumberField E] {U : HermitianLattice E (Fin δ) 𝕜} [U.Full] [AllPlaces E 𝕜] {ν : Shape δ}

/-- `|y^(⊗ j)|_v = |y|_v^j`. -/
private theorem sqAt_vpow {𝕜 : Type} [RCLike 𝕜] {U : HermitianLattice E (Fin δ) 𝕜} (v : Place E 𝕜) (y : Tab ν → E)
    (j : ℕ) :
    (U.metric.rep ((tabRep ν).pow j)).squaredNormAt v (tensorPowerVector y j) =
      (weylLattice ν U).metric.squaredNormAt v y ^ j := by
  simp [Metric.squaredNormAt, atPlace_tensorOfFamily, Metric.rep_pi, Metric.rep_wordRep, Metric.squaredNormOver_pi,
    weylLattice_h]

/-- Step 4 of the proof of Proposition 25.15: `deg (𝔠^j z) = j deg Y - mean_v log (|z|_v / |y|_v^j)` for `Y = 𝔠 y`, by
the definition of the degree. -/
private theorem deg_idealLine_pow {U : HermitianLattice E (Fin δ) 𝕜} {lam : Shape δ} {𝔠 : FractionalIdealOf E}
    (h𝔠 : 𝔠 ≠ 0) {y : Tab ν → E} (hy : y ≠ 0) {z : Tab lam → E} (hz : z ≠ 0) (j : ℕ) :
    (weylLattice lam U).metric.degree (idealLine (𝔠 ^ j) z) =
      j * (weylLattice ν U).metric.degree (idealLine 𝔠 y) -
        mean fun v => Real.log ((weylLattice lam U).metric.normAt v z / (weylLattice ν U).metric.normAt v y ^ j) := by
  simp only [Metric.deg_idealLine _ (pow_ne_zero j h𝔠) hz, Metric.deg_idealLine _ h𝔠 hy, map_pow, Rat.cast_pow,
    Real.log_pow, fun v => Real.log_div ((weylLattice lam U).metric.normAt_pos v hz).ne'
      (pow_pos ((weylLattice ν U).metric.normAt_pos v hy) j).ne', mean_sub, mean_mul_left]
  ring

/-- Step 4 of the proof of Proposition 25.15: the degree of `Y` and the degree of the line `Z = L_λ(U) ∩ E z`. -/
private theorem deg_le_deg_line {Y : (weylLattice ν U).Saturated} (hY : QL.moduleRank Y.1 = 1) {y : Tab ν → E}
    (hy : y ∈ Y.1) (h0 : y ≠ 0) {j : ℕ} {lam : Shape δ} {R : Matrix (Tab lam) (Fin j → Tab ν) ℚ}
    {π : Matrix (Tab lam) (Fin j → Tab ν) ℤ} (h : PowerMap y j R π) :
    j * (weylLattice ν U).metric.degree Y.1 - Real.log (ν.ddProd ^ (j - 1)) / 2 ≤
      (weylLattice lam U).metric.degree ((weylLattice lam U).line (R.map Rat.cast *ᵥ tensorPowerVector y j)).1 := by
  obtain ⟨𝔠, h𝔠, Y_eq⟩ := exists_eq_idealLine ((weylLattice ν U).fg_of_le Y.2.le) hY (Submodule.subset_span hy) h0
  have hz := h.ne_zero
  have mem := h.mem
  set z := R.map (Rat.cast : ℚ → E) *ᵥ tensorPowerVector y j
  have natural : IsEquivariant ((tabRep ν).pow j) (tabRep lam) (π.map (Int.cast : ℤ → E)) :=
    ElemIn.isEquivariant (e' := .refl _) h.elementary (reindex_sigmaEquiv fun _ : Fin j => ν.len) (.refl _) E
  have le_line : idealLine (𝔠 ^ j) z ≤ ((weylLattice lam U).line z).1 := by
    rintro _ ⟨t, ht, rfl⟩
    have integral := natural.mulVec_mem (U := U) (.pi fun _ => carries_word ν.len) (carries_word lam.len)
      (multiSpan_mono (fun _ => Y_eq.ge.trans (Y.2.le.trans isSat_weylLattice.le)) (smul_vpow_mem y ht))
    rw [mulVec_smul, h.agree] at integral
    exact ⟨⟨integral, Submodule.smul_mem _ t mem⟩, Submodule.smul_mem _ t (Submodule.mem_span_singleton_self z)⟩
  have log_le (v) : Real.log ((weylLattice lam U).metric.normAt v z / (weylLattice ν U).metric.normAt v y ^ j) ≤
      Real.log (ν.ddProd ^ (j - 1)) / 2 := by
    have sq_le := h.normSqLe.sqAt_le h.equivariant U.metric v (tensorPowerVector y j)
    have pos := pow_pos ((weylLattice ν U).metric.normAt_pos v h0) j
    rw [sqAt_vpow, U.metric.rep_wordRep, ← weylLattice_h, ← Metric.normAt_sq, ← Metric.normAt_sq, pow_right_comm,
      ← div_le_iff₀ (by positivity), ← div_pow] at sq_le
    rw [le_div_iff₀' two_pos, ← Nat.cast_two, ← Real.log_pow]
    exact Real.log_le_log (pow_pos (div_pos ((weylLattice lam U).metric.normAt_pos v hz) pos) 2) sq_le
  calc _ ≤ j * (weylLattice ν U).metric.degree Y.1 -
        mean fun v => Real.log ((weylLattice lam U).metric.normAt v z / (weylLattice ν U).metric.normAt v y ^ j) :=
        sub_le_sub_left (mean_le_of_le log_le) _
    _ = (weylLattice lam U).metric.degree (idealLine (𝔠 ^ j) z) := by rw [deg_idealLine_pow h𝔠 h0 hz, Y_eq]
    _ ≤ _ := (weylLattice lam U).metric.deg_le_of_rk_eq (fg_of_le _ ((weylLattice lam U).line z).2.le) le_line <| by
      rw [(isPseudoBasis_idealLine (pow_ne_zero j h𝔠) hz).rk_eq, rk_line _ (span_weylLattice.ge mem) hz,
        Fintype.card_unit]

/-- Step 3 of the proof of Proposition 25.15: the `W_k = U ∩ X_k`, of rank `g_k`, form a chain. For `λ = j ξ⁺` the line
`Z` through `𝗉_λ(ξ)` has the degree `j ∑ (x_k - x_(k+1)) deg W_k`, which is at most `j p_U(ξ⁺)`. -/
private theorem deg_line_wordVal {φ : E →+* ℂ} {ξ : WFlag δ} (hξ : ∀ k, DefinedOver φ (ξ.X k)) {γ : GL (Fin δ) E}
    (hγ : ξ.Sorted (γ.map φ)) {lam : Shape δ} {j : ℝ} (hj : 0 < j) (hl : ∀ a, (lam a : ℝ) = j * ξ.plus a) :
    (weylLattice lam U).metric.degree ((weylLattice lam U).line (wordVal lam.len γ.1)).1 = j * U.flagSum φ ξ ∧
      j * U.flagSum φ ξ ≤ j * QL.extend U.polygon ξ.plus := by
  let W (g : ℕ) : U.Saturated := U.flagTerm φ ξ (ξ.block (g - 1))
  have W_dim {k} (hk : k ∈ Icc 1 ξ.len) : W (ξ.dim k) = U.flagTerm φ ξ k := by
    have := WFlag.dim_pred_lt hk
    exact congrArg (U.flagTerm φ ξ) (ξ.block_eq (k := k) (g := ξ.dim k - 1) (by omega) (by omega))
  have chain : IsFlagFor lam W := by
    refine ⟨fun g hg => ?_, fun _ _ _ _ => (le_total _ _).imp (U.monotone_flagTerm ·) (U.monotone_flagTerm ·)⟩
    have pos : g ≠ 0 := by rintro rfl; exact hg (Nat.sub_self _)
    obtain ⟨i, hi⟩ := card_pos.1 ((Nat.pos_of_ne_zero hg).trans_eq (lam.card_len_eq pos).symm)
    obtain ⟨k, hk, e⟩ := WFlag.fits_of_eq hl i
    rw [← (mem_filter.1 hi).2, ← e, W_dim hk, U.rk_flagTerm hξ]
  have line_eq : flagLine lam W = ((weylLattice lam U).line (wordVal lam.len γ.1)).1 := by
    refine chain.eq_line γ.isUnit fun i r => ?_
    obtain ⟨k, hk, e⟩ := WFlag.fits_of_eq hl i
    rw [(congrArg W e.symm).trans (W_dim hk), U.span_flagTerm, hγ.ratPart_eq]
    exact Submodule.subset_span ⟨_, r.2.trans_eq e.symm, rfl⟩
  have drop k (hk : k ∈ Icc 1 ξ.len) :
      (lam.row (ξ.dim k - 1) : ℝ) - lam.row (ξ.dim k) = j * (ξ.x k - ξ.x (k + 1)) := by
    have := WFlag.dim_pred_lt hk
    rw [WFlag.row_eq hl (k := k) (by omega) (by omega), mul_sub, sub_right_inj]
    rcases (mem_Icc.1 hk).2.eq_or_lt with rfl | lt
    · rw [WFlag.dim_len, lam.row_of_le le_rfl, ξ.x_out _ (.inr (Nat.lt_succ_self _)), mul_zero, Nat.cast_zero]
    · exact WFlag.row_eq hl le_rfl (WFlag.dim_lt_succ lt)
  have step_nonneg k (hk : k ∈ Icc 1 ξ.len) : 0 ≤ ξ.x k - ξ.x (k + 1) :=
    nonneg_of_mul_nonneg_right (drop k hk ▸ sub_nonneg.2 (Nat.cast_le.2 (lam.row_antitone (Nat.sub_le ..)))) hj
  refine ⟨?_, mul_le_mul_of_nonneg_left ?_ hj.le⟩
  · calc _ = lam.eval fun g => U.metric.degree (W g).1 := by rw [← line_eq, chain.deg_flagLine]
      _ = ∑ k ∈ Icc 1 ξ.len,
        ((lam.row (ξ.dim k - 1) : ℝ) - lam.row (ξ.dim k)) * U.metric.degree (U.flagTerm φ ξ k).1 := by
        rw [Shape.eval, funext hl, extend_mul, WFlag.extend_plus, mul_sum]
        exact sum_congr rfl fun k hk => by rw [drop k hk, W_dim hk, mul_assoc]
      _ = j * U.flagSum φ ξ := by
        rw [flagSum, mul_sum]
        exact sum_congr rfl fun k hk => by rw [drop k hk, mul_assoc]
  · rw [WFlag.extend_plus]
    refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (step_nonneg k hk)
    exact (U.deg_le_polygon (U.flagTerm φ ξ k).2.le).trans_eq (congrArg _ (U.rk_flagTerm hξ k))

/-- PAPER. Proposition 25.15, with (25.1), for every embedding `φ` of `E` into `ℂ`; `b` is `ν.size`. -/
theorem lines {𝕜 : Type} [RCLike 𝕜] {U : HermitianLattice E (Fin δ) 𝕜} [U.Full] [AllPlaces E 𝕜] (hν : ν ≠ 0)
    (φ : E →+* ℂ) {Y : (weylLattice ν U).Saturated} (hY : QL.moduleRank Y.1 = 1) {y : Tab ν → E} (hy : y ∈ Y.1)
    (h0 : y ≠ 0) {ξ : WFlag δ} (h : ξ.Optimal (φ ∘ y)) :
    (∀ k, DefinedOver φ (ξ.X k)) ∧
    (weylLattice ν U).metric.degree Y.1 ≤ U.flagSum φ ξ + Real.log ν.ddProd / 2 ∧
    U.flagSum φ ξ + Real.log ν.ddProd / 2 ≤ ν.eval U.polygon + Real.log ν.ddProd / 2 ∧
    ((tabRep ν).toRat.SLSemistable (φ ∘ y) →
      ξ.len = 1 ∧ U.flagSum φ ξ + Real.log ν.ddProd / 2 = ν.size * U.slopeOfLattice + Real.log ν.ddProd / 2) := by
  obtain ⟨j, hj, lam, R, π, hl, hR, p, t, hp, ht⟩ := h.exists_map_eq_smul_tensor hν h0 (Y.2.le hy).2
  have j_pos : (0 : ℝ) < j := Nat.cast_pos.2 hj
  have rk_eq : U.degree.rk ⊤ = δ := U.rk_fin
  have defined := hp.definedOver j_pos hl hR.ne_zero ht
  obtain ⟨-, γ, -, hγ⟩ := U.exists_flagBasis defined
  obtain ⟨c, hc⟩ := hp.exists_eq_smul_of_map hγ ht
  obtain ⟨deg_Z, deg_Z_le⟩ := deg_line_wordVal (U := U) defined hγ j_pos hl
  have same_line : (weylLattice lam U).line (c • wordVal _ γ.1) = (weylLattice lam U).line (wordVal _ γ.1) :=
    congrArg (weylLattice lam U).saturatedCut
      (Submodule.span_singleton_smul_eq (left_ne_zero_of_smul (hc ▸ hR.ne_zero)).isUnit _)
  have deg_Y_le := deg_le_deg_line hY hy h0 hR
  rw [hc, same_line, deg_Z, Real.log_pow, Nat.cast_pred hj] at deg_Y_le
  have plus_le : Dom ξ.plus fun a => (ν a : ℝ) := by
    have h := dom_natCast.2 hR.le
    simp only [Dom, hl, Shape.coe_smul, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, psum, ← mul_sum] at h ⊢
    exact ⟨fun g => le_of_mul_le_mul_left (h.1 g) j_pos, mul_left_cancel₀ j_pos.ne' h.2⟩
  have flagSum_le : U.flagSum φ ξ ≤ ν.eval U.polygon := (le_of_mul_le_mul_left deg_Z_le j_pos).trans
    (extend_mono (U.degree.concave_polygon.mono rk_eq.ge) U.degree.polygon_zero plus_le)
  have log_nonneg : 0 ≤ Real.log ν.ddProd := Real.log_nonneg (Int.cast_one_le_of_pos ν.ddProd_pos)
  have divided : (weylLattice ν U).metric.degree Y.1 ≤ U.flagSum φ ξ + Real.log ν.ddProd / 2 :=
    le_of_mul_le_mul_left (by linarith) j_pos
  refine ⟨defined, divided, add_le_add_left flagSum_le _, fun hs => ?_⟩
  obtain ⟨len_eq, x_eq⟩ := h.len_eq_one hν ((atPlace_eq_zero φ).not.2 h0) hs
  refine ⟨len_eq, congrArg (· + _) ?_⟩
  calc U.flagSum φ ξ = ξ.x 1 * U.deg := by
        rw [flagSum, len_eq, Icc_self, sum_singleton, ξ.x_out 2 (.inr (by omega)), U.flagTerm_top len_eq.le, sub_zero]
        rfl
    _ = ν.size * U.slopeOfLattice := by
        rw [x_eq, div_mul_eq_mul_div, mul_div_assoc]
        exact congrArg (fun n : ℕ => _ * (_ / (n : ℝ))) rk_eq.symm

/-- The outer inequality of (25.1), for every line of `L_ν(U)` (Section 25.1, outline of the proof). -/
theorem deg_line_le (hν : ν ≠ 0) {Y : (weylLattice ν U).Saturated} (hY : QL.moduleRank Y.1 = 1) :
    (weylLattice ν U).metric.degree Y.1 ≤ ν.eval U.polygon + Real.log ν.ddProd / 2 := by
  obtain ⟨y, hy, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (moduleRank_eq_zero_iff.not.1 (hY ▸ one_ne_zero))
  obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
  obtain ⟨ξ, h, -⟩ := existsUnique_optimal hν ((atPlace_eq_zero φ).not.2 h0)
  obtain ⟨-, first, second, -⟩ := lines hν φ hY hy h0 h
  exact first.trans second

end HermitianLattice

end QL
