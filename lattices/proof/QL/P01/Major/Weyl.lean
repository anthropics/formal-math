/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Major.Basic
public import QL.P01.Data.Weyl
import QL.P01.WeylLattice.Products
import QL.P01.Weyl.Word
import QL.P01.Weyl.Full
import QL.LinAlg.Tensor.Two

/-! # The lattices `L_ν` with their norming sets, in the coordinates `x_Q` (Definition 15.10, Definition 17.1, Remark
20.3) -/

public section

namespace QL

open Matrix NumberField

open scoped Kronecker

variable {δ : ℕ} {F : Type*} [Field F] {ν ν' : Shape δ}

theorem isFlagSS_iff [CharZero F] {y : SST ν → F} : IsFlagSS ν y ↔ IsFlagTensor ν.len (yM ν F *ᵥ y) :=
  exists₂_congr fun z γ => and_congr_right' <| by rw [← yM_mulVec_ssVal, ← mulVec_smul, yMat_injective.eq_iff]

theorem exists_isFlagSS (ν : Shape δ) : ∃ y : SST ν → F, y ≠ 0 ∧ IsFlagSS ν y :=
  ⟨ssVal ν 1, fun h => by simpa [ssVal_one] using congrFun h (ssTop ν), 1, 1, isUnit_one, (one_smul _ _).symm⟩

variable {H γ : Matrix (Fin δ) (Fin δ) ℝ}

theorem herm_ssForm (p : SST ν → ℂ) :
    hermitianProduct (ssForm ν H) p = hermitianProduct (wordMat ν.len H) (yM ν ℂ *ᵥ p) := by
  rw [ssForm, hermitianProduct_pull]
  congr 2

/-- `p` is a unit flag vector if and only if the vector with the coordinates `p` is one. -/
theorem mem_unitFlags_iff_yM {p : SST ν → ℂ} : p ∈ unitFlags ν H ↔ IsUnitFlag ν.len H (yM ν ℂ *ᵥ p) := by
  refine ⟨?_, fun h => ⟨_, h, funext (yMat_mulVec_apply p)⟩⟩
  rintro ⟨q, hq, rfl⟩
  rwa [yMat_mulVec_coord (Submodule.subset_span hq.1)]

/-- PAPER. Definition 17.1: the unit flag vectors are the flag vectors of length one. -/
theorem mem_unitFlags {p : SST ν → ℂ} : p ∈ unitFlags ν H ↔ IsFlagSS ν p ∧ hermitianProduct (ssForm ν H) p = 1 := by
  rw [mem_unitFlags_iff_yM, isFlagSS_iff, herm_ssForm, IsUnitFlag]

/-- Remark 20.3: in an orthonormal basis the unit flag vectors are the `z κ 𝗉_ν` with `κ` unitary and `|z| = 1`. -/
theorem mem_unitFlags_iff (hγ : γᴴ * H * γ = 1) {p : SST ν → ℂ} : p ∈ unitFlags ν H ↔
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ κ ∈ unitaryGroup (Fin δ) ℂ, p = z • ssVal ν (γ.map (algebraMap ℝ ℂ) * κ) := by
  simp only [mem_unitFlags_iff_yM, isUnitFlag_iff hγ, ← yM_mulVec_ssVal, ← mulVec_smul, yMat_injective.eq_iff]

theorem isCompact_unitFlags (hH : H.PosDef) : IsCompact (unitFlags ν H) :=
  (isCompact_unitFlag hH ν).image (by fun_prop)

theorem span_unitFlags (hH : H.PosDef) : Submodule.span ℂ (unitFlags ν H) = ⊤ := by
  refine top_unique fun p _ => ?_
  have := Submodule.map_span (LinearMap.funLeft ℂ ℂ (Subtype.val : SST ν → Tab ν)) {p | IsUnitFlag ν.len H p}
  rw [span_unitFlag hH] at this
  exact this.le ⟨_, yMat_mulVec_mem p, funext (yMat_mulVec_apply p)⟩

theorem star_mem_unitFlags {p : SST ν → ℂ} (hp : p ∈ unitFlags ν H) : star p ∈ unitFlags ν H :=
  let ⟨q, hq, e⟩ := hp
  ⟨star q, hq.star, e ▸ rfl⟩

instance : FlagFacts := ⟨isCompact_unitFlags, span_unitFlags, fun _ => star_mem_unitFlags,
  fun v _ hp => ssForm_map v _ ▸ (mem_unitFlags.1 hp).2⟩

/-- After Lemma 17.2: the unit flag vectors form an orbit of `U(1) × U(δ)`. -/
theorem exists_orbit_unitFlags {g : Matrix (Fin δ) (Fin δ) ℝ} (hg : gᴴ * H * g = 1) :
    ∃ ρ : Circle × unitaryGroup (Fin δ) ℂ →* Matrix (SST ν) (SST ν) ℂ,
      (∀ γ x, ρ γ *ᵥ ssVal ν (g.map (algebraMap ℝ ℂ) * x) =
        (γ.1 : ℂ) • ssVal ν (g.map (algebraMap ℝ ℂ) * (γ.2.1 * x))) ∧ IsIrred ρ ⊤ ∧
      (∀ γ, (ρ γ)ᴴ * (ssForm ν H).map (↑) * ρ γ = (ssForm ν H).map (↑)) ∧
      ∃ p, unitFlags ν H = Set.range fun γ => ρ γ *ᵥ p := by
  have hG : IsUnit (g.map (algebraMap ℝ ℂ)).det := (isUnit_iff_isUnit_det _).1 (isUnit_map_of_frame hg)
  have hH : (g.map (algebraMap ℝ ℂ))ᴴ * H.map (↑) * g.map (algebraMap ℝ ℂ) = 1 := by
    rw [← conjTranspose_map _ (algebraMap_star_comm ·)]
    simpa only [map_mul, map_one] using! congrArg (algebraMap ℝ ℂ).mapMatrix hg
  rw [show (ssForm ν H).map Complex.ofReal = ssForm ν (H.map (↑)) from (ssForm_map Complex.ofRealHom H).symm]
  simp only [Set.ext_iff, mem_unitFlags_iff hg]
  generalize g.map (algebraMap ℝ ℂ) = G, H.map ((↑) : ℝ → ℂ) = T at hG hH
  have hy (x : Matrix (Fin δ) (Fin δ) ℂ) (p) : yM ν ℂ *ᵥ ssMat ν x *ᵥ p = wordMat ν.len x *ᵥ yM ν ℂ *ᵥ p := by
    rw [mulVec_mulVec, yM_mul_ssMat, mulVec_mulVec]
  let ρ : Circle × unitaryGroup (Fin δ) ℂ →* Matrix (SST ν) (SST ν) ℂ :=
    { toFun γ := (γ.1 : ℂ) • ssMat ν (G * γ.2.1 * G⁻¹)
      map_one' := by simp [mul_nonsing_inv _ hG, ssMat_one]
      map_mul' _ _ := by
        simp [← ssMat_mul, smul_smul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hG, mul_comm] }
  have := (tabRep ν).continuous_mat
  refine ⟨ρ, fun γ x => ?_, ⟨?_, fun _ _ _ => trivial, fun h => ?_, fun W _ hW => ?_⟩,
    fun ⟨z, κ⟩ => ?_, ssVal ν G, fun p => ?_⟩
  · simp [ρ, smul_mulVec, ssMat_mulVec_ssVal, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hG]
  · simp only [ρ, ssMat, ← mat_wordRep, MonoidHom.coe_mk, OneHom.coe_mk]
    fun_prop
  · simpa using congrFun (h.le (trivial : Pi.single (ssTop ν) (1 : ℂ) ∈ ⊤)) (ssTop ν)
  · have hs (p) : ssMat ν G *ᵥ ssMat ν G⁻¹ *ᵥ p = p := by
      rw [mulVec_mulVec, ← ssMat_mul, mul_nonsing_inv _ hG, ssMat_one, one_mulVec]
    refine (eq_bot_or_eq_V_of_unitary (ν := ν) (W := (W.comap (ssMat ν G).mulVecLin).map (yM ν ℂ).mulVecLin)
      (LinearMap.map_le_range.trans range_yMat.le) ?_).imp (fun h => bot_unique fun p hp => ?_)
      fun h => top_unique fun p _ => ?_
    · rintro κ hκ _ ⟨p, hp, rfl⟩
      refine ⟨ssMat ν κ *ᵥ p, ?_, hy κ p⟩
      simpa [ρ, ← ssMat_mul, nonsing_inv_mul_cancel_right _ _ hG] using
        hW (1, ⟨κ, hκ⟩) _ hp
    · have := (Submodule.eq_bot_iff _).1 h _
        (Submodule.mem_map_of_mem (r := ssMat ν G⁻¹ *ᵥ p) (by rwa [Submodule.mem_comap, mulVecLin_apply, hs]))
      rw [← hs p, yMat_injective (this.trans (mulVec_zero _).symm), mulVec_zero]
      rfl
    · obtain ⟨q, hq, e⟩ := h.ge (yMat_mulVec_mem (ssMat ν G⁻¹ *ᵥ p))
      rw [← hs p, ← yMat_injective e]
      exact hq
  · have e : (G * κ.1 * G⁻¹)ᴴ * T * (G * κ.1 * G⁻¹) = T := calc
      _ = G⁻¹ᴴ * (star κ.1 * (Gᴴ * T * G) * κ.1) * G⁻¹ := by simp only [conjTranspose_mul, Matrix.mul_assoc]; rfl
      _ = (G * G⁻¹)ᴴ * T * (G * G⁻¹) := by
        rw [conjTranspose_mul, hH, Matrix.mul_one, κ.2.1, ← hH]; simp only [Matrix.mul_assoc]
      _ = T := by simp [mul_nonsing_inv _ hG]
    have e' := (congrArg (ssForm ν) e).symm.trans (ssForm_conj ((G * κ.1 * G⁻¹).map (starRingEnd ℂ)) ..)
    conv_rhs => rw [e', ssMat_map]
    simp [ρ, smul_smul, ← Circle.coe_inv_eq_conj]
    rfl
  · have e (z : ℂ) (κ) : (z • ssMat ν (G * κ * G⁻¹)) *ᵥ ssVal ν G = z • ssVal ν (G * κ) := by
      rw [smul_mulVec, ssMat_mulVec_ssVal, nonsing_inv_mul_cancel_right _ _ hG]
    exact ⟨fun ⟨z, hz, κ, hκ, h⟩ => ⟨(⟨z, by simpa [Submonoid.unitSphere]⟩, ⟨κ, hκ⟩), (e z κ).trans h.symm⟩,
      fun ⟨γ, h⟩ => ⟨γ.1, γ.1.norm_coe, γ.2, γ.2.2, h.symm.trans (e ..)⟩⟩

theorem isOrbit_unitFlags (hH : H.PosDef) : IsOrbit (ssForm ν H) (unitFlags ν H) :=
  have ⟨_, frame, _⟩ := exists_frame hH
  ⟨_, _, _, inferInstance, inferInstance, (exists_orbit_unitFlags frame).imp fun _ => And.right⟩

private theorem ssAdd_mulVec {R : Type*} [CommRing R] (p : SST (ν + ν') → R) (q : SST ν × SST ν') :
    ((ssAdd ν ν').map Int.cast *ᵥ p) q = (yM (ν + ν') R *ᵥ p) ((Tab.addEquiv ν ν').symm (q.1.1, q.2.1)) := rfl

/-- Lemma 15.11 (a): the unit flag vectors of shape `ν + ν'` are products of unit flag vectors. -/
theorem exists_tensorOfTwo_of_mem_unitFlags (hH : H.PosDef) {p : SST (ν + ν') → ℂ} (hp : p ∈ unitFlags (ν + ν') H) :
    ∃ a ∈ unitFlags ν H, ∃ b ∈ unitFlags ν' H, (ssAdd ν ν').map Int.cast *ᵥ p = tensorOfTwo a b := by
  obtain ⟨a, b, ha, hb, e⟩ := (mem_unitFlags_iff_yM.1 hp).exists_tensorOfTwo hH
  exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, funext fun q => by simp [ssAdd_mulVec, e, tensorOfTwo]⟩

/-- The unit flag vectors of shape `2 ν` are the squares of the unit flag vectors of shape `ν`. -/
theorem mem_unitFlags_add_self_iff (hH : H.PosDef) {p : SST (ν + ν) → ℂ} : p ∈ unitFlags (ν + ν) H ↔
    ∃ a ∈ unitFlags ν H, (ssAdd ν ν).map Int.cast *ᵥ p = tensorOfTwo a a := by
  rw [mem_unitFlags_iff_yM, isUnitFlag_add_self_iff hH]
  refine ⟨fun ⟨a, ha, e⟩ => ⟨_, ⟨a, ha, rfl⟩, funext fun q => by simp [ssAdd_mulVec, e, tensorOfTwo]⟩, fun ⟨a, ha, e⟩ =>
    ⟨_, mem_unitFlags_iff_yM.1 ha, ?_⟩⟩
  rw [← kronecker_mulVec_tensorOfTwo, ← e, mulVec_mulVec, kronecker_mul_ssAdd]
  ext A
  simp [mulVec]

variable {E : Type} [Field E] [NumberField E]

namespace LatData

variable (U : LatData E (Fin δ))

@[simp] theorem weylN_toLat (ν : Shape δ) : (U.weylN ν).toHermitianLattice = (U.weyl ν).lat := rfl

@[simp] theorem weylN_T (ν : Shape δ) : (U.weylN ν).T = ssForm ν U.T := rfl

@[simp] theorem weylN_P (ν : Shape δ) (v : Place E) : (U.weylN ν).P v = unitFlags ν (U.T.map v) := rfl

theorem weylN_T_map (ν : Shape δ) (v : Place E) : (U.weylN ν).T.map v = ssForm ν (U.T.map v) :=
  (ssForm_map v U.T).symm

theorem orbits_weylN (ν : Shape δ) : (U.weylN ν).Orbits := fun v =>
  U.weylN_T_map ν v ▸ isOrbit_unitFlags (U.pos v)

/-- PAPER. After Lemma 17.2: the unit flag vectors of `L_ν` at a place form an orbit as in (a), for the group
`U(1) × U(δ)`. It acts in a basis of `U_v` that is orthonormal for `h_v`, the columns of `g`. -/
theorem orbits_unitary (ν : Shape δ) : (U.weylN ν).Orbits ∧ ∀ (v : Place E) (g : Matrix (Fin δ) (Fin δ) ℝ),
    gᵀ * U.T.map v * g = 1 → ∃ ρ : Circle × unitaryGroup (Fin δ) ℂ →* Matrix (SST ν) (SST ν) ℂ,
      (∀ γ x, ρ γ *ᵥ ssVal ν (g.map (↑) * x) = (γ.1 : ℂ) • ssVal ν (g.map (↑) * (γ.2.1 * x))) ∧ IsIrred ρ ⊤ ∧
      (∀ γ, (ρ γ)ᴴ * ((U.weylN ν).T.map v).map (↑) * ρ γ = ((U.weylN ν).T.map v).map (↑)) ∧
      ∃ p, (U.weylN ν).P v = Set.range fun γ => ρ γ *ᵥ p :=
  ⟨U.orbits_weylN ν, fun v _ frame => U.weylN_T_map ν v ▸ exists_orbit_unitFlags frame⟩

/-- `L_ν ⊗ L_ν'` has the pseudo-basis `y_Q ⊗ y_Q'`. -/
theorem tensor_weyl_mod (ν ν' : Shape δ) : ((U.weyl ν).lat.tensor (U.weyl ν').lat).carrierModule =
    directSumOfIdeals fun p => idealPow U.ideal (p.1.1.wt + p.2.1.wt) := by
  simp only [idealPow_add]
  exact tensorSpan_directSumOfIdeals _ _

/-- Lemma 15.11 (a): `L_(ν+ν') = (L_ν ⊗ L_ν') ∩ V_(ν+ν')(E)`, a saturated submodule. -/
theorem comapMat_ssAdd (ν ν' : Shape δ) :
    preimageUnder ((ssAdd ν ν').map Int.cast) ((U.weyl ν).lat.tensor (U.weyl ν').lat).carrierModule =
      (U.weyl (ν + ν')).lat.carrierModule := by
  have in_basis (μ : Shape δ) : imageUnder (yM μ E) (weylFull μ U.lat).carrierModule =
      (weylLattice μ U.lat).carrierModule :=
    le_antisymm (fun _ ⟨_, hx, e⟩ => e ▸ hx) fun _ hx =>
      have e := yMat_mulVec_coord hx.2
      ⟨_, (e.symm ▸ hx : _ *ᵥ _ ∈ (weylLattice μ U.lat).carrierModule), e⟩
  have hs := isSat_weylLattice_add (U := U.lat) ν ν'
  ext x
  have e : (yM ν E ⊗ₖ yM ν' E) *ᵥ (ssAdd ν ν').map Int.cast *ᵥ x = (yM (ν + ν') E *ᵥ x) ∘ (Tab.addEquiv ν ν').symm := by
    rw [mulVec_mulVec, kronecker_mul_ssAdd]
    rfl
  have e' : ((yM (ν + ν') E *ᵥ x) ∘ (Tab.addEquiv ν ν').symm) ∘ Tab.addEquiv ν ν' = yM (ν + ν') E *ᵥ x := by
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  have t := tensorSpan_imageUnder (yM ν E) (yM ν' E) (weylFull ν U.lat).carrierModule (weylFull ν' U.lat).carrierModule
  rw [in_basis, in_basis] at t
  simp only [mem_preimageUnder, lat_weyl]
  refine ⟨fun h => ⟨?_, yMat_mulVec_mem x⟩, fun h => ?_⟩
  · have := tensorBy_mono (isSat_weylLattice (ν := ν)).le (isSat_weylLattice (ν := ν')).le (t.ge ⟨_, h, e⟩)
    exact Set.mem_of_eq_of_mem e'.symm
      ((HermitianLattice.mem_reindex _).1
        ((congrArg HermitianLattice.carrierModule (reindex_word_add (U := U.lat) ν ν')).ge this))
  · obtain ⟨w, hw, hw'⟩ := t.le (hs.le ((HermitianLattice.mem_reindex _).2 (Set.mem_of_eq_of_mem e' h)))
    exact kronecker_yM_injective (hw'.trans e.symm) ▸ hw

/-- PAPER. Lemma 15.11 (a), as the hypothesis of Lemma 17.2 (c). -/
theorem isSatProd_weylN (ν ν' : Shape δ) :
    (U.weylN (ν + ν')).IsSatProd (U.weylN ν) (U.weylN ν') ((ssAdd ν ν').map Int.cast) := by
  refine ⟨⟨ssAdd_injective, fun x hx => (U.comapMat_ssAdd ν ν').ge hx, fun v p hp => ?_⟩,
    fun x hx => (U.comapMat_ssAdd ν ν').le hx, ssForm_add U.T⟩
  rw [show (((ssAdd ν ν').map (Int.cast : ℤ → E)).map v).map ((↑) : ℝ → ℂ) = (ssAdd ν ν').map Int.cast by ext; simp]
  exact exists_tensorOfTwo_of_mem_unitFlags (U.pos v) hp

/-- A flag vector over `E` is a multiple of a real unit flag vector at every place. -/
theorem exists_real_mem {y : SST ν → E} (h0 : y ≠ 0) (hy : IsFlagSS ν y) (v : Place E) :
    ∃ c : ℝ, (fun i => ((c * v (y i) : ℝ) : ℂ)) ∈ (U.weylN ν).P v := by
  obtain ⟨c, -, hc⟩ := ((isFlagSS_iff.1 hy).map v).exists_isUnitFlag (U.pos v) fun h =>
    h0 (yMat_injective (((atPlace_eq_zero v).1 h).trans (mulVec_zero _).symm))
  exact ⟨c, _, hc, funext fun Q => by simp [yMat_mulVec_apply]⟩

/-- A submodule whose span is the span of a flag vector over `E` is spanned by a real unit flag vector at every
place. -/
theorem spannedByReal_weylN {y : SST ν → E} (h0 : y ≠ 0) (hy : IsFlagSS ν y) {Y : Submodule (𝓞 E) (SST ν → E)}
    (hY : Submodule.span E (Y : Set (SST ν → E)) = Submodule.span E {y}) : (U.weylN ν).SpannedByReal Y :=
  NLat.spannedByReal_of_span_eq (U.exists_real_mem h0 hy) hY

end LatData

end QL
