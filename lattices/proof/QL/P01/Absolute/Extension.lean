/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Slope.PolygonOf
import QL.Lattice.Hermitian.Filtration.Canonical
public import QL.P01.WeylLattice.Basic
import QL.Lattice.Hermitian.Degree.Extend
import QL.NumberField.Place.Above
import QL.NumberField.Place.Span
public import QL.Lattice.Hermitian.Filtration.Scale
import QL.LinAlg.Field.Rank
import QL.LinAlg.Tensor.By
import QL.LinAlg.Tensor.Exterior

/-! # Degrees over all finite extensions of the field; invariance of the slopes under extension of scalars -/

public section

namespace QL

open NumberField Matrix

variable {E : Type} [Field E] {ι κ : Type} {δ : ℕ}

section
variable (E' : Type) [Field E'] [Algebra E E']

/-- `S ⊗ E'` in `E'^ι` for a subspace `S` of `E^ι`. -/
@[expose] def spanExt (S : Submodule E (ι → E)) : Submodule E' (ι → E') :=
  Submodule.span E' (atPlace (algebraMap E E') '' (S : Set (ι → E)))

theorem extendMod_mono {X Y : Submodule (𝓞 E) (ι → E)} (h : X ≤ Y) : extendMod E' X ≤ extendMod E' Y :=
  Submodule.span_mono (Set.image_mono h)

theorem atPlace_mem_extendMod {X : Submodule (𝓞 E) (ι → E)} {x : ι → E} (h : x ∈ X) :
    atPlace (algebraMap E E') x ∈ extendMod E' X := Submodule.subset_span ⟨x, h, rfl⟩

theorem spanExt_span (s : Set (ι → E)) :
    spanExt E' (Submodule.span E s) = Submodule.span E' (atPlace (algebraMap E E') '' s) :=
  (congrArg (fun p : Submodule E (ι → E') => Submodule.span E' (p : Set (ι → E')))
    (Submodule.map_span (Pi.algebraMap ι E E') s)).trans (Submodule.span_span_of_tower ..)

theorem span_extendMod (X : Submodule (𝓞 E) (ι → E)) :
    Submodule.span E' (extendMod E' X : Set (ι → E')) = spanExt E' (Submodule.span E X) :=
  (Submodule.span_span_of_tower ..).trans (spanExt_span E' _).symm

theorem extendMod_extendMod (X : Submodule (𝓞 E) (ι → E)) (E'' : Type) [Field E''] [Algebra E' E''] [Algebra E E'']
    [IsScalarTower E E' E''] : extendMod E'' (extendMod E' X) = extendMod E'' X := by
  rw [extendMod.eq_1 E' X, extendMod_span, Set.image_image]
  simp only [← IsScalarTower.algebraMap_apply]
  rfl

theorem HermitianLattice.extend_self (M : HermitianLattice E ι ℂ) : M.extend E = M :=
  HermitianLattice.ext (by simp [extend, extendMod]) rfl

theorem HermitianLattice.extend_extend (M : HermitianLattice E ι ℂ) (E'' : Type) [Field E''] [Algebra E' E'']
    [Algebra E E''] [IsScalarTower E E' E''] : (M.extend E').extend E'' = M.extend E'' :=
  HermitianLattice.ext (extendMod_extendMod E' _ E'') (Metric.ext (funext fun w => by
    simp only [extend, Metric.extend, Place.below, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]))

theorem HermitianLattice.extend_wedge (M : HermitianLattice E (Fin δ) ℂ) (g : ℕ) :
    (M.wedge g).extend E' = (M.extend E').wedge g := by
  refine HermitianLattice.ext
    ((extendMod_span E' _).trans (le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_))) rfl
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, fun i => atPlace_mem_extendMod E' (hx i), atPlace_wedge _ x⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine Submodule.span_mono ?_ ((wedgeSpan_span_eq _).le (mem_multiSpan hx))
    rintro _ ⟨y, hy, rfl⟩
    choose z hz hy using hy
    exact ⟨_, ⟨z, hz, rfl⟩, (atPlace_wedge _ z).trans (congrArg _ (funext hy))⟩

theorem spanAt_extendMod (X : Submodule (𝓞 E) (ι → E)) (w : Place E' ℂ) :
    spanAt (extendMod E' X) w = spanAt X (w.below E) := by
  rw [extendMod, spanAt_span, Set.image_image]
  rfl

variable [Fintype ι]

theorem HermitianLattice.extend_word (U : HermitianLattice E (Fin δ) ℂ) (d : ι → ℕ) :
    (U.word d).extend E' = (U.extend E').word d := by
  simp only [word_eq_pi, extend_pi, extend_wedge]

theorem HermitianLattice.extend_tensor [Fintype κ] [DecidableEq ι] [DecidableEq κ] (M : HermitianLattice E ι ℂ)
    (M' : HermitianLattice E κ ℂ) :
    (M.tensor M').extend E' = (M.extend E').tensor (M'.extend E') := by
  refine HermitianLattice.ext
    ((extendMod_span E' _).trans (le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_))) rfl
  · rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨_, atPlace_mem_extendMod E' hx, _, atPlace_mem_extendMod E' hy, atPlace_tensorOfTwo _ x y⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    refine Submodule.span_mono ?_ ((tensorBy_span ..).le (mem_tensorBy hx hy))
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, y, hy, rfl⟩, atPlace_tensorOfTwo _ x y⟩

theorem extendMod_mapMat (A : Matrix κ ι E) (X : Submodule (𝓞 E) (ι → E)) :
    extendMod E' (imageUnder A X) = imageUnder (A.map (algebraMap E E')) (extendMod E' X) := by
  simp only [extendMod, imageUnder, Submodule.map_span, Submodule.map_coe, Set.image_image]
  exact congrArg (fun f => Submodule.span _ (f '' _)) (funext (atPlace_mulVec _ A))

theorem finrank_spanExt (S : Submodule E (ι → E)) : Module.finrank E' (spanExt E' S) = Module.finrank E S := by
  have := rk_extendMod (E' := E') (X := S.restrictScalars (𝓞 E))
  rwa [moduleRank, span_extendMod, moduleRank, Submodule.coe_restrictScalars, S.span_eq] at this

/-- A vector lies in `S ⊗ E'` if and only if all its components over `E` lie in `S`. -/
theorem mem_spanExt {S : Submodule E (ι → E)} {x : ι → E'} : x ∈ spanExt E' S ↔ ∀ φ : Module.Dual E E', φ ∘ x ∈ S := by
  classical
  have component (φ : Module.Dual E E') :
      φ ∘ ((quotientMatrix S).map (algebraMap E E') *ᵥ x) = quotientMatrix S *ᵥ φ ∘ x := by
    ext
    simp [mulVec, dotProduct, ← Algebra.smul_def]
  refine (mem_spanAt_iff (W := S.restrictScalars (𝓞 E)) ((ker_quotientMatrix S).trans S.span_eq.symm)).trans ?_
  simp only [← SetLike.ext_iff.1 (ker_quotientMatrix S), LinearMap.mem_ker, mulVecLin_apply, ← component, funext_iff]
  exact (forall_congr' fun _ => (Module.forall_dual_apply_eq_zero_iff E _).symm).trans forall_comm

theorem spanExt_inf (S T : Submodule E (ι → E)) : spanExt E' (S ⊓ T) = spanExt E' S ⊓ spanExt E' T := by
  ext
  simp only [Submodule.mem_inf, mem_spanExt, forall_and]

theorem HermitianLattice.MapsTo.extend {M : HermitianLattice E ι ℂ} {M' : HermitianLattice E κ ℂ} {A : Matrix κ ι E}
    (h : M.MapsTo A M') :
    (M.extend E').MapsTo (A.map (algebraMap E E')) (M'.extend E') := fun x hx =>
  extendMod_mono E' (show imageUnder A M.carrierModule ≤ M'.carrierModule from fun _ ⟨y, hy, e⟩ => e ▸ h y hy)
    ((extendMod_mapMat E' A _).ge ⟨x, hx, rfl⟩)

/-- A subspace that the Galois group keeps is defined over the base field. -/
private theorem exists_spanExt_eq [FiniteDimensional E E'] [IsGalois E E'] {S : Submodule E' (ι → E')}
    (h : ∀ σ : E' ≃ₐ[E] E', ∀ x ∈ S, (fun i => σ (x i)) ∈ S) : ∃ S₀ : Submodule E (ι → E), spanExt E' S₀ = S := by
  refine ⟨(S.restrictScalars E).comap (Pi.algebraMap ι E E'),
    le_antisymm (Submodule.span_le.2 fun _ ⟨_, hy, e⟩ => e ▸ hy) fun x hx => (mem_spanExt E').2 fun φ => ?_⟩
  obtain ⟨b, rfl⟩ := ((Algebra.traceForm E E').toDual (traceForm_nondegenerate E E')).surjective φ
  refine (congrArg (· ∈ S) (funext fun i => ?_)).mpr (S.sum_mem (t := .univ) fun σ _ => h σ _ (S.smul_mem b hx))
  exact (trace_eq_sum_automorphisms _).trans (by rw [Finset.sum_apply]; rfl)

theorem HermitianLattice.OpLe.extend [Fintype κ] {M : HermitianLattice E ι ℂ} {h' : Metric E κ ℂ} {A : Matrix κ ι E}
    {c : Place E ℂ → ℝ} (h : M.OpLe A h' c) :
    (M.extend E').OpLe (A.map (algebraMap E E')) (h'.extend E') fun w => c (w.below E) :=
  fun w x hx => h (Place.below E w) x ((spanAt_extendMod E' M.carrierModule w).le hx)

variable [NumberField E] [NumberField E']

theorem HermitianLattice.extendMod_cut (M : HermitianLattice E ι ℂ) (S : Submodule E (ι → E)) :
    extendMod E' (M.intersection S) = (M.extend E').intersection (spanExt E' S) := by
  have e : Submodule.span E' (extendMod E' (M.intersection S) : Set (ι → E')) = (M.extend E').span ⊓ spanExt E' S := by
    rw [span_extendMod, M.span_intersection, spanExt_inf]
    exact congrArg (· ⊓ _) (span_extendMod E' M.carrierModule).symm
  exact le_antisymm (fun x hx => ⟨extendMod_mono E' (M.intersection_le S) hx, (e.le (Submodule.subset_span hx)).2⟩)
    fun x hx => (M.isSat_extend (M.saturatedCut S)).mem x hx.1 (e.ge ⟨Submodule.subset_span hx.1, hx.2⟩)

theorem HermitianLattice.extend_weyl (U : HermitianLattice E (Fin δ) ℂ) (ν : Shape δ) :
    (weylLattice ν U).extend E' = weylLattice ν (U.extend E') := by
  have e : spanExt E' (V ν E) = V ν E' := by
    rw [← span_bVec, ← span_bVec, spanExt_span, ← Set.range_comp]
    congr 2
    ext
    simp
  refine HermitianLattice.ext (((U.word ν.len).extendMod_cut E' _).trans ?_)
    (congrArg HermitianLattice.metric (U.extend_word E' ν.len) :)
  rw [e, extend_word]
  rfl

private theorem HermitianLattice.extendMod_ge_le (M : HermitianLattice E ι ℂ) (t : ℝ) {X : Submodule (𝓞 E) (ι → E)}
    (hX : X ≤ M.carrierModule) (h : ((M.extend E').ge t).1 = extendMod E' X) :
    extendMod E' (M.ge t).1 = ((M.extend E').ge t).1 := by
  have h₁ := (M.extend E').deg_sub_le_ge (extendMod_mono E' (M.ge t).2.le) t
  have h₂ := (M.extend E').le_ge_of_deg_sub_eq (t := t) (extendMod_mono E' (M.ge t).2.le)
  rw [h] at h₁ h₂ ⊢
  simp only [extend, rk_extendMod, M.metric.deg_extend (M.fg_of_le hX),
    M.metric.deg_extend (M.fg_of_le (M.ge t).2.le)] at h₁ h₂
  exact (h₂ (M.deg_sub_le_ge hX t)).antisymm (extendMod_mono E' (M.le_ge_of_deg_sub_eq hX h₁))

private theorem HermitianLattice.ge_extend_of_isGalois [IsGalois E E'] (M : HermitianLattice E ι ℂ) (t : ℝ) :
    extendMod E' (M.ge t).1 = ((M.extend E').ge t).1 := by
  set F := (M.extend E').ge t
  have hσ (σ : E' ≃ₐ[E] E') : @extendMod E' _ E' _ (σ : E' →+* E').toAlgebra ι F.1 ≤ F.1 := by
    let A := (σ : E' →+* E').toAlgebra
    have e := congrArg (fun N => (N.carrierModule, N.metric)) (@extend_extend E _ ι E' _ _ M E' _ A _
      (@IsScalarTower.of_algebraMap_eq E E' E' _ _ _ _ A _ fun a => (σ.commutes a).symm))
    rw [Prod.ext_iff] at e
    refine (M.extend E').le_ge_of_deg_sub_eq ((@extendMod_mono E' _ ι E' _ A _ _ F.2.le).trans_eq e.1) (le_of_eq ?_)
    rw [@rk_extendMod E' _ E' _ A,
      ← @Metric.deg_extend E' ℂ _ _ E' _ A _ _ _ _ _ _ _ _ ((M.extend E').fg_of_le F.2.le)]
    exact congrArg (fun h : Metric E' ι ℂ => h.degree _ - _) e.2
  obtain ⟨S, hS⟩ := exists_spanExt_eq (E := E) E' (S := F.span) fun σ x hx => by
    have := @span_extendMod E' _ ι E' _ (σ : E' →+* E').toAlgebra F.1
    exact Submodule.span_mono (hσ σ) (this.ge (Submodule.subset_span ⟨x, hx, rfl⟩))
  refine M.extendMod_ge_le E' t (M.intersection_le S) ?_
  rw [extendMod_cut, hS]
  exact (congrArg Subtype.val F.saturatedCut_span).symm

/-- The slope filtration is compatible with the extension of scalars (Galois descent). -/
theorem HermitianLattice.ge_extend (M : HermitianLattice E ι ℂ) (t : ℝ) :
    ((M.extend E').ge t).1 = extendMod E' (M.ge t).1 := by
  let L := IntermediateField.normalClosure E E' (AlgebraicClosure E')
  have : IsScalarTower E E' L := .of_algebraMap_eq fun _ => rfl
  have : NumberField L := .of_module_finite E L
  have : IsGalois E' L := .tower_top_of_isGalois E E' L
  have e := (M.extend E').ge_extend_of_isGalois L t
  rw [extend_extend, ← M.ge_extend_of_isGalois L t, ← extendMod_extendMod E' (M.ge t).1] at e
  have hr := congrArg QL.moduleRank e
  have hd := congrArg ((M.metric.extend E').extend L).degree e
  rw [rk_extendMod, rk_extendMod] at hr
  rw [Metric.deg_extend _ ((M.extend E').fg_of_le ((M.extend E').ge t).2.le),
    Metric.deg_extend _ (fg_extendMod (M.fg_of_le (M.ge t).2.le))] at hd
  exact congrArg Subtype.val (HermitianLattice.Saturated.eq_of_le_of_rk_le (a := ⟨_, M.isSat_extend (M.ge t)⟩)
    ((M.extend E').le_ge_of_deg_sub_eq (extendMod_mono E' (M.ge t).2.le) (by rw [hr]; exact (congrArg (· - _) hd).le))
    hr.le).symm

/-- PAPER. Remark 25.18, last item: the successive slopes `μ_g = p(g) - p(g - 1)` are invariant under extension of
scalars (Bost and Chen, Proposition 1.2). -/
theorem HermitianLattice.succSlope_extend (M : HermitianLattice E ι ℂ) {g : ℕ} (h : 1 ≤ g) (hg : g ≤ M.rank) :
    (M.extend E').polygon g - (M.extend E').polygon (g - 1) = M.polygon g - M.polygon (g - 1) := by
  change (M.extend E').degree.succSlope g = M.degree.succSlope g
  exact eq_of_forall_le_iff fun t => by
    rw [← Degree.le_rk_ge_iff _ h (hg.trans_eq rk_extendMod.symm), ← M.degree.le_rk_ge_iff h hg, degree_rk, degree_rk,
      ge_extend, rk_extendMod]

/-- Hence the canonical polygon is invariant under extension of scalars. -/
theorem HermitianLattice.polygon_extend (M : HermitianLattice E ι ℂ) {g : ℕ} (hg : g ≤ M.rank) :
    (M.extend E').polygon g = M.polygon g := by
  simp only [polygon, Degree.polygon_eq_sum]
  exact Finset.sum_congr rfl fun j hj =>
    M.succSlope_extend E' (Finset.mem_Icc.1 hj).1 ((Finset.mem_Icc.1 hj).2.trans hg)

theorem HermitianLattice.muMax_extend (M : HermitianLattice E ι ℂ) : (M.extend E').muMax = M.muMax := by
  have (t : ℝ) : (M.extend E').muMax < t ↔ M.muMax < t := by
    rw [← Degree.ge_eq_bot_iff, ← Degree.ge_eq_bot_iff, Sat.eq_bot_iff,
      Sat.eq_bot_iff, ge_extend, ← moduleRank_eq_zero_iff, rk_extendMod, moduleRank_eq_zero_iff]
  exact le_antisymm (EReal.le_of_forall_lt_iff_le.1 fun t ht => ((this t).2 ht).le)
    (EReal.le_of_forall_lt_iff_le.1 fun t ht => ((this t).1 ht).le)

end

namespace HermitianLattice

variable [Fintype ι] [Fintype κ] {M : HermitianLattice E ι ℂ} {g : ℕ} {t : EReal}

theorem absDeg_le_iff : M.absDeg g ≤ t ↔ ∀ (E' : Type) [Field E'] [NumberField E'] [Algebra E E']
    (W : (M.extend E').Saturated), QL.moduleRank W.1 = g → ((M.extend E').metric.degree W.1 : ℝ) ≤ t :=
  sSup_le_iff.trans ⟨fun h E' _ _ _ W hW => h _ ⟨E', _, _, _, W, hW, rfl⟩, fun h _ ⟨E', _, _, _, W, hW, e⟩ =>
    e ▸ h E' W hW⟩

/-- Every submodule of rank `g` over every finite extension, saturated or not, has degree at most `absDeg g`. -/
theorem deg_le_absDeg (E' : Type) [Field E'] [NumberField E'] [Algebra E E'] {X : Submodule (𝓞 E') (ι → E')}
    (hX : X ≤ (M.extend E').carrierModule) (hr : QL.moduleRank X = g) :
    ((M.extend E').metric.degree X : ℝ) ≤ M.absDeg g :=
  (EReal.coe_le_coe_iff.2 ((M.extend E').deg_le_satOf hX)).trans
    (absDeg_le_iff.1 le_rfl E' _ (((M.extend E').rk_satOf hX).trans hr))

theorem absDeg_extend_le (E' : Type) [Field E'] [Algebra E E'] :
    (M.extend E').absDeg g ≤ M.absDeg g := absDeg_le_iff.2 fun L _ _ _ W hW => by
  let := ((algebraMap E' L).comp (algebraMap E E')).toAlgebra
  have : IsScalarTower E E' L := .of_algebraMap_eq' rfl
  have e := M.extend_extend E' L
  exact (congrArg (fun N : HermitianLattice L ι ℂ => (N.metric.degree W.1 : EReal)) e).trans_le
    (deg_le_absDeg L (W.2.le.trans_eq (congrArg HermitianLattice.carrierModule e)) hW)

variable [NumberField E]

theorem deg_le_absDeg_self {X : Submodule (𝓞 E) (ι → E)} (hX : X ≤ M.carrierModule) (hr : QL.moduleRank X = g) :
    (M.metric.degree X : ℝ) ≤ M.absDeg g := by
  simpa only [extend_self] using deg_le_absDeg (M := M) E (X := X) (by rwa [extend_self]) hr

theorem absDeg_sub_le {X : Submodule (𝓞 E) (ι → E)} (hX : X ≤ M.carrierModule) :
    (M.sublattice X hX).absDeg g ≤ M.absDeg g :=
  absDeg_le_iff.2 fun L _ _ _ W hW => deg_le_absDeg (M := M) L (W.2.le.trans (extendMod_mono L hX)) hW

/-- An injective map of norm at most `c_v`. -/
theorem absDeg_le_of_mapsTo {M' : HermitianLattice E κ ℂ} {A : Matrix κ ι E} (hm : M.MapsTo A M')
    (hi : ∀ x ∈ M.carrierModule, A *ᵥ x = 0 → x = 0) {c : Place E ℂ → ℝ} (hc : ∀ v, 0 < c v)
    (hA : M.OpLe A M'.metric c) :
    M.absDeg g ≤ M'.absDeg g + (g * mean fun v => Real.log (c v) : ℝ) := absDeg_le_iff.2 fun L _ _ _ W hW => by
  have hA' := hA.extend L
  have hk : (M.extend L).intersection (LinearMap.ker (A.map (algebraMap E L)).mulVecLin) = ⊥ := by
    have := ((M.extend L).deg_sub_le_deg_imageUnder (fun _ => hc _) hA').1
    simp only [extend, HermitianLattice.rank, ← extendMod_mapMat, rk_extendMod, rk_imageUnder hi] at this
    exact moduleRank_eq_zero_iff.1 (left_eq_add.1 this.symm)
  have hi' (x) (hx : x ∈ W.1) (h0 : A.map (algebraMap E L) *ᵥ x = 0) : x = 0 := hk.le ⟨W.2.le hx, h0⟩
  have h := (M.extend L).metric.deg_le_deg_imageUnder ((M.extend L).fg_of_le W.2.le) hi' (M'.metric.extend L)
    (fun _ => pow_pos (hc _) 2)
    fun w x hx => (opLe_iff _ fun _ => (hc _).le).1 hA' w x (W.2.le hx)
  simp only [Real.log_pow, mean_mul_left, mean_below fun v => Real.log (c v), hW] at h
  refine le_trans ?_ (add_le_add_left (deg_le_absDeg L (X := imageUnder (A.map (algebraMap E L)) W.1)
    (fun _ ⟨x, hx, e⟩ => e ▸ hm.extend L x (W.2.le hx)) ((rk_imageUnder hi').trans hW)) _)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  exact h.trans_eq (congrArg _ (by push_cast; ring))

private theorem absDeg_le_of_isometry {M' : HermitianLattice E κ ℂ} {A : Matrix κ ι E} (hm : M.MapsTo A M')
    (hi : ∀ v, ∀ x ∈ M.carrierModule, M'.metric.squaredNormAt v (A *ᵥ x) = M.metric.squaredNormAt v x) :
    M.absDeg g ≤ M'.absDeg g := by
  simpa using absDeg_le_of_mapsTo (g := g) hm (Metric.eq_zero_of_squaredNormAt_eq hi) (c := fun _ => 1)
    (fun _ => one_pos)
    ((M.opLe_iff fun _ => zero_le_one).2 fun v x hx => by simp [hi v x hx])

theorem absDeg_pull {A : Matrix ι κ E} (hA : Function.Injective A.mulVec) (h : M.span ≤ LinearMap.range A.mulVecLin) :
    (M.pull A hA).absDeg g = M.absDeg g := by
  classical
  obtain ⟨B, hB⟩ := mulVec_injective_iff_exists_left_inverse.1 hA
  have e (x) (hx : x ∈ M.carrierModule) : A *ᵥ B *ᵥ x = x := by
    obtain ⟨y, rfl⟩ := h (Submodule.subset_span hx)
    simp [hB]
  exact le_antisymm (absDeg_le_of_isometry (A := A) (fun _ h => h) fun v x _ =>
    (M.metric.squaredNormAt_pullBack A hA v x).symm)
    (absDeg_le_of_isometry (A := B) (fun x hx => mem_preimageUnder.2 ((e x hx).symm ▸ hx)) fun v x hx =>
      (M.metric.squaredNormAt_pullBack A hA v _).trans (by rw [e x hx]))

theorem absDeg_reindex (e : ι ≃ κ) : (M.reindex e).absDeg g = M.absDeg g := by
  classical
  obtain ⟨hA, h⟩ := M.reindex_eq_pull e
  exact h ▸ absDeg_pull hA fun x _ => ⟨x ∘ e.symm, by ext; simp [mulVec, dotProduct, one_apply]⟩

theorem absDeg_coords : M.coords.absDeg g = M.absDeg g := absDeg_pull _ (range_subMat _).ge

/-- PAPER. Remark 25.18, last item: the supremum is at most `p_M(g)`. -/
theorem absDeg_le_polygon (hg : g ≤ M.rank) : M.absDeg g ≤ M.polygon g :=
  absDeg_le_iff.2 fun L _ _ _ W hW => EReal.coe_le_coe_iff.2
    (((M.extend L).deg_le_polygon W.2.le).trans_eq (hW ▸ M.polygon_extend L (hW ▸ hg)))

theorem absDeg_one_le_muMax : M.absDeg 1 ≤ M.muMax := absDeg_le_iff.2 fun L _ _ _ W hW => by
  simpa [Metric.submoduleSlope, hW, muMax_extend] using (M.extend L).mu_le_muMax W.2.le fun e => by simp [e] at hW

theorem bot_lt_absDeg (hg : g ≤ M.rank) : ⊥ < M.absDeg g :=
  let ⟨W, hW⟩ := M.degree.exists_rk g hg
  (EReal.bot_lt_coe _).trans_le (deg_le_absDeg_self W.2.le hW)

end HermitianLattice

end QL
