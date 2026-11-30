/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Maps.Hom
public import QL.Text.Alg.Course.Plain
public import QL.P01.Square.Pieces
public import QL.P01.Weyl.Poly
public import QL.P01.WeylLattice.Duality
public import QL.P01.DescentSetup.Calculus
import QL.P01.Maps.Proj
import QL.P01.Shape.Poly
import QL.P01.Maps.Under
import QL.P01.Weyl.Dim
import QL.P01.Shape.Basic
import QL.LinAlg.Positive.NormLe
import QL.P01.Weyl.Full
import QL.P01.Square.Alpha
import QL.P01.Square.Theorem
import QL.LinAlg.Tensor.Exterior
import QL.P01.Weyl.Product
import QL.LinAlg.Tensor.Two

/-! # The texts of Lemmas C.8 and D.1 return the objects of Sections 20 and 21 -/

public section

/-! ## The objects of Convention 21.12 for `m = 2 j`, as Section 22 reads them At the end: the index set `𝒜_m` as
data. -/

namespace QL.Square

open Matrix NumberField Shape Maps

variable {δ g : ℕ} {E : Type} [Field E]

theorem sqrt_epsSq (δ g m : ℕ) (α : Shape δ) : √(epsSq δ g m α) = epsBound δ g m α := by
  have h : (0 : ℝ) ≤ (delta0 δ : ℝ) * α.size / m := by positivity
  rw [epsSq, epsBound]
  push_cast
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_monotone.map_min, Real.sqrt_one,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast (_ / _), ← Real.rpow_mul h, mul_one_div]

/-- PAPER. The numbers `epsNear` are numbers `ε_α` as in Definition 21.10. -/
theorem isEps_epsNear [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] (hδ : 2 ≤ δ) {m : ℕ} (hm : 0 < m) :
    IsEps δ g m fun α => epsNear δ g m α := fun α _ => by
  have h := epsBound_pos (g := g) hδ hm α
  rw [← sqrt_epsSq] at h ⊢
  exact near_nearSqrt (by exact_mod_cast Real.sqrt_pos.1 h)

variable (U : LatData E (Fin δ)) (hg : g ∈ Set.Ioo 0 δ) (j : ℕ)

/-- PAPER. Convention 21.12: `projLowMat` is the matrix of `pr_*`. -/
theorem projLow_eq_projLowMat (hg : g ∈ Set.Ioo 0 δ) {m : ℕ} [CharZero E]
    (X : Matrix (SST (m • ω δ g)) (SST (m • ω δ g)) E) :
    projLow E hg m X = Matrix.ofPairs (X.uncurry ᵥ* (projLowMat hg m).map Rat.cast) := by
  rw [projLow, LinearMap.sum_apply, projLowMat, show ∀ A : Matrix _ _ ℚ, A.map (Rat.cast : ℚ → E) =
    (Rat.castHom E).toAddMonoidHom.mapMatrix A from fun _ => rfl, map_sum, vecMul_sum]
  ext a b
  simp only [Matrix.sum_apply, ofPairs_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [LinearMap.comp_apply, ssComp_eq_compMat]
  exact congrFun ((vecMul_vecMul ..).trans (congrArg _ (Matrix.map_mul (f := Rat.castHom E)).symm)) (a, b)

theorem projLow_map {m : ℕ} [CharZero E] (v : Place E) (X : Matrix (SST (m • ω δ g)) (SST (m • ω δ g)) E) :
    (projLow E hg m X).map v = projLow ℝ hg m (X.map v) := by
  simp only [projLow, LinearMap.sum_apply, LinearMap.comp_apply]
  refine (map_sum (v.mapMatrix) _ _).trans (Finset.sum_congr rfl fun α _ => ?_)
  rw [RingHom.mapMatrix_apply, formOf_map, ssComp_map, ssR_map]

theorem iota0_map {j : ℕ} [CharZero E] {F : Type} [Field F] [CharZero F] (f : E →+* F) (u : SST ((2 * j) • ω δ g) → E) :
    (iota0 E δ g j u).map f = iota0 F δ g j (f ∘ u) := by
  rw [iota0, formOf_map, ssR_map, iota0]

instance {m : ℕ} : Enc.Injective (Alpha hg m) := ⟨fun _ _ h => Alpha.ext (Enc.Injective.inj h)⟩

variable [NumberField E]

theorem calculus_w [Part3.Apps] [Pow2Rule] (α : AlphaEven hg (2 * j)) :
    ((calculus U hg j).w α : ℝ) = wOf δ g j (fun α => epsNear δ g (2 * j) α) α.1.sh := by
  unfold Descent.Calculus.w wOf
  split_ifs with h₁ h₂ h₂
  exacts [rfl, absurd h₁ h₂, absurd h₂ h₁, by push_cast; rfl]

theorem calculus_proj [Part3.Apps] [Pow2Rule] (X : Matrix (SST ((2 * j) • ω δ g)) (SST ((2 * j) • ω δ g)) E) :
    (calculus U hg j).proj X = projLow E hg (2 * j) X := (projLow_eq_projLowMat hg X).symm

/-- Proof of Lemma 22.13 (c): for a flag vector `y` we have `y ⊗ y ∈ V_(2m)(E)`, and by Theorem 21.2 (c) its line is
`(∧^g W)^(⊗ m)`; `W` is the saturated submodule that Lemma D.1 computes. -/
theorem line_eq_of_isFlagSS [IsTotallyReal E] {m : ℕ} (hm : 0 < m) {y : SST (m • ω δ g) → E} (h0 : y ≠ 0)
    (hy : IsFlagSS _ y) : moduleRank (U.lat.saturatedCut (underLine hg.2.le (.span E {y}))).1 = g ∧
      ((U.weyl (m • ω δ g)).lat.line y).1 =
        flagLineFull (m • ω δ g) fun _ => U.lat.saturatedCut (underLine hg.2.le (.span E {y})) := by
  have hV : tensorOfTwo (yM _ E *ᵥ y) (yM _ E *ᵥ y) ∈ Vsq (m • ω δ g) E :=
    Vsq_eq_span.ge (Submodule.subset_span ⟨_, isFlagSS_iff.1 hy, rfl⟩)
  obtain ⟨W, -, -, hW, -, -, -, e⟩ := exists_line_eq hg hm U.lat
    (fun e => h0 (yMat_injective (e.trans (mulVec_zero _).symm))) hV
  have eW : U.lat.saturatedCut (underLine hg.2.le (.span E {y})) = W := by
    rw [underLine_span hg.2.le h0]
    refine cutSat_under hW hg.1 hg.2.le hm h0 ?_
    rw [flagLine, ← e]
    exact (HermitianLattice.span_intersection _ _).ge
      ⟨(span_weylLattice (U := U.lat)).ge (yMat_mulVec_mem y), Submodule.mem_span_singleton_self _⟩
  rw [eW]
  refine ⟨hW, ?_⟩
  rw [flagLineFull, flagLine, ← e, LatData.lat_weyl]
  refine Submodule.ext fun x => and_congr_right' (Submodule.mem_span_singleton.trans
    (.trans (exists_congr fun a => ?_) Submodule.mem_span_singleton.symm))
  rw [← mulVec_smul]
  exact yMat_injective.eq_iff.symm

/-- Proof of Lemma 22.13 (c): `deg_T Y = m deg W` by Lemma 15.11 (b). -/
theorem deg_line_of_isFlagSS [IsTotallyReal E] {m : ℕ} (hm : 0 < m) {y : SST (m • ω δ g) → E} (h0 : y ≠ 0)
    (hy : IsFlagSS _ y) : (U.weyl (m • ω δ g)).lat.metric.degree ((U.weyl (m • ω δ g)).lat.line y).1 =
      m * U.lat.metric.degree (U.lat.saturatedCut (underLine hg.2.le (.span E {y}))).1 := by
  obtain ⟨h, e⟩ := line_eq_of_isFlagSS U hg hm h0 hy
  have hW := isFlagFor_const m h
  rw [e, LatData.lat_weyl, hW.deg_flagLineFull, ← hW.deg_flagLine, deg_flagLine_const m h]

/-- Convention 21.12: `pr_*` has the kernel `𝒮^(e_*)`. -/
theorem projLow_eq_zero_iff {m : ℕ} {ϖ ε} {X : Matrix (SST (m • ω δ g)) (SST (m • ω δ g)) E} (hX : X.IsSymm) :
    projLow E hg m X = 0 ↔ X ∈ (pieces U hg m ϖ ε).on {α | eStar (tg δ g) ≤ α.1.size} := by
  rw [Filtered.mem_on, and_iff_right (Filtered.mem_space.2 fun _ => hX), projLow, LinearMap.sum_apply]
  simp only [comp_pieces U hg, Set.mem_ofPred_eq, not_le, LinearMap.comp_apply]
  refine ⟨fun h α hα => ?_, fun h => Finset.sum_eq_zero fun α hα => by rw [h α (Finset.mem_filter.1 hα).2, map_zero]⟩
  have := congrArg (ssComp α.1.R) h
  rwa [map_sum, Finset.sum_eq_single_of_mem α (Finset.mem_filter.2 ⟨Finset.mem_univ _, hα⟩) fun β _ hβ =>
    ssComp_formOf_of_ne (decompHyp hg m) (Subtype.val_injective.ne hβ.symm) _, ssComp_formOf (decompHyp hg m),
    map_zero] at this

variable [Part3.Apps] [Pow2Rule]

private theorem size_lt_two_iff (α) : (calculus U hg j).size α < 2 ↔ α = ⊥ := by
  rw [Subtype.ext_iff]
  refine Iff.trans ?_ Alpha.size_eq_zero
  change α.1.size < 2 ↔ _
  obtain ⟨r, hr⟩ := α.2
  omega

/-- `ι_0` is injective, and the second inequality of (21.3) holds. -/
private theorem roundingData_iota0 [IsTotallyReal E] (hj : 0 < j) :
    let C := calculus U hg j
    C.L.RoundingData C.lift₀ C.L'.T (2 ^ C.t) C.nZ where
  inj := iota0_injective
  symm := isSymm_iota0
  pos := (U.weylN _).totPos
  ε_pos := by positivity
  one_le := by
    change (1 : ℝ) ≤ nZ δ (2 * j)
    exact_mod_cast Nat.one_le_pow _ _ (Nat.mul_pos (by have := hg.2; omega) (by omega))
  operator v := by
    obtain ⟨Z, sub, card, bound⟩ := (calculus_squares U hg hj).2.2.2 v
    refine ⟨Z, sub, by exact_mod_cast card, fun u => ?_⟩
    have norm := (formNorm_le_iff ((U.weylN _).totPos v) (isSymm_iota0 u)).1 (bound u).2
    exact liftAt_eq (L := iota0 ℝ δ g j) (iota0_map v) u ▸ (normLe_iff ((U.weylN _).totPos v) (isSymm_iota0 u)).1 norm

/-- Proposition 21.13, Theorem 21.2 and the bounds for the rank, as Section 22 uses them. -/
theorem valid_calculus [Pow2Rule.Sound] [IsTotallyReal E] (hj : 2 ≤ j) : (calculus U hg j).Valid :=
  have hm : 0 < 2 * j := by omega
  have hδ : 2 ≤ δ := Nat.le_trans (Nat.succ_le_succ hg.1) hg.2
  have filtration := calculus_filtration U hg hm (isProj_varpi (decompHyp hg _).hom U) (isEps_epsNear hδ hm)
  have flags := calculus_flags U hg hm (varpi Alpha.R E) fun α => epsNear δ g (2 * j) α
  have squares := calculus_squares U hg (j := j) (by omega)
  { symm := rfl
    psi₀_eq := rfl
    incl_eq := by
      refine (Weyl.eq_mul_flagInv _).trans ?_
      simp only [calculus, incl_mulVec_ssVal]
      simp only [Weyl.point_eq, ← Weyl.gam_map _ (Rat.castHom E), ssVal_map]
      rfl
    filtered := filtration.1
    card_Z := filtration.2
    eps_eq _ := rfl
    size_mono _ _ h := Alpha.size_mono h
    size_lt_two := size_lt_two_iff U hg j
    lift_eq _ := formOf_apply _
    integral α _ _ _ := smul_ssR_mem U hg α
    mem_ord_two X hX := (flags.1 X hX).1
    flag_of_pure := flags.2
    flag_real _ := U.exists_real_mem
    exists_flag := exists_isFlagSS _
    proj_apply X := by
      rw [calculus_proj, projLow, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun α _ => congrArg (formOf (ssR E α.1.R))
        (comp_pieces U hg (ϖ := varpi Alpha.R E) (ε := fun α => epsNear δ g (2 * j) α) α X).symm
    low v := by
      obtain ⟨Z, card, unit, bound⟩ := calculus_projection U hg hm v
      refine ⟨Z, card, unit, fun X hX b hb h => ?_⟩
      rw [calculus_proj, projLow_map]
      exact (formNorm_le_iff ((U.weylN _).totPos v) (isSymm_projLow hg _)).1 ((bound _ ((hX rfl).map v)).trans
        (mul_le_mul_of_nonneg_left (Real.iSup_le (fun z => h z z.2) hb) (Nat.cast_nonneg _)))
    T_eq := squares.1.2.1
    squares v p hp := by
      obtain ⟨p', hp', e⟩ := (squares.2.1 v).le ⟨p, hp, rfl⟩
      replace e := e.symm
      refine ⟨p', hp', ?_, fun u => ?_⟩
      · convert e using 2
        ext
        simp [calculus]
      · refine .trans (congrArg (p' ⬝ᵥ · *ᵥ p') ?_) (iota0_apply (fun i => (v (u i) : ℂ)) p e)
        exact (congrArg (map · _) (iota0_map v u)).trans (iota0_map Complex.ofRealHom _)
    net_le v u ρ h :=
      have ⟨_, _, _, bound⟩ := squares.2.2.2 v
      (bound (v ∘ u)).1.trans ((formNorm_le_iff ((U.weylN _).totPos v) (isSymm_iota0 _)).2 (iota0_map v u ▸ h))
    net := roundingData_iota0 U hg j (by omega)
    orbits := U.orbits_weylN _
    sub_spec _ h0 hy := ⟨(line_eq_of_isFlagSS U hg hm h0 hy).1, deg_line_of_isFlagSS U hg hm h0 hy⟩
    two_pow_le := by
      rw [Fintype.card_fin]
      exact Nat.pow_le_pow_right two_pos (show δ ^ 2 ≤ 10 * δ ^ 2 by omega)
    t_le := by
      have : 4 * tg δ g ≤ δ ^ 2 := four_mul_tg_le
      have : 2 ^ 2 ≤ δ ^ 2 := Nat.pow_le_pow_left hδ 2
      rw [Fintype.card_fin]
      change tg δ g + 2 ≤ _
      omega
    two_le_card := dimV_eq_card _ ▸ (Nat.add_le_add_left hm 1).trans (one_add_le_dimV hg.1 hg.2 _)
    card_le := dimV_eq_card _ ▸ (dimV_smul_ω_le _ _).trans
      (Nat.pow_le_pow_left (show 2 * j + 1 ≤ 3 * j by omega) _) }

end QL.Square

namespace QL.Poly

open Square

variable {Γ : Ctx} {δ g m : Γ.ι → ℕ} {hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)} {α : ∀ i, Alpha (hg i) (m i)}

@[poly] theorem alpha_sh (hα : Poly Γ α) : Poly Γ fun i => (α i).sh := hα

@[poly] theorem alpha_size (hα : Poly Γ α) : Poly Γ fun i => (α i).size := hα.alpha_sh.shape_size

@[poly] theorem alpha_nu (hg' : Poly Γ g) (hm : PolyU Γ m) (hα : Poly Γ α) : Poly Γ fun i => (α i).nu :=
  nuOf hg' hm.toPoly hα.alpha_sh (hm.bd.of_le fun i => (α i).cols_le)

@[poly] theorem alpha_lt {β : ∀ i, Alpha (hg i) (m i)} (hg' : Poly Γ g) (hm : PolyU Γ m) (hα : Poly Γ α)
    (hβ : Poly Γ β) : Poly Γ fun i => α i < β i := by poly [Alpha.lt_iff]

@[poly] theorem alpha_le {β : ∀ i, Alpha (hg i) (m i)} (hg' : Poly Γ g) (hm : PolyU Γ m) (hα : Poly Γ α)
    (hβ : Poly Γ β) : Poly Γ fun i => α i ≤ β i := (alpha_lt hg' hm hβ hα).not.congr_iff fun _ => not_lt

@[poly] theorem alphaEven_bot (hδ : PolyU Γ δ) : Poly Γ fun i => (⊥ : AlphaEven (hg i) (m i)) := shape_zero hδ

end QL.Poly

/-! ## The texts -/

namespace QL

open Matrix Shape Alg Square Maps

variable {S : Interface} {δ : ℕ} {ν : Shape δ}

theorem Alg.Plain.step_eq {α β : Type} [Enc α] {l} {a b : α} {k : α → Alg S β} {c} (e : a = b)
    (h : Plain (k b) c) : Plain ((Alg.step l a).bind k) c := e ▸ h.step_bind

namespace Weyl

noncomputable instance instEncFlag : Enc (Flag ν) := ⟨fun F => enc (F.γ, F.inv)⟩

/-- The matrices `γ_k` and `𝖸⁻¹`. -/
@[expose] noncomputable def flag (ν : Shape δ) : Flag ν := ⟨gam ν ℚ, (flagY ν)⁻¹⟩

variable {E : Type} [Field E]

theorem flagVal_eq (H γ γ' : Matrix (Fin δ) (Fin δ) E) : flagVal ν H γ γ' = ssVal ν γ ⬝ᵥ ssForm ν H *ᵥ ssVal ν γ' := by
  simp only [flagVal, ← factor_eq_det, ← form_eq_prod, ssForm, ← yM_mulVec_ssVal, ← mulVec_mulVec,
    dotProduct_mulVec _ (yM _ _)ᵀ, vecMul_transpose]

/-- The values of `x` at flag vectors and its bound are the products of those of the members of `l`. -/
structure IsProduct (l : List (Σ ν : Shape δ, MForm E (SST ν))) (x : MForm E (SST ν)) : Prop where
  φ γ γ' : ssVal ν γ ⬝ᵥ x.φ *ᵥ ssVal ν γ' = (l.map fun y => ssVal y.1 γ ⬝ᵥ y.2.φ *ᵥ ssVal y.1 γ').prod
  G γ γ' : ssVal ν γ ⬝ᵥ x.G *ᵥ ssVal ν γ' = (l.map fun y => ssVal y.1 γ ⬝ᵥ y.2.G *ᵥ ssVal y.1 γ').prod
  s : x.s = (l.map (·.2.s)).prod

theorem _root_.QL.LatData.withData_self {ι : Type} (L : LatData E ι) : L.withData L.ideal L.T = L :=
  dite_eq_left ⟨L.ne, L.pos⟩

theorem _root_.QL.LatData.weylN_withData [NumberField E] (U : LatData E (Fin δ)) :
    (U.weylN ν).withData (U.weyl ν) = U.weylN ν := dite_eq_left (U.weylN ν).unit

variable [CharZero E]

theorem flag_map (k : SST ν) : ((flag ν).γ k).map Rat.cast = gam ν E k := gam_map ν (Rat.castHom E) k

theorem conj_flag {V : Matrix (Fin δ) (Fin δ) E → Matrix (Fin δ) (Fin δ) E → E} {Φ : Matrix (SST ν) (SST ν) E}
    (h : ∀ x y, ssVal ν x ⬝ᵥ Φ *ᵥ ssVal ν y = V x y) : ((flag ν).inv.map Rat.cast)ᵀ *
      (of fun k k' => V (((flag ν).γ k).map Rat.cast) (((flag ν).γ k').map Rat.cast)) *
        (flag ν).inv.map Rat.cast = Φ := by
  simp only [flag_map, ← h]
  exact (eq_conj_flagInv _).symm

theorem act_flag (x : Matrix (Fin δ) (Fin δ) ℚ) :
    (of fun Q k => ssVal ν (x * (flag ν).γ k) Q) * (flag ν).inv = ssMat ν x := by
  simp only [← ssMat_mulVec_ssVal]
  exact (eq_mul_flagInv _).symm

variable {J : Type} [Enumeration J] [Enc J] {μ : J → Shape δ} [Enc E]

theorem plain_columnText {line} {P : ∀ j, Tab (μ j) → Prop} :
    Plain (S := S) (columnText line P) fun j => (segments (μ j) (P j)).getLastD [] := .step_bind .step

theorem plain_basisText : Plain (S := S) (basisText μ) (fun j => flag (μ j), fun j => flagY (μ j)) :=
  .bind plain_columnText (.step_bind (.step_eq (funext fun _ => funext (point_eq _)) (.step_bind (.step_bind .pure))))

theorem plain_flagText : Plain (S := S) (flagText μ) fun j => flag (μ j) := plain_basisText.bind .pure

theorem plain_formText {V} {Φ : ∀ j, Matrix (SST (μ j)) (SST (μ j)) E}
    (h : ∀ j x y, ssVal (μ j) x ⬝ᵥ Φ j *ᵥ ssVal (μ j) y = V j x y) :
    Plain (S := S) (formText (fun j => flag (μ j)) V) Φ :=
  .step_bind (Plain.step.congr (funext fun j => conj_flag (h j)))

theorem plain_restrictText (H : Matrix (Fin δ) (Fin δ) E) :
    Plain (S := S) (restrictText (fun j => flag (μ j)) H) fun j => ssForm (μ j) H :=
  plain_formText fun _ _ _ => (flagVal_eq ..).symm

theorem plain_productOn {c} {x : ∀ j, MForm E (SST (μ j))} (h : ∀ j, IsProduct (c j) (x j)) :
    Plain (S := S) (productOn (fun j => flag (μ j)) c) x :=
  .bind (plain_formText fun j => (h j).φ) <| .bind (plain_formText fun j => (h j).G) <|
    Plain.step.congr (funext fun j => MForm.ext rfl rfl (h j).s.symm)

theorem plain_productText {c} {x : ∀ j, MForm E (SST (μ j))} (h : ∀ j, IsProduct (c j) (x j)) :
    Plain (S := S) (productText μ c) x := .bind plain_flagText (plain_productOn h)

theorem plain_actText : Plain (S := S) (actText fun j => flag (μ j))
    fun j p => ssMat (μ j) (transvection p.1.1 p.1.2 1) :=
  .step_bind ((funext fun _ => funext fun _ => act_flag _ :
    _ = fun j (p : Off δ) => ssMat (μ j) (transvection p.1.1 p.1.2 (1 : ℚ))) ▸ .step)

theorem plain_weylText {k : ℕ} (U : LatData (EN k) (Fin δ)) :
    Plain (S := S) (weylText (fun j => flag (μ j)) U) fun j => U.weyl (μ j) :=
  .bind (plain_restrictText _) <| .step_bind <| .step_eq (funext fun _ => funext fun _ => lookup_partials ..) <|
    Plain.pure.congr (funext fun j => (U.weyl (μ j)).withData_self)

theorem plain_latText {k : ℕ} (U : LatData (EN k) (Fin δ)) : Plain (S := S) (latText μ U) fun j => U.weyl (μ j) :=
  .bind plain_flagText (plain_weylText U)

end Weyl

namespace Maps

open Weyl

/-- A vector of `L` that is determined by the value of `φ` is a multiple of the projection of `φ` to `L`. -/
theorem onLine_eq {J : Type} [Fintype J] {L : Submodule ℚ (J → ℚ)} {φ x : J → ℚ} {c : ℚ}
    (h : ∀ y, y = x ↔ y ∈ L ∧ φ ⬝ᵥ y = c) : onLine L φ c = x := by
  have adj (y) (hy : y ∈ L) : φ ⬝ᵥ y = projOf L *ᵥ φ ⬝ᵥ y := by
    rw [dotProduct_comm (_ *ᵥ _), dotProduct_mulVec, ← mulVec_transpose, transpose_projOf, mem_iff_projOf.1 hy,
      dotProduct_comm]
  have mem : projOf L *ᵥ φ ∈ L := (range_projOf L).le ⟨φ, rfl⟩
  by_cases h0 : projOf L *ᵥ φ = 0
  · obtain ⟨hx, hc⟩ := (h x).1 rfl
    rw [adj x hx, h0, zero_dotProduct] at hc
    rw [onLine, h0, smul_zero, (h 0).2 ⟨zero_mem _, hc ▸ dotProduct_zero _⟩]
  · have ne : φ ⬝ᵥ projOf L *ᵥ φ ≠ 0 := adj _ mem ▸ mt dotProduct_self_eq_zero.1 h0
    exact (h _).2 ⟨L.smul_mem _ mem, by rw [onLine, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ ne]⟩

open Classical in
theorem onLine_path (α : Path ν ν) :
    (of fun Q p => onLine α.ssLine (Pi.single (ssTop _, ssTop _, α.sst) 1) 1 (Q, p)) = ssMap α.R := by
  rw [onLine_eq (x := ssVec α.R) fun y => by rw [single_one_dotProduct, Path.eq_ssVec_R_iff]]
  rfl

/-- The map `A` is the solution of the equations of Step 3 for the shape `sh`. -/
@[expose] def IsChart (g : ℕ) {lam : Shape δ} (sh : Shape δ) (A : Matrix (Tab lam) (Tab ν × Tab ν) ℚ) : Prop :=
  ∀ x, x = ssVec A ↔ x ∈ ssHom ν ν lam ∧ topFun g ν lam ⬝ᵥ x = Dsh sh (anti (δ - g) g)

theorem IsChart.onLine {g : ℕ} {lam sh : Shape δ} {A : Matrix (Tab lam) (Tab ν × Tab ν) ℚ} (h : IsChart g sh A) :
    (of fun Q p => onLine (ssHom ν ν lam) (topFun g ν lam) (Dsh sh (anti (δ - g) g)) (Q, p)) = ssMap A := by
  rw [onLine_eq h]
  rfl

/-- Proof of D.1, Step 3: `R'_∅` is `R_∅` with `j` in the place of `m`. -/
theorem isChart_projSq {g : ℕ} (hg : g ∈ Set.Ioo 0 δ) (j : ℕ) : IsChart g 0 (projSq δ g j) := by
  have move {lam lam' : Shape δ} {ν : Shape δ} (e : lam = ν + ν) (e' : lam' = ν + ν) (h : IsChart g 0 (sqProj e)) :
      IsChart g 0 (sqProj e') := by
    subst e e'
    exact h
  have bot : IsChart g 0 (⊥ : Alpha hg j).R := fun _ => eq_ssVec_R_iff ⊥
  exact move _ _ (R_bot (hg := hg) (m := j) ▸ bot)

variable {𝒜 : Type} [Enumeration 𝒜] [Enc 𝒜] {μ : 𝒜 → Shape δ}

theorem plain_homText : Plain (S := S) (homText (Weyl.flag ν) fun α => Weyl.flag (μ α)) fun α => ssHom ν ν (μ α) :=
  .bind plain_actText (.bind plain_actText .step)

/-- D.1, Step 1: the text returns the matrices of the `R_α`. -/
theorem plain_pathText : Plain (S := S) (pathText (Weyl.flag ν) fun l => Weyl.flag l.1) fun α => ssMap α.R := by
  refine .bind plain_homText (.step_bind ?_)
  refine .bind (plain_restrictText _) (.bind (plain_restrictText _) ?_)
  exact .step_bind (Plain.step.congr (funext onLine_path))

variable {R : ∀ α, Matrix (Tab (μ α)) (Tab ν × Tab ν) ℚ}

theorem plain_chartText {g : ℕ} {sh : 𝒜 → Shape δ} (h : ∀ α, IsChart g (sh α) (R α)) :
    Plain (S := S) (chartText g sh (Weyl.flag ν) fun α => Weyl.flag (μ α)) fun α => ssMap (R α) :=
  .bind plain_homText (.step_bind (.step_bind
    ((funext fun α => (h α).onLine : _ = fun α => ssMap (R α)) ▸ .step)))

variable [LinearOrder 𝒜]

theorem plain_projText : Plain (S := S) (projText fun α => ssMap (R α)) (varpiZ R) :=
  .step_bind <| .step_bind <| .step_bind <| .step_bind <| Plain.step.congr <| by
    simp only [getD_weights]
    rfl

variable [Fintype 𝒜]

theorem plain_compText {π} (h : DecompHyp ν ν μ R π) :
    Plain (S := S) (compText fun α => ssMap (R α)) fun α => compMat (R α) := .step_eq (pinv_allR h) .pure

noncomputable instance instEncFound : Enc (Found ν μ) := ⟨fun d => enc (d.F, d.G, d.R, d.C, d.ϖ)⟩

/-- The bases and the matrices for the maps `R_α`. -/
@[expose] noncomputable def found (R : ∀ α, Matrix (Tab (μ α)) (Tab ν × Tab ν) ℚ) : Found ν μ :=
  ⟨Weyl.flag ν, fun α => Weyl.flag (μ α), fun α => ssMap (R α), fun α => compMat (R α), varpiZ R⟩

theorem plain_foundText {π} (h : DecompHyp ν ν μ R π) :
    Plain (S := S) (foundText (fun α => ssMap (R α)) (Weyl.flag ν) fun α => Weyl.flag (μ α)) (found R) :=
  .bind (plain_compText h) (.bind plain_projText .pure)

/-- D.1 (a): the text returns the matrices for the `R_α`, `α ∈ 𝒜(ν,ν)`. -/
theorem plain_pathsOn : Plain (S := S) (pathsOn (Weyl.flag ν) fun l => Weyl.flag l.1) (found Path.R) :=
  .bind plain_pathText (plain_foundText (decompHyp_path ν ν))

theorem plain_shapesText : Plain (S := S) (shapesText ν) (Path.shape, Weyl.flag ν, fun l => Weyl.flag l.1) :=
  .bind plain_columnText <| .step_bind <| .bind plain_flagText <| .bind plain_flagText .pure

theorem plain_pathsText : Plain (S := S) (pathsText ν) (found Path.R) := .bind plain_shapesText plain_pathsOn

/-- D.1 (b): the text returns the matrices for the `R_α`, `α ∈ 𝒜_m`. -/
theorem plain_alphaText {g : ℕ} (hg : g ∈ Set.Ioo 0 δ) (m : ℕ) : Plain (S := S) (alphaText hg m) (found Alpha.R) :=
  .step_bind <| .bind plain_flagText <| .bind plain_flagText <|
    .bind (plain_chartText fun α _ => eq_ssVec_R_iff α) (plain_foundText (decompHyp hg m))

theorem coords_flag {E : Type} [Field E] [CharZero E] (y : SST ν → E) :
    (fun A => ∑ q, ((Weyl.flag ν).inv.map Rat.cast *ᵥ y) q *
    wordVal _ (((Weyl.flag ν).γ q).map Rat.cast) A) = yM ν E *ᵥ y := by
  simp only [flag_map]
  exact funext fun A => (coord_eq_flagInv y A).symm

theorem plain_underText {E : Type} [Field E] [CharZero E] [IsFormallyReal E] [Enc E] {g m : ℕ} (hg : g ≤ δ)
    (y : SST (m • ω δ g) → E) : Plain (S := S) (underText hg y) (under hg y) := by
  refine .bind plain_flagText (.step_bind (.step_bind (.step_bind (Plain.step.congr ?_))))
  rw [coords_flag]
  rfl

end Maps

/-- Proof of D.1, Step 3: `ψ_0(ξ^(2j)) = (∧^g h)(ξ, ξ)^j`, for `ξ` the exterior product of the first `g`
columns of `γ`. -/
theorem psi₀_ssVal {δ g j : ℕ} {E : Type} [Field E] [NumberField E] (hg : g ∈ Set.Ioo 0 δ) (U : LatData E (Fin δ))
    (γ : Matrix (Fin δ) (Fin δ) E) : (calculus U hg j).psi₀ ⬝ᵥ ssVal ((2 * j) • ω δ g) γ =
    (wedge (fun r => γ.col (r.castLE hg.2.le)) ⬝ᵥ compound g U.T *ᵥ wedge fun r => γ.col (r.castLE hg.2.le)) ^ j := by
  have e' (T : Matrix (SST (j • ω δ g)) (SST (j • ω δ g)) E) (y) :
      Function.uncurry T ⬝ᵥ tensorOfTwo y y = y ⬝ᵥ T *ᵥ y := by
    rw [dotProduct_comm, tensorOfTwo_dotProduct_eq]
    rfl
  have c (n : ℕ) (hn : n ≤ δ) (h : n = g) : wedge (fun r : Fin n => (γᵀ * U.T * γ).col (r.castLE hn)) (head hn) =
      wedge (fun r => γ.col (r.castLE hg.2.le)) ⬝ᵥ compound g U.T *ᵥ wedge fun r => γ.col (r.castLE hg.2.le) := by
    subst h
    rw [compound_mulVec_wedge, wedge_dotProduct, wedge_apply, increasingList_head, ← det_transpose]
    refine congrArg det (Matrix.ext fun a b => ?_)
    rw [Matrix.mul_assoc]
    rfl
  change (((incl δ g j).map Int.cast)ᵀ *ᵥ Function.uncurry (ssForm (j • ω δ g) U.T)) ⬝ᵥ _ = _
  rw [mulVec_transpose, ← dotProduct_mulVec, incl_mulVec_ssVal, e', ssVal_ssForm]
  refine (Finset.prod_congr (s₁ := .univ) rfl fun i _ => c _ ((j • ω δ g).len_le i) (len_smul_ω hg.2.le i)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, cols_smul, cols_ω hg.1 hg.2.le, mul_one]

open Weyl in
/-- Proof of D.1, Step 3: `ψ_0` from its values at the `w_k`. -/
theorem psi₀_flag {δ g j : ℕ} {E : Type} [Field E] [NumberField E] (hg : g ∈ Set.Ioo 0 δ) (U : LatData E (Fin δ)) :
    (fun q => (((((Weyl.flag ((2 * j) • ω δ g)).γ q).map Rat.cast)ᵀ * U.T * ((Weyl.flag _).γ q).map Rat.cast).submatrix
      (Fin.castLE hg.2.le) (Fin.castLE hg.2.le)).det ^ j) ᵥ* (Weyl.flag _).inv.map Rat.cast =
      (calculus U hg j).psi₀ := by
  simp only [flag_map, ← factor_eq_det, ← wedge_col_castLE, ← psi₀_ssVal hg]
  exact congrFun (eq_mul_flagInv (replicateRow Unit (calculus U hg j).psi₀)).symm ()

namespace Square

open Weyl

variable {k g j : ℕ} (U : LatData (EN k) (Fin δ))

/-- D.1 (a): the text returns the filtered space of the square-root step and the metric of `L_ν`. -/
theorem plain_rootText : Plain (S := S) (rootText U ν) (rootFiltered U (varpi Path.R (EN k)), ssForm ν U.T) := by
  refine .bind plain_shapesText (.bind plain_pathsOn (.step_bind (.step_bind (.bind (plain_weylText U) ?_))))
  simp only [LatData.weylN_withData]
  exact .step_bind (.bind (plain_restrictText _) .pure)

/-- D.1 (b): the text returns the `ε_α`, the maps for `𝒜_m⁺` and the matrix of `pr_*`. -/
theorem plain_piecesText [Part3.Apps] [Pow2Rule] {m : ℕ} {hg : g ∈ Set.Ioo 0 δ} (k : ℕ) :
    Plain (S := S) ((found (Alpha.R (hg := hg) (m := m))).piecesText fun α =>
      ((found Alpha.R).lift (EN k) α.1, (found Alpha.R).cut (EN k) α.1)) (fun α => epsNear δ g m α.sh,
      fun α => .mk ((found Alpha.R).lift (EN k) α.1) (thetaSym ((found Alpha.R).cut (EN k) α.1))
        ((compMat α.1.R).map Rat.cast), projLowMat hg m) :=
  .step_bind (.step_bind (.step_bind .pure))

/-- D.1, Step 3, last sentence: the text returns `ι_0` and `ψ_0`. -/
theorem plain_evenText [Part3.Apps] [Pow2Rule] (hg : g ∈ Set.Ioo 0 δ) :
    Plain (S := S) (evenText U hg (Weyl.flag _) (Weyl.flag _)) (iota0 _ δ g j, (calculus U hg j).psi₀) :=
  .bind (plain_chartText fun _ => isChart_projSq hg j) (.step_bind (.step_eq (psi₀_flag hg U) .pure))

/-- D.1 (b): the text returns the objects of Convention 21.12. -/
theorem plain_calculusText [Part3.Apps] [Pow2Rule] (hg : g ∈ Set.Ioo 0 δ) :
    Plain (S := S) (calculusText U hg j) (calculus U hg j) := by
  refine .bind (plain_alphaText hg _) (.step_bind (.bind (plain_piecesText k) (.bind plain_flagText ?_)))
  refine .bind (plain_evenText U hg) (.step_bind ?_)
  refine .bind (plain_weylText U) (.bind (plain_weylText U) (.bind (plain_weylText U) ?_))
  simp only [LatData.weylN_withData]
  exact Plain.step.congr (by simp only [calculus, point_eq]; rfl)

end Square

end QL
