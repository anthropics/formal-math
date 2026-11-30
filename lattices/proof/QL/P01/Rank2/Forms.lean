/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Side.RankTwo.Forms
public import QL.P01.Zero.Trusted.Facts
import QL.LinAlg.Tensor.Family
import QL.Text.Alg.Runs.History
import QL.P01.Exact.Certificates
public import QL.P01.Rank2.Basic
import QL.P01.Maps.Root
import QL.P01.Major.SpecialShapes
import QL.P01.Weyl.LR
import QL.P01.Boot.Params
import QL.P01.Square.Theorem
import QL.P01.Weyl.Product
import QL.P01.RankTwo.Base
public import QL.P01.Shape.Alpha
import QL.P01.Maps.Text
import QL.Gauss.Form.SamplingInstance
import QL.P01.Shape.Basic
import QL.Num.Logs.Basic
public import QL.P01.Square.Components
public import QL.P01.Major.Weyl
import QL.NumberField.Place.Span
import QL.Lattice.Hermitian.Degree.Product
import QL.LinAlg.Tensor.Two
import QL.LinAlg.Positive.Sup
public import QL.Lattice.Hermitian.Filtration.Canonical
import QL.LinAlg.Positive.NormLe

/-! # Rank two over `ℤ`: majorized forms, the tensor square, the square-root step (Examples 18.1 to 18.3) -/

public section

namespace QL.Rank2

open Matrix NumberField Shape Square Part3
open scoped Kronecker

theorem Ends.of_events {S : Interface} {α : Type} {laws : Laws S} {t : Alg S α} (h : t.events laws < ⊤) : Ends laws t :=
  ⟨_, h, .of_wp le_rfl⟩

/-- Section 18, the text before Example 18.1. -/
theorem lines [Apps] (U : LatData (EN 0) (Fin 2)) (hU : U.lat.deg = 0) : Lines U := by
  refine ⟨numbers, fun _ => exists_eq_line U,
    exists_basis U, fun γ hγ => ⟨fun laws => .of_events ((gauss_filtration hγ hU).1 laws),
    (gauss_filtration hγ hU).2.mono fun b hb S => ?_⟩⟩
  have bot : U.lat.saturatedCut S = ⊥ ↔ S = ⊥ :=
    HermitianLattice.saturatedCut_bot (M := U.lat) ▸ HermitianLattice.saturatedCut_injective.eq_iff
  have top : U.lat.saturatedCut S = ⊤ ↔ S = ⊤ :=
    HermitianLattice.saturatedCut_top (M := U.lat) ▸ HermitianLattice.saturatedCut_injective.eq_iff
  rw [isStep_iff, HermitianLattice.IsTerm, Degree.isTerm_iff, ← bot, ← top, ← U.lat.degree.term_len,
    ← U.lat.degree.term_zero]
  split_ifs at hb with short
  · have line : S = .span (EN 0) {γ *ᵥ fun i => (b.1 i : EN 0)} ↔ U.lat.saturatedCut S = U.lat.degree.term 1 := by
      rw [← (U.lat.degree.term 1).saturatedCut_span, HermitianLattice.saturatedCut_injective.eq_iff,
        Sat.span, hb.2, linearSpan, Submodule.span_span_of_tower]
    rw [line, hb.1, and_iff_right short]
    refine ⟨fun ⟨i, hi, e⟩ => ?_, by rintro (e | e | e) <;> exact ⟨_, by omega, e⟩⟩
    interval_cases i <;> simp only [e, true_or, or_true]
  · rw [hb, or_iff_left (b := _ ∧ _) fun h => short h.1]
    refine ⟨fun ⟨i, hi, e⟩ => ?_, by rintro (e | e) <;> exact ⟨_, by omega, e⟩⟩
    interval_cases i <;> simp only [e, true_or, or_true]

section Forms

/-- Weyl's dimension formula for `δ = 2`. -/
theorem dimV_two (ν : Shape 2) : dimV ν + ν 1 = ν 0 + 1 := by
  have h := dimV_eq_prod ν
  have e : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have e' : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp only [Fin.prod_univ_two, e, e', Finset.prod_singleton, Finset.prod_empty, Shape.dd] at h
  exact_mod_cast show (dimV ν : ℚ) + ν 1 = ν 0 + 1 by simp [h]; ring

theorem dimV_row (l : ℕ) : dimV (row l) = l + 1 := by simpa using dimV_two (row l)

theorem card_SST_row (l : ℕ) : Fintype.card (SST (row l)) = l + 1 := (dimV_eq_card _).symm.trans (dimV_row l)

variable (U : LatData (EN 0) (Fin 2)) {l : ℕ}

/-- Example 18.1, first two sentences: `L_l` is the lattice of the symmetric tensors in `U^(⊗ l)`, of rank `l + 1`, with
the metric that `h` induces; the unit flag vectors are the `x^(⊗ l)` with `x ∈ U ⊗ ℂ` and `h(x, x̄) = 1`. -/
private theorem symmetric (hl : 1 ≤ l) : Symmetric U l where
  mod y := by
    rw [tensor, ← tensorPowerSpan, ← mem_wordMod_row, LatData.weylN_toLat, LatData.lat_weyl]
    exact and_iff_left (yMat_mulVec_mem y)
  range z := by
    refine ⟨fun h => ?_, fun ⟨y, e⟩ => e ▸ (mem_V_row_iff two_pos).1 (yMat_mulVec_mem y)⟩
    have : z ∘ (letters two_pos l).symm ∈ V (row l) (EN 0) :=
      (mem_V_row_iff two_pos).2 (by rwa [Function.comp_assoc, Equiv.symm_comp_self])
    exact ⟨_, by rw [tensor, yMat_mulVec_coord this, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]⟩
  rank := (L U l).rk_eq_card.trans (card_SST_row l)
  metric y y' := by
    have gram : (of fun f g => ∏ i, U.T (f i) (g i)) =
        (wordMat (row l).len U.T).submatrix (letters two_pos l) (letters two_pos l) :=
      Matrix.ext fun f g => (wordMat_letters two_pos U.T f g).symm
    rw [tensor, tensor, LatData.weylN_T, ssForm, form_pull, gram, submatrix_mulVec_equiv]
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, comp_equiv_dotProduct_comp_equiv]
  powers := yM_mulVec_pw two_pos
  flags v _ := mem_unitFlags_row two_pos hl (U.pos v)

/-- Example 18.1, on a majorized form. Weak duality: for a line `W = ℤ w` the number `φ(w^(⊗ l), w^(⊗ l))` is a positive
integer, and `φ ≤ G`; so `1 ≤ s h(w, w)^l`. Randomized rounding: the bound in the proof of Proposition 19.3. -/
private theorem majorized [Apps] {c : MForm (EN 0) (SST (row l))} (hc : (L U l).IsMajorized c)
    (v : Place (EN 0)) : Majorized U c v where
  values y hy y' hy' := isIntegral_iff.1 (hc.integral.val y hy y' hy')
  trace := hc.trace_le v
  bound _ := hc.herm_le
  duality w hw := by
    obtain ⟨z, hz⟩ := isIntegral_iff.1 (hc.integral.val _ (pw_mem U hw.mem) _ (pw_mem U hw.mem))
    have ne := pw_ne_zero (l := l) two_pos hw.1
    have pos : 0 < z := by
      simpa [← map_form, hz] using (hc.integral.totPos v).dotProduct_mulVec_pos (mt (atPlace_eq_zero v).1 ne)
    have one_le : 1 ≤ c.s * v (w ⬝ᵥ U.T *ᵥ w) ^ l :=
      calc (1 : ℝ) ≤ v (pw l w ⬝ᵥ c.φ *ᵥ pw l w) := by simpa [hz] using Int.cast_one_le_of_pos (R := ℝ) pos
        _ ≤ v (pw l w ⬝ᵥ c.G *ᵥ pw l w) := by simpa only [map_form, quad_apply] using quad_mono (hc.le v) (atPlace v _)
        _ ≤ c.s * v (pw l w ⬝ᵥ (L U l).T *ᵥ pw l w) := by
          simpa only [map_form] using (U.spannedByReal_weylN ne ((isFlagSS_row_iff two_pos).2 ⟨1, w, hw.1, by simp⟩)
            (Submodule.span_span_of_tower ..)).le (fun _ => hc.herm_le)
            (atPlace_mem_spanAt (Submodule.subset_span (Submodule.mem_span_singleton_self _)) v)
        _ = _ := by rw [LatData.weylN_T, pw_ssForm two_pos, map_pow]
    refine ⟨⟨z, pos, hz⟩, hc.le, one_le, ?_⟩
    rw [RankTwo.deg_span numbers.1 _ hw.1 v, U.over.squaredNormAt_eq]
    logs [hc.s_pos, U.over.squaredNormAt_eq v w ▸ U.lat.metric.squaredNormAt_pos v hw.1]
  rounding c₀ := by
    refine ⟨hc.valid_roundInst c₀, fun y x hx => isIntegral_iff.1 ((L U l).ofCoords_mem y x hx), fun Z hZ h0 μ hμ => ?_⟩
    let good := {y | ∀ p ∈ Z,
      ‖complexValue (atPlace v ((L U l).ofCoords y - c₀)) p‖ ≤ 17 * √(Real.log (2 * Z.card)) * √c.s}
    have gaussian : ((L U l).roundInst c c₀).law.prob goodᶜ ≤ 1 / 4 := by
      refine le_trans (PMF.pr_mono _ fun y => mt fun small p hp => ?_)
        (hc.pr_law_points (Z := fun _ => Z) (fun w => Subsingleton.elim v w ▸ hZ) (m := Z.card)
          (mod_cast h0.card_pos) (fun _ => le_rfl) c₀)
      simpa [Theta0] using small v p hp
    have answer : 1 - μ.prob good ≤ ((L U l).roundInst c c₀).law.prob goodᶜ + ((L U l).roundInst c c₀).eps :=
      PMF.pr_compl μ good ▸ hμ.pr_le goodᶜ
    change 1 / 2 ≤ μ.prob good
    linarith [((L U l).roundInst c c₀).eps_le]

/-- Example 18.1. -/
theorem majorizedForms [Apps] : MajorizedForms U := fun _ hl => ⟨symmetric U hl, fun _ v hc => majorized U hc v⟩

end Forms

section Pieces

variable {m a : ℕ} (U : LatData (EN 0) (Fin 2))

private theorem bijective_of_card {F ι κ : Type} [Field F] [Fintype ι] [Fintype κ] {A : Matrix ι κ F}
    (h : Function.Injective A.mulVec) (e : Fintype.card κ = Fintype.card ι) : Function.Bijective A.mulVec :=
  ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.mulVecLin) (by simpa using e)).1 h⟩

private theorem card_add (ν : Shape 2) (k : ℕ) : Fintype.card (SST (ν + k • ω 2 2)) = Fintype.card (SST ν) := by
  have h := dimV_two ν
  have h' := dimV_two (ν + k • ω 2 2)
  simp only [coe_add, coe_smul, Pi.add_apply, Pi.smul_apply, ω_apply] at h'
  rw [← dimV_eq_card, ← dimV_eq_card]
  simp at h'
  omega

/-- `L_(ν + k ω_2) = L_ν ⊗ L_(k ω_2)`. -/
private theorem isIsometry_add {ν μ : Shape 2} {k : ℕ} (e : μ = ν + k • ω 2 2) :
    IsIsometry U μ (((ssAdd _ _).submatrix id (SST.cast e)).map Int.cast)
      (tensorSpan (U.weylN ν).carrierModule (U.weylN (k • ω 2 2)).carrierModule)
      ((U.weylN ν).T ⊗ₖ (U.weylN (k • ω 2 2)).T) := by
  subst e
  exact ⟨bijective_of_card ssAdd_injective (by simp [card_add]),
    fun x => iff_of_eq (congrArg (x ∈ ·) (U.comapMat_ssAdd _ _).symm), (ssForm_add U.T).symm⟩

/-- A lattice of rank one and degree zero over `ℤ` is isometric to `ℤ`. -/
private theorem exists_unit {ι : Type} [Fintype ι] {M : HermitianLattice (EN 0) ι} {T} (hT : M.metric.Over T)
    (h1 : M.rank = 1) (h0 : M.deg = 0) : ∃ e, M.carrierModule = .span (𝓞 (EN 0)) {e} ∧ e ⬝ᵥ T *ᵥ e = 1 := by
  obtain ⟨e, he, h⟩ := exists_eq_span M.finitelyGenerated h1
  have v := onePlace
  rw [HermitianLattice.deg, h, RankTwo.deg_span numbers.1 _ he v] at h0
  refine ⟨e, h, v.injective ?_⟩
  rw [← hT.squaredNormAt_eq, map_one, Real.eq_one_of_pos_of_log_eq_zero (M.metric.squaredNormAt_pos v he) (by linarith)]

private theorem tensorOfTwo_mem_iff {ι κ : Type} [Unique κ] {X : Submodule (𝓞 (EN 0)) (ι → EN 0)} {e : κ → EN 0}
    (h0 : e default ≠ 0) {y : ι → EN 0} : tensorOfTwo y e ∈ tensorSpan X (.span _ {e}) ↔ y ∈ X := by
  refine ⟨fun h => ?_, fun h => mem_tensorBy h (Submodule.mem_span_singleton_self e)⟩
  have := (Submodule.span_le (p := X.comap ((e default)⁻¹ • LinearMap.funLeft _ _ (·, default)))).2 ?_ h
  · refine Set.mem_of_eq_of_mem (funext fun _ => ?_) this
    simp [tensorOfTwo_apply, LinearMap.funLeft_apply, mul_left_comm _ (y _), h0]
  rintro _ ⟨x, hx, _, hy, rfl⟩
  obtain ⟨z, rfl⟩ := mem_span_singleton.1 hy
  refine Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (funext fun _ => ?_) (X.toAddSubgroup.zsmul_mem hx z))
  simp [tensorOfTwo_apply, LinearMap.funLeft_apply]
  field_simp

/-- As `deg U = 0`, the lattice `∧² U` is isometric to `ℤ`. -/
private theorem exists_unit_wedge (hU : U.lat.deg = 0) :
    ∃ e, exteriorPowerModule 2 U.lat.carrierModule = .span (ON 0) {e} ∧ e ⬝ᵥ compound 2 U.T *ᵥ e = 1 :=
  exists_unit (M := U.lat.wedge 2) (fun v => compound_map v U.T)
    ((rk_wedgeMod U.lat.finitelyGenerated).trans (by rw [show moduleRank U.lat.carrierModule = 2 from rk_lat U]; rfl))
    ((U.lat.metric.deg_exteriorPowerModule_top U.lat.finitelyGenerated (rk_lat U)).trans hU)

/-- `L_(a ω_2) = (∧² U)^(⊗ a)`. -/
private theorem isIsometry_top (a : ℕ) :
    IsIsometry U _ (yM (a • ω 2 2) (EN 0)) (wordMod _ fun _ => U.lat.carrierModule) (wordMat _ U.T) :=
  ⟨⟨yMat_injective, fun _ => ⟨_, yMat_mulVec_coord ((V_smul_ω_top a).ge trivial)⟩⟩,
    fun y => (iff_of_eq (congrArg (y ∈ ·.carrierModule) (U.lat_weyl _))).trans (and_iff_left (yMat_mulVec_mem y)), rfl⟩

/-- So `L_(a ω_2)` is isometric to `ℤ`, with the generator `e^(⊗ a)`. -/
private theorem exists_unit_top (hU : U.lat.deg = 0) (a : ℕ) :
    ∃ e, (U.weylN (a • ω 2 2)).carrierModule = .span (ON 0) {e} ∧ e ⬝ᵥ ssForm _ U.T *ᵥ e = 1 := by
  have column (c : ℕ) (two : c = 2) :
      ∃ e, exteriorPowerModule c U.lat.carrierModule = .span (ON 0) {e} ∧ e ⬝ᵥ compound c U.T *ᵥ e = 1 :=
    two ▸ exists_unit_wedge U hU
  choose e span unit using fun i => column ((a • ω 2 2).len i) (len_smul_ω le_rfl i)
  have top := isIsometry_top U a
  obtain ⟨y, hy⟩ := top.bijective.2 (tensorOfFamily e)
  have power : wordMod (a • ω 2 2).len (fun _ => U.lat.carrierModule) = .span (ON 0) {tensorOfFamily e} := by
    rw [wordMod, funext span, tensorSpanOfFamily_span]
    exact congrArg (Submodule.span _) (Set.eq_singleton_iff_unique_mem.2
      ⟨⟨e, fun _ => rfl, rfl⟩, fun _ ⟨x, hx, eq⟩ => eq.trans (congrArg tensorOfFamily (funext hx))⟩)
  refine ⟨y, Submodule.ext fun x => ?_, ?_⟩
  · rw [top.mod, power, mem_span_singleton, mem_span_singleton, ← hy]
    exact exists_congr fun n => by rw [← mulVec_smul, top.bijective.1.eq_iff]
  · rw [ssForm, form_pull, hy]
    exact (congrArg _ (tensorMatrixOfFamily_mulVec_tensorOfFamily _ e)).trans
      ((tensorOfFamily_dotProduct ..).trans (Finset.prod_eq_one fun i _ => unit i))

section Unit

variable {ν : Shape 2} {k : ℕ} {e : SST (k • ω 2 2) → EN 0}

/-- The map `L_(ν + k ω_2) → L_ν` that sends `y ⊗ e` to `y`. -/
private noncomputable def dropUnit (ν : Shape 2) (e : SST (k • ω 2 2) → EN 0) :
    Matrix (SST ν) (SST (ν + k • ω 2 2)) (EN 0) :=
  (e default)⁻¹ • ((ssAdd ν (k • ω 2 2)).map Int.cast).submatrix (·, default) id

variable (h0 : e default ≠ 0) {F : Type} [Field F] (f : EN 0 →+* F)
include h0

private theorem tensorOfTwo_dropUnit (x) :
    (ssAdd ν (k • ω 2 2)).map Int.cast *ᵥ x = tensorOfTwo ((dropUnit ν e).map f *ᵥ x) (f ∘ e) := by
  ext ⟨Q, Q'⟩
  obtain rfl := Subsingleton.elim default Q'
  have := (map_ne_zero f).2 h0
  simp only [dropUnit, tensorOfTwo_apply, mulVec, dotProduct, Finset.sum_mul, map_apply, Matrix.smul_apply,
    submatrix_apply, smul_eq_mul, map_mul, map_inv₀, map_intCast, Function.comp_apply, id]
  exact Finset.sum_congr rfl fun _ _ => by field_simp

private theorem dropUnit_injective : Function.Injective ((dropUnit ν e).map f).mulVec := fun x y h =>
  ssAdd_injective ((tensorOfTwo_dropUnit h0 f x).trans (h ▸ (tensorOfTwo_dropUnit h0 f y).symm))

private theorem dropUnit_ssVal {γ : Matrix (Fin 2) (Fin 2) F} (hγ : IsUnit γ) :
    ∃ c : F, c ≠ 0 ∧ (dropUnit ν e).map f *ᵥ ssVal _ γ = c • ssVal ν γ := by
  have unit_ne := (map_ne_zero f).2 h0
  refine ⟨ssVal (k • ω 2 2) γ default / f (e default), div_ne_zero (fun zero => ?_) unit_ne, funext fun Q => ?_⟩
  · refine wordVal_ne_zero (ν := k • ω 2 2) hγ ?_
    rw [← yM_mulVec_ssVal, show ssVal _ γ = 0 from funext fun Q => Subsingleton.elim default Q ▸ zero, mulVec_zero]
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff unit_ne, mul_comm (ssVal _ _ _)]
    exact congrFun ((tensorOfTwo_dropUnit h0 f _).symm.trans (ssAdd_mulVec_ssVal γ)) (Q, default)

/-- Flag vectors correspond to flag vectors. -/
private theorem isFlagSS_dropUnit (y) : IsFlagSS _ y ↔ IsFlagSS ν ((dropUnit ν e).map f *ᵥ y) := by
  refine ⟨fun ⟨z, γ, hγ, hy⟩ => ?_, fun ⟨z, γ, hγ, hy⟩ => ?_⟩ <;>
    obtain ⟨c, hc, image⟩ := dropUnit_ssVal (ν := ν) h0 f hγ
  · exact ⟨z * c, γ, hγ, by rw [hy, mulVec_smul, image, smul_smul]⟩
  · exact ⟨z / c, γ, hγ, dropUnit_injective h0 f (by rw [hy, mulVec_smul, image, smul_smul, div_mul_cancel₀ _ hc])⟩

end Unit

variable {U} in
/-- As `deg U = 0`, the lattice `L_(ν + k ω_2)` is isometric to `L_ν`, and flag vectors correspond to flag vectors. -/
private theorem exists_isometry (hU : U.lat.deg = 0) {ν μ : Shape 2} {k : ℕ} (shape : μ = ν + k • ω 2 2) :
    ∃ A, IsIsometry U μ A (U.weylN ν).carrierModule (U.weylN ν).T ∧ (∀ y, IsFlagSS μ y ↔ IsFlagSS ν (A *ᵥ y)) ∧
      ∀ v p, p ∈ (U.weylN μ).P v ↔ (A.map v).map (↑) *ᵥ p ∈ (U.weylN ν).P v := by
  subst shape
  obtain ⟨e, span, unit⟩ := exists_unit_top U hU k
  have h0 : e default ≠ 0 := fun h => by simp [dotProduct, h] at unit
  have split (x) : (ssAdd ν (k • ω 2 2)).map Int.cast *ᵥ x = tensorOfTwo (dropUnit ν e *ᵥ x) e :=
    tensorOfTwo_dropUnit h0 (.id _) x
  have metric : (dropUnit ν e)ᵀ * ssForm ν U.T * dropUnit ν e = ssForm (ν + k • ω 2 2) U.T := by
    ext i j
    have := sesq_kronecker_tensorOfTwo (.id _) (ssForm ν U.T) (ssForm _ U.T) (dropUnit ν e *ᵥ Pi.single i 1)
      (dropUnit ν e *ᵥ Pi.single j 1) e e
    simp only [bilin_apply] at this
    rw [unit, mul_one, ← split, ← split, ← form_pull, ← form_pull, ← ssForm_add] at this
    simpa using this.symm
  refine ⟨dropUnit ν e, ⟨bijective_of_card (dropUnit_injective h0 (.id _)) (card_add ν k), fun x => ?_, metric⟩,
    isFlagSS_dropUnit h0 (.id _), fun v p => ?_⟩
  · rw [LatData.weylN_toLat, ← U.comapMat_ssAdd, mem_preimageUnder, split]
    exact (iff_of_eq (congrArg (_ ∈ tensorSpan _ ·) span)).trans (tensorOfTwo_mem_iff h0)
  · simp only [LatData.weylN_P, mem_unitFlags]
    refine and_congr (isFlagSS_dropUnit h0 (Complex.ofRealHom.comp v) p) ?_
    rw [ssForm_map, ssForm_map, ← metric, Matrix.map_mul, Matrix.map_mul, transpose_map, hermitianProduct_pull]
    rfl

variable {U}

variable {F : Type} [Field F] [CharZero F]

/-- Example 18.2: every bilinear form on `Σ` is a sum `∑_a [X]_a ∘ R_a` with unique functionals `[X]_a` on `Σ_a`. -/
private theorem hasComponents_iff {X : Matrix (SST (row m)) (SST (row m)) F} {u} :
    HasComponents X u ↔ u = fun a => ssComp (part a.is_le).R X :=
  ⟨fun h => funext fun a => h ▸ (ssComp_sum (decompHyp inRange m) (partEquiv m).injective u a).symm, fun h => h ▸
    (((partEquiv m).sum_comp fun α => formOf (ssR F α.R) (ssComp α.R X)).trans
      (sum_formOf_ssComp (decompHyp inRange m) X)).symm⟩

/-- Example 18.2: the Clebsch-Gordan decomposition of `Σ ⊗ Σ`, to which the decomposition of the forms is dual. -/
private theorem clebschGordan (m : ℕ) : Function.Bijective fun (x : SST (row m) × SST (row m) → F) (a : Fin (m + 1)) =>
    R F a.is_le *ᵥ x := by
  have H := decompHyp inRange m
  refine ⟨fun x y h => ?_, fun y => ⟨∑ a : Fin (m + 1), (pieceNorm Alpha.R (part a.is_le) : F)⁻¹ •
    (ssAdj (part a.is_le).R).map Rat.cast *ᵥ y a, funext fun b => ?_⟩⟩
  · rw [← one_mulVec x, ← one_mulVec y, ← sum_ssAdj_mul_ssR H, ← (partEquiv m).sum_comp, sum_mulVec, sum_mulVec]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact congrArg (_ • _ *ᵥ ·) (congrFun h a)
  · have other (α β : Alpha inRange m) (e : β ≠ α) (z : SST α.nu → F) :
        ssR F β.R *ᵥ ((pieceNorm Alpha.R α : F)⁻¹ • (ssAdj α.R).map Rat.cast *ᵥ z) = 0 := by
      rw [mulVec_smul, mulVec_mulVec, ssR_mul_ssAdj_of_ne H e, zero_mulVec, smul_zero]
    have same (α : Alpha inRange m) (z : SST α.nu → F) :
        ssR F α.R *ᵥ ((pieceNorm Alpha.R α : F)⁻¹ • (ssAdj α.R).map Rat.cast *ᵥ z) = z := by
      rw [mulVec_smul, mulVec_mulVec, ssR_mul_ssAdj H, smul_mulVec, one_mulVec,
        inv_smul_smul₀ (Rat.cast_ne_zero.2 (H.pieceNorm_pos _).ne')]
    refine ((R F b.is_le).mulVec_sum _ _).trans
      ((Fintype.sum_eq_single b fun a hab => ?_).trans (same (part b.is_le) (y b)))
    exact other (part a.is_le) (part b.is_le) ((partEquiv m).injective.ne hab.symm) (y a)

/-- Example 18.2: a form is symmetric if and only if its components at odd `a` are zero; it vanishes at all flag vectors
if and only if its component at `a = 0` is zero. -/
theorem components (F : Type) [Field F] [CharZero F] (m : ℕ) : Components F m where
  equivariant _ h := ssMap_mul_ssMat (part h).R_mem
  unique X := ⟨_, hasComponents_iff.2 rfl, fun _ => hasComponents_iff.1⟩
  clebschGordan := clebschGordan m
  symmetric X u h := hasComponents_iff.1 h ▸ (isSymm_iff_odd inRange).trans ((partEquiv m).surjective.forall.trans
    (forall_congr' fun a => imp_congr_left (by rw [show (partEquiv m a).size = a from size_part a.is_le])))
  vanishes X u h := by
    have bot_iff (α : Alpha inRange m) (e : α = ⊥) : ssComp α.R X = 0 ↔ ∀ y, IsFlagSS (row m) y → y ⬝ᵥ X *ᵥ y = 0 :=
      e ▸ ssComp_bot_eq_zero_iff inRange X
    exact hasComponents_iff.1 h ▸ (bot_iff _ (part_zero m)).symm

/-- The bound of Definition 21.10 for `δ = 2`, `α = (a)`. -/
theorem epsBound_row (hm : 0 < m) (h : a ≤ m) :
    epsBound 2 1 m (row a) = 2 * (a + 1) ^ 2 * ((a : ℝ) / m) ^ ((a : ℝ) / 2) := by
  rw [epsBound, size_row, min_eq_right (Real.rpow_le_one (by positivity) (by logs [numbers.2.2.2]) (by positivity))]
  simp [numbers.2.1, numbers.2.2.2, bE, add_comm]

variable (U) in
/-- Example 18.2, last sentence, by (Filtration) of Proposition 21.13: for even `a` the operator norm, with respect to
`T`, of a form `u ∘ R_a` is at most `ε_a` times the largest absolute value of `u` at the unit flag vectors, for all real
functionals `u`. -/
theorem normLe_formOf_R [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] (hm : 0 < m) (h : a ≤ m) (ha : Even a)
    (v : Place (EN 0)) (u : SST (nu m a) → ℝ) :
    NormLe ((L U m).T.map v) (formOf (R ℝ h) u) (eps m a * supFun ((Sigma U m a).P v) u) := by
  obtain ⟨ϖ, hϖ⟩ := exists_isProj U (Alpha.R (hg := inRange) (m := m))
  have H := (calculus_filtration U inRange hm hϖ (isEps_epsNear le_rfl hm)).1
  let α : AlphaEven inRange m := ⟨part h, (size_part h).symm ▸ ha⟩
  exact (ssForm_map (ν := row m) v U.T ▸ normLe_pieces U inRange (ϖ := ϖ) hm (isEps_epsNear le_rfl hm) α v u).mono
    (mul_le_mul_of_nonneg_left (supFun_mono ((Sigma U m a).compact v) (H.Z_sub α v) _) (H.ε_pos α).le)

/-- Example 18.2. The lattice `Σ_a` has the shape `2 (m - a) ω_1 + a ω_2` (`nu_eq`). -/
theorem tensorSquare [Apps] [Pow2Rule] [Pow2Rule.Sound] (hU : U.lat.deg = 0) : TensorSquare U where
  piece m a :=
    { tensor := ⟨nu_eq m a, isIsometry_add U _⟩
      top := isIsometry_top U a
      even _ _ _ _ := rfl
      isometric := exists_isometry hU (nu_eq m a) }
  unit :=
    have deg {ν : Shape 2} (e : ν = 0 • ω 2 2) : (U.weyl ν).lat.deg = 0 := e ▸ by simpa using U.deg_weyl_top 0
    ⟨exists_unit (L U 0).over ((L U 0).rk_eq_card.trans (card_SST_row 0)) (deg (by simp)), exists_unit_wedge U hU⟩
  components := components
  norm _ _ h hm he := ⟨epsBound_row hm h ▸ isEps_epsNear le_rfl hm _ (part h).mem, normLe_formOf_R U hm h he⟩

end Pieces

variable {l : ℕ}

theorem row_nu {m a : ℕ} (h : a ≤ m) : nu m a 0 = 2 * m - a ∧ nu m a 1 = a := by
  simp [nu_eq]
  omega

theorem nu_zero (l : ℕ) : nu l 0 = row (2 * l) := by simp [nu_eq]

/-- For `0 ≤ a ≤ l` exactly one element of `𝒜(l ω_1, l ω_1)` has the shape `2 (l - a) ω_1 + a ω_2`. -/
theorem existsUnique_path {a : ℕ} (h : a ≤ l) : ∃! α : Path (row l) (row l), α.shape = nu l a := by
  have e := finrank_pairHom (row l) (row l) (part h).nu
  rw [show PairHom (row l) (row l) (part h).nu = _ from (part h).hom_eq_span,
    finrank_span_singleton ((decompHyp inRange l).ne_zero _), eq_comm, Finset.card_eq_one] at e
  obtain ⟨P, e⟩ := e
  have only (Q) := Finset.ext_iff.1 e Q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at only
  exact ⟨⟨P, ((only P).2 rfl).1⟩, DFunLike.coe_injective ((only P).2 rfl).2, fun α hα =>
    Path.tab_injective ((only _).1 ⟨α.dominant, congrArg DFunLike.coe hα⟩)⟩

theorem shape_one_le (α : Path (row l) (row l)) : α.shape 1 ≤ l ∧ α.shape 0 + α.shape 1 = 2 * l := by
  have size := α.shape_le.2
  have antitone := α.shape.antitone (show (0 : Fin 2) ≤ 1 by decide)
  simp only [psum, Finset.sum_filter, Fin.sum_univ_two] at size
  simp at size
  omega

/-- The elements of `𝒜(l ω_1, l ω_1)` have the shapes `2 (l - a) ω_1 + a ω_2`, `0 ≤ a ≤ l`. -/
theorem exists_shape_eq (α : Path (row l) (row l)) : ∃ a ≤ l, α.shape = nu l a := by
  obtain ⟨le, sum⟩ := shape_one_le α
  obtain ⟨first, second⟩ := row_nu le
  exact ⟨_, le, Shape.ext (Fin.forall_fin_two.2 ⟨by omega, second.symm⟩)⟩

variable (U : LatData (EN 0) (Fin 2))

/-- Example 18.3, with (18.1), by Proposition 21.14. -/
theorem squareRoot [Apps] [Pow2Rule] [Pow2Rule.Sound] : SquareRoot U where
  reads _ := ⟨exists_shape_eq, fun _ => existsUnique_path⟩
  root l cs Ω hl hc := by
    have h (α : Path (row l) (row l)) : HasBound U (cs α.shape) ((Finset.Iic l).sup' Finset.nonempty_Iic Ω) := by
      obtain ⟨a, ha, e⟩ := exists_shape_eq α
      exact e ▸ ⟨(hc a ha).maj, (hc a ha).le.trans (Finset.le_sup' Ω (Finset.mem_Iic.2 ha))⟩
    refine ⟨(root_sure (fun α => (h α).maj) le_rfl (row_ne_zero hl)).mono fun r hr => ?_,
      .of_wp ((root_events fun α => (h α).maj).trans_eq ?_)⟩
    · have bounds := hr _ fun α => (h α).le
      exact ⟨bounds.majorized, bounds.log_le.trans_eq (by rw [cols_row, pow_zero])⟩
    · rw [dimV_row]
      push_cast
      ring
  error := ⟨theta0 1 / Real.log 2 + Const.Cz * 4, fun l hl => by
    have nonneg : 0 ≤ theta0 1 := zero_le_two.trans (two_le_theta0 le_rfl)
    have le_log : Real.log 2 ≤ Real.log (1 + l) := Real.log_le_log two_pos (by num)
    have first : theta0 1 ≤ theta0 1 / Real.log 2 * Real.log (1 + l) := by logs
    rw [Boot.zErr, abs_of_nonneg (by logs)]
    linarith⟩
  square l := by
    have product {μ : Shape 2} (e : μ = row l + row l) (c) (hc : (L U l).IsMajorized c) :
        (U.weylN μ).IsMajorized (c.prod c ((sqIncl e).map Int.cast)) ∧
          1 / 2 * (c.prod c ((sqIncl e).map Int.cast)).logBound = c.logBound := by
      subst e
      exact ⟨hc.satProd hc (U.isSatProd_weylN _ _), by rw [hc.logBound_prod hc]; ring⟩
    exact ⟨nu_zero l, (nu_zero l).trans (two_mul_smul l _), product _⟩

end QL.Rank2
