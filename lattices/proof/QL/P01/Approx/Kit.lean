/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Approx.Cycles
public import QL.P01.Approx.Output
public import QL.P01.Major.Normal
public import QL.P01.MajorRules
public import QL.P01.Shape.Poly
public import QL.P01.Weyl.Product
public import QL.P01.Maps.Text
import QL.P01.Maps.Under
import QL.P01.Maps.Root
import QL.P01.Weyl.Dim
import QL.P01.Boot.Params
import QL.P01.Constants
import QL.P01.Major.SpecialShapes
public import QL.P01.Data.Check.Plain

/-! # Majorized forms on the L_ν(U) as the data of the two stages; Steps 1 and 3 of the proof of Theorem 17.16 -/

public section

namespace QL.Approx

open Matrix Shape Boot Real Part3
open scoped MatrixOrder

variable {k δ : ℕ} (U : LatData (EN k) (Fin δ))

/-- The form is (F, s T, s) with the first part of (17.2). -/
structure IsRootForm {ν : Shape δ} (c : MForm (EN k) (SST ν)) : Prop where
  G_eq : c.G = (c.s : EN k) • ssForm ν U.T
  lower : TotLe (((3 / 10 * c.s : ℚ) : EN k) • ssForm ν U.T) ((dimV ν : EN k) • c.φ)
  upper : TotLe ((dimV ν : EN k) • c.φ) ((c.s : EN k) • ssForm ν U.T)

/-- A form is determined by its values at flag vectors. -/
theorem product_eq {sb ν l} {c : MForm (EN k) (SST ν)} (h : Weyl.IsProduct l c) : (kit U sb).product ν l = c :=
  have : Nonempty (Unit → MForm (EN k) (SST ν)) := ⟨fun _ => c⟩
  congrFun ((Weyl.plain_productText (x := fun _ => c) fun _ => h).value_eq _) ()

/-- The empty product. -/
theorem isProduct_nil : Weyl.IsProduct [] (⟨1, 1, 1⟩ : MForm (EN k) (SST (0 : Shape δ))) := by
  constructor <;> simp [dotProduct, ssVal, wordVal]

/-- After Lemma 17.2: products of several forms are defined by induction. -/
theorem isProduct_cons {ν : Shape δ} {l} {c : MForm (EN k) (SST ν)} (h : Weyl.IsProduct l c)
    (x : Σ μ, MForm (EN k) (SST μ)) :
    Weyl.IsProduct (x :: l) (x.2.prod c ((ssAdd x.1 ν).map Int.cast)) :=
  ⟨fun a b => (ssVal_form_add ..).trans (congrArg _ (h.φ a b)),
    fun a b => (ssVal_form_add ..).trans (congrArg _ (h.G a b)), congrArg _ h.s⟩

/-- (Product) in Proposition 17.9, for the forms in a list; the values of the product at flag vectors. -/
theorem product_spec {sb ν l} (e : Kit.shape (R := kit U sb) l = ν) : Weyl.IsProduct l ((kit U sb).product ν l) ∧
    ((∀ x ∈ l, (U.weylN x.1).IsMajorized x.2) → (U.weylN ν).IsMajorized ((kit U sb).product ν l) ∧
      MForm.logBound ((kit U sb).product ν l) = (l.map fun x => MForm.logBound x.2).sum) := by
  subst e
  suffices ∃ c : MForm (EN k) (SST _), Weyl.IsProduct l c ∧ (_ → (U.weylN _).IsMajorized c ∧ c.logBound = _) from
    have ⟨_, prod, maj⟩ := this
    (product_eq U prod).symm ▸ ⟨prod, maj⟩
  induction l with
  | nil => exact ⟨_, isProduct_nil, fun _ => ⟨U.isMajorized_unit, by simp [MForm.logBound]⟩⟩
  | cons x l ih =>
    obtain ⟨c, prod, maj⟩ := ih
    refine ⟨_, isProduct_cons prod x, fun h => ?_⟩
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 h
    exact (LatData.rule_product first (maj rest).1).imp_right (·.trans (congrArg _ (maj rest).2))

theorem plain_normalProduct {S ν l} {c : MForm (EN k) (SST ν)} (h : Weyl.IsProduct l c) :
    (normalProduct (S := S) U ν l).Plain (c.normalization (ssForm ν U.T)) :=
  .bind Weyl.plain_flagText <| .bind (Weyl.plain_productOn (x := fun _ => c) fun _ => h) <|
    .bind (Weyl.plain_restrictText _) (c.plain_normalizationText _)

theorem normal_eq {sb ν} (c : MForm (EN k) (SST ν)) : (kit U sb).normal c = c.normalization (ssForm ν U.T) :=
  have : Nonempty ((kit U sb).Form ν) := ⟨c⟩
  have plain : ((kit U sb).normalText (S := noInterface) ν [⟨ν, c⟩]).Plain (c.normalization (ssForm ν U.T)) :=
    plain_normalProduct U (by constructor <;> simp)
  plain.value_eq _

instance {sb} : (kit U sb).Plain where
  normal h := (plain_normalProduct U (product_spec U h).1).congr (normal_eq U _).symm
  prod h := Weyl.plain_productText fun j => (product_spec U (h j)).1
  polygon _ W :=
    have ⟨_, plain⟩ : ∃ x, ∀ S, ((kit U sb).polygonText (S := S) W).Plain x :=
      ⟨_, fun _ => .bind (.bind (Test.plain_degrees ..) (by exact .step)) (by exact .pure)⟩
    (plain _).congr ((plain _).value_eq _).symm

variable {U} in
/-- The bases that are handed to the test of vertices span the members of the chain. -/
theorem map_listSpan (W : List U.Sub) : (W.map fun Y => U.basisOf Y.span).map (listSpan _) = W :=
  List.map_map.trans ((List.map_congr_left fun Y _ => (U.basisOf_spec Y.span).2).trans (List.map_id W))

variable {U} in
theorem plain_corners {S} {W : List U.Sub} (h₀ : ⊥ ∈ chainOf U.lat.saturatedCut W)
    (h₁ : ⊤ ∈ chainOf U.lat.saturatedCut W) :
    ∃ P, (Test.vertices U (W.map fun Y => U.basisOf Y.span) : Alg S _).Plain P ∧ P.map Prod.snd = U.corners W :=
  ⟨_, Test.plain_vertices U
    ((map_listSpan W).symm ▸ HermitianLattice.saturatedCut_mem_satSet.1 (U.lat.saturatedCut_bot.symm ▸ h₀))
    ((map_listSpan W).symm ▸ HermitianLattice.saturatedCut_mem_satSet.1 (U.lat.saturatedCut_top.symm ▸ h₁)), by
      have corners := congrArg (List.map U.point) ((U.lat.map_vertexBases _).trans (congrArg _ (map_listSpan W)))
      rw [List.map_map] at corners ⊢
      exact corners⟩

variable {U} in
theorem polygon_kit {sb} {W : List U.Sub} (h₀ : ⊥ ∈ chainOf U.lat.saturatedCut W)
    (h₁ : ⊤ ∈ chainOf U.lat.saturatedCut W) :
    (kit U sb).polygon W = U.corners W :=
  have ⟨_, plain, points⟩ := plain_corners (S := noInterface) h₀ h₁
  points ▸ (plain.bind (by exact .pure)).value_eq _

theorem rk_top {U : LatData (EN k) (Fin δ)} : U.lat.degree.rk ⊤ = δ := U.lat.rk_fin

variable {η : ℚ} (P : Setting Const.boot (2 ^ k) δ η) {sb : List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ}
  (ε : ℕ → ℕ → Shape δ → ℝ) (hε : ∀ g j, 0 < j → IsEps δ g (2 * j) (ε g j))
  (hsb : ∀ W (A : ℚ) g m, ⊥ ∈ chainOf U.lat.saturatedCut W → ⊤ ∈ chainOf U.lat.saturatedCut W → g < δ →
    Near (sb (U.corners W) A g m) (exp (P.B (U.lat.polygonOf (chainOf U.lat.saturatedCut W)) A g m - P.cQ - 2)))

/-- The meaning of the data: (Weak duality), (Product), and the numbers w_α of Definition 21.10. -/
@[expose, reducible] noncomputable def model : Model (kit U sb) P U.lat.degree where
  Maj {ν} c := (U.weylN ν).IsMajorized c
  lb c := c.logBound
  Root c := IsRootForm U c
  sat := U.lat.saturatedCut
  w g j := wOf δ g j (ε g j)
  rk_top := rk_top
  rank_eq Y := (HermitianLattice.rk_saturatedCut Y).symm
  lb_unit := by simp [MForm.logBound]
  prod e := (product_spec U e).2
  normal h := normal_eq U _ ▸ h.normalization
  weak h0 hg _ h hW := LatData.rule_weak h0 hg h hW
  lam_le ν a _ := have ⟨α, _, e⟩ := Finset.mem_image.1 a.2; (e ▸ two_smul ℕ ν ▸ α.shape_le :)
  finite_ix _ := inferInstance
  nonempty_ix _ := by exact ⟨⟨_, shape_mem_rootShapes (Classical.arbitrary _)⟩⟩
  weights g j h0 hg hm :=
    have hj : 0 < j := Nat.pos_of_mul_pos_left ((Nat.two_pow_pos _).trans_le hm)
    ⟨fun _ => (hε g j hj).wOf_pos hj, (hε g j hj).weightBound h0 hg hm⟩
  near W A g m h₀ h₁ hg := by
    rw [Kit.sumBound, polygon_kit h₀ h₁]
    exact hsb W A g m h₀ h₁ hg
  mem_shapes _ _ := mem_list.2

/-- Theorem 17.16, Step 1: p_𝒲(g) = g μ(U) for 𝒲 = {0, U}. -/
theorem polygonOf_start {g : ℕ} (hg : g ≤ δ) :
    U.lat.polygonOf (chainOf U.lat.saturatedCut [⊥, ⊤]) g = g * U.lat.slopeOfLattice := by
  classical
  have chain_eq : chainOf U.lat.saturatedCut [⊥, ⊤] = {⊥, ⊤} := Finset.ext (by simp [mem_chainOf, eq_comm])
  rw [chain_eq, ← U.lat.degree_mu]
  exact U.lat.degree.polygonOf_pair (hg.trans rk_top.ge)

theorem ends_increasing (hδ : 0 < δ) : (ends U).Pairwise fun Y Z => (kit U sb).rank Y < (kit U sb).rank Z :=
  have ranks : Module.finrank (EN k) (⊥ : Span k δ) < Module.finrank (EN k) (⊤ : Span k δ) := by simpa using hδ
  List.pairwise_pair.2 ranks

/-- The initial family: 𝒞(ν) = (φ_ν, s T, s), where φ_ν is the restriction of ⨂_i ∧^{c_i} (b h). -/
@[expose] noncomputable def initTab (D b : ℕ) (s : Shape δ → ℚ) : (kit U sb).Tab D := fun ν =>
  if _ : ν.1.IsReduced ∧ ν.1 ≠ 0 then .ofForm (ssForm ν.1 ((b : EN k) • U.T)) (ssForm ν.1 U.T) (s ν)
  else (kit U sb).blank ν

theorem plain_initText {S : Interface} (D b : ℕ) (s : Shape δ → ℚ) :
    (initText (S := S) (sb := sb) U D b s).Plain (initTab U D b s) :=
  .bind Weyl.plain_flagText (.bind (Weyl.plain_restrictText _) (.bind (Weyl.plain_restrictText _) .step))

variable {U P ε hε hsb} {O C : (kit U sb).Tab P.D} {W : List (Span k δ)}

/-- Theorem 17.16, Step 1: the initial family; and A₀ > A_* (Step 2). -/
theorem inv_start (hO : (model U P ε hε hsb).Ones O) {b : ℕ} (hb0 : 0 < b)
    (hb : U.lat.HasIntegralValues ((b : EN k) • U.T)) {A : ℚ} (hA : Near A (max 1 (log b - 2 * U.lat.slopeOfLattice)))
    {s : Shape δ → ℚ}
    (hs : ∀ ν, Near (s ν) (dimV ν * exp (2 * ν.eval (U.lat.polygonOf (chainOf U.lat.saturatedCut [⊥, ⊤])) + A * ν.f))) :
    (model U P ε hε hsb).Inv O (initTab U P.D b s) (ends U) A ∧ P.Astar < A := by
  obtain ⟨one_le, log_le⟩ := max_le_iff.1 hA.le
  have A_nonneg : (0 : ℝ) ≤ A := zero_le_one.trans one_le
  have Astar_lt : P.Astar < A := P.Astar_lt_one.trans_le one_le
  have entry {ν : Shape δ} (reduced : ν.IsReduced) (ne : ν ≠ 0) (cols_le : ν.cols ≤ P.D) :
      (initTab (sb := sb) U P.D b s).get ν = .ofForm (ssForm ν ((b : EN k) • U.T)) (ssForm ν U.T) (s ν) := by
    simp [Kit.Tab.get, initTab, reduced, ne, cols_le]
  have φ_le {ν : Shape δ} (reduced : ν.IsReduced) (v : Place (EN k)) : (ssForm ν ((b : EN k) • U.T)).map v ≤
      exp (2 * ν.eval (U.lat.polygonOf (chainOf U.lat.saturatedCut [⊥, ⊤])) + A * ν.f) • (U.weylN ν).T.map v := by
    let p := U.lat.polygonOf (chainOf U.lat.saturatedCut [⊥, ⊤])
    have exponent : 2 * ν.eval p + A * ν.f = ν.eval fun g => 2 * p g + A * tg δ g := by
      simp only [eval_eq, f_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    refine exponent ▸ U.ssForm_le (U.isIntegralForm_smul hb0 hb) (fun g _ hg => ?_) reduced
    rw [ssForm_smul, size_ω hg.le, Matrix.map_smul_ringHom, map_pow, map_natCast]
    exact smul_le_smul_of_nonneg_right
      (Setting.pow_le_exp (mod_cast hb0) log_le A_nonneg (polygonOf_start U hg.le) hg)
      ((U.weyl _).pos v).posSemidef.nonneg
  refine ⟨{
    ones := hO
    family ν reduced ne cols_le := ?family
    bot := mem_chainOf.2 ⟨U.hold ⊥, by simp, HermitianLattice.saturatedCut_bot⟩
    top := mem_chainOf.2 ⟨U.hold ⊤, by simp, HermitianLattice.saturatedCut_top⟩
    le := Astar_lt.le
    slack := ⟨A_nonneg, fun ν reduced ne cols_le => ?slack⟩
    term := by simpa using ⟨U.lat.degree.isTerm_bot, U.lat.degree.isTerm_top⟩
    increasing := ends_increasing U (two_pos.trans_le P.two_le_δ) }, Astar_lt⟩
  case family =>
    rw [entry reduced ne cols_le]
    refine .ofForm (U.isIntegralForm_ssForm (U.isIntegralForm_smul hb0 hb) ν) (φ_le reduced) ?_ (mod_cast (hs ν).pos)
    rw [← dimV_eq_card, mul_comm]
    exact (hs ν).le
  case slack =>
    have dim_pos := dimV_pos ν
    have log_s_le := (hs ν).log_le
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at log_s_le
    rw [Model.H_of_isReduced reduced, entry reduced ne cols_le]
    change log (s ν) ≤ 2 * ν.eval (U.lat.polygonOf (chainOf U.lat.saturatedCut [⊥, ⊤])) + _ + _
    linarith [P.log_rk_le Const.boot_good (cols_pos.2 ne) dim_pos (dimV_le ν)]

/-- An inequality of forms on L_{ω_1} = U, read in the coordinates of U and divided by δ. -/
private theorem leAt_of_smul_le (hδ : 0 < δ) {v : Place (EN k)} {F G : Matrix (SST (ω δ 1)) (SST (ω δ 1)) ℝ}
    {F' G' : Matrix (Fin δ) (Fin δ) ℝ} (le : F ≤ G)
    (hF : F.submatrix (SST.oneEquiv hδ).symm (SST.oneEquiv hδ).symm = (δ : ℝ) • F')
    (hG : G.submatrix (SST.oneEquiv hδ).symm (SST.oneEquiv hδ).symm = (δ : ℝ) • G') : U.lat.IsAtMostAt v F' G' := by
  intro x _
  have smul_le : (δ : ℝ) • F' ≤ (δ : ℝ) • G' := hF ▸ hG ▸ (le_iff.1 le).submatrix _
  have value_le : δ * (x ⬝ᵥ F' *ᵥ x) ≤ δ * (x ⬝ᵥ G' *ᵥ x) := by
    simpa only [quad_apply, smul_mulVec, dotProduct_smul, smul_eq_mul] using quad_mono smul_le x
  exact le_of_mul_le_mul_left value_le (mod_cast hδ)

variable (I : (model U P ε hε hsb).Inv O C W (η / (4 * tau δ))) (hR : (model U P ε hε hsb).Roots C)
include I hR

/-- Theorem 17.16, Step 3: for i ≤ M ≤ D/2 the majorized form 𝒞(i ω_g) is one of (Square root). -/
private theorem root_smul_ω {g i : ℕ} (h0 : 0 < g) (hg : g < δ) (hi : 0 < i) (hM : i ≤ P.M) :
    (U.weylN _).IsMajorized (C.get (i • ω δ g)) ∧ IsRootForm U (C.get (i • ω δ g)) := by
  have cols_le : 2 * (i • ω δ g).cols ≤ P.D := by
    rw [cols_smul_ω h0 hg.le]
    linarith [P.M_le_D]
  exact ⟨I.family _ ((isReduced_ω hg).smul i) (smul_ω_ne_zero hi h0 hg.le) (by omega),
    hR _ ((isReduced_ω hg).smul i) (smul_ω_ne_zero hi h0 hg.le) cols_le⟩

/-- Theorem 17.16, Step 3: the forms φ_g are a certificate ((b)). -/
theorem certificate : Certificate U.lat (chainOf U.lat.saturatedCut W) (3 / 16 * η) P.mc (output U P.mc W C).φ := by
  have η_pos : (0 : ℝ) < η := P.η_pos
  have mc_pos : 0 < P.mc := (pow_pos (two_pos.trans_le P.two_le_δ) 2).trans_le (P.mc_bound Const.boot_good).2
  have root {g} (h0 : 0 < g) (hg : g < δ) := root_smul_ω I hR h0 hg mc_pos (P.large Const.boot_good).mc_le
  refine {
    two_le := P.two_le_δ
    bot := I.bot
    top := I.top
    η_pos := by positivity
    η_le := by linarith [P.η_le_one]
    one_le := mc_pos
    integral g := U.lat_weyl _ ▸ (root g.2 g.1.2).1.integral
    le := fun ⟨⟨g, hg⟩, h0⟩ v => ?_ }
  obtain ⟨maj, rootForm⟩ := root h0 hg
  have log_le : (C.get (P.mc • ω δ g)).logBound ≤
      2 * P.mc * (U.lat.polygonOf (chainOf U.lat.saturatedCut W) g + 3 / 16 * η) :=
    (Model.H_of_isReduced ((isReduced_ω hg).smul _)).ge.trans
      ((cast_astar (P := P) ▸ I.slack).le_mc Const.boot_good h0 hg)
  rw [← U.lat_weyl, (U.weyl _).over v]
  calc (C.get (P.mc • ω δ g)).φ.map v ≤ (C.get (P.mc • ω δ g)).G.map v := maj.le v
    _ = exp (C.get (P.mc • ω δ g)).logBound • (ssForm _ U.T).map v := by
        rw [rootForm.G_eq, map_smul_ringHom, map_ratCast, maj.exp_logBound]
    _ ≤ _ := smul_le_smul_of_nonneg_right (exp_le_exp.2 log_le) ((U.weyl _).pos v).posSemidef.nonneg

omit hR in
/-- Theorem 17.16, Step 3: the members of the chain, being terms, are listed in increasing order. -/
private theorem increasing : W.Pairwise fun S T : Span k δ => S < T := by
  refine I.increasing.imp_of_mem fun {S T : Span k δ} hS hT lt => ?_
  have total := (I.term S hS).le_total (I.term T hT)
  simp only [← Sat.span_le_span, HermitianLattice.span_saturatedCut] at total
  have nle : ¬T ≤ S := fun le => (Submodule.finrank_mono le).not_gt lt
  exact lt_of_le_not_ge (total.resolve_right nle) nle

/-- Theorem 17.16, Step 3: the clause on gaps of (a), by Corollary 15.14 and Lemma 10.13. -/
private theorem mem_of_gap {S} (step : IsStep U S) (ne_bot : S ≠ ⊥) (ne_top : S ≠ ⊤)
    (gap : 3 / 8 * η < slope U (Module.finrank (EN k) S) - slope U (Module.finrank (EN k) S + 1)) : S ∈ W := by
  have cert := certificate I hR
  have polygon_le (g) (hg : g ≤ U.lat.degree.rk ⊤) :
      U.lat.polygon g ≤ U.lat.polygonOf (chainOf U.lat.saturatedCut W) g + 3 / 16 * η := by
    simpa using (cert.sound (hg.trans rk_top.le)).2
  rw [← U.lat.rk_saturatedCut] at gap
  exact HermitianLattice.saturatedCut_mem_satSet.1
    (U.lat.degree.mem_of_polygon_le cert.bot cert.top cert.η_pos.le polygon_le
    (isStep_iff.1 step)
    (mt HermitianLattice.saturatedCut_eq_bot.1 ne_bot)
      (fun e => ne_top (HermitianLattice.saturatedCut_injective (e.trans HermitianLattice.saturatedCut_top.symm)))
    (lt_of_eq_of_lt (by ring) gap))

/-- Theorem 17.16, Step 3: the form in (c). -/
private theorem form : let o := output U P.mc W C
    U.lat.IsIntegralForm o.F ∧ ∀ v : Place (EN k),
      U.lat.IsAtMostAt v ((3 / (10 * δ) * o.a : ℝ) • U.T.map v) (o.F.map v) ∧
      U.lat.IsAtMostAt v (o.F.map v) ((1 / δ * o.a : ℝ) • U.T.map v) := by
  have hδ : 0 < δ := two_pos.trans_le P.two_le_δ
  have cast_ne : (δ : ℝ) ≠ 0 := by positivity
  obtain ⟨maj, root⟩ := one_smul ℕ (ω δ 1) ▸ root_smul_ω I hR one_pos P.two_le_δ one_pos P.M_pos
  have dim_eq : dimV (ω δ 1) = δ := by rw [dimV_eq_card, Fintype.card_congr (SST.oneEquiv hδ), Fintype.card_fin]
  have gram_eq (v : Place (EN k)) :
      ((ssForm (ω δ 1) U.T).map v).submatrix (SST.oneEquiv hδ).symm (SST.oneEquiv hδ).symm = U.T.map v := by
    simp [ssForm_ω_one hδ, ← submatrix_map]
  have F_eq (v : Place (EN k)) : (((dimV (ω δ 1) : EN k) • (C.get (ω δ 1)).φ).map v).submatrix
      (SST.oneEquiv hδ).symm (SST.oneEquiv hδ).symm = (δ : ℝ) • (output U P.mc W C).F.map v := by
    rw [Matrix.map_smul_ringHom, map_natCast, dim_eq]
    rfl
  refine ⟨U.isIntegralForm_of_weyl_one hδ maj.integral, fun v => ⟨?lower, ?upper⟩⟩
  case lower =>
    refine leAt_of_smul_le hδ (root.lower v) ?_ (F_eq v)
    rw [map_smul_ringHom, map_ratCast, submatrix_smul, Pi.smul_apply, Pi.smul_apply, gram_eq, smul_smul]
    congr 1
    simp only [output]
    push_cast
    field_simp
  case upper =>
    refine leAt_of_smul_le hδ (root.upper v) (F_eq v) ?_
    rw [map_smul_ringHom, map_ratCast, submatrix_smul, Pi.smul_apply, Pi.smul_apply, gram_eq, smul_smul]
    congr 1
    simp only [output]
    field_simp

omit hR in
/-- Theorem 17.16, Step 3: (17.5). -/
theorem log_scale_le : log (output U P.mc W C).a ≤
    2 * U.lat.polygonOf (U.lat.satSet W) 1 + 1 + 4 * theta0 (2 ^ k) + Const.Cc * δ ^ 2 :=
  (Model.H_of_isReduced (isReduced_ω P.two_le_δ)).ge.trans (cast_astar (P := P) ▸ I.slack).le_one

/-- Theorem 17.16, Step 3: the output has the properties (a) to (c) of Theorem 14.1. -/
theorem approximates : Part3.Approximates Const.CR U η (output U P.mc W C) := by
  have one_le : (1 : ℝ) ≤ δ := mod_cast one_le_two.trans P.two_le_δ
  have spans : (output U P.mc W C).claim.𝒲 = W := Claim.𝒲_basisOf ..
  refine
    { chain := ⟨HermitianLattice.saturatedCut_mem_satSet.1 (U.lat.saturatedCut_bot.symm ▸ I.bot),
        HermitianLattice.saturatedCut_mem_satSet.1 (U.lat.saturatedCut_top.symm ▸ I.top), increasing I⟩
      terms S hS := isStep_iff.2 (I.term S hS)
      gaps _ := mem_of_gap I hR
      exponent := ⟨(P.mc_bound Const.boot_good).2, Nat.cast_le.1 (P.mc_near.le_four.trans ?exponent)⟩
      certificate := ⟨spans, certifies_iff.2 (spans.symm ▸ certificate I hR)⟩
      form := form I hR
      scale := (log_scale_le I).trans ?scale
      slope := ?slope }
  case exponent =>
    have le_CR : (4 * Const.Cm : ℝ) ≤ Const.CR := mod_cast (by unfold Const.CR; omega : 4 * Const.Cm ≤ Const.CR)
    have η_pos : (0 : ℝ) < η := P.η_pos
    have log_nonneg : 0 ≤ log (2 * δ * 2 ^ k / η) := log_nonneg ((one_le_div η_pos).2
      (P.η_le_one.trans (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ one_le_two))))
    refine le_trans ?_ (Nat.le_ceil _)
    calc 4 * mcBound Const.Cm (2 ^ k) δ η = 4 * Const.Cm * δ ^ 2 * log (2 * δ * 2 ^ k / η) / η := by
          rw [mcBound]
          push_cast
          ring
      _ ≤ _ := by gcongr
  case scale =>
    have le_CR : (Const.Cc + 1 : ℝ) ≤ Const.CR := mod_cast (by unfold Const.CR; omega : Const.Cc + 1 ≤ Const.CR)
    change _ ≤ 2 * U.lat.polygonOf (U.lat.satSet W) 1 + _ + _
    grw [theta0, Nat.cast_pow, Nat.cast_ofNat, ← le_CR]
    linarith [one_le_pow₀ (n := 2) one_le]
  case slope =>
    have one_le_rk : 1 ≤ U.lat.degree.rk ⊤ := (one_le_two.trans P.two_le_δ).trans rk_top.ge
    rw [HermitianLattice.muMax, ← U.lat.degree.polygon_one one_le_rk]
    exact EReal.coe_le_coe (U.lat.degree.polygonOf_le_polygon I.bot I.top one_le_rk)

end QL.Approx
