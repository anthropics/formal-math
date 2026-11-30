/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Counts.Sizes.Stages
import QL.P01.Data.Invariants
import QL.P01.Counts.Sizes.RankOne
public import QL.P01.Counts.Steps.Descent
import QL.Poly.Tactic.Reuse.Keep
import QL.Data.Sets.Closure
import QL.P01.Boot.Params
import QL.P01.Major.SpecialShapes
import QL.P01.Descent.Rule
import QL.P01.Data.PseudoText
import QL.Comb.List.Split
public import QL.P01.ApproxAlgorithm

/-! # Steps and bit lengths in Approx (Proposition D.4 for Construction 17.15) -/

public section

namespace QL

open Approx Shape Boot Matrix
open scoped Kronecker

/-! ## The data of the two stages for a lattice `U` in polynomial time (Proposition D.4, Steps 1 and 2) -/

section
variable {k δ : ℕ} (U : LatData (EN k) (Fin δ))

/-- The forms on the `L_ν` that loops pass on. -/
abbrev Approx.Trim (ν : Shape δ) : MForm (EN k) (SST ν) → Prop := (U.weylN ν).Tidy

end

section Kit

variable {Γ : Ctx} {k δ : Γ.ι → ℕ} {U : ∀ i, LatData (EN (k i)) (Fin (δ i))}
  {sb : Γ.ι → List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ} (hk : PolyU Γ fun i => 2 ^ k i) (hδ : PolyU Γ δ)
  (hU : Poly Γ U)

include hk hU

/-- Construction 17.13, part 1: the product and the metric read one basis of flag vectors. -/
private theorem Feas.normalProduct {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {ν : ∀ i, Shape (δ i)} {l : ∀ i, List (Σ μ : Shape (δ i), MForm (EN (k i)) (SST μ))}
    {c : ∀ i, MForm (EN (k i)) (SST (ν i))} (hν : Flags Γ ν) (hl : Poly Γ l) (prod : ∀ i, Weyl.IsProduct (l i) (c i)) :
    Feas Γ ans fun i => normalProduct (U i) (ν i) (l i) := by
  have metric := PolyMat.self (.en_one hk) hν.fin hν.fin (LatData.poly_T hU)
  unfold Approx.normalProduct
  kept F := Computed.flagText .unit hν.unit
  have flags := hν.unit.read F
  kept product := Computed.productOn .unit flags (.en_one hk) hl.weaken fun i _ => prod i
  kept T := Computed.restrictText .unit flags metric
  have form := product.app (.const ())
  exact Feas.normalizationText hk (MForm.poly_φ form).enum_of_matrix form (T.app (.const ()))

include hδ

omit hk hU in
/-- The one semistandard tableau of shape `0`. -/
private theorem PolyEnum.sst_zero : PolyEnum Γ fun i => SST (0 : Shape (δ i)) :=
  ((Poly.ssTop (.shape_zero hδ) ((PBd.const 0).of_le fun _ => cols_zero.le)).cons .nil).congr fun _ =>
    (List.perm_singleton.1
      ((List.perm_ext_iff_of_nodup Enumeration.nodup (by simp)).2 (by simp [Subsingleton.elim _ default]))).symm

open Poly in
theorem Approx.fast_kit : Kit.Fast Γ fun i => kit (U i) (sb i) where
  rank := hδ
  unit :=
    have one := matrix_one (en_one hk) (.sst_zero hδ)
    one.mk (one.mk (const 1))
  blank o _ hν :=
    have zero := matrix_zero hν.sst.enum hν.sst.enum (en_one (hk.le o)).ring_zero
    zero.mk (zero.mk (const 0))
  product o := fun hν hl shape => (Computed.poly (.productText .unit hν.unit (en_one (hk.le o)) hl.weaken
    fun j _ => (product_spec _ (shape j)).1)).app (const ())
  normal o := fun hν hl shape => .normalProduct (hk.le o) (hU.le o) hν hl fun j => (product_spec _ (shape j)).1
  prodText o := fun hJ hν hl shape =>
    Computed.productText (.of_enum hJ) hν (en_one (hk.le o)) hl fun j a => (product_spec _ (shape j a)).1
  inj _ ν := inferInstanceAs (Enc.Injective (rootShapes ν))
  subRank o _ hY := (sub_rank (hk.le o) (.fin (hδ.le o)) hY).toPoly
  ix _ _ hν := .coe_finset ((finset_univ hν.path).finset_image (path_shape hν.shape.weaken var))
  lam _ := fun _ => val
  shapes o _ := shape_list (hδ.le o)

section
variable {D b : Γ.ι → ℕ} (hD : PolyU Γ D) (hX : Roomy Γ δ D)
include hD hX

omit hk hU hD hX in
private theorem Poly.tab_member :
    Poly (Γ.all fun i => Shape.upTo (δ i) (D i)) fun p => p.2.1.1.IsReduced ∧ p.2.1.1 ≠ 0 :=
  have shape : Poly (Γ.all fun i => Shape.upTo (δ i) (D i)) fun p => p.2.1.1 := var.val
  have zero : Poly (Γ.all fun i => Shape.upTo (δ i) (D i)) fun p => (0 : Shape (δ p.1)) := shape_zero hδ.weaken
  shape.shape_isReduced.and (shape.ne zero).weakenSub

/-- The initial family, from the restrictions of `b h` and `h`. -/
private theorem Poly.initTab {s : ∀ i, Shape (δ i) → ℚ}
    (φ : Poly Γ fun i (ν : Member (δ i) (D i)) => ssForm ν.1.1 ((b i : EN (k i)) • (U i).T))
    (T : Poly Γ fun i (ν : Member (δ i) (D i)) => ssForm ν.1.1 (U i).T)
    (hs : Poly (Γ.all fun i => Shape.upTo (δ i) (D i)) fun p => s p.1 p.2.1) :
    Poly Γ fun i => initTab (sb := sb i) (U i) (D i) (b i) (s i) := by
  refine lam (.tab hδ hD hX) ?_
  let Δ := (Γ.all fun i => Shape.upTo (δ i) (D i)).sub fun p => p.2.1.1.IsReduced ∧ p.2.1.1 ≠ 0
  have member : Poly Δ fun p => (⟨p.1.2.1, p.2⟩ : Member (δ p.1.1) (D p.1.1)) :=
    var.weakenSub.of_enc fun _ => rfl
  have form := φ.weaken.weakenSub.app member
  have metric := T.weaken.weakenSub.app member
  have blank := (fast_kit (sb := sb) hk hδ hU).blank Ctx.Le.refl.ext (hX.index hδ hD).toShaped
  exact dite (tab_member hδ) (MForm.ofForm.poly form metric hs.weakenSub (en_one hk).weaken.weakenSub)
    blank.weakenSub

/-- Construction 17.15, part 1: the initial family. -/
theorem Computed.initText {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {s : ∀ i, Shape (δ i) → ℚ} (hb : Poly Γ b)
    (hs : Poly (Γ.all fun i => Shape.upTo (δ i) (D i)) fun p => s p.1 p.2.1) :
    Computed Γ ans (fun i => initText (sb := sb i) (U i) (D i) (b i) (s i))
      fun i => initTab (U i) (D i) (b i) (s i) := by
  have shapes : Idx Γ fun i => Member (δ i) (D i) := .of_enum ((PolyEnum.tab hδ hD hX).subtype (.tab_member hδ))
  have index : Flags (Γ.all fun i => Member (δ i) (D i)) fun p => p.2.1.1.1 :=
    have shape : Poly (Γ.all fun i => Member (δ i) (D i)) fun p => p.2.1.1 := Poly.var.val
    (hX.index hδ hD).le (Ctx.Le.refl.ext.cut shape fun _ => trivial)
  have rank := Idx.fin hδ hδ.bd (hδ.bd.mul hδ.bd)
  have hT : Poly Γ fun i => (U i).T := hU.tl
  have scaled : Poly Γ fun i => (b i : EN (k i)) • (U i).T := by poly
  refine ⟨?_, fun i => plain_initText (U i) ..⟩
  kept F := Computed.flagText shapes index
  have flags := index.read F
  kept φ := Computed.restrictText shapes flags (.self (.en_one hk) rank rank scaled)
  kept T := Computed.restrictText shapes flags (.self (.en_one hk) rank rank hT)
  exact .step _ (.initTab hk hδ hU hD hX φ T hs)

theorem Poly.approx_output {m : Γ.ι → ℕ} {W : ∀ i, List (U i).Sub}
    {C : ∀ i, (kit (U i) (sb i)).Tab (D i)} (hm : Poly Γ m) (hW : Poly Γ W) (hC : Poly Γ C)
    (le : ∀ i, m i ≤ D i ∧ 1 ≤ D i ∧ 0 < δ i) : Poly Γ fun i => output (U i) (m i) (W i) (C i) := by
  have hR := fast_kit (sb := sb) hk hδ hU
  have hJ := PolyEnum.fin hδ
  have w := shape_ω hδ (const 1)
  have first := Kit.Tab.get.poly hR hD hX hC w fun i => by
    have := le i
    have := cols_ω_le (δ := δ i) 1
    omega
  have column : Poly (Γ.all fun i => Fin (δ i)) fun p => (SST.oneEquiv p.2.1.pos).symm p.2.1 :=
    subtypeMk (lam (.fin (PolyU.of_bd w.shape_cols ((PBd.const 1).of_le fun _ => cols_ω_le 1)).weaken)
      (PolyT.congr (finset_singleton var).weaken fun _ => rfl))
  have certificate : Poly Γ fun i => (output (U i) (m i) (W i) (C i)).φ :=
    lam (.inner hJ) (MForm.poly_φ (Kit.Tab.get.poly hR.weaken hD.weaken hX.weaken hC.weaken
      (hm.weaken.shape_smul (shape_ω hδ.weaken var.val.fin_val))
      fun p => by grw [cols_smul, cols_ω_le, (le p.1).1]; omega))
  have form : Poly Γ fun i => (output (U i) (m i) (W i) (C i)).F :=
    submatrix hJ hJ (MForm.poly_φ first) column column
  exact PolyT.cons hW (PolyT.cons hm (PolyT.cons certificate (PolyT.cons form (MForm.poly_s first))))

end

variable {η : Γ.ι → ℚ} {P : ∀ i, Setting Const.boot (2 ^ k i) (δ i) (η i)} {ε : ∀ i, ℕ → ℕ → Shape (δ i) → ℝ}
  {hε : ∀ i g j, 0 < j → IsEps (δ i) g (2 * j) (ε i g j)}
  {hsb : ∀ i W (A : ℚ) g m, ⊥ ∈ chainOf (U i).lat.saturatedCut W → ⊤ ∈ chainOf (U i).lat.saturatedCut W → g < δ i →
    Near (sb i ((U i).corners W) A g m)
      (Real.exp ((P i).B ((U i).lat.polygonOf (chainOf (U i).lat.saturatedCut W)) A g m - (P i).cQ - 2))} {A₀ : Γ.ι → ℚ}

omit hk hδ hU in
/-- Proposition D.4, Step 4: the number of outer iterations. -/
theorem PBd.left (hη : Poly Γ η) (hA : Poly Γ A₀) (hδ : PBd Γ δ) : PBd Γ fun i => (P i).left (A₀ i) := by
  have hτ : PBd Γ fun i => 4 * tau (δ i) := (hδ.pow 2).of_le fun _ => four_mul_tau_le
  have hl := PLog.of_bd hτ
  refine (((PBdR.natCast hτ).mul ((PLog.ratCast hA).div ((PLog.ratCast hη).div hl))).ceil.add
    (.const 1)).of_le fun i => ?_
  unfold Setting.left Setting.Astar
  split_ifs
  · push_cast; exact Nat.floor_le_ceil _
  · omega

/-- Proposition D.4, Step 1, third item: a bound for the logarithms of the bounds. -/
theorem Approx.exists_tame (hD : PBd Γ fun i => (P i).D) (hA : PBdR Γ fun i => A₀ i) :
    ∃ y : Γ.ι → ℕ, PBd Γ y ∧ ∀ i, (model (U i) (P i) (ε i) (hε i) (hsb i)).Tame (Trim (U i)) (A₀ i) (y i) := by
  obtain ⟨n, hn, le⟩ := exists_deg_le hk (.fin hδ) hU
  have hθ := PBdR.theta0 hk.bd fun i => (P i).one_le_N
  have hc : PBdR Γ fun i => (P i).c (P i).D := .cErr hk.bd (fun i => (P i).one_le_N) hδ.bd hD
  have hz : PBdR Γ fun i => (P i).z (P i).D := .zErr hδ.bd hD
  have ceiling : PBdR Γ fun i => (model (U i) (P i) (ε i) (hε i) (hsb i)).ceiling (A₀ i) (n i) := by
    poly [Model.ceiling, cphi]
  refine ⟨_, ceiling.ceil, fun i => ⟨fun h => normal_eq (U i) _ ▸ (Normalized.normalization h).tidy,
    fun _ => by simp [MForm.logBound], n i,
    Nat.cast_nonneg _, fun g hg => ?_, Nat.le_ceil _⟩⟩
  exact (U i).lat.degree.polygon_le (u := fun _ => n i) (fun _ _ => (two_mul _).ge) (fun W => le i W)
    (hg.trans rk_top.ge)

/-- Proposition D.4, Step 2, last item. -/
theorem Small.fine {y : Γ.ι → ℕ} (hD : PolyU Γ fun i => (P i).D) (hX : Roomy Γ δ fun i => (P i).D) (hy : PBd Γ y) :
    Small (Γ.all fun i => upTo (δ i) (P i).D) (fun p => (kit (U p.1) (sb p.1)).Form p.2.1) fun p =>
      (model (U p.1) (P p.1) (ε p.1) (hε p.1) (hsb p.1)).Fine (Trim (U p.1)) (y p.1) := by
  have hν := hX.index hδ hD
  refine (neat hk.weaken (hν.weylN hk.weaken hU.weaken) (fun _ => LatData.orbits_weylN _ _) hν.enum
    ((PBd.const 2).mul hy.weaken)).mono fun p c h => ⟨h.tidy, h.maj, ?_⟩
  exact_mod_cast h.maj.exp_logBound.ge.trans ((Real.exp_le_exp.2 h.le).trans (Real.exp_natCast_le_two_pow _))

end Kit

/-! ## The algorithm -/

open Alg Real

variable {Γ : Ctx} {cs ca : ℕ} {k δ : Γ.ι → ℕ} {U : ∀ i, LatData (EN (k i)) (Fin (δ i))} {η : Γ.ι → ℚ}

theorem Feas.after_tick {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β : Γ.ι → Type} [∀ i, Enc (β i)]
    {ans : ∀ i, AllowedAnswers (S i)} {t : ∀ i, Alg (S i) (β i)} (h : Feas Γ ans t) :
    Feas Γ ans fun i => Alg.tick.bind fun _ => t i := tick.bind h.weaken

private theorem succ_pow_le_three_mul {n e : ℕ} (pos : 0 < n) (h : e ≤ n) : (n + 1) ^ e ≤ 3 * n ^ e := by
  have ratio : (1 + (n : ℝ)⁻¹) ^ e ≤ 3 :=
    (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) h).trans
      (one_add_inv_pow_le_exp.trans exp_one_lt_three.le)
  exact_mod_cast calc
    ((n : ℝ) + 1) ^ e = (1 + (n : ℝ)⁻¹) ^ e * n ^ e := by
      rw [← mul_pow]
      congr 1
      field_simp
    _ ≤ 3 * n ^ e := by gcongr

/-- The forms that the improvement procedure and the square-root steps return. -/
theorem Approx.calls_tidy {k δ : ℕ} (U : LatData (EN k) (Fin δ)) {η : ℚ} (h : ParOk (2 ^ k, δ, η)) {A : ℚ} :
    ∀ q, Sum.elim ((modelOf U h).DescIn A) (modelOf U h).RootOk q →
      Sure ⊤ (calls U η q) ((modelOf U h).tidy (Trim U) q)
  | .inl q, hq => Sure.tick_bind fun r o => ⟨descentCall_sure U h q r o, fun c e => by
      subst e
      obtain ⟨-, normalized, -⟩ := (input hq.ok).descentOn_sure (par_for h) _ o
      exact normalized.tidy⟩
  | .inr q, _ => Sure.tick_bind (.inl fun c o => ⟨rootCall_sure U h q c o, Square.root_tidy c o⟩)

variable (hk : PolyU Γ fun i => 2 ^ k i) (hδ : PolyU Γ δ) (hU : Poly Γ U) (hη : Poly Γ η)
  (ok : ∀ i, ParOk (2 ^ k i, δ i, η i)) (hX : PBd Γ fun i => (2 * DOf (2 ^ k i) (δ i) (η i) + 1) ^ δ i ^ 2)
include ok hX

theorem Approx.roomy : Roomy Γ δ fun i => DOf (2 ^ k i) (δ i) (η i) :=
  ((PBd.const 3).mul hX).of_le fun i => succ_pow_le_three_mul (Nat.succ_pos _) <| calc
    δ i ^ 2 ≤ mcOf (2 ^ k i) (δ i) (η i) := ((setting (ok i)).mc_bound Const.boot_good).2
    _ ≤ DOf (2 ^ k i) (δ i) (η i) := (mcOf_le (ok i)).trans (MOf_le (ok i))
    _ ≤ 2 * DOf (2 ^ k i) (δ i) (η i) + 1 := by omega

include hk hδ hη

theorem PolyU.num_DOf : PolyU Γ fun i => DOf (2 ^ k i) (δ i) (η i) :=
  .of_bd (Poly.num_DOf hk.toPoly hδ hη ok) (.num_DOf ok hX)

theorem PolyU.num_MOf : PolyU Γ fun i => MOf (2 ^ k i) (δ i) (η i) :=
  .of_le (Poly.num_MOf hk.toPoly hδ hη ok) (.num_DOf hk hδ hη ok hX) fun i => MOf_le (ok i)

theorem PolyU.num_mcOf : PolyU Γ fun i => mcOf (2 ^ k i) (δ i) (η i) :=
  .of_le (Poly.num_mcOf hk.toPoly hδ hη ok) (.num_MOf hk hδ hη ok hX) fun i => mcOf_le (ok i)

omit hX in
theorem Poly.num_par : Poly Γ fun i => par (k i) (δ i) (η i) :=
  (Poly.num_sizes hk.toPoly hδ hη ok).snd.snd.rat_natCast.mk
    (Poly.num_a0 hk.toPoly fun _ => Nat.one_le_two_pow)

/-- Construction 17.15: the numbers `m_c`, `M`, `D`, `Θ` and `a₀`. -/
private theorem Poly.num_all : Poly Γ fun i =>
    (mcOf (2 ^ k i) (δ i) (η i), MOf (2 ^ k i) (δ i) (η i), DOf (2 ^ k i) (δ i) (η i), par (k i) (δ i) (η i)) := by
  have sizes := Poly.num_sizes hk.toPoly hδ hη ok
  have hD := PolyU.of_bd sizes.snd.fst (.num_DOf ok hX)
  have hM := PolyU.of_le sizes.fst hD fun i => MOf_le (ok i)
  have hP : Poly Γ fun i => par (k i) (δ i) (η i) :=
    sizes.snd.snd.rat_natCast.mk (Poly.num_a0 hk.toPoly fun _ => Nat.one_le_two_pow)
  exact (PolyU.num_mcOf hk hδ hη ok hX).toPoly.mk (hM.toPoly.mk (hD.toPoly.mk hP))

include hU

/-- The parameters `M`, `D`, `Θ` and `A₀` are given. -/
theorem Approx.exists_fast {A₀ : Γ.ι → ℚ} (hM : PolyU Γ fun i => MOf (2 ^ k i) (δ i) (η i))
    (hD : PolyU Γ fun i => DOf (2 ^ k i) (δ i) (η i)) (hP : Poly Γ fun i => par (k i) (δ i) (η i)) (hA : Poly Γ A₀)
    (hA' : PBdR Γ fun i => A₀ i) : ∃ y,
    Model.Fast Γ (fun i => modelOf (U i) (ok i)) (fun i => Trim (U i)) A₀ y := by
  have hR := fast_kit hk hδ hU
    (sb := fun i => sumOf (2 ^ k i) (δ i) (MOf (2 ^ k i) (δ i) (η i)) (par (k i) (δ i) (η i)).Θ)
  have hΘ := Descent.Par.poly_Θ hP
  obtain ⟨y, hy, tame⟩ : ∃ y, PBd Γ y ∧ ∀ i, (modelOf (U i) (ok i)).Tame (Trim (U i)) (A₀ i) (y i) :=
    exists_tame hk hδ hU hD.bd hA'
  have fine : Small (Γ.all fun i => upTo (δ i) (setting (ok i)).D) (fun p => (kitOf (U p.1) (η p.1)).Form p.2.1)
      fun p => (modelOf (U p.1) (ok p.1)).Fine (Trim (U p.1)) (y p.1) :=
    .fine hk hδ hU (P := fun i => setting (ok i))
      (sb := fun i => sumOf (2 ^ k i) (δ i) (MOf _ _ (η i)) (par (k i) _ (η i)).Θ)
      (hε := fun i _ _ _ => Square.isEps_epsNear (ok i).two_le (by omega)) (hsb := fun i => near_sumOf (U i) _ _) hD
      (roomy ok hX) hy
  obtain ⟨n, hn, le⟩ := hA'
  refine ⟨fun i => y i, hR, hM, hD, roomy ok hX, hη, .left hη hA hδ.bd, tame, fine, .term_sub hk (.fin hδ) hU,
    fun {_ φ} o _ _ _ _ hW => ?polygon, fun {_ φ} o W A g m hp hA hg hm h => ?sum⟩
  case polygon =>
    exact (Feas.test_vertices (hk.le o) (.fin (hδ.le o)) (hU.le o)
      (.sub_basesOf (hk.le o) (.fin (hδ.le o)) (hU.le o) hW)).bind (.pure (Poly.var.list_map Poly.var.snd))
  case sum =>
    simp only [forall_and] at h
    obtain ⟨bot, top, nonneg, slack_le, rank_lt, cols_le⟩ := h
    have height : PBdR _ fun j => heightAt (2 ^ k (φ j)) ((kitOf (U (φ j)) (η (φ j))).polygon (W j)) (g j) :=
      (PBdR.polygonOf_chain (hk.le o) (hδ.le o) (hU.le o) fun j => ⟨bot j, top j, (rank_lt j).le⟩).congr fun j => by
        rw [polygon_kit (bot j) (top j), heightAt_chain (bot j) (top j) (rank_lt j)]
    have slack : PBdR _ fun j => A j := ⟨_, hn.le o, fun j =>
      (abs_le_abs_of_nonneg (Rat.cast_nonneg.2 (nonneg j)) (Rat.cast_le.2 (slack_le j))).trans (le _)⟩
    exact Poly.sumOf (hk.le o) (hδ.le o) (hM.le o) (hΘ.le o) hp hA slack hg
      (PolyU.of_bd hm ((hD.bd.le o).of_le cols_le)) (fun _ => (ok _).two_le) height

omit hη in
theorem Feas.ones (hD : PolyU Γ fun i => DOf (2 ^ k i) (δ i) (η i))
    (sharp : Poly Γ fun i => QL.sharp (EN (k i))) :
    Feas Γ (fun _ => baseAns cs) fun i => ones (U i) (η i) (DOf (2 ^ k i) (δ i) (η i)) := by
  have hR := fast_kit hk hδ hU
    (sb := fun i => sumOf (2 ^ k i) (δ i) (MOf (2 ^ k i) (δ i) (η i)) (par (k i) (δ i) (η i)).Θ)
  have hr := roomy ok hX
  obtain ⟨n, hn, le⟩ := PBdR.lat_deg hk (.fin hδ) hU
  let y i := 4 * (DOf (2 ^ k i) (δ i) (η i) * n i) + 16 * 2 ^ k i + 36
  have hy : PBd Γ y := (((PBd.const 4).mul (hD.bd.mul hn)).add ((PBd.const 16).mul hk.bd)).add (.const 36)
  have flags := hr.index hδ hD
  have cols (i l) : (l • ω (δ i) (δ i)).cols = l := by
    rw [cols_smul, cols_ω (two_pos.trans_le (ok i).two_le) le_rfl, mul_one]
  refine .forEach (fun i _ O => ∀ ν, O ν = (kitOf (U i) (η i)).blank ν ∨ ((U i).weylN _).Neat (y i) (O ν))
    (fun _ _ => .inl rfl) (fun i u l v O e hO => ?_)
    ((Small.tab (P := fun i ν c => c = (kitOf (U i) (η i)).blank ν ∨ ((U i).weylN ν).Neat (y i) c) hδ hD hr
      ((hR.blank Ctx.Le.refl.ext flags.toShaped).small.or (.neat hk.weaken
        (flags.weylN hk.weaken hU.weaken) (fun _ => LatData.orbits_weylN _ _) flags.enum
        hy.weaken))).mono fun _ _ ⟨_, _, _, h⟩ => h)
    (.list_range' (.const 1) hD) (.tab_blank hR hD hr) ?_
  · refine (Weyl.plain_latText _).sure_bind <|
      (((U i).weyl _).rankOne_neat (S := (U i).weylN _) (y := y i) rfl ?_).of_top.bind
      fun c hc => .pure fun ν => ?_
    · have l_le : (l : ℝ) ≤ DOf (2 ^ k i) (δ i) (η i) := by
        have := List.range'_eq_append_cons e
        exact_mod_cast (by omega)
      have theta_le := theta0_le (N := 2 ^ k i) Nat.one_le_two_pow
      have log_le := Real.log_le_self (x := 2 * (2 ^ k i : ℕ)) (by positivity)
      have deg_le : (l : ℝ) * (U i).lat.deg ≤ DOf (2 ^ k i) (δ i) (η i) * n i :=
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le i)) l.cast_nonneg).trans (by gcongr)
      rw [LatData.deg_weyl_top, cphi]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9] : 1 / 2 ≤ Real.log 2)
        (by positivity))
      unfold y
      push_cast at *
      linarith
    · exact Kit.Tab.forall_set (fun ν c => c = (kitOf (U i) (η i)).blank ν ∨ ((U i).weylN _).Neat (y i) c) hO
        (fun _ => .inr hc) ν
  · let Δ := Γ.ext (fun i => ℕ × (kitOf (U i) (η i)).Tab (DOf (2 ^ k i) (δ i) (η i))) fun i p => ∃ u v,
      List.range' 1 (DOf (2 ^ k i) (δ i) (η i)) = u ++ p.1 :: v ∧
        ∀ ν, p.2 ν = (kitOf (U i) (η i)).blank ν ∨ ((U i).weylN _).Neat (y i) (p.2 ν)
    have range (p : Δ.ι) : 1 ≤ p.2.1.1 ∧ p.2.1.1 ≤ DOf (2 ^ k p.1) (δ p.1) (η p.1) := by
      obtain ⟨u, v, e, -⟩ := p.2.2
      have := List.range'_eq_append_cons e
      omega
    have hl : Poly Δ fun p => p.2.1.1 := Poly.var.fst.resize_small (.nat_le hD.toPoly.weaken) fun p => (range p).2
    have hν : Poly Δ fun p => p.2.1.1 • ω _ (δ p.1) := hl.shape_smul (.shape_ω hδ.weaken hδ.toPoly.weaken)
    have flags := Flags.of_room (hν.resize_small (.shape hδ.bd.weaken hD.toPoly.weaken)
      fun p => (cols ..).trans_le (range p).2) hr.weaken
      fun p => (cols ..).trans_le ((range p).2.trans (Nat.le_mul_of_pos_left _ two_pos))
    have powers := small_tpow hk.weaken hU.weaken (fun p => ok p.1) hX.weaken hl flags.enum range
    obtain ⟨-, d, hd, degree⟩ := pbd_tpow hk.weaken hU.weaken (fun p => ok p.1) hX.weaken hl hk.toPoly.weaken range
      fun _ => ⟨Nat.one_le_two_pow, le_rfl⟩
    refine (Computed.latText .unit flags.unit hk.weaken flags.fin hU.weaken).keep fun o L => ?_
    have lattice := L.app (.const ())
    exact .bind (.rankOne (hk.weaken.le o) (LatData.poly_T lattice).enum_of_matrix lattice (powers.le o)
      ⟨_, hd.le o, fun _ => degree _⟩ (sharp.weaken.le o))
      (.pure (.tab_set (Poly.var.snd.le o).weaken (hν.le o).weaken .var))

omit hη in
theorem Feas.calls (hD : PolyU Γ fun i => DOf (2 ^ k i) (δ i) (η i)) (hP : Poly Γ fun i => par (k i) (δ i) (η i))
    {ok' : ∀ i, ((kitOf (U i) (η i)).descSig ⊞ (kitOf (U i) (η i)).rootSig).Query → Prop}
    (h : ∀ i q, ok' i q → Sum.elim (modelOf (U i) (ok i)).DescOk (modelOf (U i) (ok i)).RootOk q)
    (sharp : Poly Γ fun i => QL.sharp (EN (k i))) :
    Feas (Γ.query _ ok') (fun p => twoAns cs ca (RankTwo.a0 (2 ^ k p.1))) fun p => calls (U p.1) (η p.1) p.2.1 := by
  have hr := roomy ok hX
  refine .query_add (S := fun i => (kitOf (U i) (η i)).descSig) (S' := fun i => (kitOf (U i) (η i)).rootSig)
    (ans := fun i => twoAns cs ca (RankTwo.a0 (2 ^ k i))) (h := fun i => Approx.calls (U i) (η i)) ?_ ?_
  · let Δ := Γ.ext (fun i => (kitOf (U i) (η i)).descSig.Query) fun i q => ok' i (.inl q)
    have q : Poly Δ fun p => p.2.1 := .var
    have valid (p : Δ.ι) := input (h _ _ p.2.2)
    have cols_le (p : Δ.ι) : 2 * p.2.1.1.2 ≤ DOf (2 ^ k p.1) (δ p.1) (η p.1) := (valid p).le
    have g := q.sigma_fst.fst.resize_small (.nat_le hδ.toPoly.weaken) fun p => (valid p).mem.2.le
    have j := PolyU.of_bd q.sigma_fst.snd (hD.bd.weaken.of_le fun p => by have := cols_le p; omega)
    have room := hr.weaken.of_le fun p : Δ.ι => room_mono _ (Nat.mul_le_mul_left 2 (cols_le p))
    exact after_tick <| descentOn hk.weaken hδ.weaken g j room hU.weaken hP.weaken (PBd.num_numSk hk.bd ok hX).weaken
      q.sigma_snd.fst q.sigma_snd.snd.fst q.sigma_snd.snd.snd (fun p => par_for (ok p.1)) valid sharp.weaken
  · let Δ := Γ.ext (fun i => (kitOf (U i) (η i)).rootSig.Query) fun i q => ok' i (.inr q)
    have q : Poly Δ fun p => p.2.1 := .var
    have valid (p : Δ.ι) : (modelOf (U p.1) (ok p.1)).RootOk p.2.1 := h _ _ p.2.2
    have cols_le (p : Δ.ι) : p.2.1.1.cols ≤ DOf (2 ^ k p.1) (δ p.1) (η p.1) :=
      have ⟨_, twice, _⟩ := valid p
      (Nat.le_mul_of_pos_left _ two_pos).trans twice
    have ν := q.sigma_fst.resize_small (.shape hδ.bd.weaken hD.toPoly.weaken) cols_le
    have room := hr.weaken.of_le fun p : Δ.ι => room_mono _ (Nat.mul_le_mul_left 2 (cols_le p))
    have shape : Poly (Δ.all fun p => Path p.2.1.1 p.2.1.1) fun p =>
        (⟨p.2.1.shape, shape_mem_rootShapes p.2.1⟩ : rootShapes p.1.2.1.1) := (Poly.path_shape ν.weaken .var).subtypeMk
    have forms : Poly (Δ.all fun p => Path p.2.1.1 p.2.1.1) fun p =>
        p.1.2.1.2 ⟨p.2.1.shape, shape_mem_rootShapes p.2.1⟩ := q.sigma_snd.weaken.app shape
    exact after_tick <| inl_two <|
      root ν hk.weaken room hU.weaken forms (fun p => (valid p).1) (fun p => rootInput (valid p)) sharp.weaken

omit hη in
theorem Feas.cycles_calls (hP : Poly Γ fun i => par (k i) (δ i) (η i)) {A : Γ.ι → ℚ} {y}
    {O C : ∀ i, (kitOf (U i) (η i)).Tab (setting (ok i)).D}
    {W : ∀ i, List (U i).Sub} (hF : Model.Fast Γ (fun i => modelOf (U i) (ok i)) (fun i => Trim (U i)) A y)
    (hO : Poly Γ O) (hC : Poly Γ C) (hW : Poly Γ W) (hA : Poly Γ A)
    (I : ∀ i, (modelOf (U i) (ok i)).Inv (O i) (C i) (W i) (A i))
    (sharp : Poly Γ fun i => QL.sharp (EN (k i))) :
    Feas Γ (fun i => twoAns cs ca (RankTwo.a0 (2 ^ k i))) fun i =>
      (Approx.cycles (setting (ok i)).M (η i) (O i) (C i) (W i) (A i)).subst (Approx.calls (U i) (η i)) :=
  have asks i q o := (I i).cycles_asks Const.boot_good q (.mono ((modelOf _ _).tidy_le (Trim (U i))) o)
  .subst (cycles Const.boot_good hF hO hC hW hA I)
    (calls hk hδ hU ok hX hF.D hP (fun i q o => by have := asks i q o; cases q; exacts [this.ok, this]) sharp)
    (fun i q o => (calls_tidy _ _ q (asks i q o)).of_top) fun _ q => by cases q <;> trivial

omit hη ok hX in
/-- The numbers `exp(-2N deg U)` and `A₀`. -/
private theorem Feas.slackText {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    (hb : Poly Γ fun i => (U i).lat.denScale (U i).T) :
    Feas Γ ans fun i => slackText (U i) ((U i).lat.denScale (U i).T) := by
  have short :=
    (Poly.expDeg hk (.fin hδ) (LatData.poly_T hU) (.data_mod hk (.fin hδ) hU) fun i => (U i).pos).leafCount
  have number : Poly Γ fun i => expDeg (U i).T (U i).lat.carrierModule :=
    .resize (hs := short) ((Poly.normDet_single hk (.fin hδ) hU).congr fun i => normDet_given (U i))
  simp only [Approx.slackText, normDet_given]
  keep number
  keep slack := Poly.startOf hk hδ hU hb number
  exact .pure (number.mk slack)

/-- The lines of Approx after the forms `O` of (Rank one). -/
private theorem Feas.afterOnes {O : ∀ i, (kitOf (U i) (η i)).Tab (DOf (2 ^ k i) (δ i) (η i))}
    (hm : Poly Γ fun i => mcOf (2 ^ k i) (δ i) (η i)) (hM : PolyU Γ fun i => MOf (2 ^ k i) (δ i) (η i))
    (hD : PolyU Γ fun i => DOf (2 ^ k i) (δ i) (η i)) (hP : Poly Γ fun i => par (k i) (δ i) (η i))
    (hb : Poly Γ fun i => (U i).lat.denScale (U i).T) (hr : Poly Γ fun i => expDeg (U i).T (U i).lat.carrierModule)
    (hA : Poly Γ fun i => startOf (U i) ((U i).lat.denScale (U i).T)) (hO : Poly Γ O)
    (out : ∀ i, (Approx.ones (U i) (η i) (DOf (2 ^ k i) (δ i) (η i))).inl.Out
      (twoAns (k := k i) cs ca (RankTwo.a0 (2 ^ k i))) (O i))
    (sharp : Poly Γ fun i => QL.sharp (EN (k i))) :
    Feas Γ (fun i => twoAns cs ca (RankTwo.a0 (2 ^ k i))) fun i =>
      (Approx.initText (U i) _ ((U i).lat.denScale (U i).T)
        (boundOf (U i) (startOf (U i) ((U i).lat.denScale (U i).T)))).bind fun C =>
        ((Approx.cycles (MOf (2 ^ k i) (δ i) (η i)) (η i) (O i) C (ends (U i))
          (startOf (U i) ((U i).lat.denScale (U i).T))).subst (Approx.calls (U i) (η i))).bind fun r =>
            .step [17, 15, 3] (output (U i) (mcOf (2 ^ k i) (δ i) (η i)) r.1 r.2) := by
  obtain ⟨y, hF⟩ := exists_fast hk hδ hU hη ok hX hM hD hP hA (PBdR.startOf hk hδ hU)
  have hW : Poly Γ fun i => ends (U i) := .cons .data_hold_bot (.cons (.data_hold_top hk (.fin hδ) hU) .nil)
  have I i := (inv_approx (U i) (ok i) ((Sure.inl (ones_sure _ (ok i))).of_top _ (out i))).1
  have init := Computed.initText (S := fun i => Two (EN (k i))) (ans := fun i => twoAns cs ca (RankTwo.a0 (2 ^ k i)))
    hk hδ hU hF.D hF.room (sb := fun i => sumOf (2 ^ k i) (δ i) (MOf (2 ^ k i) (δ i) (η i)) (par (k i) (δ i) (η i)).Θ)
    (s := fun i => boundOf (U i) (startOf (U i) ((U i).lat.denScale (U i).T))) hb
    (Poly.boundOf hk.weaken hδ.weaken hU.weaken hr.weaken hA.weaken (PBdR.startOf hk hδ hU).weaken
      (hF.room.index hδ hF.D))
  refine init.feas.plain_bind init.plain fun hC => ?_
  refine .bind ?_ (.step _ ?_)
  · exact cycles_calls hk.weaken hδ.weaken hU.weaken (fun p => ok p.1) hX.weaken hP.weaken
      (hF.le Ctx.Le.refl.ext) hO.weaken hC hW.weaken hA.weaken (fun p => I p.1) sharp.weaken
  · exact .approx_output hk.weaken.weaken hδ.weaken.weaken hU.weaken.weaken hF.D.weaken.weaken
      hF.room.weaken.weaken hm.weaken.weaken (.fst .var) (.snd .var)
      fun _ => ⟨(mcOf_le (ok _)).trans (MOf_le (ok _)), le_trans (by omega) (four_le_DOf (ok _)),
        two_pos.trans_le (ok _).two_le⟩

/-- Proof of Proposition D.4, Step 2: Approx and the algorithms that it executes consist of parts, and the objects that
the loops pass on are small. -/
theorem Feas.approx :
    Feas Γ (fun i => twoAns cs ca (RankTwo.a0 (2 ^ k i))) fun i => Approx.approx (U i) (η i) := by
  unfold Approx.approx
  have sharp := Poly.sharp hk
  keep numbers := Poly.num_all hk hδ hη ok hX
  have hD := PolyU.of_bd numbers.snd.snd.fst (.num_DOf ok hX)
  have hM := PolyU.of_le numbers.snd.fst hD fun i => MOf_le (ok i)
  refine (Feas.test_scale hk (.fin hδ) hU (LatData.poly_T hU)).plain_bind (fun _ => Test.plain_scale ..) ?_
  keep scale
  refine (slackText hk hδ hU scale).plain_bind (fun _ => plain_slackText ..) fun slack => ?_
  refine .bind (.inl_two (ones hk.weaken hδ.weaken hU.weaken (fun _ => ok _) hX.weaken hD.weaken sharp.weaken)) ?_
  exact afterOnes hk.weaken.weaken hδ.weaken.weaken hU.weaken.weaken hη.weaken.weaken (fun _ => ok _) hX.weaken.weaken
    numbers.fst.weaken.weaken hM.weaken.weaken hD.weaken.weaken numbers.snd.snd.snd.weaken.weaken scale.weaken.weaken
    slack.fst.weaken slack.snd.weaken .var (fun p => p.2.2) sharp.weaken.weaken

omit hk hδ hU hη ok hX in
/-- The outputs are formed from a chain of terms and a family of tidy forms. -/
private theorem Approx.sure_output {k δ : ℕ} (U : LatData (EN k) (Fin δ)) {η : ℚ} (h : ParOk (2 ^ k, δ, η)) {y : ℝ}
    (tame : (modelOf U h).Tame (Trim U) (startOf U (U.lat.denScale U.T)) y) : (approx U η).Sure ⊤ fun o =>
      ∃ r : List U.Sub × (kitOf U η).Tab (setting h).D, ((∃ O C A, (modelOf U h).Inv O C r.1 A) ∧
        ∀ μ, (modelOf U h).Entry (Trim U) y (r.2 μ)) ∧ o = output U (mcOf (2 ^ k) δ η) r.1 r.2 := by
  refine .step_bind ((Test.plain_scale ..).sure_bind ((plain_slackText ..).sure_bind ?_))
  refine .bind (.inl (ones_sure U h)) fun O hO => (plain_initText ..).sure_bind ?_
  obtain ⟨start, first⟩ := inv_approx U h hO
  have cycles := (start.cycles_tidy Const.boot_good tame first).subst_asked (ans' := ⊤) fun q asked =>
    calls_tidy U h q (start.cycles_asks Const.boot_good q (asked.mono ((modelOf U h).tidy_le (Trim U))))
  refine .bind cycles ?_
  rintro r ⟨⟨A, last⟩, entries⟩
  exact .step ⟨r, ⟨⟨O, _, A, last⟩, entries⟩, rfl⟩

/-- The outputs of Approx are small, whatever the oracles answer. -/
theorem Small.approx_out : Small Γ (fun i => Output (U i)) fun i => (Approx.approx (U i) (η i)).Out ⊤ := by
  have numbers := Poly.num_all hk hδ hη ok hX
  have hD := PolyU.of_bd numbers.snd.snd.fst (.num_DOf ok hX)
  have scale : Poly Γ fun i => (U i).lat.denScale (U i).T :=
    .of_plain (Feas.test_scale hk (.fin hδ) hU (LatData.poly_T hU)) fun _ => Test.plain_scale ..
  have number := Poly.expDeg hk (.fin hδ) (LatData.poly_T hU) (.data_mod hk (.fin hδ) hU) fun i => (U i).pos
  obtain ⟨y, hF⟩ := exists_fast hk hδ hU hη ok hX (.of_le numbers.snd.fst hD fun i => MOf_le (ok i)) hD
    numbers.snd.snd.snd (.startOf hk hδ hU scale number) (PBdR.startOf hk hδ hU)
  have hm : Poly Γ fun i => mcOf (2 ^ k i) (δ i) (η i) := numbers.fst
  refine (((Small.chain hF).prod (Small.entry hF)).image
    (f := fun i (r : List (U i).Sub × (kitOf (U i) (η i)).Tab (setting (ok i)).D) =>
      output (U i) (mcOf (2 ^ k i) (δ i) (η i)) r.1 r.2) ?_).mono fun i o => sure_output _ _ (hF.tame i) o
  exact .approx_output hk.weaken hδ.weaken hU.weaken hF.D.weaken hF.room.weaken hm.weaken (.fst .var) (.snd .var)
    fun _ => ⟨(mcOf_le (ok _)).trans (MOf_le (ok _)), le_trans (by omega) (four_le_DOf (ok _)),
      two_pos.trans_le (ok _).two_le⟩

end QL
