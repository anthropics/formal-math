/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Descent.Stages
import QL.P01.Zero.Trusted.Approx
import QL.P01.ApproxInfima
public import QLStatement.P01.Lemmas.Three.Majorized
import QL.P01.Descent.Rule
import QL.Text.Alg.Runs.History
import QL.P01.Boot.Params
import QL.P01.Boot.Slack
import QL.P01.Counts.Elementary.Digits
public import QL.P01.ApproxAlgorithm
import QL.Num.Logs.Basic

/-! # The trusted statements of Sections 17 and 19.1 -/

public section

namespace QL.Part3

open Approx Shape Real

variable {k δ : ℕ} (U : LatData (EN k) (Fin δ)) {η : ℚ} [Apps] [Pow2Rule]

/-- PAPER. Proposition 17.9 (Rank one); `(∧^δ U)^(⊗ l)` is `L_(l,δ)`, and `l ≥ 1` is not needed. -/
theorem computes_rankOne [Pow2Rule.Sound] (l : ℕ) : Computes (U.weyl (l • ω δ δ)).rankOne fun c =>
    (U.weylN (l • ω δ δ)).IsMajorized c ∧ c.logBound ≤ 2 * l * U.lat.deg + cphi (2 ^ k) :=
  ⟨U.rule_one l, ⟨_, LatData.rankOne_onInstance _⟩, (U.weyl (l • ω δ δ)).seedRounds + (1 + 7 * k),
    .of_wp ((LatData.rankOne_events _).trans_eq (by norm_num))⟩

/-- PAPER. Proposition 21.14, that is (Square root) of Proposition 17.9 with the shapes `λ(α)` and the constant `C_z`:
these shapes form the finite set `rootShapes ν`, and `c λ` is the given form on `L_λ`. The proof of 17.14 reads the
assertion on the outputs, `Square.root_sure`. -/
theorem computes_root [Pow2Rule.Sound] (hδ : 2 ≤ δ) {η : ℚ} {ν : Shape δ} (columns : 1 ≤ ν.cols) :
    (∀ μ ∈ rootShapes ν, μ ≤ 2 • ν ∧ μ.cols ≤ 2 * ν.cols) ∧
      ∀ (c : ∀ μ : rootShapes ν, MForm (EN k) (SST μ.1)) (Ω : ℝ),
        (∀ μ, (U.weylN _).IsMajorized (c μ) ∧ (c μ).logBound ≤ Ω) →
        Computes (rootCall U η ⟨ν, c⟩) (Square.IsRoot U (2 ^ k) Ω) := by
  refine ⟨fun μ mem => ?_, fun c Ω given => ?_⟩
  · obtain ⟨α, rfl⟩ : ∃ α : Path ν ν, α.shape = μ := by simpa [rootShapes] using mem
    exact ⟨Square.shape_le_two_smul α, Square.cols_shape_le α⟩
  have maj (α : Path ν ν) := (given ⟨_, shape_mem_rootShapes α⟩).1
  exact ⟨(Square.root_sure maj hδ (cols_pos.1 columns)).mono fun _ root => root Ω fun _ => (given _).2,
    ⟨_, Square.root_asks maj⟩, 1 + dimV ν * 5, .of_wp ((Square.root_events maj).trans_eq (by norm_num))⟩

/-- PAPER. Proposition 17.9 (Improvement), with `c_Q = 22 log Θ` for the number `Θ` of Definition 22.2, `x = exp Ω_sum`
and the numbers `w_α` of Definition 21.10. The proof of 17.14 reads `descentOn_sure`. -/
theorem descent_rule [Pow2Rule.Sound] (hδ : 2 ≤ δ) {D : ℕ} (hD : 4 ≤ D) :
    (∃ P : Descent.Par, P.Θ = thetaOf (2 ^ k) δ D ∧ P.For k δ D) ∧ ∀ P : Descent.Par, P.For k δ D →
    (0 ≤ 22 * log P.Θ ∧ 22 * log P.Θ ≤ Const.CQ * (log (2 * 2 ^ k) + δ ^ 2 + log (log D))) ∧
      (∀ g j c cs x, Descent.Input U D g j c cs x → (Descent.descentOn U P g j c cs x).Sure ⊤ (Sum.elim
        (fun c' => (U.weylN _).IsMajorized c' ∧ Normalized (U.weylN _) c' ∧ c'.logBound ≤ log x + 22 * log P.Θ)
        fun S => moduleRank (U.lat.saturatedCut S).1 = g ∧
          log x ≤ 2 * (2 * j : ℕ) * U.lat.metric.degree (U.lat.saturatedCut S).1)) ∧
      ∀ g j, 0 < g → g < δ → 4 ≤ 2 * j → let w := wOf δ g j fun α => Square.epsNear δ g (2 * j) α
        (∀ α ∈ Pset δ g j, 0 < w α) ∧ (2 ^ δ ^ 2 ≤ 2 * j → WeightBound δ g j w) := by
  have near : Near (thetaOf (2 ^ k) δ D : ℚ) (Delta (2 ^ k) δ D ^ Const.CTheta) :=
    Rat.cast_natCast (α := ℝ) _ ▸ near_thetaOf Nat.one_le_two_pow hδ hD
  have one_le : (1 : ℚ) ≤ thetaOf (2 ^ k) δ D := mod_cast Nat.one_le_two_pow
  refine ⟨⟨⟨_, _, near.pow, one_le⟩, rfl, near, RankTwo.near_a0 Nat.one_le_two_pow⟩, fun P numbers => ?_⟩
  have number := Const.cQ_le Nat.one_le_two_pow hδ hD (le_trans (by norm_num) Const.le_CTheta) numbers.theta
  rw [Const.CQ_eq, Nat.cast_pow, Nat.cast_ofNat] at number
  refine ⟨number, fun _ _ _ _ _ input => input.descentOn_sure numbers, fun g j h0 hg hj => ?_⟩
  have eps := Square.isEps_epsNear (g := g) hδ (m := 2 * j) (by omega)
  exact ⟨fun _ => eps.wOf_pos (by omega), eps.weightBound h0 hg⟩

omit [Apps] [Pow2Rule] in
/-- PAPER. After Lemma 17.2: products of several forms are defined by induction, and the text `productText` returns
them. -/
theorem productText_induction :
    let product (ν : Shape δ) (l : List (Σ μ : Shape δ, MForm (EN k) (SST μ))) :=
      Weyl.productText (S := noInterface) (fun _ : Unit => ν) fun _ => l
    (∀ o, (product 0 []).Out ⊤ o ↔ o = fun _ => ⟨1, 1, 1⟩) ∧
      ∀ l x c, (product (l.map (·.1)).sum l).Out ⊤ c → ∀ o, (product (x.1 + (l.map (·.1)).sum) (x :: l)).Out ⊤ o ↔
        o = fun _ => x.2.prod (c ()) ((ssAdd _ _).map Int.cast) := by
  refine ⟨(Weyl.plain_productText fun _ => isProduct_nil).out _, fun l x c out => ?_⟩
  let standard : LatData (EN k) (Fin δ) := .free 1 fun _ => by simpa using Matrix.PosDef.one
  have known := (product_spec standard (sb := fun _ _ _ _ => 0) (l := l) rfl).1
  obtain rfl := ((Weyl.plain_productText fun _ => known).out ..).1 out
  exact (Weyl.plain_productText fun _ => isProduct_cons known x).out _

omit [Apps] [Pow2Rule] in
/-- PAPER. Theorem 14.1 (a), Proposition 17.14 (i): `IsStep` describes the terms of the canonical filtration (Definition
10.9). -/
theorem isStep_iff_term (S : Submodule (EN k) (Fin δ → EN k)) : IsStep U S ↔ ∃ t, U.lat.IsGe t (U.lat.saturatedCut S) :=
  isStep_iff.trans (exists_congr fun _ => U.lat.eq_ge_iff _)

omit [Apps] [Pow2Rule] in
/-- PAPER. Construction 17.15, part 1: the text `Test.scale` returns the least integer `b ≥ 1` such that `b h` is
`𝓞`-valued on `U`. -/
theorem scale_least : ∃ b, (∀ o, (Test.scale (S := noInterface) U U.T).Out ⊤ o ↔ o = b) ∧
    IsLeast {b : ℕ | 1 ≤ b ∧ U.lat.HasIntegralValues ((b : EN k) • U.T)} b :=
  ⟨_, (Test.plain_scale U U.T).out _, U.lat.denScale_spec U.T, fun _ h => HermitianLattice.denScale_le h.1 h.2⟩

omit [Apps] [Pow2Rule] in
/-- PAPER. Proof of Theorem 17.16, Step 2, and Section 14.2: the number `A₀ ≃ max {1, log b - 2 μ(U)}` of Construction
17.15 is at most `β^C`. -/
theorem start_le : ∃ C : ℕ, ∀ [Apps] [Pow2Rule] [Pow2Rule.Sound] (k δ : ℕ) (U : LatData (EN k) (Fin δ)) (η : ℚ) (β : ℕ),
    ParOk (2 ^ k, δ, η) → bits (U, η) ≤ β → ∀ b a, (Test.scale (S := noInterface) U U.T).Out ⊤ b →
      (slackText (S := noInterface) U b).Out ⊤ a → Near a.2 (max 1 (log b - 2 * U.lat.slopeOfLattice)) ∧
        (a.2 : ℝ) ≤ β ^ C := by
  obtain ⟨C, bound⟩ := exists_startOf_le
  refine ⟨C, fun k δ U η β ok le b a scale slack => ?_⟩
  obtain rfl := ((Test.plain_scale ..).out ..).1 scale
  obtain rfl := ((plain_slackText ..).out ..).1 slack
  exact ⟨near_startOf U _, (bound ⟨k, δ, U, η, ok⟩).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (mod_cast le) C)⟩

section Family

variable {U} {P : Boot.Setting Const.boot (2 ^ k) δ η} {O C : (kitOf U η).Tab P.D} {p p' : ℕ → ℝ} {A : ℝ}

/-- PAPER. Definition 17.11 and the sentence after it: the products `𝒞(λ)` are majorized forms, and the function of the
logarithms of the bounds satisfies (16.6), by (Product) and (Rank one). -/
theorem IsFamily.rankOne (family : IsFamily U η P C) (ones : RankOneForms U η P O) (top : p δ = U.lat.deg) :
    (∀ μ : Shape δ, μ.cols ≤ P.D → 1 ≤ μ.mult δ → (U.weylN _).IsMajorized
      (MForm.prod (C.get μ.reduced) (O.get (μ.mult δ • ω δ δ)) ((ssAdd _ _).map Int.cast))) ∧
    P.RankOne p (familyBound U η P O C) := by
  have unit : C.get 0 = (⟨1, 1, 1⟩ : MForm (EN k) (SST 0)) := dite_eq_left rfl
  have reduced (μ : Shape δ) (hD : μ.cols ≤ P.D) : (U.weylN _).IsMajorized (C.get μ.reduced) := by
    rcases eq_or_ne μ.reduced 0 with zero | ne
    · rw [zero, unit]
      exact U.isMajorized_unit
    · exact family _ μ.isReduced_reduced ne (μ.cols_reduced_le.trans hD)
  have one (μ : Shape δ) (hD : μ.cols ≤ P.D) (pos : 1 ≤ μ.mult δ) := ones _ pos ((μ.mult_le_cols δ).trans hD)
  have product (μ hD pos) := LatData.rule_product (reduced μ hD) (one μ hD pos).1
  refine ⟨fun μ hD pos => (product μ hD pos).1, ?_, fun μ hD pos => ?_⟩
  · rw [familyBound, ite_eq_left isReduced_zero, unit]
    simp [MForm.logBound]
  · have nonreduced : ¬μ.IsReduced := Nat.one_le_iff_ne_zero.1 pos
    rw [familyBound, familyBound, ite_eq_right nonreduced, ite_eq_left μ.isReduced_reduced, (product μ hD pos).2, top]
    linarith [(one μ hD pos).2]

/-- PAPER. After Definition 17.11, second sentence; the properties of `p'` are not needed. -/
theorem HasSlack.mono_left (h : HasSlack U η P O p A C) (le : ∀ g ≤ δ, p g ≤ p' g) : HasSlack U η P O p' A C :=
  ⟨h.family, h.slack.mono_left le⟩

end Family

variable [Pow2Rule.Sound]

private theorem hasSlack_iff (h : ParOk (2 ^ k, δ, η)) {O C p A} : HasSlack U η (setting h) O p A C ↔
    (modelOf U h).Family C ∧ (setting h).Slack p ((modelOf U h).H O C) A := by
  have same {ν : Shape δ} (reduced : ν.IsReduced) : familyBound U η (setting h) O C ν = (modelOf U h).H O C ν :=
    (ite_eq_left reduced).trans (Model.H_of_isReduced (X := modelOf U h) reduced).symm
  exact ⟨fun c => ⟨c.family, c.slack.nonneg, fun ν reduced ne le => same reduced ▸ c.slack.le ν reduced ne le⟩,
    fun ⟨family, slack⟩ => ⟨family, slack.nonneg, fun ν reduced ne le => same reduced ▸ slack.le ν reduced ne le⟩⟩

/-- Proposition 17.14. -/
theorem twoStages (h : ParOk (2 ^ k, δ, η)) : TwoStages U η (setting h) := by
  intro O C W A bot top le _ _ ones start
  obtain ⟨family, slack⟩ := (hasSlack_iff U h).1 start
  have I : (modelOf U h).StageIn O C W A := ⟨ones, family, mem_chainOf.2 ⟨_, bot, HermitianLattice.saturatedCut_bot⟩,
    mem_chainOf.2 ⟨_, top, HermitianLattice.saturatedCut_top⟩, le, slack⟩
  have first := (Model.firstStage_spec Const.boot_good I).anti (descentCall_sure U h)
  refine ⟨first.sure.mono ?_, first.asks.mono fun _ input => input.sub_le⟩
  rintro (G | Y) out
  · refine ⟨fun g i h0 hg h1 hD => ⟨(out g h0 hg i h1 hD).maj, (out g h0 hg i h1 hD).bound⟩, ?_⟩
    exact ((Model.secondStage_spec I Const.boot_good out).anti (rootCall_sure U h)).sure.mono
      fun _ ⟨family, _, slack⟩ => (hasSlack_iff U h).2 ⟨family, slack⟩
  · exact ⟨isStep_iff.2 out.term, mt HermitianLattice.saturatedCut_eq_bot.2 out.ne_bot,
      fun e => out.ne_top ((congrArg _ e).trans HermitianLattice.saturatedCut_top),
      HermitianLattice.rk_saturatedCut (U := U.lat) Y.span ▸ out.lt⟩

/-- Theorem 17.16 and Proposition 17.14, for every constant `C` that bounds the number of outer iterations as in
`Approx.relaxation`. -/
theorem relaxation_of {C : ℕ} (outer : ∀ k δ (U : LatData (EN k) (Fin δ)) (η : ℚ), ParOk (2 ^ k, δ, η) → ∀ l o,
    (approx U η).Logs ⊤ l o → ∀ β : ℕ, bits (U, η) ≤ β → l.count (stagesAt, .enter) ≤ C * δ ^ 2 * log (2 * β / η)) :
    Relaxation Const.CR (max C (Const.CM + 3)) := by
  obtain ⟨_, all⟩ := Approx.relaxation
  intro k δ U hδ η h0 h1
  have h : ParOk (2 ^ k, δ, η) := ⟨Nat.one_le_two_pow, hδ, h0, h1⟩
  obtain ⟨outputs, counts, columns⟩ := all k δ U η h
  refine ⟨⟨outputs, fun l o log β le => (outer k δ U η h l o log β le).trans ?_,
    fun l o log => (counts l o log).2, columns.trans ?_⟩, setting h, rfl, rfl, twoStages U h⟩
  · have one : 1 ≤ β := (one_le_two.trans (two_le_bits_rat η)).trans ((Nat.le_add_left ..).trans le)
    have : 0 ≤ Real.log (2 * β / η) := by logs
    gcongr
    exact le_max_left ..
  · have : 0 ≤ Real.log (2 * 2 ^ k) ∧ 0 ≤ Real.log (1 / η) := by logs
    obtain ⟨_, _⟩ := this
    push_cast
    gcongr
    exact le_max_right ..

end QL.Part3

namespace QL

open Matrix Real Shape

/-- PAPER. After Proposition 17.9: as `M ≥ 2^(δ²)` by Lemma 16.4, the `w_α` satisfy (16.5). -/
theorem Approx.weights [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] {N δ : ℕ} {η : ℝ} (P : Boot.Setting Const.boot N δ η) :
    2 ^ δ ^ 2 ≤ P.M ∧ P.Weights fun g j => wOf δ g j fun α => Square.epsNear δ g (2 * j) α :=
  ⟨P.two_pow_le_M Const.boot_good, weights_descentWeight P⟩

/-- PAPER. Remark 17.10. `H(ν)` is the infimum, a real number, of the logarithms of the bounds of the majorized forms on
`L_ν`. It has the properties of Proposition 16.6 for `p_U`, with `c_Q = 22 log Θ` (Definition 22.2) and the `w_α` of
Definition 21.10, which satisfy (16.5). -/
theorem Approx.infima [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] : Const.boot.Good ∧
    ∀ (k δ : ℕ) (U : LatData (EN k) (Fin δ)), 2 ≤ δ → let H := infBound U
      (∀ ν ≠ 0, IsGLB {Ω | ∃ c, (U.weylN ν).IsMajorized c ∧ c.logBound = Ω} (H ν)) ∧
      ∀ (η : ℚ) (mc M : ℕ) (Θ : ℚ), 0 < η → η ≤ 1 → Near mc (Boot.mcBound Const.Cm (2 ^ k) δ η) →
        Near M (exp (Const.CM * Boot.bigL (2 ^ k) δ η)) → Near Θ (Delta (2 ^ k) δ (16 * tau δ * M) ^ Const.CTheta) →
        let w (g j : ℕ) := wOf δ g j fun α => Square.epsNear δ g (2 * j) α
        ∃ P : Boot.Setting Const.boot (2 ^ k) δ η, P.mc = mc ∧ P.M = M ∧ P.cQ = 22 * log Θ ∧ P.Weights w ∧
          P.Properties U.lat.polygon w H :=
  ⟨Const.boot_good, fun _ _ U hδ => ⟨fun _ ne => isGLB_infBound U ne, fun _ _ _ _ hη hη1 hmc hM hΘ =>
    ⟨_, rfl, rfl, rfl, weights_descentWeight _, infBound_properties U hδ (mod_cast hη) (mod_cast hη1) hmc hM hΘ⟩⟩⟩

/-- PAPER. Convention 17.6: the number `B~ ∈ [B, 2B]`, the least power of two `x ≥ B~`, which lies in `[B, 4B]`, and the
last sentence. The second sentence is `Pow2Rule.rules_named`. -/
theorem powersOfTwo :
    (∀ [∀ y : ℚ, HasApp (exp y)] (B : ℝ) [HasApp (log B)], 0 < B → let B' := expWindow (app (log B) 2)
      (B ≤ B' ∧ B' ≤ 2 * B) ∧ @simeq .printed B _ = leastPow2 B' ∧ Near (leastPow2 B') B) ∧
    ∀ x B : ℝ, Near x B → |logb 2 x| ≤ |logb 2 B| + 2 ∧ (1 ≤ B → ∃ n : ℕ, x = n) :=
  ⟨fun B _ pos => ⟨expWindow_mem pos ((app_spec (log B) 2).trans_eq (by norm_num)), rfl,
      Pow2Rule.sound_printed.near B pos⟩,
    fun _ _ near => ⟨Approx.abs_logb_le near, fun one_le =>
      have ⟨n, power⟩ := near.exists_nat one_le
      ⟨2 ^ n, mod_cast power⟩⟩⟩

/-- PAPER. Definition 17.5 and the sentence after it: the text `normalizationText` returns the normalized majorized form
for the least power of two `s' ≥ 4 s`, which is less than `8 s`; the logarithm of the bound grows by at most
`log 8 ≤ 3`. -/
theorem leastNormalization : ∀ (k r : ℕ) (S : NLat (EN k) (Fin r)) c, S.IsMajorized c → S.Orbits →
      ∃ c', (∀ o, (c.normalizationText (S := noInterface) S.T).Out ⊤ o ↔ o = c') ∧
        (c.normalText (S := noInterface) S.T c'.s).Out ⊤ c' ∧ IsLeast {x : ℚ | IsPow2 x ∧ 4 * c.s ≤ x} c'.s ∧
        S.IsMajorized c' ∧ c'.s < 8 * c.s ∧ c'.logBound ≤ c.logBound + log 8 ∧ log 8 ≤ 3 := by
  intro k r S c h orbits
  have : Nonempty (Fin r) := orbits.nonempty
  obtain ⟨pow, le, -⟩ := leastPow2_spec (mul_pos four_pos h.s_pos)
  refine ⟨c.normalization S.T, (c.plain_normalizationText _).out _, ((c.plain_normalText ..).out ..).2 rfl,
    ⟨⟨pow, le⟩, ?_⟩, h.normalization.1, h.normalization_lt, h.logBound_normalization_le, by interval⟩
  rintro x ⟨⟨m, hm⟩, hx⟩
  obtain rfl : x = 2 ^ m := Rat.cast_injective (α := ℝ) (by simp [hm])
  exact zpow_le_zpow_right₀ one_le_two
    ((Int.le_zpow_iff_clog_le one_lt_two (mul_pos four_pos h.s_pos)).1 (by simpa using hx))

/-- PAPER. Lemma 19.2, for `Σ ≠ 0` of full rank in its coordinates. -/
theorem integralSampler :
    ∀ (k : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (M : HermitianLattice (EN k) ι) φ S c eighth, M.Full →
      M.IsIntegralForm φ → TotPos S → ∑ v : Place (EN k), ((S.map v)⁻¹ * φ.map v).trace ≤ 1 / 2 ^ 6 →
      (∀ χ ∈ dualModule M.carrierModule, ∀ x ∈ sharpMod M.carrierModule, ∃ z : ℤ, tr (χ ⬝ᵥ x) = z) ∧
        (∀ f : sharpMod M.carrierModule →+ ℤ, ∃! χ : dualModule M.carrierModule,
          ∀ x : sharpMod M.carrierModule, tr (χ.1 ⬝ᵥ x.1) = f x) ∧
        (∃ (D : ℕ) (e : Fin D → ι → EN k), IsZBasis (sharpMod M.carrierModule) e) ∧
        ∀ D e, IsZBasis (sharpMod M.carrierModule) e → IntegralSamples (D := D) M φ S c eighth e := by
  intro k ι _ _ _ M φ S c eighth _ integral hS trace
  obtain ⟨D₀, e₀, basis₀⟩ := exists_isZBasis (fg_sharpMod M.finitelyGenerated)
  refine ⟨fun _ => mem_dualMod_iff_tr.1, fun f => ?_, ⟨_, _, basis₀⟩, fun D e basis => ?_⟩
  · exact ⟨⟨_, basis₀.ofCoordsOn_mem _⟩, basis₀.tr_ofCoordsOn f, fun χ hχ => Subtype.ext
      (basis₀.trVal_injective ((funext fun j => hχ ⟨_, _⟩).trans (basis₀.trVal_ofCoordsOn _).symm))⟩
  obtain ⟨valid, gram, trace_le⟩ := basis.valid_instOn integral.val integral.totPos hS trace c eighth
  refine ⟨valid, gram, by simpa using basis.card_eq, trace_le, fun v z x hx => ?_⟩
  refine le_trans ?_ ((basis.pr_law_instOn φ hS c eighth
    {χ | ¬‖complexValue (atPlace v (χ - c)) z‖ ^ 2 ≤ x * 2 ^ k * hermitianProduct (S.map v) z}).trans_le
    (dualModLaw_tail integral.val integral.totPos hS trace c v z hx))
  refine PMF.pr_mono _ ?_
  rintro y ⟨χ, -, values, far⟩
  obtain rfl := basis.trVal_injective (values.trans (basis.trVal_ofCoordsOn y).symm)
  simpa only [map_sub] using! far

end QL
