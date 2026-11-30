/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Lemmas.Peel.Induction
public import QL.Text.Alg.Law.Chance
import QL.P02.PartTwo.Texts
import QL.P02.Cut.Alg
import QL.P03.Peel.Chain
import QL.P03.Peel.Profile
import QL.P03.Sivp.Hsvp
public import QL.P03.Peel.Rare
import QL.P03.Peel.TransferClose

/-! # Paper 3, Sections 17 and 18: the inner lemmas on Peel and on Algorithm 18.2 -/

public section

namespace QL.P03

open MeasureTheory P02 Euclid Real
open scoped ENNReal

variable {n : ℕ} {S : Interface} {α : Type} {g g' ĝ : ℚ} {A H : EReal} {ℛ : Common.RandomFunction TransQ TransA}
  {ν : PMF (QMat n)}

/-! ## Section 17 -/

private theorem Desk.Sound.profiled {F V K : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [Enc V] [Enc K] {n : ℕ} {d : Desk F V K} {P : PeelPar n} {X g t ε η γ}
    (hd : d.Sound n X g) (hP : P.Valid) (hρ : d.Near P t ε η X) (tol : Tol P ε η γ) (ht : P.w ≤ t) :
    d.Profiled P t X := by
  intro _ _ _ signs _ _ out
  have ends := (hd.run_sure (R := ⊤) hP (fun _ _ _ _ _ _ => trivial) _ out _ rfl).1
  exact ⟨_, hd.out_lifts .., (hd.lifts ends.inv.held ends.basis).1,
    fun _ low high => hd.profile hP hρ tol ht ⟨low, high⟩ signs _ out _ rfl⟩

/-- The numbers under the rules, for `t₊ ≥ w`. -/
private theorem near_rules [PeelReals] [∀ h k, (smithTask h k).Method] {P : PeelPar n} {W T : ℚ} (hP : P.Valid)
    (hW : 0 < W) (le : W ≤ T) (hw : P.w = logb 2 W / 2) :
    P.w ≤ logb 2 T / 2 ∧ ∀ {Θ B : List (QVec n)}, Indep Θ → Θ.length = n →
      (Desk.rat (ratRules P.nb W T Θ) Θ B).Near P (logb 2 T / 2) (epsB n) (2⁻¹ ^ (5 * n)) (latL Θ) := by
  refine ⟨?_, fun hΘ len => near_ratRules (by have := hP.ranks; omega) hP.le hW (hW.trans_le le) hΘ len hw⟩
  rw [hw]
  gcongr
  norm_num

/-- PAPER. P03 Lemma 17.10. -/
theorem peelProfile : PeelProfile := by
  intro methods _
  let := methods.peel
  let := methods.smith
  refine fun n P hP => ⟨fun F _ _ _ _ X B t hB ht => ?_, fun Θ B hΘ len hB => ⟨fun t ht => ?_, ?_⟩⟩
  · have sound := Desk.sound_ideal (P := P) (t := t) hB
    exact sound.profiled hP (sound.near_ideal rfl) (.ideal P) ht
  · have sound := sound_rat (ρ := .ideal P t (latL Θ) toSpace) hΘ len hB
    exact sound.profiled hP (sound.near_ideal rfl) (.ideal P) ht
  · intro W T hW le hw
    obtain ⟨ht, near⟩ := near_rules hP hW le hw
    exact (sound_rat hΘ len hB).profiled hP (near hΘ len) (.rules P) ht

/-- Fair bits and the algorithm `ℛ`. -/
private noncomputable abbrev laws (ℛ : Common.RandomFunction TransQ TransA) : Laws TransAsk := .one (besideBits ℛ)

private theorem SolvesSivpWith.prob_le {𝒜 γ r₁} (h : SolvesSivpWith ℛ 𝒜 γ r₁) (r M) (pos : 1 ≤ r) (le : r ≤ r₁)
    (basis : Common.HasIndependentColumns M) : (∃ μ, (𝒜 r M).Dist (laws ℛ) μ) ∧
      (𝒜 r M).prob (laws ℛ) (fun o => ¬∃ v ∈ o, (Common.SIVP r γ).IsSolution M v) ≤ 2⁻¹ ^ r := by
  obtain ⟨law, distributed, wins⟩ := h r M pos le basis
  have dist := distributed.dist
  refine ⟨⟨law, dist⟩, ?_⟩
  rw [dist.prob, ← ofReal_inv_two_pow]
  exact ENNReal.ofReal_le_ofReal ((law.pr_compl _).trans_le (sub_le_comm.1 wins))

/-- Lemma 17.12 for the law of `Θ`. -/
private theorem peelFailure_le {K : Type} [Enc K] {A : ∀ q, PMF (S.Answer q)} {L : Laws S} {P : PeelPar n} {t ε η γ : ℝ}
    {d : List (QVec n) → List (QVec n) → Desk (Vec (Fin n)) (QVec n) K} {u} (hP : P.Valid) (hν : End.Perturbed ν)
    (ht : P.w ≤ t) (hL : ∀ q, A q ∈ L q)
    (ready : ∀ Θ B, Indep Θ → Θ.length = n → IsBasis (fam B) (latL Θ) → maxGramSchmidtNorm (fam B) ≤
      P.input t ε (latL Θ) → (d Θ B).Ready u P L t ε η γ (latL Θ) (P.input t ε (latL Θ))) :
    peelFailure A ν P t ε d u ≤ .ofReal (6 * 0.74 ^ rstar P.nb) := by
  obtain ⟨Ω, _, Q, Y, U, Θ, hΘ, law⟩ := hν.exists_variables (by have := hP.ranks; omega)
  have rare := lintegral_run_le hP ht hΘ (d := fun ω => d (cols (Θ ω)))
    (I := fun ω B => IsBasis (fam B) (latL (cols (Θ ω))) ∧ maxGramSchmidtNorm (fam B) ≤ P.input t ε (latL (cols (Θ ω))))
    fun ω B hB => ready _ B (hΘ.basis ω).indep List.length_ofFn hB.1 hB.2
  refine le_trans ?_ ((hΘ.lintegral_eq_tsum law fun M => ⨆ (B) (_ : IsBasis (fam B) (latL (cols M)) ∧
    maxGramSchmidtNorm (fam B) ≤ P.input t ε (latL (cols M))),
      ((d (cols M) B).runFrom u P []).prob L ((d (cols M) B).Fails P)).ge.trans rare)
  exact ENNReal.tsum_le_tsum fun M => mul_le_mul_right (iSup₂_mono fun _ _ => Alg.ofReal_chance_le fun _ => hL) _

/-- PAPER. P03 Lemma 17.12. -/
theorem peelRarelyFails : PeelRarelyFails := by
  intro methods _
  let := methods.peel
  let := methods.draw
  let := methods.smith
  refine fun n P ν ℛ hP hν => ⟨fun 𝒜 t h𝒜 ht => ?_, fun 𝒜 W T h𝒜 hW le hw => ?_⟩
  · refine peelFailure_le (L := (laws ℛ).add (.one (idealAnswers 𝒜))) hP hν ht (fun | .inl _ | .inr _ => rfl)
      fun Θ B hΘ len hB short => ready_ideal hP hΘ len hB ?_ (good_idealSubs h𝒜 ..)
    simpa [PeelPar.input] using short
  · obtain ⟨ht, near⟩ := near_rules hP hW le hw
    exact peelFailure_le (L := laws ℛ) hP hν ht (fun _ => rfl) fun Θ B hΘ len hB short =>
      ⟨⟨hP, (sound_rat hΘ len hB).mono short, near hΘ len⟩, .rules P,
        good_rules hP hW hw (fun _ => .ask rfl) h𝒜.prob_le ..⟩

/-! ## Appendix B -/

private theorem outLaw_eq (K : ∀ q, PMF (S.Answer q)) : outLaw K = lawUnder (.one K) := by
  funext α _ t
  unfold outLaw
  split_ifs with distributed
  · exact distributed.choose_spec.dist.law_eq.symm
  · have lawless : ¬t.Lawful (.one K) := fun ⟨μ, dist⟩ => distributed ⟨μ, dist.distributed⟩
    rw [lawUnder, Alg.law, dite_eq_right lawless]

/-- PAPER. P03 Proposition B.4. -/
theorem peelCoupling : PeelCoupling := by
  intro methods
  let := methods.peel
  let := methods.draw
  let := methods.smith
  refine fun n P ℛ 𝒜 W W' Y T Θ B hP h𝒜 hW le hw hY rank near hΘ hB => ?_
  have len : Θ.length = n := by
    obtain ⟨f, close, -⟩ := exists_biLip_act (Y := Y) (by have := hP.ranks; omega) near
    rw [← hΘ.latticeRank_eq, (close.norms hY (epsB_pos n).le).1, rank]
  have same : latL Θ = linearImage T.lin Y := hΘ.spannedLattice_eq
  have basis : IsBasis (fam (B.getD Θ)) (latL Θ) := by
    obtain _ | b := B
    exacts [same ▸ hΘ, same ▸ (hB b rfl).1]
  have short (given : B.isSome) : maxGramSchmidtNorm (fam (B.getD Θ)) ≤ P.input (logb 2 W' / 2) (epsB n) (latL Θ) := by
    obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.1 given
    exact same ▸ (hB b rfl).2
  have ready : (Desk.rat (ratRules P.nb W W' Θ) Θ (B.getD Θ)).Ready (ratSubs 𝒜 W) P (laws ℛ) _ _ _ _ (latL Θ) _ :=
    ⟨⟨hP, sound_rat hΘ.indep len basis, (near_rules hP hW le hw).2 hΘ.indep len⟩, .rules P,
      good_rules hP hW hw (fun _ => .ask rfl) h𝒜.prob_le ..⟩
  rw [outLaw_eq, ← same]
  simp only [← RandStrategy.law_eq_markov]
  refine ⟨fun given A => Alg.chance_le (L := laws ℛ) (fun _ _ => rfl) (PMF.pr_nonneg ..) ?_,
    ready.tv_peelTraj_le short, peel_coupling ready hY rank near same short⟩
  rw [given, PMF.ofReal_pr]
  exact ready.prob_hist_le (short given) A

/-! ## Section 18 -/

/-- The price of a call is one or zero. -/
private abbrev price (c : S.Query → Bool) (q : S.Query) : ℝ≥0∞ := if c q then 1 else 0

private theorem callsAtMost {t : Alg S α} {c : S.Query → Bool} {N : ℕ} (h : t.wp ((Laws.on ⊤).fn (price c)) 0 0 ≤ N) :
    CallsAtMost t c N := by
  intro O k x hx
  have count (l : History S) : (l.countP (c ·.1) : ℝ≥0∞) = (l.map fun e => price c e.1).sum := by
    induction l with
    | nil => simp
    | cons e l ih => cases he : c e.1 <;> simp [price, he, ih, add_comm]
  have cost := Alg.cost_le_wp (ans := ⊤) (fun _ _ _ _ => trivial) (price c) 0 0 hx
  refine Nat.cast_le (α := ℝ≥0∞).1 ((count _).trans_le ((le_self_add.trans le_self_add).trans (cost.trans ?_)))
  simpa using h

/-- A text that asks the first oracle only contains no call of the second. -/
private theorem wp_inl_le {S' : Interface} (t : Alg S α) :
    (t.inl (S' := S')).wp ((Laws.on ⊤).fn (price Sum.isRight)) 0 0 ≤ 0 := by
  rw [Alg.wp_inl]
  exact (Alg.wp_zero (L := .on ⊤)).le

private theorem EitherLevels.levels {Θ : List (QVec n)} {T} (h : EitherLevels g g' ĝ Θ T) (hg : 1 ≤ g) (hg' : 1 ≤ g')
    (hΘ : Indep Θ) : Levels g g' ĝ g' (normalizedDet (latL Θ)) T := by
  obtain ⟨rfl, ideal⟩ | ⟨rfl, rfl⟩ := h
  exacts [levels_ideal hg hg' hΘ.isLat ideal, levels_levelT hg hg' hΘ]

/-- PAPER. Rank `n ≥ 16`. P03 Lemma 18.3. A round begins with a run of `𝒫`; for the count of the rounds this run is a
call. -/
theorem hermiteOutput : ∀ n ≥ 16, ∀ g g' : ℚ, 1 ≤ g → 1 ≤ g' →
    (∀ (S : Interface) (R : List (QVec n) → ℚ → Alg S (Option (TransOut n))) j (Θ : QMat n) ĝ T,
      Common.HasIndependentColumns Θ → EitherLevels g g' ĝ (cols Θ) T →
      (∀ P ans a, (hermite R g g' ĝ g' j P T (cols Θ)).Out ans (some a) →
        ∃ p ∈ a.vectors, IsHsvpPm (1.01 * 2 ^ astar g g') (latL (cols Θ)) p) ∧
      let S' := S ⊞ .fn (List (QVec n) × ℕ) fun _ => Option (List (QVec n))
      CallsAtMost (hermite (S := S') (fun B T => (R B T).inl) g g' ĝ g' j (fun B i => .ask (S := S') (.inr (B, i))) T
        (cols Θ)) Sum.isRight n) ∧
    ∀ ν : PMF (QMat n), End.Perturbed ν →
      ν.prob {Θ | 2 ^ (astar g g' + rounds n g g') * normalizedDet (latL (cols Θ)) <
        maxGramSchmidtNorm (fam (lll (cols Θ)))} ≤ 2⁻¹ ^ n := by
  refine fun n hn g g' hg hg' => ⟨fun S R j Θ ĝ T basis either => ?_, fun ν hν => ?_⟩
  · have indep : Indep (cols Θ) := indep_cols.2 basis
    have levels := either.levels hg hg' indep
    refine ⟨fun P ans a out => hermite_sure indep List.length_ofFn (by omega) levels _ out a rfl, ?_⟩
    refine callsAtMost ((hermite_wp (x := 1) (y := 0) indep hg hg' levels (fun B i _ => Alg.wp_ask_le ..)
      fun B T => wp_inl_le _).trans_eq (by simp))
  · obtain ⟨Ω, _, Q, Y, U, Θ, hΘ, law⟩ := hν.exists_variables (by omega)
    set long := {M : QMat n | 2 ^ (astar g g' + rounds n g g') * normalizedDet (latL (cols M)) <
      maxGramSchmidtNorm (fam (lll (cols M)))}
    have measurable : MeasurableSet (Θ ⁻¹' long) := (hΘ.measurable_comp (· ∈ long)).setOf
    have same : ν.toOuterMeasure long = Q (Θ ⁻¹' long) := by
      rw [← lintegral_indicator_one measurable, PMF.toOuterMeasure_apply]
      refine .trans (tsum_congr fun M => ?_) (hΘ.lintegral_eq_tsum law (long.indicator 1)).symm
      by_cases mem : M ∈ long <;> simp [mem]
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), PMF.ofReal_pr, ofReal_inv_two_pow, same]
    exact measure_gsMax_lll_le hΘ hn hg hg'

theorem meanBot_eq (K : ∀ q, PMF (S.Answer q)) (t : QMat n → Alg S (Option α)) :
    meanBot K ν t = ∑' Θ, ν Θ * (t Θ).prob (.one K) (· = none) := by
  simp only [meanBot, Alg.chance_fresh, ENNReal.ofReal_toReal (Alg.prob_le_one.trans_lt ENNReal.one_lt_top).ne,
    Set.mem_singleton_iff]

/-- The bound for the mean over the random variables is a bound for the mean over the law of `Θ`. -/
private theorem meanBot_le {K : ∀ q, PMF (S.Answer q)} {L : Laws S} {t : QMat n → Alg S (Option α)} {c : ℝ≥0∞}
    (h : LevelSetting g g' A H ℛ ν) (hL : ∀ q, K q ∈ L q)
    (mean : ∀ (Ω : Type) [MeasurableSpace Ω] (Q : Measure Ω) Y U (Θ : Ω → QMat n),
      Haar.Perturbed Q Y U Θ → ∫⁻ ω, (t (Θ ω)).prob L (· = none) ∂Q ≤ c) : meanBot K ν t ≤ c := by
  obtain ⟨Ω, _, Q, Y, U, Θ, hΘ, law⟩ := h.input.exists_variables (by have := h.rank; omega)
  refine le_trans ?_ ((hΘ.lintegral_eq_tsum law fun M => (t M).prob L (· = none)).ge.trans (mean Ω Q Y U Θ hΘ))
  exact ENNReal.tsum_le_tsum fun M => mul_le_mul_right (Alg.ofReal_chance_le fun _ => hL) _

/-- PAPER. P03 Proposition 18.4 (a), with `j = 2 n`, as printed and under the rules of Appendix B.3. It bounds the
probability of the output `⊥`. -/
theorem hermiteSucceeds_base (h : LevelSetting g g' A H ℛ ν) (fit : BaseFit n g A H) :
    (∀ T : QMat n → ℕ → ℚ, (∀ Θ, Common.HasIndependentColumns Θ → IdealLevels g g' (latL (cols Θ)) (T Θ)) →
      meanBot (besideBits ℛ) ν
      (fun Θ => hermite transDirect g g' g g' (2 * n) trivialP (T Θ) (cols Θ)) ≤ .ofReal 0.01) ∧
    meanBot (besideBits ℛ) ν (fun Θ => hermite (transVia (5 * n)) g g' (slack * g) g' (2 * n) trivialP
      (levelT g g' (cols Θ)) (cols Θ)) ≤ .ofReal 0.01 := by
  refine ⟨fun T hT => meanBot_le (L := laws ℛ) h (fun _ => rfl) fun Ω _ Q Y U Θ hΘ => ?_,
    meanBot_le (L := laws ℛ) h (fun _ => rfl) fun Ω _ Q Y U Θ hΘ => ?_⟩
  · exact level_base hΘ h.rank le_rfl h.g_ge h.g'_ge (transfers_direct (fun _ => rfl) h.transfers rfl)
      (fun M hM => levels_ideal h.g_ge h.g'_ge hM.isLat (hT M (indep_cols.1 hM))) fit.1 fit.2
  · exact level_base hΘ h.rank le_rfl h.g_ge h.g'_ge (transfers_slack (fun _ => rfl) h.transfers h.g_ge h.rank rfl)
      (T := fun M => levelT g g' (cols M)) (fun M => levels_levelT h.g_ge h.g'_ge) fit.1 fit.2

/-- PAPER. P03 Proposition 18.4 (b), with `j = 2 n`; in the round with `a = a_* + i` we have `t₊ = a + G = w + i`. -/
theorem hermiteSucceeds_step [∀ h k, (smithTask h k).Method] [Enc ℝ] {T : QMat n → ℕ → ℚ} {P : PeelPar n} {𝒜}
    (h : LevelSetting g g' A H ℛ ν) (hT : ∀ Θ, Common.HasIndependentColumns Θ → IdealLevels g g' (latL (cols Θ)) (T Θ))
    (hP : P.Valid) (h𝒜 : SolvesSivp 𝒜 P.γ P.r₁) (fit : Fit P g g' A H) :
    let alg (Θ : QMat n) := hermite (fun B T => (transDirect B T).inl) g g' g g' (2 * n)
      (fun B i => (idealDesk P (P.w + i) (cols Θ) B).peel (idealSubs _ n) P) (T Θ) (cols Θ)
    meanBot (S := TransAsk ⊞ idealSig n) (Sum.rec (besideBits ℛ) (idealAnswers 𝒜)) ν alg ≤ .ofReal 0.01 ∧
      ∀ Θ, Common.HasIndependentColumns Θ → CallsAtMost (alg Θ) isSivpCall (n ^ 2) := by
  have transfers : Transfers (laws ℛ) (transDirect (n := n)) g g' A H (· = n) :=
    transfers_direct (fun _ => rfl) h.transfers rfl
  have levels (M) (hM : Indep (cols M)) : Levels g g' g g' (normalizedDet (latL (cols M))) (T M) :=
    levels_ideal h.g_ge h.g'_ge hM.isLat (hT M (indep_cols.1 hM))
  constructor
  · refine meanBot_le (L := (laws ℛ).add (.one (idealAnswers 𝒜))) h (fun | .inl _ | .inr _ => rfl)
      fun Ω _ Q Y U Θ hΘ => ?_
    refine level_step (ρ := fun M i => .ideal P (P.w + i) (latL (cols M)) toSpace) hΘ hP le_rfl h.g_ge h.g'_ge
      (fun B T a b c d e => Alg.prob_inl.trans_le (transfers B T a b c d e)) levels fit (.ideal P)
      fun M B i hM _ _ => ⟨?_, good_idealSubs h𝒜 ..⟩
    exact Desk.near_ideal rfl hM.isLat (hM.rk_latL.trans List.length_ofFn) fun _ ς held =>
      isBasis_sideBasis hM List.length_ofFn held ς
  · intro Θ basis
    have indep : Indep (cols Θ) := indep_cols.2 basis
    refine callsAtMost ((level_step_wp (y := 1) (z := 0) hP indep List.length_ofFn h.g_ge h.g'_ge (levels Θ indep)
      (fun _ _ => Alg.wp_ask_le ..) (fun _ _ => Alg.wp_ask_le ..) (fun _ => Alg.wp_ask_le ..)
      fun _ _ _ _ => Alg.wp_ask_le ..).trans ?_)
    simp [sq]

/-- PAPER. P03 Proposition 18.4 (b) under the rules of Appendix B.3. -/
theorem peelLevelByRules : PeelLevelByRules := by
  intro methods
  let := methods.peel
  let := methods.draw
  let := methods.smith
  refine fun n P W g g' A H ℛ ν h hP hW hw fit => ⟨fun 𝒜 h𝒜 => ?_, fun Θ basis => ?_⟩
  · exact meanBot_le (L := laws ℛ) h (fun _ => rfl) fun Ω _ Q Y U Θ hΘ =>
      level_step_rules hP hW hw (fun _ => .ask rfl) h𝒜.prob_le hΘ le_rfl h.g_ge h.g'_ge
        (transfers_slack (fun _ => rfl) h.transfers h.g_ge h.rank rfl) fit
  have indep : Indep (cols Θ) := indep_cols.2 basis
  have coins {β : Type} (t : Alg coinSig β) := (Alg.wp_subst_le_on (t := t) (ans := ⊤) (T := 0) (Alg.good_on ..)
    (fun _ _ _ _ => trivial) (fun m _ => wp_inl_le (S' := .fn (Σ r, QMat r) fun q => Option (Fin q.1 → QVec q.1))
      (Common.toss (I := TransQ) (O := TransA) m)) 0).trans Alg.wp_zero.le
  refine callsAtMost ((level_step_wp (y := 1) (z := 0) hP indep List.length_ofFn h.g_ge h.g'_ge
    (levels_levelT h.g_ge h.g'_ge indep) (fun _ _ => wp_inl_le _) (fun _ _ => coins _) (fun _ => coins _)
    fun C hC _ _ => (always_cholText hC.posDef).wp_laws.trans_le (Alg.wp_ask_le ..)).trans ?_)
  simp [sq]

end QL.P03
