/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartTwo
public import QL.P01.Desk.Host
public import QL.P01.Zero.Trusted.Oracles
public import QLStatement.P01.Lemmas.Descent.Towers
public import QL.P01.Descent.Trial

/-! # Programs with a sampling oracle: from the statements with texts to those of `PaperDefs` -/

public section

namespace QL.P01

open Crypto Common Common.Letter ModuleLattices Part3

/-- The same data. -/
@[expose] def ofGiven (I : QL.SamplingInstance) : SamplingInstance := ⟨I.D, I.b, I.S, I.c, I.eighth⟩

theorem error_eq (I : QL.SamplingInstance) : (ofGiven I).error = I.eps := rfl

theorem isValid_iff {I : QL.SamplingInstance} : (ofGiven I).IsValid ↔ I.Valid ∧ 1 ≤ I.D := by
  rw [SamplingInstance.IsValid, error_eq]
  exact ⟨fun ⟨pos, b, S, trace⟩ => ⟨⟨b, S, trace⟩, pos⟩, fun ⟨⟨b, S, trace⟩, pos⟩ => ⟨pos, b, S, trace⟩⟩

private theorem samples_iff {I : QL.SamplingInstance} (valid : I.Valid) {μ : PMF (Fin I.D → ℤ)} :
    Samples (ofGiven I).gaussian (ofGiven I).error μ.prob ↔ I.Close μ := by
  have share (S) : (ofGiven I).gaussian S = I.law.prob S :=
    (pr_gaussianLaw (gaussSummable_form valid.posDef_S.inv _) S).symm
  simp only [Samples, share]
  exact ⟨fun near => μ.tv_le_of_pr _ fun S => sub_le_iff_le_add'.1 (le_of_abs_le (near.2 S)),
    fun near => ⟨μ.pr_univ, fun S => (μ.abs_pr_sub_le_tv _ S).trans near⟩⟩

theorem samplers_le {c : ℕ} (I : QL.SamplingInstance) : samplingOracles c (ofGiven I) ⊆ samplers c I :=
  Set.image_mono fun _ brief y occurs valid pos => brief (isValid_iff.2 ⟨valid, pos⟩) y occurs

private theorem close_of_zero {I : QL.SamplingInstance} (zero : I.D = 0) (μ : PMF (Fin I.D → ℤ)) : I.Close μ := by
  have : Unique (Fin I.D → ℤ) := zero ▸ inferInstanceAs (Unique (Fin 0 → ℤ))
  have sure (ν : PMF (Fin I.D → ℤ)) y : ν y = 1 :=
    (tsum_eq_single y fun y' ne => absurd (Subsingleton.elim ..) ne).symm.trans ν.tsum_coe
  have same : μ = I.law := PMF.ext fun y => (sure _ y).trans (sure _ y).symm
  rw [QL.SamplingInstance.Close, same, PMF.tv_self, QL.SamplingInstance.eps]
  positivity

theorem gaussians_le {c : ℕ} (I : QL.SamplingInstance) : gaussianOracles c (ofGiven I) ⊆ gaussians c I := by
  refine Set.image_mono fun μ law => ⟨fun valid => ?_, fun y occurs valid pos =>
    (law (isValid_iff.2 ⟨valid, pos⟩)).2 y occurs⟩
  obtain zero | pos := I.D.eq_zero_or_pos
  exacts [close_of_zero zero μ, (samples_iff valid).1 (law (isValid_iff.2 ⟨valid, pos⟩)).1]

variable {L : OracleClass SamplingInstance fun I => Fin I.rank → ℤ} {L' : OracleClass sampSig.Query sampSig.Answer}

theorem kept_given {u u'} {log : List (BitVec (64 * 1) × BitVec (64 * 1))} (le : ∀ I, L (ofGiven I) ⊆ L' I)
    (same : ∀ I, u (ofGiven I) = u' I) (kept : AnswersFit L u log) :
    AnswersFit L' u' log := fun e earlier I last fetch asked => by
  have now := kept e earlier (ofGiven I) last fetch asked
  revert now
  cases bit e.2
  exacts [fun ⟨μ, mem, possible⟩ => ⟨μ, le I mem, possible⟩, fun short => same I ▸ short]

theorem afterEveryHistory {I α : Type} {O : I → Type} [Enc I] [∀ q, Enc (O q)] [Enc α] {F} {x : α} {L : OracleClass I O}
    {u T} (h : VegasByLetters F x L u (.ofReal T)) : AfterEveryHistory F x L u T :=
  fun _ speaks kept _ possible ended => h.after speaks kept possible ended

private theorem solves_of_solves {α β : Type} [Enc α] [Enc β] {F c} {x : α} {good : β → Prop} {D B : ℕ} {T : ℝ}
    (h : SolvesBySamples F c x good D B (.ofReal T)) :
    SolvesByLetters F x (samplingOracles c) (gaussianOracles c) (bitSize · ^ c)
      (fun I => I.IsValid ∧ I.rank ≤ D ∧ bitSize I ≤ B) good (.ofReal T) where
  classical := h.classical
  sure := h.sure.imp fun _ sure 𝒪 T m r hr ⟨u, kept⟩ =>
    (sure 𝒪 T m r hr ⟨u, kept_given samplers_le (fun _ => rfl) kept⟩).imp_left fun asked e earlier last fetch =>
      have ⟨I, ⟨valid, pos, dim, short⟩, spelt⟩ := asked e earlier last fetch
      ⟨ofGiven I, ⟨isValid_iff.2 ⟨valid, pos⟩, dim, short⟩, spelt⟩
  steps K speaks kept := h.steps K
    ⟨fun t possible => (speaks.1 t possible).imp fun _ => kept_given gaussians_le fun _ => rfl,
      fun t I now => (speaks.2 t (ofGiven I) now).imp_right fun ⟨μ, mem, law⟩ => ⟨μ, gaussians_le I mem, law⟩⟩
    fun t possible => kept_given gaussians_le (fun _ => rfl) (kept t possible)

theorem composes_of_solves {α β : Type} [Enc α] [Enc β] {F c} {x : α} {good : β → Prop} {D B : ℕ} {T : ℝ}
    (h : SolvesBySamples F c x good D B (.ofReal T)) : ComposesWithSamplingOracle F c x good D B T :=
  ⟨solves_of_solves h, afterEveryHistory (solves_of_solves h).steps⟩

/-- An answer that has ended has the length of what was fetched. -/
private theorem fit_samplingOracles {c : ℕ} {log : List (BitVec 64 × BitVec 64)}
    (kept : AnswersFit (fun I : SamplingInstance => .range (PMF.map (some : (Fin I.rank → ℤ) → _))) (bitSize · ^ c)
      log) : ∃ u, AnswersFit (samplingOracles c) (fun _ => u) log := by
  have short (l : List (BitVec 64 × BitVec 64)) : (pending l).2.length ≤ l.length := by
    induction l with
    | nil => rfl
    | cons e l ih => rw [pending]; cases bit e.1 <;> cases bit e.2 <;> simp [ih]
  refine ⟨log.length, fun e earlier I last fetch asked => ?_⟩
  have now := kept e earlier I last fetch asked
  revert now
  cases bit e.2
  swap
  · exact fun _ => (short earlier).trans_lt last.length_le
  rintro ⟨_, ⟨μ, rfl⟩, drawn⟩
  obtain ⟨y, -, spelt⟩ := (PMF.mem_support_map_iff ..).1 drawn
  refine ⟨_, ⟨.pure y, fun _ z same => ?_, rfl⟩, by simp [← spelt]⟩
  obtain rfl := (PMF.mem_support_pure_iff ..).1 same
  have bits : bitsOf z = (pending earlier).2 := by
    unfold Letter.read at spelt
    split at spelt <;> cases spelt
    exact Exists.choose_spec ‹_›
  rw [show bitSize z = (pending earlier).2.length from congrArg _ bits]
  obtain _ | ⟨e', rest⟩ := earlier
  · exact Nat.zero_le _
  have before := kept e' rest I ((List.suffix_cons ..).trans last)
  rw [pending] at asked ⊢
  revert asked before
  cases bit e'.1 <;> cases bit e'.2 <;> simp +contextual

theorem ComposesWithSamplingOracle.alone {α β : Type} [Enc α] [Enc β] {F c} {x : α} {good : β → Prop} {D B : ℕ} {T : ℝ}
    (h : ComposesWithSamplingOracle F c x good D B T) : WithSamplingOracle F c x good D B T :=
  ⟨h.1.classical, h.1.sure.imp fun b sure 𝒪 T r hr kept =>
    (sure 𝒪 T b r hr (fit_samplingOracles kept)).imp_right fun ends halted =>
    have ⟨y, fine, short, spelt⟩ := (ends halted).2; ⟨y, fine, spelt short⟩, fun K good =>
    have vegas := h.1.steps K good.1 good.2; ⟨vegas.terminates, vegas.steps⟩⟩

theorem withSamplingOracle_of_solves {α β : Type} [Enc α] [Enc β] {F c} {x : α} {good : β → Prop} {D B : ℕ} {T : ℝ}
    (h : SolvesBySamples F c x good D B (.ofReal T)) : WithSamplingOracle F c x good D B T :=
  (composes_of_solves h).alone

theorem statement_afterEveryHistory : Statement_afterEveryHistory :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ h => afterEveryHistory fun K speaks kept =>
    have vegas := h.steps K ⟨speaks, kept⟩; ⟨vegas.1, vegas.2⟩, fun _ _ _ _ _ _ => conditionallyOnHistory⟩

/-- A program that executes a text whose outputs have fewer than `w` bits, for every sampling oracle. -/
theorem _root_.QL.Part3.Samples.withSamplingOracle {α β : Type} [Enc α] [Enc β] {F c} {x : α}
    {t : Alg SamplingAndCoins β} {good : β → Prop} {D B w : ℕ} {T : ℝ} (h : Part3.Samples F c x t good D B T)
    (short : t.Sure ((IsBrief c).add ⊤) (bitSize · < w)) : WithSamplingOracle F c x good D B T := by
  have spoken_sure q :
      (spoken q).Sure (Letter.possible (samplers c)) (((IsBrief c).add ⊤ : AllowedAnswers SamplingAndCoins) q) := by
    obtain I | n := q
    · rintro _ ⟨_, ⟨_, ⟨μ, mem, rfl⟩, drawn⟩, rfl⟩
      obtain ⟨y, occurs, rfl⟩ := (PMF.mem_support_map_iff ..).1 drawn
      exact mem y occurs
    · exact fun _ _ => trivial
  have solves : SolvesBySamples F c x (fun y => good y ∧ bitSize y < w) D B (.ofReal T) := by
    refine .of_text h.classical h.executes h.begun (Alg.Asks.subst_asked (fun q _ => spoken_sure q) ?_)
      ((h.outputs.of_top.and short).subst_asked fun q _ => spoken_sure q) h.steps fun _ => And.right
    rintro (I | n) asked
    exacts [.bind (.ask (h.calls _ asked)) fun _ _ => .pure, .ask trivial]
  exact withSamplingOracle_of_solves { solves with
    sure := solves.sure.imp fun _ sure 𝒪 T m r hr kept => (sure 𝒪 T m r hr kept).imp_right fun ends halted =>
      (ends halted).imp_right fun ⟨y, good, rest⟩ => ⟨y, good.1, rest⟩ }

/-- For `c ≥ 5` there is a Gaussian sampling oracle. -/
theorem exists_gaussianOracle {c : ℕ} (large : 5 ≤ c) :
    ∃ K : AnswerLaw (64 * 1), AnswersByLetters K (gaussianOracles c) ∧
    ∀ t, K.law.chance t ≠ 0 → AnswersFit (gaussianOracles c) (bitSize · ^ c) t.base.log := by
  obtain ⟨K, speaks, kept⟩ := gaussianExists.2 c large
  let given (I : SamplingInstance) : QL.SamplingInstance := ⟨I.rank, I.gram, I.form, I.center, I.eighth⟩
  have le (I) : gaussians c (given I) ⊆ gaussianOracles c I := Set.image_mono fun μ law valid =>
    have ⟨valid, pos⟩ := (isValid_iff (I := given I)).1 valid
    ⟨(samples_iff valid).2 (law.1 valid), fun y occurs => law.2 y occurs valid pos⟩
  have keeps {u u' log} (same : ∀ I, u' (given I) = u I) (h : AnswersFit (gaussians c) u' log) :
      AnswersFit (gaussianOracles c) u log := fun e earlier I last fetch asked => by
    have now := h e earlier (given I) last fetch asked
    revert now
    cases bit e.2
    exacts [fun ⟨μ, mem, possible⟩ => ⟨μ, le I mem, possible⟩, fun short => same I ▸ short]
  exact ⟨K, ⟨fun t possible => (speaks.1 t possible).imp fun _ => keeps fun _ => rfl, fun t I now =>
    (speaks.2 t (given I) now).imp_right fun ⟨μ, mem, law⟩ => ⟨μ, le I mem, law⟩⟩,
    fun t possible => keeps (fun _ => rfl) (kept t possible)⟩

theorem gaussianOraclesExist : GaussianOraclesExist := fun _ => exists_gaussianOracle

end QL.P01
