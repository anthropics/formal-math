/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Long.Closings.Written
import QL.Host.Rounds.Stretches
import QL.Machine.Runs.Halting
import QL.Close.Format.Marks

/-! # Las Vegas programs and single circuits on written inputs -/

public section

namespace QL.Program

open Crypto Machine Alg Long
open scoped Function

theorem VegasGiven.mono {P} {α β : Type} [Enc α] [Enc β] {x : α} {N q N' q'} {good good' : β → Prop}
    (h : VegasGiven P x N q good) (time : ∀ b ≥ 64, bitSize x < b → N b ≤ N' b)
    (qubits : ∀ b ≥ 64, bitSize x < b → q b ≤ q' b) (imp : ∀ y, good y → good' y := by exact fun _ => id) :
    VegasGiven P x N' q' good' :=
  OnWritten.mono h fun κ _ pos long => .imp_right <| .imp fun _ vegas =>
    vegas.mono (time _ (by omega) long) (qubits _ (by omega) long) fun _ => .imp fun y => .imp_left (imp y)

theorem VegasRuns.mono {P books key} {α β : Type} [Enc α] [Enc β] {x : α} {S : Interface} {R kind} {t : Alg S β} {N N'}
    {good good' : β → Prop} (h : VegasRuns P books key x R kind t N good) (le : ∀ b ≥ 64, bitSize x < b → N b ≤ N' b)
    (imp : ∀ y, good y → good' y := by exact fun _ => id) : VegasRuns P books key x R kind t N' good' :=
  ⟨OnWritten.mono h.1 fun κ _ pos long => .imp_right (·.mono (le _ (by omega) long)), h.2.mono le le imp⟩

theorem CircuitGiven.mono {P plans} {α β : Type} [Enc α] [Enc β] {x : α} {𝓕 𝓕' : Set (InputTrial β)}
    {N q N' q' Φ Φ'} (h : CircuitGiven P plans x 𝓕 N q Φ) (sub : 𝓕 ⊆ 𝓕') (time : ∀ b ≥ 64, bitSize x < b → N b ≤ N' b)
    (qubits : ∀ b ≥ 64, bitSize x < b → q b ≤ q' b) (imp : ∀ μ, Φ μ → Φ' μ) : CircuitGiven P plans x 𝓕' N' q' Φ' :=
  OnWritten.mono h fun κ _ pos long => .imp (.imp fun _ => .imp_left (@sub _))
    (·.mono (time _ (by omega) long) (qubits _ (by omega) long) imp)

theorem CircuitGiven.imp {P plans} {α β : Type} [Enc α] [Enc β] {x : α} {𝓕 𝓕' : Set (InputTrial β)} {N q Φ Φ'}
    (h : CircuitGiven P plans x 𝓕 N q Φ) (sub : 𝓕 ⊆ 𝓕') (imp : ∀ μ, Φ μ → Φ' μ) : CircuitGiven P plans x 𝓕' N q Φ' :=
  h.mono sub (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) imp

theorem ReturnsAfter.mono {P} {α₀ α β : Type} [Enc α₀] [Enc α] [Enc β] {x₀ : α₀} {x : α} {N q N' q'}
    {Φ Φ' : PMF (Option β) → Prop} (h : ReturnsAfter P x₀ x N q Φ) (time : ∀ b ≥ 64, bitSize x₀ < b → N b ≤ N' b)
    (qubits : ∀ b ≥ 64, bitSize x₀ < b → q b ≤ q' b) (imp : ∀ μ, Φ μ → Φ' μ) : ReturnsAfter P x₀ x N' q' Φ' :=
  fun κ₀ long κ few input given =>
    (h κ₀ long κ few input given).mono (time _ (by omega) long) (qubits _ (by omega) long) imp

theorem ReturnsAfter.imp {P} {α₀ α β : Type} [Enc α₀] [Enc α] [Enc β] {x₀ : α₀} {x : α} {N q}
    {Φ Φ' : PMF (Option β) → Prop} (h : ReturnsAfter P x₀ x N q Φ) (imp : ∀ μ, Φ μ → Φ' μ) :
    ReturnsAfter P x₀ x N q Φ' :=
  h.mono (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) imp

/-- Short data need not be counted: with `β = 64 κ₀`, the input has at most `3 β + 2 β^e ≤ β^(e + 2)` bits. -/
theorem ReturnsGiven.after {P} {α₀ α β : Type} [Enc α₀] [Enc α] [Enc β] {x₀ : α₀} {x : α} {S : ℝ} {C C' e : ℕ}
    {Φ : PMF (Option β) → Prop} (h : ReturnsGiven P x (S * · ^ C) (S * · ^ C) Φ) (nonneg : 0 ≤ S)
    (short : leafCount x ≤ leafCount x₀ + (leafCount x₀ + 2) ^ e) (le : C * (e + 2) ≤ C') :
    ReturnsAfter P x₀ x (S * · ^ C') (S * · ^ C') Φ := fun κ₀ long κ few input given => by
  have before : bitSize x₀ + 1 = _ := length_bitsOf x₀
  have after : bitSize x + 1 = _ := length_bitsOf x
  have data : (leafCount x₀ + 2) ^ e ≤ (64 * κ₀) ^ e := Nat.pow_le_pow_left (by omega) e
  have pos : 0 < (64 * κ₀) ^ e := Nat.pow_pos (by omega)
  have room : 3 * (64 * κ₀) + 2 * (64 * κ₀) ^ e ≤ (64 * κ₀) ^ (e + 2) := by
    have square : 3 * (64 * κ₀) + 2 ≤ (64 * κ₀) ^ 2 := by nlinarith [show 0 < κ₀ by omega]
    rw [pow_add]
    nlinarith [Nat.mul_le_mul_left ((64 * κ₀) ^ e) square]
  have words : 64 * κ ≤ (64 * κ₀) ^ (e + 2) := le_trans (by omega) room
  have time : S * ((64 * κ : ℕ) : ℝ) ^ C ≤ S * ((64 * κ₀ : ℕ) : ℝ) ^ C' :=
    mul_le_mul_of_nonneg_left (mod_cast (Nat.pow_le_pow_left words C).trans
      ((pow_mul' (64 * κ₀) C (e + 2)).ge.trans (Nat.pow_le_pow_right (by omega) le))) nonneg
  exact (h _ input given).mono time time fun _ => id

theorem Samples.mono {α β Y : Type} [Enc α] [Enc β] {x : α} {e e'} {f : β → Y} {D ε μ} (h : Samples x e f D ε μ)
    (le : e ≤ e') : Samples x e' f D ε μ :=
  ⟨h.1.trans (μ.pr_mono fun _ => .imp fun _ => .imp_right (·.trans (Nat.pow_le_pow_right (by omega) le))), h.2⟩

theorem succeeds_map {β : Type} {ν : PMF β} {good : β → Prop} {p : ℝ} :
    Succeeds good p (ν.map some) ↔ p ≤ ν.prob {y | good y} := by simp [Succeeds, PMF.pr_map]

theorem oneSided_map {β : Type} {ν : PMF β} {ok good : β → Prop} {ε : ℝ} (sure : ∀ y ∈ ν.support, ok y)
    (prob : 1 - ε ≤ ν.prob {y | good y}) : OneSided ok good ε (ν.map some) :=
  ⟨succeeds_map.2 (PMF.pr_eq_one sure).ge, succeeds_map.2 prob⟩

theorem samples_map {α β : Type} [Enc α] [Enc β] {x : α} {e} {ν ν' : PMF β} {ε : ℝ}
    (short : ∀ y ∈ ν.support, leafCount y ≤ (leafCount x + 2) ^ e) (h : ν.totalVariation ν' ≤ ε) :
    Samples x e id ν'.prob ε (ν.map some) :=
  ⟨succeeds_map.2 (PMF.pr_eq_one short).ge, fun A => by simpa [PMF.pr_map] using (PMF.abs_pr_sub_le_tv _ _ A).trans h⟩

/-- The same for a text whose output has the law `ν`. -/
theorem samples_of_outLaw {α β : Type} [Enc α] [Enc β] {x : α} {e} {t : Alg runSig β} {ν ν' μ} {ε : ℝ}
    (h : Below (t.bind fun y => .pure (some y)) runLaws μ) (law : t.OutLaw ν) (near : ν.totalVariation ν' ≤ ε)
    (short : t.Sure runLaws.ans (leafCount · ≤ (leafCount x + 2) ^ e)) : Samples x e id ν'.prob ε μ :=
  ⟨(h.sure (short.bind fun y ok => .pure ⟨y, rfl, ok⟩)).ge, fun A => by
    rw [h.eq fun f => ((law.map some).wp f).le]
    simpa [PMF.pr_map] using (PMF.abs_pr_sub_le_tv _ _ A).trans near⟩

theorem eq_map_of_outLaw {β : Type} {t : Alg runSig β} {ν μ} (law : t.OutLaw ν)
    (h : Below (t.bind fun y => .pure (some y)) runLaws μ) : μ = ν.map some := h.eq fun f => ((law.map some).wp f).le

/-- Bounds for the probabilities of an event and of its complement. -/
theorem near_of_below {S : Interface} {L : Laws S} {β Y : Type} {t : Alg S β} {μ : PMF (Option β)}
    (h : Below (t.bind fun y => .pure (some y)) L μ) {f : β → Y} {D ε}
    (le : ∀ A, 0 ≤ D A + ε ∧ D A ≤ 1 + ε ∧ (t.prob L (f · ∈ A) ≤ .ofReal (D A + ε)) ∧
      t.prob L (f · ∉ A) ≤ .ofReal (1 - (D A - ε))) : Near f D ε μ := fun A => by
  obtain ⟨pos, small, inside, outside⟩ := le A
  have upper := h.pr_le (P := fun o => ∃ y ∈ o, f y ∈ A) pos (le_of_eq_of_le (prob_bind_pure _) (by simpa using inside))
  have lower := h.le_pr (P := fun o => ∃ y ∈ o, f y ∈ A) (p := D A - ε) (by linarith)
    (le_of_eq_of_le (prob_bind_pure _) (by simpa using outside))
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc.Injective (β i)] {x : ∀ i, α i}
  {M W N q : ι → ℝ}

omit [∀ i, Enc.Injective (β i)] in
theorem exists_short {P : ∀ i, β i → Prop} (h : Small (.given x) β P) :
    ∃ᵈ e₀ : ℕ, ∀ e ≥ e₀, ∀ i y, P i y → leafCount y ≤ (leafCount (x i) + 2) ^ e :=
  have ⟨_, bound, small⟩ := h
  bound.exists_le.imp fun _ le _ he i y hy => (small i y hy).trans ((le i).trans (Nat.pow_le_pow_right (by omega) he))

/-- One Las Vegas program for algorithms that make `E poly` calls and rounds on average. -/
theorem exists_vegasGiven {key : ι → BinaryTree} {S : Interface} {R : ∀ q, Set (InputTrial (S.Answer q))}
    {t : ∀ q, Alg runSig (S.Answer q)} {kind} (answers : AnswersOn R t kind) {u : ∀ i, Alg S (β i)} {E : ι → ℕ}
    {rounds : ι → ℝ} (h : TimedMany (.given x) (fun i => (u i).subst t) E M W) (hM : Gauge (.given x) M N (Eq on key))
    (hW : Gauge (.given x) W q (Eq on key)) (le : ∀ i, q i ≤ N i) (count : ∀ i, E i + 1 ≤ rounds i * 2) :
    ∃ᵈ (P : Resumed) (C : ℕ) (e : ℕ), ∃ books : Books, ∀ i, ∀ C' ≥ C,
      (OnWritten (x i) (β i) fun b s => RunsCircuits s P.prog R (u i) (books s.told (key i)).1 kind ∧
        CircuitQubits P.prog s.told s.input (N i * b ^ C')) ∧
      ∀ good, (((u i).subst t).Sure runLaws.ans fun y => leafCount y ≤ (leafCount (x i) + 2) ^ e → good y) →
        VegasGiven P.prog (x i) (fun b => rounds i * (N i * b ^ C')) (q i * · ^ C') good := by
  obtain ⟨o, given, gauge⟩ := opens_written x
  obtain ⟨O, hO, small⟩ := h.feas.small
  obtain ⟨P, C, Λ, levels, H⟩ := o.resumed (fun _ _ => congrArg Prod.fst) (gauge hM) (gauge hW) (fun _ => le _)
    ((h.map (f := fun _ a => mark a) (.cons (.const true) (.val_prefixCode .var))).le given)
    (((PBd.const 64).mul hO).le given) fun _ => count _
  have reads i y (out : ((u i).subst t).Out runLaws.ans y) : Says (Common.word (64 * O i) (mark y)) y :=
    prefix_bitList_word ((length_bitsOf y).trans_le (by have := small i y out; omega))
  obtain ⟨books, n, read, found⟩ := exists_books_by_kind answers fun _ => levels
  obtain ⟨d, hd⟩ := hO.exists_le
  refine ⟨P, C, d, books, fun i C' hC => ⟨fun _ input ⟨rfl, given⟩ => ?_, fun good sure _ input ⟨rfl, given⟩ => ?_⟩⟩
  all_goals obtain ⟨runs, bounds⟩ := H ⟨(i, input), rfl, given⟩
  · obtain ⟨B, sees, shown⟩ := found ⟨(i, input), rfl, given⟩ _
    refine ⟨Executes.runsCircuits (n := n) (read := read) (.of_spells (runs B sees) ?_), (bounds C' hC).1⟩
    rintro l _ _ run rfl
    obtain ⟨y, seen, rfl⟩ := shown_map.1 run
    exact ⟨y, shown (fun _ _ => subset_rfl) seen, reads i y (seen.out sees.answers_display)⟩
  · refine ⟨unique_objectCode rfl, _, (bounds C' hC).2 _ ?_⟩
    rintro _ ⟨y, out, rfl⟩
    exact ⟨y, sure y out ((small i y out).trans (hd i)), reads i y out⟩

/-- The case of polynomially many calls and rounds on average. -/
theorem exists_vegasRuns {key : ι → BinaryTree} {S : Interface} {R : ∀ q, Set (InputTrial (S.Answer q))}
    {t : ∀ q, Alg runSig (S.Answer q)} {kind} (answers : AnswersOn R t kind) {u : ∀ i, Alg S (β i)}
    (h : Timed (.given x) runLaws (fun i => (u i).subst t) M M) (size : Gauge (.given x) M N (Eq on key))
    {good : ∀ i, β i → Prop} (sure : ∀ i, ((u i).subst t).Sure runLaws.ans (good i)) :
    ∃ᵈ (P : Resumed) (C : ℕ), ∃ books, ∀ i, ∀ C' ≥ C,
      VegasRuns P.prog books (key i) (x i) R kind (u i) (N i * · ^ C') (good i) :=
  have ⟨P, C, _, books, H⟩ :=
    exists_vegasGiven answers (rounds := 1) h.many size size (fun _ => le_rfl) fun _ => by norm_num
  ⟨P, C, books, fun i C' hC => (H i C' hC).imp_right fun vegas => by
    simpa using vegas _ ((sure i).mono fun _ ok _ => ok)⟩

/-- One program runs the circuit `F i` on its input. Its plan depends on the length of the input and on the
parameters `par i` of the circuit. -/
theorem exists_runsCircuit {F : ∀ i, InputTrial (β i)} {J : ι → Stream} {out : ∀ i, List Bool → β i} {τ} {n v : ι → ℕ}
    {κ : Type} {par : ι → κ} {w} (ready : Ready x w)
    (hN : Gauge ((Ctx.given x).on w) (fun i => n i + 1) N (Eq on par))
    (hV : Gauge ((Ctx.given x).on w) (fun i => v i + 1) q (Eq on par)) (le : ∀ i, q i ≤ N i)
    (feas : Feas ((Ctx.given x).on w) (fun _ => runAns) fun i => (J i).run (out i))
    (sized : Sized ((Ctx.given x).on w) n v fun i => (J i).run (out i)) (runs : ∀ i, (J i).RunsUnder τ (out i) (F i))
    (tells : Indifferent (Eq on fun i => Set.range (F i).bits) par) {μ : ∀ i, PMF (β i)}
    (law : ∀ i, ((F i).R (F i).input).HasLaw (μ i))
    (small : Small ((Ctx.given x).on w) β fun i => (· ∈ (μ i).support)) :
    ∃ᵈ (P : Long.Source) (C : ℕ), ∃ plans, ∀ i, ∀ C' ≥ C,
      CircuitGiven P.prog plans (x i) {F i} (N i * · ^ C') (q i * · ^ C') (· = (μ i).map some) := by
  have same i : (J i).law.map (out i) = μ i := (runs i).runsOn.hasLaw.unique (law i)
  have outLaw i : ((J i).run (out i)).OutLaw (μ i) := same i ▸ Stream.outLaw_run ..
  obtain ⟨w', o, start, given, -⟩ := ready
  let key (p : WrittenInput x) := ([p.1.2.length], Set.range (F p.1.1).bits)
  have gauge {M N} : Gauge ((Ctx.given x).on w) M N (Eq on par) →
      Gauge ((onWritten x).on w') (fun p => M p.1.1) (fun p => N p.1.1) (Eq on key) := fun ⟨_, _, hn, hp, le⟩ =>
    ⟨_, _, ⟨hn.1.le given, fun _ _ e => hn.2 _ _ (tells _ _ (congrArg Prod.snd e))⟩, hp.le given, fun _ => le _⟩
  obtain ⟨P, C, Λ, levels, H⟩ := o.returnsWithin start (fun _ _ => congrArg Prod.fst) (gauge hN) (gauge hV)
    (fun _ => le _) ((Timed.run feas sized (small.mono fun i _ hy => same i ▸ hy)).le given)
  have blind : Indifferent (Eq on key) fun p => (planOf · (τ (key p).2)) '' Λ p :=
    (levels.1.mk fun _ _ => congrArg Prod.snd).comp fun y => (planOf · (τ y.2)) '' y.1
  obtain ⟨sets, found⟩ := blind.exists_comp
  classical
  let plans k : QAct.Plan := if h : (sets k).Nonempty then h.some else Classical.arbitrary _
  refine ⟨P, C, plans.curry, fun i C' hC _ input ⟨rfl, given⟩ => ?_⟩
  let p : WrittenInput x := ⟨(i, input), rfl, given⟩
  have listed : (planOf · (τ (key p).2)) '' Λ p ⊆ {plans (key p)} := fun a ha => by
    have some : (sets (key p)).Nonempty := ⟨a, (found p).subset ha⟩
    exact ((levels.2 p).image _ ha ((found p).superset some.some_mem)).trans (dite_eq_left some).symm
  refine ⟨⟨_, rfl, _, fun y : BitVec (J i).b => out i (bitList y), ((H p).1 _ (sees_planned _)).mono fun l a run => ?_⟩,
    ((H p).2 C' hC).mono le_rfl le_rfl fun _ => eq_map_of_outLaw (outLaw i)⟩
  have ⟨first, l', e, idle, shown⟩ := (runs i).shown rfl run
  exact ⟨first, l', e, idle, InputTrial.following_mono listed shown.1⟩

end QL.Program
