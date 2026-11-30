/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Close.Format.Bounds
import QL.Close.Format.Reading
import QL.Machine.Runs.Halting
public import QL.Quantum.Long.Closings.Ahead

/-! # The closing for long circuits: the input and the output are written objects -/

public section

namespace QL.Program

open Crypto Machine Alg Long
open scoped Function ENNReal

section
variable {γ : Type} {s : Setting γ} {P : Prog Empty Empty}

theorem unique_objectCode [Enc γ] [Enc.Injective γ] (h : s.code = objectCode) : s.Unique := fun _ _ _ le le' =>
  eq_of_marked_prefix (h ▸ le :) (h ▸ le' :)

theorem Executes.of_spells {α : Type} {m : ℕ} {B : Behavior (Sight .empty) α} {spells : BitVec m → α → Prop}
    (h : QL.Executes .empty ⊤ s.told s.input P B spells) {B' : Behavior (Sight .empty) γ}
    (le : ∀ l a r, B l (some a) → spells r a → ∃ y, B' l (some y) ∧ s.Reads r y) : Executes s P B' :=
  ⟨m, h.mono fun l a r run out => (le l a r run out).imp fun _ => .imp_left Behavior.to_loose⟩

theorem Executes.mono {B B' : Behavior (Sight .empty) γ} (h : Executes s P B)
    (le : ∀ l y, B l (some y) → B' l (some y)) : Executes s P B' :=
  h.elim fun _ h => .of_spells h fun l y _ run out => ⟨y, le l y run, out⟩

theorem Executes.runsCircuits {S : Interface} {R : ∀ q, Set (InputTrial (S.Answer q))} {t : Alg S γ} {n read}
    {book : ℕ → Set (List Bool) → Set QAct.Plan} {kind : S.Query → ℕ}
    (h : Executes s P (t.Shown (.onInputs R (m := n) read (book ∘ kind)))) : RunsCircuits s P R t book kind :=
  h.imp fun _ h => ⟨n, read, h⟩

theorem ReturnsWithin.mono {N q N' q' Φ Φ'} (h : ReturnsWithin s P N q Φ) (time : N ≤ N') (qubits : q ≤ q')
    (imp : ∀ μ, Φ μ → Φ' μ) : ReturnsWithin s P N' q' Φ' :=
  h.imp_right (.imp fun _ h => h.mono time qubits fun _ => .imp fun μ => .imp_left (imp μ))

variable {S : Interface} {L : Laws S} {ans : AllowedAnswers S} {α : Type} {t : Alg S α} {w : α → List Bool}
  {v : α → γ} {O E N q m : ℕ} {T Q : ℝ} (unique : s.Unique)
  (reads : t.Sure ans fun y => s.Reads (Common.word m (w y)) (v y)) (time : N ≤ T) (qubits : q ≤ Q)
include unique reads time qubits

/-- The program carries out `t` and writes `w y`, which is read as `v y`. -/
private theorem returns_of_mean (h : Keeps .empty P s.told s.input N q) (lawful : ∀ q a, L.ans q a → ans q a)
    (mean : ∀ f : BitVec m → ℝ≥0∞, (emptyLaw.avg P s.told N s.input fun r => f r.out) ≤
      t.wp (L.fn 0) 0 fun y => f (Common.word m (w y))) :
    ReturnsWithin s P T Q (Below (t.bind fun y => .pure (.some (v y))) L) := by
  classical
  obtain ⟨ν, hν⟩ := exists_law_avg (K := emptyLaw) (m := m) (QL.Tape.avg_const (h.halts N le_rfl) 1)
  let read (r : BitVec m) : Option γ := if h : ∃ y, s.Reads r y then .some h.choose else none
  have read_eq {r y} : read r = .some y ↔ s.Reads r y := by
    refine ⟨fun e => ?_, fun h => ?_⟩
    · simp only [read] at e
      split at e <;> cases e
      exact Exists.choose_spec ‹_›
    · have ex : ∃ y, s.Reads r y := ⟨y, h⟩
      simp only [read, dite_eq_left ex, unique _ _ _ ex.choose_spec h]
  refine ⟨unique, m, h.within time qubits ⟨ν.map read, fun f => ?_, fun y => ?_⟩⟩
  · rw [PMF.tsum_map_mul, ← hν fun r => f (read r)]
    exact (mean fun r => f (read r)).trans
      (wp_mono (L.good 0) fun y out => (congrArg f (read_eq.2 (reads y (out.mono lawful)))).le)
  · rw [← ENNReal.toReal_ofReal (outputWeight_nonneg _), ← emptyLaw_avg_ite, hν fun r => if s.Reads r y then 1 else 0]
    simp only [PMF.real, PMF.map_apply, ← read_eq, eq_comm, mul_ite, mul_one, mul_zero]
    congr!

theorem _root_.QL.Machine.Performs.returnsWithin
    (h : Machine.Performs L ans P s.told s.input N q (t.bind fun y => .pure (w y))) :
    ReturnsWithin s P T Q (Below (t.bind fun y => .pure (.some (v y))) L) :=
  returns_of_mean unique reads time qubits h.toKeeps h.lawful (h.mean N m le_rfl)

/-- The text makes at most `E` calls and rounds in every execution. -/
theorem _root_.QL.Machine.Bears.returnsWithin (h : Bears L ans P s.told s.input O E N q (t.bind fun y => .pure (w y)))
    (hm : m ≤ 64 * O) (events : t.events (.on ans) ≤ E) :
    ReturnsWithin s P T Q (Below (t.bind fun y => .pure (.some (v y))) L) :=
  have ⟨_, _, never, average⟩ := h.mean
  returns_of_mean unique reads time qubits h.toKeeps h.lawful fun f => by
    simpa [never events] using average N m le_rfl hm f

end

theorem OnWritten.mono {α β : Type} [Enc α] [Enc β] {x : α} {clause clause'} (h : OnWritten x β clause)
    (le : ∀ κ input, 1 ≤ κ → bitSize x < 64 * κ → clause (64 * κ) (written κ input β) →
      clause' (64 * κ) (written κ input β)) : OnWritten x β clause' :=
  fun κ input given => le κ input given.begins.pos (by
    have : leafCount x ≤ _ := given.begins.size_le
    have : bitSize x + 1 = _ := length_bitsOf x
    omega) (h κ input given)

theorem RunsGiven.mono {P books key} {α β : Type} [Enc α] [Enc β] {x : α} {S : Interface} {R kind} {t : Alg S β}
    {N q N' q' Φ Φ'} (h : RunsGiven P books key x R kind t N q Φ) (time : ∀ b ≥ 64, bitSize x < b → N b ≤ N' b)
    (qubits : ∀ b ≥ 64, bitSize x < b → q b ≤ q' b) (imp : ∀ μ, Φ μ → Φ' μ) :
    RunsGiven P books key x R kind t N' q' Φ' :=
  OnWritten.mono h fun κ _ pos long => .imp_right (·.mono (time _ (by omega) long) (qubits _ (by omega) long) imp)

theorem RunsGiven.imp {P books key} {α β : Type} [Enc α] [Enc β] {x : α} {S : Interface} {R kind} {t : Alg S β}
    {N q Φ Φ'} (h : RunsGiven P books key x R kind t N q Φ) (imp : ∀ μ, Φ μ → Φ' μ) :
    RunsGiven P books key x R kind t N q Φ' :=
  h.mono (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) imp

/-- What the text returns surely, and what it returns except with probability `ε`. -/
theorem succeeds_of_below {S : Interface} {L : Laws S} {β : Type} {t : Alg S β} {μ : PMF (Option β)}
    (h : Below (t.bind fun y => .pure (some y)) L μ) {ok good : β → Prop} {ε : ℝ} (pos : 0 ≤ ε)
    (sure : t.Sure L.ans ok) (prob : (t.prob L fun y => ¬good y) ≤ .ofReal ε) :
    Succeeds ok 1 μ ∧ Succeeds good (1 - ε) μ :=
  ⟨(h.sure (sure.bind fun y ok => .pure ⟨y, rfl, ok⟩)).ge, h.le_pr (by simpa)
    ((prob_mono (t := t) fun y _ bad good => bad ⟨y, rfl, good⟩).trans (by simpa using prob))⟩

/-- One program for an algorithm that makes polynomially many calls in every execution. -/
theorem _root_.QL.Long.Opens.returnsWithin {Γ : Ctx} {ps input} (o : Opens Γ ps input) (found : Found Γ ps input)
    {M W S S' : Γ.ι → ℝ} {same} (told : Indifferent same ps) (hM : Gauge Γ M S same) (hW : Gauge Γ W S' same)
    (le : ∀ i, S' i ≤ S i)
    {α : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc.Injective (α i)] {t : ∀ i, Alg runSig (α i)}
    (h : Timed Γ runAll t M W) :
    ∃ᵈ (P : Long.Source) (C : ℕ), ∃ Λ, Levels same Λ ∧ ∀ i,
      let s : Setting (α i) := { told := ps i, input := input i, code := objectCode }
      (∀ B, Sees B (Λ i) → Executes s P.prog ((t i).Shown (display B))) ∧ ∀ C' ≥ C,
        ReturnsWithin s P.prog (S i * Γ.sz i ^ C') (S' i * Γ.sz i ^ C')
          (Below ((t i).bind fun y => .pure (some y)) runLaws) := by
  obtain ⟨O, hO, small⟩ := h.feas.small
  have h := h.map (f := fun _ a => mark a) (.cons (.const true) (.val_prefixCode .var))
  obtain ⟨E, hE, events⟩ := h.events
  obtain ⟨B, hB, _, factor, under⟩ := h.fits
  obtain ⟨n, w, hn, hw, sizes, d, acts, cells, fits⟩ := o.exists_fits hM hW factor told
  obtain ⟨lv, x, front, L, work, hL, up, first, start⟩ := found
  obtain ⟨s, l, back⟩ := o.scaled told hL up first
  obtain ⟨code, _, hK, sim⟩ := (h.feas.le l).sim
  obtain ⟨P, p, hp, Λ, hΛ, made⟩ := exists_long_poly (start · |>.1) (start · |>.2) s ((hn.mk hw).le l) code hK
    (hE.le l) (hB.le l) (hO.le l)
    ((sizes.mk (Spans.indifferent (start · |>.1) told)).comp fun ((n, w), L) => (n, w, L))
  have H i := (made i).2 (sim i) ((under i).mono (fits i _))
  obtain ⟨C, scaled⟩ := o.exists_time (back hp)
  have reads i y (out : (t i).Out runLaws.ans y) : Says (Common.word (64 * O i) (mark y)) y :=
    prefix_bitList_word ((length_bitsOf y).trans_le (by have := small i y out; omega))
  refine ⟨P, C + (d + 1), _, .one hΛ, fun i => ⟨fun B hB => ?_, fun C' hC => ?_⟩⟩
  · refine .of_spells ((H i).2.enacted (events i) B hB _ le_rfl) ?_
    rintro l _ _ run rfl
    obtain ⟨y, shown, rfl⟩ := shown_map.1 run
    exact ⟨y, shown, reads i y (shown.out hB.answers_display)⟩
  obtain ⟨time, space⟩ := Opens.add_le (o.two i) (acts i) (cells i) (le i)
  exact Bears.returnsWithin (s := ⟨ps i, input i, objectCode⟩) (t := t i) (unique_objectCode rfl) (reads i)
    (scaled i time hC) (scaled i space hC) (H i).1.toBears le_rfl (events i)

section
variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] (x : ∀ i, α i)

/-- An index and words that begin with its input. -/
abbrev WrittenInput : Type := {p : ι × List Word // Gives p.2.length p.2 (x p.1)}

/-- The situations of a program that is told the number of these words. -/
abbrev onWritten : Ctx := reading (fun p : WrittenInput x => [p.1.2.length]) (·.1.2) fun p => bits p.1.2

/-- The program reads `x i`; a size that depends on `key i` only depends on what it is told and on `key i`. -/
theorem opens_written : Opens (onWritten x) (fun p => [p.1.2.length]) (·.1.2) ∧
    (onWritten x).Le (.given x) (·.1.1) ∧ ∀ {key : ι → BinaryTree} {M N}, Gauge (.given x) M N (Eq on key) →
      Gauge (onWritten x) (fun p => M p.1.1) (fun p => N p.1.1) (Eq on fun p => ([p.1.2.length], key p.1.1)) := by
  obtain ⟨o, -, words⟩ := opens_input (ι := WrittenInput x) (ps := fun p => [p.1.2.length]) (input := (·.1.2)) (by simp)
    (·.2.begins.pos) (by simp) (numbers_par 0)
  have given : (onWritten x).Le (.given x) (·.1.1) := Poly.le_given (by exact Poly.of_prefix words (·.2.begins))
  exact ⟨o, given, fun ⟨_, _, hn, hp, le⟩ =>
    ⟨_, _, ⟨hn.1.le given, fun _ _ e => hn.2 _ _ (congrArg Prod.snd e)⟩, hp.le given, fun _ => le _⟩⟩

/-- Both the run that computes the sizes and the main run find `w i`, which is made from `x i` once. -/
@[expose] def Ready (w : ι → BinaryTree) : Prop :=
  ∃ w', let Γ := (onWritten x).on w'
    Opens Γ (fun p => [p.1.2.length]) (·.1.2) ∧ Found Γ (fun p => [p.1.2.length]) (·.1.2) ∧
    Γ.Le ((Ctx.given x).on w) (·.1.1) ∧ ∀ {key : ι → BinaryTree} {M N}, Gauge ((Ctx.given x).on w) M N (Eq on key) →
      Gauge Γ (fun p => M p.1.1) (fun p => N p.1.1) (Eq on fun p => ([p.1.2.length], key p.1.1))

variable {x}

/-- They find the input. -/
theorem Ready.now : Ready x fun i => enc (x i) :=
  have ⟨o, given, gauge⟩ := opens_written x
  ⟨_, o, o.plain, given, gauge⟩

/-- They find `v i` beside it. -/
theorem Ready.holding {v : ι → BinaryTree} (hv : PolyT (.given x) v) : Ready x fun i => enc (x i) ⫶ v i := by
  obtain ⟨o, given, -⟩ := opens_written x
  obtain ⟨o', found⟩ := o.holding ((PolyT.cons Poly.given hv).le given)
  have held := given.held (w := fun i => enc (x i) ⫶ v i)
  exact ⟨_, o', found, held, fun ⟨_, _, hn, hp, le⟩ =>
    ⟨_, _, ⟨hn.1.le held, fun _ _ e => hn.2 _ _ (congrArg Prod.snd e)⟩, hp.le held, fun _ => le _⟩⟩

variable [∀ i, Enc (β i)] [∀ i, Enc.Injective (β i)]
  {key : ι → BinaryTree} {S : Interface} {R : ∀ q, Set (InputTrial (S.Answer q))} {t : ∀ q, Alg runSig (S.Answer q)}
  {kind : S.Query → ℕ} (answers : AnswersOn R t kind) {u : ∀ i, Alg S (β i)} {M W N s : ι → ℝ}
include answers

/-- The input `x i` is written; the sizes of the circuits depend on `key i` only. -/
theorem Ready.exists_runsGiven {w} (ready : Ready x w)
    (h : Timed ((Ctx.given x).on w) runAll (fun i => (u i).subst t) M W)
    (hM : Gauge ((Ctx.given x).on w) M N (Eq on key)) (hW : Gauge ((Ctx.given x).on w) W s (Eq on key))
    (le : ∀ i, s i ≤ N i) :
    ∃ᵈ (P : Long.Source) (C : ℕ), ∃ books, ∀ i, ∀ C' ≥ C, RunsGiven P.prog books (key i) (x i) R kind (u i)
      (N i * · ^ C') (s i * · ^ C')
        (Below (((u i).subst t).bind fun y => .pure (some y)) runLaws) := by
  obtain ⟨_, o, start, given, gauge⟩ := ready
  obtain ⟨P, C, Λ, levels, H⟩ := o.returnsWithin start (fun _ _ => congrArg Prod.fst) (gauge hM) (gauge hW)
    (fun _ => le _) (h.le given)
  obtain ⟨books, n, read, found⟩ := exists_books_by_kind answers fun _ => levels
  refine ⟨P, C, books, fun i C' hC _ input ⟨rfl, given⟩ => ?_⟩
  obtain ⟨runs, returns⟩ := H ⟨(i, input), rfl, given⟩
  obtain ⟨B, sees, shown⟩ := found ⟨(i, input), rfl, given⟩ _
  exact ⟨((runs B sees).mono fun _ _ => shown fun _ _ => subset_rfl).runsCircuits, returns C' hC⟩

/-- The case that nothing is prepared. -/
theorem exists_runsGiven (h : Timed (.given x) runAll (fun i => (u i).subst t) M W)
    (hM : Gauge (.given x) M N (Eq on key)) (hW : Gauge (.given x) W s (Eq on key)) (le : ∀ i, s i ≤ N i) :
    ∃ᵈ (P : Long.Source) (C : ℕ), ∃ books, ∀ i, ∀ C' ≥ C, RunsGiven P.prog books (key i) (x i) R kind (u i)
      (N i * · ^ C') (s i * · ^ C')
        (Below (((u i).subst t).bind fun y => .pure (some y)) runLaws) :=
  Ready.now.exists_runsGiven answers h hM hW le

end

end QL.Program
