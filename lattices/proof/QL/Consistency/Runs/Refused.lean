/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Consistency.Runs.Itinerary
import QL.Close.Law.Executes
public import QLStatement.Base.Tie.Guest.HandOver
public import QLStatement.Base.Tie.Guest.Passage
public import QLStatement.Base.Tie.Guest.Desk
import QL.Consistency.Runs.Passage
import QL.Machine.Recorded.Stopped
public import QLStatement.Base.Tie.Run.Replies
public import QLStatement.Base.Tie.Text.Log
public import QLStatement.Base.Tie.Text.Vegas
public import QLStatement.Base.Tie.Given.Unbounded
import QL.Text.Alg.Records.Log
import QL.Text.Alg.Vegas.Composition
import QL.Machine.Recorded.TraceSide
import QL.Close.Words.Vegas
import QL.Close.Short.ToPoly
import QL.Given.Interp.Course
import QL.Machine.Recorded.Alike
public import QL.Close.Letters.Exist
public import QL.Text.Party.Shown

/-! # What the clause «the program executes the text» refuses, and what it lets pass

A program that halts does not execute a text that never ends; it drops, adds and reorders no record, makes no call that
the text does not make, and writes the output of the text. A program that never halts executes every text. -/

public section

namespace QL

open Crypto Machine Tape

variable {Ω α β γ : Type} {ar : Arity Ω Empty} {S : Interface}

/-! ## Texts that do not end -/

/-- The text without end has no complete execution. -/
theorem Alg.not_shown_stuck {E : Type} {D : Display S E} {l} {a : α} : ¬(stuck : Alg S α).Shown D l (some a) := by
  suffices ∀ s, ¬(loop (fun _ : Unit => pure (.inl ())) s : Alg S α).Shown D l (some a) from this ()
  intro s run
  induction run using Shown.loop_induction with
  | last one => cases (shown_pure.1 one).2
  | more _ _ rest => exact rest

/-- Below its depth a recursive text has no complete execution. -/
theorem Alg.not_shown_recurse_zero {E : Type} {D : Display S E} {R : Interface} {body q l a} :
    ¬(recurse R body 0 q).Shown D l (some a) := not_shown_stuck

/-- The text without end has no complete log. -/
theorem Alg.not_logs_stuck {ans : AllowedAnswers S} {l} {a : α} : ¬(stuck : Alg S α).Logs ans l (some a) :=
  fun log => not_out_stuck log.out

/-- It is no party. -/
theorem Alg.not_unfolds_stuck {ans : AllowedAnswers S} {u : Cryptography.Text S α} :
    ¬(stuck : Alg S α).Unfolds ans u := by
  have ends {β : Type} {t : Alg S β} {u} (h : t.Unfolds ans u) (quiet : t.Asks ans ⊥) : ∃ b, t.Out ans b := by
    induction h with
    | pure | note => exact ⟨_, rfl⟩
    | ask q => exact (quiet q rfl).elim
    | bind _ _ first rest =>
      obtain ⟨a, out⟩ := first fun q asked => quiet q (.inl asked)
      exact (rest a out fun q asked => quiet q (.inr ⟨a, out, asked⟩)).imp fun _ later => ⟨a, out, later⟩
    | loop _ round =>
      obtain ⟨b, _ | _, out, later⟩ := round <| by
        rintro q (asked | ⟨_ | _, out, asked⟩)
        exacts [quiet q ⟨_, .refl, asked⟩, asked.elim fun s h => quiet q ⟨s, h.1.head out, h.2⟩, asked]
      exacts [⟨b, out.more later⟩, ⟨b, later ▸ .stop out⟩]
  exact fun h => (ends h fun _ ⟨_, _, asked⟩ => asked).elim fun _ => not_out_stuck

/-- Its output has no law. -/
theorem Alg.not_distributed_stuck {O : S.Oracle} {μ : PMF α} : ¬(stuck : Alg S α).Distributed O μ := fun law => by
  have never n m h r : (runLoop (fun _ : Unit => (pure (.inl ()) : Alg S (Unit ⊕ α)).run O n) m () h r).support ⊆
      {x | x.out = none} := by
    induction m generalizing r with
    | zero => simp [runLoop]
    | succ m ih => simpa [runLoop, run] using ih _
  obtain ⟨a, possible⟩ := μ.support_nonempty
  refine (ENNReal.toReal_pos possible (μ.apply_ne_top a)).ne' ((law a).symm.trans ?_)
  refine (congrArg ENNReal.toReal (ENNReal.iSup_eq_zero.2 fun n => ?_)).trans ENNReal.toReal_zero
  refine (PMF.toOuterMeasure_apply_eq_zero_iff ..).2 (Set.disjoint_left.2 ?_)
  rintro x reached ⟨_, -, out⟩
  cases out.symm.trans (never n n [] 0 reached)

/-- It is no Las Vegas algorithm, if every call has an answer. -/
theorem Counting.not_lasVegas_stuck {ans : AllowedAnswers S} {L p good T} (lawful : ∀ q, L q ⊆ Laws.on ans q)
    (total : ∀ q, (L q).Nonempty) : ¬LasVegas ans L p (.stuck : Alg S α) good T := fun h => by
  obtain ⟨a, out⟩ := LasVegas.exists_good (good := Alg.stuck.Out ans)
    ⟨fun O hO _ _ _ _ _ reached e => (Alg.out_of_run hO reached e).mono fun _ _ ⟨_, mem, ha⟩ => mem _ ha,
      h.stop, h.steps⟩ lawful total
  exact Alg.not_out_stuck out

variable [DecidableEq Ω] {fair : Exchange ar.inLen ar.outLen → Prop} {ps : List ℕ} {input : List Word} {m : ℕ}
  {P : Prog Ω Empty} {spells : BitVec m → α → Prop}

/-- A program that executes a text without end has no fair branch of positive weight. -/
theorem Executes.weight_eq_zero {D : Display S (Sight ar)}
    (h : Executes ar fair ps input P ((Alg.stuck : Alg S α).Shown D) spells) {T O r}
    (run : r ∈ runsWith P ps T input O m) (fairly : ∀ e ∈ r.side, fair e) : r.weight = 0 := by
  by_contra occurs
  obtain ⟨_, _, shown, -⟩ := h.side run occurs fairly
  exact Alg.not_shown_stuck shown

/-! ## The program that never halts -/

/-- It jumps to its only instruction. -/
def spin : Prog Ω Empty := .cons (.jmp 0) .nil

private theorem exec_spin {O : Crypto.Oracle ar} {R} (n : ℕ) (C x K) :
    ∀ r ∈ Prog.exec ar O R n ((Prog.Control.root spin 0 id 0 C).cfg K x), ¬r.1.Final ∧ r.1.side = x := by
  induction n with
  | zero => exact List.forall_mem_singleton.2 ⟨fun final => Nat.not_succ_le_zero 0 final.2, rfl⟩
  | succ n ih =>
    intro r mem
    obtain ⟨_, first, later⟩ := List.mem_flatMap.1 mem
    obtain rfl := List.mem_singleton.1 first
    obtain ⟨r', mem', rfl⟩ := List.mem_map.1 later
    exact ih r' mem'

/-- It executes every text: halting has to be stated beside the clause. -/
theorem executes_spin (B : Behavior (Sight ar) α) : Executes ar fair ps input spin B spells := by
  refine ⟨spin, ⟨by simp [spin, renameCalls], trivial⟩, ?_⟩
  rintro O r es ⟨fuel, c, mem, halted, -⟩
  have listed := List.mem_map_of_mem (f := (·.1)) mem
  rw [map_fst_traces nofun] at listed
  obtain ⟨_, reached, rfl⟩ := List.mem_map.1 listed
  exact ((exec_spin fuel _ _ _ _ reached).1 halted).elim

private theorem not_halted_spin {O : Crypto.Oracle ar} {T r} (run : r ∈ runsWith spin ps T input O m) : ¬r.halted := by
  rw [runsWith, Prog.run] at run
  obtain ⟨c, mem, rfl⟩ := List.mem_map.1 run
  exact fun halted => (exec_spin T _ _ _ c mem).1 (of_decide_eq_true halted).1

private theorem side_spin {O : Crypto.Oracle ar} {T r} (run : r ∈ runsWith spin ps T input O m) : r.side = [] := by
  rw [runsWith, Prog.run] at run
  obtain ⟨c, mem, rfl⟩ := List.mem_map.1 run
  exact (exec_spin T _ _ _ c mem).2

/-- It has no run that halts. -/
theorem not_haltsAfter_spin {x} {r : BitVec m} : ¬HaltsAfter (ar := ar) spin ps input x r :=
  fun ⟨_, _, _, run, halted, _⟩ => not_halted_spin run halted

/-- All its means are zero: it meets no clause «with probability `p > 0`». -/
theorem mean_spin {K : OracleLaw ar} {T} {f : RunOutcome ar m → ENNReal} : K.mean spin ps T input f = 0 := by
  rw [OracleLaw.mean_classical rfl]
  refine ENNReal.tsum_eq_zero.2 fun _ => mul_eq_zero_of_right _ ?_
  simp only [ENNReal.iSup_eq_zero]
  exact fun O r run halted => (not_halted_spin run halted.1).elim

/-- It does not meet `PolyOracleProgram.ComputesOn`, if the problem has solutions. -/
theorem not_computesOn_spin {I : Type} {A : I → Type} [Enc α] [Enc β] [Enc I] [Enc.Injective I] [∀ y, Enc (A y)]
    [∀ y, Enc.Injective (A y)] {P : Common.PolyOracleProgram} (spins : P.prog = spin) {u} {x : α}
    {B : Common.Search I A} (total : B.Total) {ok Q} {good : β → Prop} : ¬P.ComputesOn u x B ok Q good := fun h => by
  obtain ⟨K, obeys⟩ := Common.exists_obeys _ (h := total.spec le_rfl) (P.wide u x)
  simpa [Common.PolyOracleProgram.prob, OracleLaw.prob, spins, mean_spin] using h K obeys

/-- It does not meet `BitwiseOracleProgram.Finds` or `BitwiseOracleProgram.Meets` (`Finds.meets`) for `p > 0`. -/
theorem not_meets_spin {I : Type} {A : I → Type} [Enc α] [Enc β] [Enc I] [Enc.Injective I] [∀ y, Enc (A y)]
    [∀ y, Enc.Injective (A y)] {C} {x : α} {L : Common.OracleClass I A} {p : ℝ} (pos : 0 < p)
    {good : β → Prop} :
    ¬Common.BitwiseOracleProgram.Meets ⟨spin, C⟩ x L p good := fun ⟨_, h⟩ => by
  obtain ⟨K, speaks, -⟩ := Common.Letter.exists_speaks L
  simpa [OracleLaw.prob, mean_spin, pos.not_ge] using h K speaks

/-- It does not meet `BitwiseOracleProgram.Confers`, whatever `L` is. -/
theorem not_confers_spin {I : Type} {A : I → Type} [Enc α] [Enc β] [Enc I] [∀ y, Enc (A y)] {C v} {x : α}
    {L : Common.OracleClass I A} {t : Alg (Common.Ask I A) β} :
    ¬Common.BitwiseOracleProgram.Confers ⟨spin, C⟩ v x L t :=
  fun h => by
  obtain ⟨r, only, -⟩ := runsWith_classical (ar := oracleAndCoin (64 * 1)) (P := spin) rfl [(wordsOf x).length]
    ⌈v ^ C * (bitSize x + (0 : ℕ) + 2) ^ C⌉₊ (wordsOf x) (fun _ _ _ => 0) 0
  have run := only ▸ List.mem_singleton_self r
  refine not_halted_spin run (h.halts 0 _ (Nat.le_ceil _) _ r run fun _ _ _ last => ?_)
  simp [side_spin run, Transcript.base, Transcript.log] at last

/-- It does not meet `AsksInBits`. -/
theorem not_asksInBits_spin {I : Type} {A : I → Type} [Enc α] [Enc β] [Enc I] [∀ y, Enc (A y)] {F : ∀ y, A y} {x : α}
    {t : Alg (Common.askSig I A) β} {T good} : ¬Common.AsksInBits F spin x t T good := fun h => by
  obtain ⟨_, halts⟩ := h.halts
  simpa [OracleLaw.prob, mean_spin] using halts _ (Nat.le_ceil _)

/-- It does not meet `VegasByLetters`, if every query has an answer and the answers keep to the bound. -/
theorem not_vegasByLetters_spin {I : Type} {A : I → Type} [Enc α] [Enc I] [Enc.Injective I] [∀ y, Enc (A y)]
    [∀ y, Enc.Injective (A y)] {x : α} {L : Common.OracleClass I A} [L.Total] {u N}
    (short : ∀ q, ∀ μ ∈ L q, ∀ y, some y ∈ μ.support → bitSize y ≤ u q) : ¬Common.VegasByLetters spin x L u N :=
  fun h => by
  obtain ⟨K, speaks, kept⟩ := Common.Letter.exists_speaks L
  simpa [mean_spin] using (OracleLaw.terminates_iff (m := 0)).1 (h K speaks (kept u short)).terminates

/-- It does not meet `PolyQuantumProgram.FindsIn` for `p > 0`. -/
theorem not_findsIn_spin [Enc α] [Enc β] {G : Type} [Gates G] [Enc G] {D : Common.QuantumCircuit G} {e C l N u} {x : α}
    {good : β → Prop} {p : ℝ} (pos : 0 < p) : ¬Common.PolyQuantumProgram.FindsIn ⟨spin, e, C⟩ l x D N u good p :=
  fun h => by
  refine (pos.trans_le (h _ _ (gives_wordsOf x))).not_ge (outputWeight_le_zero_iff.2 fun r run occurs => ?_)
  rw [← Machine.runsWith_empty (O := nofun)] at run
  obtain ⟨r', only, weight⟩ := runsWith_classical (ar := .empty) (P := spin) rfl _ _ _ nofun _
  obtain rfl : r = r' := List.mem_singleton.1 (only.subst (motive := (r ∈ ·)) run)
  exact (occurs (weight.trans (ite_eq_right (not_halted_spin run)))).elim

/-- A call of it gets no answer. -/
theorem not_program_spin [Enc α] [Enc β] {q l y} : ¬(Display.program (ar := ar) spin α β).call q l (some y) := by
  rintro ⟨_, _, -, -, ⟨-, ⟨⟩⟩ | ⟨_, ⟨-, _, _, _, _, run, halted, -⟩, -⟩⟩
  exact not_halted_spin run halted

@[inherit_doc not_program_spin]
theorem not_guest_spin {L W q l y} : ¬Behavior.guest spin L W q l (some y) := by
  rintro (⟨-, ⟨⟩⟩ | ⟨_, ⟨-, _, _, _, run, halted, -⟩, -⟩)
  exact not_halted_spin run halted

/-- Run for `T` steps inside a text, it returns «failure». -/
theorem sure_forSteps_spin {h T ans} : (Alg.forSteps (S := S) (ar := ar) h m spin ps input T).Sure ans (· = none) := by
  rintro (_ | r) out
  · rfl
  obtain ⟨_, _, never, -⟩ :=
    (executes_spin (α := Unit) (spells := ⊤) ⊥).sure_forSteps rfl _ out r rfl
  exact never.elim

/-- No text with a complete execution is its run; the text without end is the run of every program, so that the law of
the text has to be stated beside `RunBy`. -/
theorem runBy_spin {I : Type} {A : I → Type} [Enc I] {e C κ u input write ans spells} {t : Alg (coinSig ⊞ ⟨I, A⟩) γ} :
    Common.PolyOracleProgram.RunBy ⟨spin, e, C⟩ κ u input write ans spells t ↔
      ∀ es y, ¬t.Shown (Common.openly ans) es (some y) := by
  refine ⟨fun h es y run => ?_, fun never es y run => (never es y run).elim⟩
  obtain ⟨_, _, _, _, reached, halted, -⟩ := h.exists_exec run
  exact (exec_spin _ _ _ _ _ reached).1 halted

@[inherit_doc runBy_spin]
theorem runBy_stuck {I : Type} {A : I → Type} [Enc I] {P : Common.PolyOracleProgram} {κ u input write}
    {ans : ∀ x, A x → Prop} {spells : _ → γ → Prop} : P.RunBy κ u input write ans spells .stuck := fun _ _ run =>
  (Alg.not_shown_stuck run).elim

/-- Its states have no list. -/
theorem not_itinerary_spin [Enc α] {x : α} {l} : ¬Itinerary spin x l := fun h =>
  have ⟨_, mem, halted⟩ := h.halts
  (exec_spin _ _ _ _ _ mem).1 halted

/-! ## The empty program -/

omit [DecidableEq Ω] in
private theorem eq_nil_of_silence {P : Prog (Adjoin Ω) Empty} (silent : silence P = .nil) : P = .nil := by
  rcases P with _ | ⟨_ | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _, _⟩ <;> simp [renameCalls] at silent ⊢

/-- It executes only what can be executed without an event. -/
theorem Executes.of_nil {B : Behavior (Sight ar) α} (h : Executes ar fair ps input .nil B spells) :
    ∃ a, B [] (some a) := by
  obtain ⟨P, silent, h⟩ := h
  cases eq_nil_of_silence silent.1
  obtain ⟨l, last, a, events, -, shown, -⟩ := h (fun _ _ _ => 0) _ []
    ⟨0, _, List.mem_singleton_self _, ⟨rfl, le_rfl⟩, by simp [QState.basis, Matrix.trace], nofun, rfl⟩
  obtain rfl : l = [] := by simp_all [annotate]
  exact ⟨a, shown⟩

/-- In no format that shows records as `Display.plain` does it execute a text that begins with a printed line. -/
theorem not_executes_nil_step [Enc β] {D : Display S (Sight ar)} (notes : D.note = Display.plain.note) {line} {y : β}
    {k : β → Alg S α} : ¬Executes ar fair ps input .nil (((Alg.step line y).bind k).Shown D) spells := fun h => by
  obtain ⟨_, shown⟩ := h.of_nil
  obtain ⟨_, _, _, marked, -, events⟩ := Alg.shown_bind.1 shown
  obtain ⟨_, noted, -⟩ := Alg.shown_map.1 marked
  rw [Alg.Shown, notes] at noted
  obtain ⟨_, l, rfl, -, ⟨-, ⟨⟩⟩ | ⟨_, words, -⟩⟩ := noted
  obtain rfl : l = [] := by simp_all
  exact List.ne_nil_of_length_pos (length_wordsOf_pos _) (List.map_eq_nil_iff.1 words.symm)

/-- It does not hand over to a program that shows an event. -/
theorem not_handsOver_nil [Enc α] [Enc β] [Enc γ] {x : α} {Q : Common.PolyQuantumProgram} {y : γ} {first}
    {B : Behavior (Sight .empty) (Option β)} (behaves : Q.Behaves 0 y B) (seen : ∀ a, ¬B [] (some a)) :
    ¬HandsOver .nil x Q y β first := fun h => by
  obtain ⟨_, -, run⟩ := h B behaves
  obtain ⟨a, _, _, events, -, shown⟩ := run.of_nil
  exact seen a ((List.append_eq_nil_iff.1 events.symm).2 ▸ shown)

/-! ## Outputs -/

/-- Zero bits spell no output: a clause «for some number `m` of bits» is not met with `m = 0`. -/
theorem not_says_zero [Enc α] (r : BitVec 0) (y : α) : ¬Says r y := by simp [Says]

/-! ## Calls -/

omit [DecidableEq Ω] in
private theorem calls_of_shown {B : ∀ q, Behavior (Sight ar) (S.Answer q)} {ok : Exchange ar.inLen ar.outLen → Prop}
    (calls : ∀ q l a, B q l (some a) → ∀ e, .call e ∈ l.map (·.1) → ok e) {t : Alg S α} {l a}
    (run : t.Shown (.onMachine B) l (some a)) : ∀ e ∈ exchanges (l.map (·.1)), ok e := by
  induction run using Alg.Shown.induction with
  | pure => nofun
  | ask call =>
    obtain ⟨first, l, rfl, idle, call⟩ := call
    rw [exchanges_idle_append idle]
    exact fun e mem => calls _ _ _ call e (mem_exchanges.1 mem)
  | note noted =>
    obtain ⟨first, l, rfl, idle, ⟨-, ⟨⟩⟩ | ⟨_, words, -⟩⟩ := noted
    rw [exchanges_idle_append idle, words]
    simp [mem_exchanges]
  | bind _ _ first rest | more _ _ first rest => exact exchanges_seen_append .. ▸ List.forall_mem_append.2 ⟨first, rest⟩
  | last _ one => exact one

/-- On a fair branch of positive weight, a program that executes a text without calls tosses no coin and puts no
query. -/
theorem Executes.side_eq_nil {t : Alg noInterface α} (h : Executes ar fair ps input P (t.Shown .plain) spells) {T O r}
    (run : r ∈ runsWith P ps T input O m) (occurs : r.weight ≠ 0) (fairly : ∀ e ∈ r.side, fair e) : r.side = [] := by
  obtain ⟨_, _, shown, -, side⟩ := h.side run occurs fairly
  exact List.reverse_eq_nil_iff.1 (List.eq_nil_iff_forall_not_mem.2
    (side ▸ calls_of_shown (ok := ⊥) (fun q : Empty => q.elim) shown))

/-- On such a branch, a program that executes a deterministic text with an oracle tosses no coin. -/
theorem Executes.no_coin {I : Type} {A : I → Type} [Enc I] {W} {fair read} {P} {t : Alg ⟨I, A⟩ α}
    (h : Executes (oracleAndCoin W) fair ps input P (t.Shown (.oracle read)) spells) {T O r}
    (run : r ∈ runsWith P ps T input O m) (occurs : r.weight ≠ 0) (fairly : ∀ e ∈ r.side, fair e) :
    ∀ e ∈ r.side, e.name ≠ none := by
  obtain ⟨_, _, shown, -, side⟩ := h.side run occurs fairly
  refine fun e mem => calls_of_shown (ok := (·.name ≠ none)) ?_ shown e (side ▸ List.mem_reverse.2 mem)
  rintro q l a (⟨-, ⟨⟩⟩ | ⟨_, ⟨_, _, -, -, call⟩, -⟩) e mem
  cases List.mem_singleton.1 (call ▸ mem)
  nofun

omit [DecidableEq Ω] in
/-- CONSISTENCY of `askDisplay`: a program that leaves no room for the answer gets none. -/
theorem Common.two_mul_le_of_call {I : Type} {A : I → Type} [Enc I] [∀ y, Enc (A y)] {bd : I → ℕ} {W x l o}
    (h : (askDisplay (O := A) bd W).call (.inr x) l (some o)) : 2 * bd x ≤ W := by
  obtain ⟨_, _, -, -, ⟨-, ⟨⟩⟩ | ⟨_, ⟨_, _, -, ⟨room, -⟩, -⟩, -⟩⟩ := h
  exact room

/-- CONSISTENCY of `Strays`, `Misled`, `unless`: if no call that the text can make shows `bad` events, nothing is
excused. -/
theorem Executes.of_not_misled [Enc β] {D : Display S (Sight ar)} {ans bad} {t : Alg S α} {B : Behavior (Sight ar) β}
    (h : Executes ar fair ps input P (B.unless (Misled fair D ans bad t)) (m := m) fun r o => ∀ y ∈ o, Says r y)
    (never : ∀ q, t.Asked ans q → ∀ l, ¬bad q l) : Executes ar fair ps input P B (m := m) Says := by
  refine .of_unless (h.mono fun l o _ shown spelt => ⟨o, Behavior.to_loose (shown.imp_right ?_), spelt⟩)
  rintro ⟨-, -, _, strays, -⟩
  obtain ⟨_, _, q, -, asked, wrong⟩ := strays.exists_call
  exact (never q asked _ wrong).elim

/-! ## Hosts -/

omit [DecidableEq Ω] in
private theorem size_plugNames {Ω' Ξ : Type} (τ : Ω → Callee Ω' Ξ) : (A : Prog Ω Ξ) → (A.plugNames τ).size = A.size
  | .nil => rfl
  | .cons _ A => congrArg (· + 1) (size_plugNames τ A)

omit [DecidableEq Ω] in
/-- CONSISTENCY of `Plugged`: for classical guests, the host is the guest itself, or the number of its own instructions
(those of called texts are not counted) does not depend on the guest. -/
theorem Plugged.size {F : Prog Ω Empty → Prog Ω Empty} (h : Plugged F) :
    (∀ A, A.classical → F A = A) ∨ ∃ n, ∀ A, A.classical → (F A).size = n := by
  have either {Ω' Ξ' : Type} (H : HostProgram Ω Empty Ω' Ξ') :
      (∀ A, HEq (H.plug A) A) ∨ ∃ n, ∀ A, (H.plug A).size = n := by
    cases H with
    | guest => exact .inl fun _ => .rfl
    | host => exact .inr ⟨_, fun _ => size_plugNames ..⟩
  obtain ⟨H, plugs⟩ := h
  exact (either H).imp (fun same A hA => (plugs A hA).trans (eq_of_heq (same A)))
    (.imp fun _ same A hA => plugs A hA ▸ same A)

omit [DecidableEq Ω] in
/-- A host need not call its guest: only a clause on the runs with all guests binds it. -/
theorem plugged_nil {Ω' : Type} : Plugged fun _ : Prog Ω' Empty => (.nil : Prog Ω Empty) :=
  ⟨.host (Ωm := Empty) (Ξm := Empty) 0 nofun nofun nofun nofun nofun .nil nofun, fun _ _ => rfl⟩

/-! ## Records -/

/-- A list of values is determined by the words that hold them. -/
theorem flatMap_wordsOf_injective : Function.Injective (List.flatMap (wordsOf (α := BinaryTree))) := by
  have begins (v : BinaryTree) (l : List Word) : v.prefixCode <+: unpack (wordsOf v ++ l) := by
    rw [unpack_append, wordsOf_eq, unpack_pack, List.append_assoc]
    exact List.prefix_append ..
  have some (v : BinaryTree) : wordsOf v ≠ [] := List.ne_nil_of_length_pos (length_wordsOf_pos v)
  intro l l' same
  induction l generalizing l' with
  | nil => cases l' <;> simp_all
  | cons v l ih =>
    obtain _ | ⟨v', l'⟩ := l'
    · simp_all
    rw [List.flatMap_cons, List.flatMap_cons] at same
    obtain rfl : v = v' := BinaryTree.eq_of_prefixCode_prefix (same ▸ begins v _) (begins v' _)
    rw [ih (List.append_cancel_left same)]

/-- The words that are sent to the recorder. -/
private def noted (es : List (Event ar)) : List Word := es.filterMap fun | .note w => some w | _ => none

omit [DecidableEq Ω] in
private theorem listed_of_plain {t : Alg noInterface α} {l : List (Sight ar)} {a} (run : t.Shown .plain l (some a)) :
    ∃ vs, t.Shown .listed vs (some a) ∧ noted (l.map (·.1)) = vs.flatMap (wordsOf (α := BinaryTree)) := by
  refine run.whole.exists_rel (ans := ⊤) (R := fun l (vs : List BinaryTree) => noted (l.map (·.1)) = vs.flatMap wordsOf)
    (fun _ _ _ _ => trivial) rfl (fun early late => ?_) (fun q : Empty => q.elim) ?_
  · rw [List.map_append, noted, List.filterMap_append, List.flatMap_append, ← early, ← late]
    rfl
  · rintro v _ _ ⟨rfl, first, l, rfl, idle, ⟨-, ⟨⟩⟩ | ⟨_, words, -⟩⟩
    have silent : noted (first.map (·.1)) = [] := List.filterMap_eq_nil_iff.2 <| List.forall_mem_map.2 fun s hs => by
      obtain ⟨_, _, act | act⟩ := idle s hs <;> rw [act]
    refine ⟨[v], .inr ⟨(), rfl, fun _ _ => rfl⟩, ?_⟩
    rw [List.map_append, noted, List.filterMap_append, words, ← noted, silent]
    simp [List.filterMap_map]

/-- CONSISTENCY of `Executes` for records: two texts without calls that one halting program executes record the same
values in the same order. So no record can be dropped, added, changed or moved. -/
theorem Executes.records_eq {m' N} {spells' : BitVec m' → β → Prop} {t : Alg noInterface α} {t' : Alg noInterface β}
    (halts : HaltsWith ar P ps N input) (h : Executes ar ⊤ ps input P (t.Shown .plain) spells)
    (h' : Executes ar ⊤ ps input P (t'.Shown .plain) spells') :
    ∃ vs a a', t.Shown .listed vs (some a) ∧ t'.Shown .listed vs (some a') := by
  obtain ⟨classical, all⟩ := Tape.haltsWith_iff.1 halts
  obtain ⟨p, last, path⟩ := (all_tree_louder (Φ := ⊤) (all.mono fun _ _ _ => trivial)).exists_path
  obtain ⟨l, a, events, shown, -⟩ := h.of_path classical (ITree.path_map.2 ⟨last, path, rfl⟩) fun _ _ => trivial
  obtain ⟨l', a', events', shown', -⟩ := h'.of_path classical (ITree.path_map.2 ⟨last, path, rfl⟩) fun _ _ => trivial
  obtain ⟨vs, listed, words⟩ := listed_of_plain shown
  obtain ⟨vs', listed', words'⟩ := listed_of_plain shown'
  obtain rfl : vs = vs' := flatMap_wordsOf_injective (by rw [← words, ← words', events, events'])
  exact ⟨vs, a, a', listed, listed'⟩

end QL
