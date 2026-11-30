/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Draw
public import QLStatement.Base.Tie.Text.Chance
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import QLStatement.Base.Math.Ring
public import QLStatement.Base.Lattice.Codes
public import QL.Prob.Uniform.Matrix
public import QL.Analysis.Growth.Tactic
public import QLStatement.Base.Routines.Prime
public import QL.Close.Long.Basic
public import QL.Run.Long.Paced.Calls
public import QL.Text.Alg.Loops.Intervals
public import QL.Text.Alg.Course.Plain
public import QL.Prob.Sampling.Reject
public import QL.Text.Alg.Loops.Counter
public import QL.Text.Alg.Loops.Attempts
public import QLStatement.Base.Tie.Run.Letters
import QL.Machine.Recorded.TraceSide
import Crypto.Machine.Paths
import Crypto.Machine.Sober
import QL.Close.Short.ToPoly
import QL.Consistency.Runs.Refused
import QL.Machine.Events.Occurs
import QL.Machine.Recorded.Alike
import QL.Text.Alg.Hosted.Attempted

/-! # Consistency of the notions on runs

`Executes` (a program that executes a text of two lines, one that does not, one that hands the recorder on),
`ByLetters`, `ExpTime`, `OracleLaw.mean`. -/

public section

namespace QL.Consistency

open Crypto Crypto.Comp Machine

/-- Two records of the empty tree. -/
def twice : Alg noInterface Unit := (Alg.note .nil).bind fun _ => .note .nil

/-- Two calls of the recorder. -/
def recordTwice : Prog (Adjoin Empty) Empty := .cons (.call (.name none) 0) (.cons (.call (.name none) 0) .nil)

private theorem wordsOf_nil : wordsOf BinaryTree.nil = [0] := by decide

private theorem output_recordTwice (T : ℕ) (hT : 2 ≤ T) : recordTwice.output (Rec .empty) [] 0 T [] 0 =
    .ask (.call none) (0 : Word) fun _ => .ask (.call none) (0 : Word) fun _ => .done 0 := by
  obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le' hT
  have word (C : Prog.Store) (h : C.mem (C.aregs 0) = 0) : readBits C.mem (C.aregs 0) 64 = 0 :=
    (readBits_word ..).trans h
  rw [Prog.output, Prog.tree, Prog.Control.tree_succ (by decide), Prog.Control.next_of_some rfl]
  simp only [Prog.nextInstr, Prog.nextCall, ITree.ask_bind, ITree.done_bind, ITree.map_ask]
  refine congrArg₂ _ (word _ rfl) (funext fun a => ?_)
  rw [Prog.Control.tree_succ (by exact fun final => Nat.lt_irrefl 1 final.2), Prog.Control.next_of_some rfl]
  simp only [Prog.nextInstr, Prog.nextCall]
  refine congrArg₂ _ (word _ rfl) (funext fun b => ?_)
  simp only [ITree.done_bind]
  rw [Prog.Control.tree_final (by exact ⟨rfl, le_rfl⟩)]
  exact congrArg ITree.done (Subsingleton.elim ..)

/-- The program that calls the recorder twice executes the text. -/
theorem executes_twice : Executes .empty ⊤ [] [] (silence recordTwice) (twice.Shown .plain) (m := 0) ⊤ := by
  have one (s : Sight .empty) (e : s.1 = .note 0) : (Alg.note .nil : Alg noInterface Unit).Shown .plain [s] (some ()) :=
    Behavior.to_framed (.inr ⟨(), by simp [e, wordsOf_nil], fun _ _ => rfl⟩)
  have : Withheld none recordTwice := ⟨trivial⟩
  refine Traced.executes (.call fun _ _ => .call fun _ _ => .done fun s e s' e' => ?_) output_recordTwice
  exact ⟨_, [], (), by simp, idle_nil, .inr ⟨_, _, _, one s' e', one s e, rfl⟩, trivial⟩

/-- The empty program does not. -/
theorem not_executes_nil : ¬Executes .empty ⊤ [] [] .nil (twice.Shown .plain) (m := 0) ⊤ := fun h => by
  obtain ⟨_, ⟨-, ⟨⟩⟩ | ⟨_, _, _, ⟨_, l, rfl, -, ⟨-, ⟨⟩⟩ | ⟨_, words, -⟩⟩, -, events⟩⟩ := h.of_nil
  obtain rfl : l = [] := by simp_all
  simp [wordsOf_nil] at words

/-- The empty program does not execute a text that begins with a query: the exception of `ByLetters` (`Confers`,
`Converses`) does not excuse it. -/
theorem not_byLetters_nil {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc γ] {x : α}
    {L : Common.OracleClass I O} {q : I} {k : Option (O q) → Alg (Common.Ask I O) γ} :
    ¬Common.ByLetters .nil x L ((Common.query q).bind k) := fun executes => by
  obtain ⟨_, ⟨y, -, shown⟩ | ⟨-, strays⟩⟩ := (executes 0).of_nil
  · obtain ⟨_, _, _, exchange, -, whole⟩ := Alg.shown_bind.1 shown
    obtain ⟨_, _, _, -, fetch, rfl⟩ := Alg.shown_bind.1 exchange
    obtain ⟨_, _, _, round, -, rfl⟩ := Alg.shown_bind.1 (Alg.shown_round.1 fetch)
    obtain ⟨_, ⟨_, call, rfl, -, ⟨-, ⟨⟩⟩ | ⟨_, ⟨_, _, -, -, event⟩, -⟩⟩, -⟩ := Alg.shown_map.1 round
    obtain rfl : call = [] := by simp_all
    cases event
  · exact strays 0 fun _ _ _ last => by simp [exchanges, Transcript.base, Transcript.log] at last

/-- The silent program tells where the recorder is called. -/
theorem at?_silence {Ω Ξ : Type} (a : ℕ) : (P : Prog (Adjoin Ω) Ξ) → (pc : ℕ) →
    ((silence P).at? pc = some (.atom (.op .and a a a)) ↔ P.at? pc = some (.call (.name none) a))
  | .nil, _ => by simp [renameCalls, Prog.at?]
  | .cons i P, 0 => by
    rcases i with u | _ | ⟨(_ | _) | _, _⟩ | _ | _ | _ | _ | _ | _ <;> simp [renameCalls, Prog.at?]
    cases u <;> simp only [respell] <;> grind
  | .cons i P, pc + 1 => by
    rcases i with _ | _ | ⟨(_ | _) | _, _⟩ | _ | _ | _ | _ | _ | _ <;>
      simpa only [renameCalls, Prog.at?] using at?_silence a P pc

/-! ## The recorder is handed on -/

/-- A program that calls a guest with the one instruction `call`; unless said otherwise, this is a call of the only name
of the guest, which is bound by `b`. -/
def caller {Ω : Type} (b : Binding Ω Empty Ω) (call : Instr Unit Empty := .call (.name ()) 0) : Prog Ω Empty :=
  .cons (.call (.text (fun _ => (0, 0)) nofun (.cons call .nil) (fun _ => b) nofun ⟨0, 0, none, 0⟩) 0) .nil

/-- The guest reaches the recorder that is handed on to it. -/
theorem output_caller : (caller (.same none)).output (Rec .empty) [] 0 3 [] 0 =
    .ask (.call none) (0 : Word) fun _ => .done 0 :=
  congrArg₂ _ (readBits_word ..) (funext fun _ => congrArg ITree.done (Subsingleton.elim ..))

/-- In the silent program the call that the guest makes is dropped. -/
theorem silence_caller : silence (caller (Ω := Adjoin Empty) (.same none)) =
    caller (.code (.cons (.jmp 1) .nil)) (.atom (.op .and 0 0 0)) := by
  simp [caller, renameCalls, renameBound, handedOn]
  exact funext nofun

/-- It is not a program in which a handler answers the call. -/
example (b : Binding Empty Empty Empty) : silence (caller (.same none)) ≠ caller b := by
  rw [silence_caller]
  simp [caller]

/-- The silent program runs as the program that hands the recorder on, without the call of the recorder. -/
example : (caller (.code (.cons (.jmp 1) .nil)) (.atom (.op .and 0 0 0))).output noOracle [] 0 3 [] 0 =
    .done 0 := by
  rw [← silence_caller, output_silence, output_caller]
  rfl

/-- A program that hands the recorder on does not count for `Executes`. -/
theorem not_voices_caller (P : Prog Empty Empty) : ¬Voices (caller (.same none)) P :=
  fun voices => (voices.2.1 ()).1 rfl

/-- The program in which the handler answers the call records nothing: it does not execute the text whose record the
program shows that hands the recorder on. -/
theorem not_executes_caller :
    ¬Executes .empty ⊤ [] [] (caller (.code .nil)) ((Alg.note .nil : Alg noInterface Unit).Shown .plain)
    (m := 0) ⊤ := by
  intro h
  have quiet : (louder (caller (.code .nil))).output (Rec .empty) [] 0 4 [] 0 = .done 0 := by
    simp only [caller, louder]
    exact congrArg ITree.done (Subsingleton.elim ..)
  obtain ⟨l, _, events, ⟨first, l', rfl, -, ⟨-, ⟨⟩⟩ | ⟨_, words, -⟩⟩, -⟩ :=
    h.of_path (N := 4) (p := []) (r := 0) rfl (quiet ▸ .done _) nofun
  obtain rfl : l' = [] := by simp_all [eventsOf]
  simp [wordsOf_nil] at words

/-! ## Times and means -/

/-- A deterministic program has one output: `ExpTime` cannot hold for two different values. -/
example {α β : Type} [Enc α] [Enc β] [Enc.Injective β] {P c c' n n'} {x : α} {y y' : β}
    (h : Common.ExpTime P c n x (· = y)) (h' : Common.ExpTime P c' n' x (· = y')) : y = y' := by
  let N := 2 ^ (c * n) * (bitSize x + 2) ^ c + 2 ^ (c' * n') * (bitSize x + 2) ^ c' + bitSize y + bitSize y' + 1
  have all := TimeWithOracles.all_tree (n := N) h (Nat.cast_le.2 (by omega)) (by rintro _ rfl; omega)
  have all' := TimeWithOracles.all_tree (n := N) h' (Nat.cast_le.2 (by omega)) (by rintro _ rfl; omega)
  obtain ⟨_, _, path⟩ := all.exists_path
  obtain ⟨_, rfl, out⟩ := all.path path
  obtain ⟨_, rfl, out'⟩ := all'.path path
  exact out.unique out'

/-- The guard in `OracleLaw.mean`: a text that is not classical has the means of a classical text that never halts. -/
example {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {K : OracleLaw ar} {P : Prog Ω Empty} (hP : ¬P.classical)
    {ps T input m} (f : RunOutcome ar m → ENNReal) :
    K.mean P ps T input f = K.mean spin ps T input f := (OracleLaw.mean_eq_zero hP).trans mean_spin.symm

/-- A text that is one gate, or one call that takes a qubit, has mean zero and meets neither `HaltsWith` nor
`TimeWithOracles`; the empty text halts at once. -/
example {α β : Type} [Enc α] [Enc β] {K : OracleLaw .empty} {ps T input m} {f : RunOutcome .empty m → ENNReal} {x : α}
    {t s : ℝ} {ok : β → Prop} {P : Prog Empty Empty} (quantum : P = .cons (.qgate .h fun _ => 0) .nil ∨
      P = .cons (.call (.text (Ω' := Empty) (Ξ' := Empty) nofun nofun .nil nofun nofun ⟨0, 0, some 1, 0⟩) 0) .nil) :
    K.mean P ps T input f = 0 ∧ ¬HaltsWith .empty P ps T input ∧ ¬TimeWithOracles .empty P x t (space := s) ok ∧
      HaltsWith .empty .nil [] T input := by
  have hP : ¬P.classical := by rcases quantum with rfl | rfl <;> simp [Prog.classical]
  refine ⟨OracleLaw.mean_eq_zero hP, (hP ·.1), (hP ·.1), Tape.haltsWith_iff.2 ⟨rfl, ?_⟩⟩
  rw [Timely, Prog.tree, Prog.Control.tree_final (Prog.Control.final_root.2 rfl)]
  exact .done T.zero_le

end QL.Consistency
