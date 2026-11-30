/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Compose.Then
public import QL.Machine.Recorded.Stopped
public import QL.Machine.Runs.Halting
import QL.Machine.Recorded.TraceSide
import QL.Machine.Events.Occurs
import QL.Machine.Recorded.Alike
import QL.Machine.Recorded.StoppedLaw
import Crypto.Machine.Paths
import Crypto.Machine.Width
import Crypto.Comp.Outside

/-! # A text that prepares the start of a given program

`Prefaces F ps input l ps' input' T S`: the classical text `F` turns the first store for `ps` and `input` into the one
for `ps'` and `input'`. Then `F.before A` records `l` and goes on as `A` does when it is told `ps'` and given `input'`,
whatever the program `A` is. -/

public section

namespace QL.Machine

open Crypto Crypto.Comp ITree Prog Tape

variable {Ω Ξ α : Type}

/-- The words `l` are recorded. -/
@[expose] def notes (ar : Arity Ω Empty) : List Word → Comp (Rec ar) Unit
  | [] => .done ()
  | x :: l => .ask (.call none) x fun _ => notes ar l

section
variable {ar : Arity Ω Empty} {l : List Word}

theorem notes_append (l l' : List Word) : notes ar (l ++ l') = (notes ar l).bind fun _ => notes ar l' := by
  induction l <;> simp [notes, *]

theorem mute_notes : mute (notes ar l) = .done () := by induction l <;> simp [notes, mute, *]

private theorem classical_notes : (notes ar l).Classical := by
  induction l with
  | nil => trivial
  | cons _ _ ih => exact fun _ => ih

theorem exists_path_notes : ∃ p, (notes ar l).Path p () ∧ eventsOf 0 p = l.map .note := by
  induction l with
  | nil => exact ⟨_, .done _, rfl⟩
  | cons _ _ ih => exact have ⟨_, path, events⟩ := ih; ⟨_, .ask (0 : BitVec 0) path, congrArg (_ :: ·) events⟩

theorem all_notes : (notes ar l).All fun p _ =>
    Trace.exchanges (ar := recording ar) p = l.map (⟨none, ·, (0 : BitVec 0)⟩) := by
  induction l with
  | nil => exact .done rfl
  | cons _ _ ih =>
    exact .ask ⟨0⟩ fun r => ih.mono fun _ _ e => Subsingleton.elim (α := BitVec 0) 0 r ▸ congrArg (_ :: ·) e

variable (ar) in
/-- The recorder among more names. -/
@[expose] def recorder : (Rec .empty).Hom (Rec ar) where
  call := Option.map Empty.elim
  qcall := id
  inW_eq | none => rfl
  outW_eq | none => rfl
  a_eq := nofun
  b_eq := nofun

theorem mapNames_notes : mapNames (recorder ar) (notes .empty l) = notes ar l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact congrArg (ITree.ask _ _) (funext fun _ => ih)

/-- A classical computation with the recorder alone records some words. -/
theorem exists_eq_notes {t : Comp (Rec .empty) α} (classical : t.Classical) (total : t.Total) :
    ∃ l a, t = (notes _ l).map fun _ => a := by
  induction t, classical using Classical.effect_induction with
  | done a => exact ⟨[], a, rfl⟩
  | abort => exact (not_all_abort _ total).elim
  | call o x _ _ ih =>
    obtain _ | ⟨⟨⟩⟩ := o
    obtain ⟨l, a, rest⟩ := ih 0 (total.next _)
    exact ⟨x :: l, a, congrArg (ITree.ask _ _) (funext fun r => Subsingleton.elim (α := BitVec 0) 0 r ▸ rest)⟩

end

/-- Within `T` steps, its text and `ps` being paid, and `S` words, `F` records `l` and leaves nothing but the first
store for `ps'` and `input'`. -/
structure Prefaces (F : Prog (Adjoin Empty) Empty) (ps : List ℕ) (input l : List Word) (ps' : List ℕ)
    (input' : List Word) (T : ℕ) (S : ℕ∞) : Prop where
  ends : F.Ends
  classical : F.Classical
  withheld : Withheld none F
  runs : ∀ w, F.Runs (Rec .empty) w 0 (Store.start ps input).forget (notes _ l) fun _ D κ =>
    D = (Store.start ps' input').forget ∧ startCost(F, ps) + κ.steps ≤ T ∧ κ.space ≤ S

/-- `F` without its records, among any names. -/
abbrev _root_.Crypto.Prog.opening (F : Prog (Adjoin Empty) Empty) : Prog Ω Ξ :=
    (silence F).mapNames Empty.elim Empty.elim

/-- `F` without its records, then `A`. -/
@[expose] def _root_.Crypto.Prog.before (F : Prog (Adjoin Empty) Empty) (A : Prog Ω Ξ) : Prog Ω Ξ :=
  F.opening.andThen A

variable {F G : Prog (Adjoin Empty) Empty} {A : Prog Ω Empty} {B : Prog Ω Ξ}

theorem before_eq : F.before A = ((silence F).mapNames Empty.elim id).andThen A :=
  congrArg (fun g => ((silence F).mapNames Empty.elim g).andThen A) (funext nofun)

theorem IsHost.before {Ωg Ξg : Type} {F : Prog Ωg Ξg → Prog (Adjoin Empty) Empty} (h : IsHost F)
    [∀ G, Withheld none (F G)] (A : Prog Ω Empty) : IsHost fun G => (F G).before A := by
  simpa only [before_eq] using (h.silence.mapNames _).andThen A

theorem length_before : (F.before B).length = F.length + B.length := by
  rw [before, length_andThen, length_mapNames, length_silence]

theorem classical_before (hF : F.Classical) (hB : B.Classical) : (F.before B).Classical :=
  ((classical_mapNames ..).2 (classical_silence.2 hF)).andThen hB

theorem before_andThen : (F.andThen G).before A = F.before (G.before A) := by
  rw [before_eq, before_eq, before_eq, silence, (Respells.renameCalls id).andThen, (Respells.mapNames _).andThen,
    andThen_assoc]

/-- The same with the records. -/
private def aloud (F : Prog (Adjoin Empty) Empty) (A : Prog Ω Empty) : Prog (Adjoin Ω) Empty :=
  (F.mapNames (Option.map Empty.elim) id).andThen (louder A)

theorem _root_.QL.Ceases.steps [DecidableEq Ω] {ar : Arity Ω Empty} {ps N input} (h : Ceases ar A ps N input) :
    (A.tree ar.qsig 0 0 (.start ps input) N).All fun _ y => y.2.steps ≤ N :=
  h.steps_le.mono fun _ _ => le_of_add_le_right

namespace Prefaces

variable {ps ps' ps'' : List ℕ} {input input' input'' l l' : List Word} {T T' N f f' w m : ℕ} {S S' : ℕ∞}

theorem mono (h : Prefaces F ps input l ps' input' T S) (hT : T ≤ T') (hS : S ≤ S') :
    Prefaces F ps input l ps' input' T' S' :=
  { h with runs w := (h.runs w).mono fun _ _ _ r => ⟨r.1, r.2.1.trans hT, r.2.2.trans hS⟩ }

theorem trans (h : Prefaces F ps input l ps' input' T S) (h' : Prefaces G ps' input' l' ps'' input'' T' S) :
    Prefaces (F.andThen G) ps input (l ++ l') ps'' input'' (T + T') S := by
  have := h.withheld
  have := h'.withheld
  refine ⟨h.ends.andThen h'.ends, h.classical.andThen h'.classical, inferInstance, fun w => ?_⟩
  rw [notes_append, length_andThen]
  refine (h.runs w).andThen h.ends ?_
  rintro _ _ κ ⟨rfl, steps, space⟩
  refine (h'.runs w).mono fun _ _ _ ⟨store, steps', space'⟩ => ⟨store, by rw [Cost.add_steps]; omega, ?_⟩
  rw [Cost.add_space, Nat.mono_cast.map_max]
  exact max_le space space'

/-- What is told and given counts only through the first store. -/
theorem congr (h : Prefaces F ps input l ps' input' T S) (same : Store.start ps' input' = .start ps'' input'') :
    Prefaces F ps input l ps'' input'' T S := { h with runs := same ▸ h.runs }

/-- How the last stores and the costs of `F.before A` and of `A` are related. -/
structure After (F : Prog (Adjoin Empty) Empty) (ps : List ℕ) (input input' : List Word) (T : ℕ) (S : ℕ∞)
    (x y : Store × Cost) : Prop where
  store : x.1.forget = y.1.forget
  steps : startCost(F, ps) + x.2.steps ≤ T + y.2.steps
  space : x.2.space ≤ max S (y.2.space + input'.length : ℕ) + input.length

theorem After.result {x y} (h : After F ps input input' T S x y) (m : ℕ) : x.1.result m = y.1.result m :=
  (congrArg (Store.result · m) h.store :)

private theorem rel_andThen {Θ : QSig Ω Ξ} {E A : Prog Ω Ξ} {s : Comp Θ Unit} (ends : E.Ends)
    (first : E.Runs Θ w 0 (Store.start ps input).forget s fun _ D κ =>
      D = (Store.start ps' input').forget ∧ startCost(F, ps) + κ.steps ≤ T ∧ κ.space ≤ S)
    (all : (A.tree Θ w 0 (.start ps' input') f).All fun _ y => y.2.steps ≤ N) (late : T + N ≤ f') :
    Rel (After F ps input input' T S) ((E.andThen A).tree Θ w 0 (.start ps input) f')
      (s.bind fun _ => A.tree Θ w 0 (.start ps' input') f) := by
  have run := first.andThen (A := A) (k := fun _ => A.tree Θ w 0 (.start ps' input') f) (R := fun y D κ =>
    D = y.1.forget ∧ startCost(F, ps) + κ.steps ≤ T + y.2.steps ∧
      κ.space ≤ max S (y.2.space + input'.length : ℕ)) ends (by
    rintro _ _ κ ⟨rfl, steps, space⟩
    refine (runs_guest all.total).mono fun _ _ _ ⟨store, steps', space'⟩ => ⟨store, by rw [Cost.add_steps]; omega, ?_⟩
    rw [Cost.add_space, Nat.mono_cast.map_max]
    exact max_le_max space (Nat.cast_le.2 space'))
  refine ((tree_of_forget_eq (C := (Store.start ps input).forget) (D := .start ps input) rfl f').trans (run.rel_tree
      ?_)).mono ?_
  · intro _ _ _ _ path r
    obtain ⟨_, _, _, -, path, -⟩ := path_bind.1 path
    have := all.path path
    omega
  · rintro x y ⟨z, ⟨store, steps, space⟩, κ, le, same, steps', space'⟩
    refine ⟨by rw [store, same], by have := le.1; omega, space.trans ?_⟩
    rw [show (Store.start ps input).forget.inputs = 0 by simp [Store.inputs], add_zero]
    exact add_le_add ((Nat.cast_le.2 le.2).trans space') (Store.inputs_start ..)

variable (h : Prefaces F ps input l ps' input' T S)
include h

/-- The prepared run has the effects, the results and the qubits of the run of `A`; the costs add. -/
theorem rel_tree {Θ : QSig Ω Ξ} (all : (B.tree Θ w 0 (.start ps' input') f).All fun _ y => y.2.steps ≤ N)
    (late : T + N ≤ f') : Rel (After F ps input input' T S) ((F.before B).tree Θ w 0 (.start ps input) f')
      (B.tree Θ w 0 (.start ps' input') f) := by
  have quiet := (runs_silence (h.runs w)).mapNames (noNames Θ)
  rw [mute_notes, show (noNames Θ).qcall = Empty.elim from funext nofun,
    show (noNames Θ).call = Empty.elim from funext nofun] at quiet
  exact rel_andThen (s := .done ()) (h.ends.silence.mapNames _) quiet all late

theorem output_before {Θ : QSig Ω Ξ} (all : (B.tree Θ w 0 (.start ps' input') f).All fun _ y => y.2.steps ≤ N)
    (late : T + N ≤ f') (m : ℕ) : (F.before B).output Θ ps w f' input m = B.output Θ ps' w f input' m :=
  Rel.map_eq ((h.rel_tree all late).mono fun _ _ same => same.result m)

theorem qubitsWithin {Θ : QSig Ω Empty} {s} (all : (A.tree Θ w 0 (.start ps' input') f).All fun _ y => y.2.steps ≤ N)
    (few : QubitsWithin s w (A.tree Θ w 0 (.start ps' input') f)) (n : ℕ) :
    QubitsWithin s w ((F.before A).tree Θ w 0 (.start ps input) n) :=
  qubitsWithin_of_le (le_max_left n (T + N)) ((h.rel_tree all (le_max_right ..)).qubitsWithin few)

private theorem withheld_aloud : Withheld none (aloud F A) :=
  have : Withheld none (F.mapNames (Option.map (Empty.elim : _ → Ω)) id) :=
    ⟨(Respells.mapNames _).withholds (n := (· = none)) (by rintro (_ | ⟨⟨⟩⟩) _ _ _; rfl) F
      (by convert F.withholds_bot; simp) h.withheld.withholds⟩
  inferInstanceAs (Withheld none (andThen ..))

private theorem silence_aloud : silence (aloud F A) = F.before A := by
  rw [before_eq, aloud, silence, (Respells.renameCalls id).andThen, ← silence, ← silence, silence_louder]
  refine congrArg (andThen · A) (((Respells.mapNames _).comp (.renameCalls id)).ext
    ((Respells.renameCalls id).comp (.mapNames _)) (by rintro (_ | ⟨⟨⟩⟩) out; exact (out rfl).elim) ?_ F
    h.withheld.withholds)
  rintro (u | _ | ⟨(_ | ⟨⟨⟩⟩) | _, _⟩ | _ | _ | ⟨⟨⟩⟩ | _ | _) flat
  case call.text => cases flat
  all_goals simp [renameCalls, Prog.mapNames, Instr.mapNames, Callee.mapNames]

section
variable {ar : Arity Ω Empty} (all : (A.tree ar.qsig 0 0 (.start ps' input') f).All fun _ y => y.2.steps ≤ N)
include all

omit h in
private theorem steps_louder_le :
    ((louder A).tree (Rec ar) 0 0 (.start ps' input') f).All fun _ y => y.2.steps ≤ 2 * N :=
  (all_tree_louder all).mono fun _ _ ⟨_, loud, _⟩ => by omega

private theorem rel_aloud (far : T + 2 * N ≤ f') : Rel (After F ps input input' T S)
    ((aloud F A).tree (Rec ar) 0 0 (.start ps input) f')
    ((notes ar l).bind fun _ => (louder A).tree (Rec ar) 0 0 (.start ps' input') f) :=
  rel_andThen (h.ends.mapNames _) (mapNames_notes ▸ (h.runs 0).mapNames (recorder ar)) (steps_louder_le all) far

private theorem output_aloud (far : T + 2 * N ≤ f') : (aloud F A).output (Rec ar) ps 0 f' input m =
    (notes ar l).bind fun _ => (louder A).output (Rec ar) ps' 0 f input' m :=
  (Rel.map_eq ((h.rel_aloud all far).mono fun _ _ same => same.result m)).trans (map_bind ..)

end

/-- The records of `F` are seen, and then what `A` executes. -/
theorem executes_after {A : Prog Empty Empty}
    (all : (A.tree noOracle 0 0 (.start ps' input') f).All fun _ y => y.2.steps ≤ N) {fair}
    {B : Behavior (Sight .empty) α} {spells : BitVec m → α → Prop} (run : Executes .empty fair ps' input' A B spells) :
    Executes .empty fair ps input (F.before A)
      (fun s o => ∃ s₁ s₂, s = s₁ ++ s₂ ∧ s₁.map (·.1) = l.map .note ∧ B s₂ o) spells := by
  obtain ⟨p, path, events⟩ := exists_path_notes (ar := .empty) (l := l)
  have := h.withheld_aloud (A := A)
  exact h.silence_aloud ▸ events ▸ run.of_output_after (steps_louder_le all).total classical_notes path
    fun _ => h.output_aloud all

theorem timely {ar : Arity Ω Ξ} (halts : Timely ar B ps' N input' w) (late : N + T ≤ T') :
    Timely ar (F.before B) ps T' input w := by
  have rel := h.rel_tree (N := N) (halts.mono fun _ _ => by omega) (f' := T') (by omega)
  refine (rel.total halts.total).of_path fun es _ path => ?_
  obtain ⟨_, path', same⟩ := rel.path path
  have time := halts.path path'
  have steps := same.steps
  rw [length_before]
  omega

variable {ar : Arity Ω Empty} [DecidableEq Ω] (halts : Ceases ar A ps' N input') (late : N + T ≤ T')
include halts late

theorem ceases : Ceases ar (F.before A) ps T' input := ceases_iff.2 (h.timely (ceases_iff.1 halts) late)

theorem mean (hA : A.Classical) (K : OracleLaw ar) (g : BitVec m → Transcript ar → ENNReal) :
    (K.mean (F.before A) ps T' input fun r => g r.out r.side) = K.mean A ps' N input' fun r => g r.out r.side := by
  rw [mean_output (classical_before h.classical hA) (h.ceases halts late).timely, mean_output hA halts.timely,
    h.output_before halts.steps (by omega)]

theorem side {O : Oracle ar} {r} (run : r ∈ runsWith (F.before A) ps T' input O m) :
    ∃ O : Oracle ar, ∃ r' ∈ runsWith A ps' N input' O m, r'.side = r.side := by
  obtain ⟨r₀, run₀, halted, -⟩ := exists_reread 0 run
  obtain ⟨es, _, path, along⟩ := Tape.path_of_halted run (halted.symm.trans (h.ceases halts late O _ run₀).1)
  obtain ⟨_, path', -⟩ := (h.rel_tree halts.steps (f' := T') (by omega)).path path
  obtain ⟨O', r', run', -, along'⟩ := Tape.halted_of_path (m := m) path' (halts.timely _ _ path')
  exact ⟨O', r', run', List.reverse_injective (along'.side.trans along.side.symm)⟩

end Prefaces

/-! ## Nothing is recorded -/

namespace Prefaces

variable {ps ps' : List ℕ} {input input' : List Word} {T T' N m : ℕ} {S : ℕ∞} [DecidableEq Ω] {ar : Arity Ω Empty}
  (h : Prefaces F ps input [] ps' input' T S) (hA : A.Classical)
include h hA

theorem executes {f fair} (all : (A.tree ar.qsig 0 0 (.start ps' input') f).All fun _ y => y.2.steps ≤ N)
    {B : Behavior (Sight ar) α} {spells : BitVec m → α → Prop}
    (run : Executes ar fair ps' input' A B spells) : Executes ar fair ps input (F.before A) B spells := by
  have := h.withheld_aloud (A := A)
  exact h.silence_aloud ▸ run.of_rel hA (classical_silence.1 (h.silence_aloud ▸ classical_before h.classical hA))
    (steps_louder_le all).total ((h.rel_aloud all le_rfl).flip.mono fun _ _ same _ spelt => same.result m ▸ spelt)

theorem stopped (halts : Ceases ar A ps' N input') (late : N + T ≤ T') :
    stopped ar (F.before A) ps input T' m = stopped ar A ps' input' N m := by
  have ends : HaltsWith ar (silence (aloud F A)) ps T' input :=
    h.silence_aloud ▸ ⟨classical_before h.classical hA, h.ceases halts late⟩
  have := h.withheld_aloud (A := A)
  rw [← h.silence_aloud, stopped_eq ends (le_max_left _ _), h.output_aloud halts.steps (le_max_right ..),
    ← silence_louder A,
    stopped_eq (by rw [silence_louder]; exact ⟨hA, halts⟩) le_rfl, silence_louder]
  rfl

end Prefaces

end QL.Machine
