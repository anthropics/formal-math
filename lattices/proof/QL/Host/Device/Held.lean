/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Events.Traces
public import QL.Host.Device.Record
public import QLStatement.Base.Tie.Circuit.Alone
import QL.Machine.Recorded.Louder
import Crypto.Machine.Paths
import QLStatement.Base.Tasks.Gram
import QL.Machine.Events.Occurs
public import QL.Machine.Text.Withheld

/-! # Programs that hold qubits only while they run a circuit -/

public section

namespace QL

open Crypto Crypto.Comp ITree

variable {Ω α β : Type} {ar : Arity Ω Empty}

/-! ## Events -/

/-- A gate or a measurement. -/
@[expose] def Event.Works : Event ar → Prop
  | .act (.gate ..) | .act (.read ..) => True
  | _ => False

/-- The events of a machine that holds `w` qubits. It writes records only while it holds none, and the qubits that it
then takes are put to work at once. -/
inductive Sparing : (w : ℕ) → List (Event ar) → Prop
  | nil : Sparing 0 []
  | note {x l} : Sparing 0 l → Sparing 0 (.note x :: l)
  | take {n e l} : e.Works → Sparing n (e :: l) → Sparing 0 (.act (.fresh 0 n) :: e :: l)
  | work {w e l} : 0 < w → e.Works → Sparing w l → Sparing w (e :: l)
  | more {w k l} : 0 < w → Sparing (w + k) l → Sparing w (.act (.fresh w k) :: l)
  | give {w k l} : 0 < w → Sparing (w - k) l → Sparing w (.act (.free k) :: l)

namespace Sparing

variable {l : List (Event ar)}

private theorem of_notes {xs : List Word} (h : Sparing 0 (xs.map .note ++ l)) : Sparing 0 l := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    cases h with
    | note h => exact ih h
    | work pos => cases pos

private theorem of_acts {acts : List QAct} {K : QBank} (h : Sparing K.W (acts.map .act ++ l)) :
    Sparing (acts.foldl QAct.apply K).W l := by
  induction acts generalizing K with
  | nil => exact h
  | cons a acts ih =>
    refine ih ?_
    generalize width : K.W = w, rest : acts.map Event.act ++ l = l₀ at h
    rw [List.map_cons, List.cons_append, rest] at h
    cases h with
    | take _ h | more _ h | give _ h => simpa [QAct.apply, QBank.extend, width] using h
    | work _ works h =>
      convert h using 1
      rcases a with ⟨_, qs⟩ | _ | _ | _ <;> simp only [QAct.apply] <;> try exact works.elim
      exacts [by cases qubits id K.W K.W _ qs <;> exact width, by split <;> exact width]

/-- Qubits are not taken for nothing. -/
private theorem idle_eq_nil {first : List (Sight ar)} (idle : Idle first) (h : Sparing 0 (first.map (·.1) ++ l))
    (next : ∀ e ∈ l.head?, ¬e.Works) : first = [] := by
  obtain _ | ⟨s, first⟩ := first
  · rfl
  have lazy : ∀ e ∈ (first.map (·.1) ++ l).head?, ¬e.Works := by
    obtain _ | ⟨s', first⟩ := first
    · exact next
    rintro _ ⟨⟩
    obtain ⟨_, _, e | e⟩ := idle s' (by simp) <;> simp [e, Event.Works]
  rw [List.map_cons, List.cons_append] at h
  generalize first.map (·.1) ++ l = l₀ at h lazy
  obtain ⟨_, _, e | e⟩ := idle s (.head _) <;> rw [e] at h <;> cases h
  case take works _ => exact (lazy _ rfl works).elim
  all_goals omega

end Sparing

/-- The branches lead from `n` qubits to `n` qubits. -/
private def Level (n : ℕ) (p : Branches) : Prop := ∀ l ∈ p, ∀ σ, (l.foldl QAct.apply ⟨n, σ⟩).W = n

private theorem Level.foldl {n p l} (h : Level n p) (mem : l ∈ p) {K : QBank} (width : K.W = n) :
    (l.foldl QAct.apply K).W = n := by
  subst width
  exact h l mem K.qs

private theorem Compiles.level {n J p X} {A B : X → Type} {C : ∀ x, Staged (A x) (B x)} {lay lay'}
    (h : Compiles (banks n J) p C lay lay') : Level n p := by
  have append {p q} (hp : Level n p) (hq : Level n q) : Level n ((banks n J).append p q) := by
    rintro _ ⟨l, first, l', second, rfl⟩ σ
    rw [List.foldl_append]
    exact hq.foldl second (hp l first σ)
  induction h with
  | step h | measured h => exact h.1.2
  | holds h | only h => exact fun l mem _ => by rw [Set.mem_singleton_iff.1 (h.1.subset mem)]; rfl
  | seq _ _ ih ih' => exact append ih ih'
  | before h _ ih => exact append h.1.2 ih
  | after _ h ih => exact append ih h.1.2
  | ctl _ ih | named _ ih | guarded _ _ _ ih | settled _ _ _ _ _ ih | occurring _ _ _ _ _ ih => exact ih

/-- A run begins by taking qubits; if none were held, none are held after it. -/
@[expose] def Behavior.Returns (B : Behavior (Sight ar) α) : Prop := ∀ l y, B l (some y) →
  ∃ base n b, l.map (·.1) = .act (.fresh base n) :: b ∧
    ∀ rest, base = 0 → Sparing 0 (l.map (·.1) ++ rest) → Sparing 0 rest

/-- Acts that give back all qubits, and records. -/
theorem Sparing.of_run {acts : List QAct} {xs : List Word} {rest : List (Event ar)}
    (back : (acts.foldl QAct.apply ⟨0, 0⟩).W = 0) (h : Sparing 0 (acts.map .act ++ xs.map .note ++ rest)) :
    Sparing 0 rest :=
  Sparing.of_notes (back ▸ Sparing.of_acts (K := ⟨0, 0⟩) (List.append_assoc .. ▸ h))

private theorem InputTrial.returns_following {Y : Type} {F : InputTrial Y} {plans} {m : ℕ} {read : BitVec m → Y} :
    (F.following (ar := ar) plans read).Returns := by
  rintro l y (⟨-, ⟨⟩⟩ | ⟨y, ⟨base, p, run, ⟨s, b, mem, out, events⟩, -⟩, -⟩)
  obtain ⟨n, J, j, _, _, _, write, body, _, last, -, written, compiles, -, -, measured, parts⟩ := run
  obtain ⟨l₀, mem₀, l₁, mem₁, l₂, mem₂, rfl⟩ := parts y b (Set.mem_biUnion out mem)
  refine ⟨base, n, _, events, ?_⟩
  rintro rest rfl sparing
  have unshifted (a : QAct) : a.shift 0 = a := by cases a <;> simp [QAct.shift]
  simp only [events, unshifted] at sparing
  refine sparing.of_run ?_
  have level := Level.foldl (measured y).1.1.2 mem₂ (compiles.level.foldl mem₁
    (Level.foldl written.1.2 mem₀ (K := QAct.apply ⟨0, 0⟩ (.fresh 0 n)) (Nat.zero_add n)))
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [show (QAct.apply _ (.free n)).W = _ - n from rfl, level, Nat.sub_self]

/-- Such a run is not preceded by idle events, and it takes its qubits when none are held. -/
private theorem Behavior.Returns.unframed {B : Behavior (Sight ar) α} (returns : B.Returns) {l a rest}
    (h : B.framed l (some a)) (sparing : Sparing 0 (l.map (·.1) ++ rest)) :
    (B l (some a) ∧ ∀ e ∈ l.head?, ∃ n, e.1 = .act (.fresh 0 n)) ∧ Sparing 0 rest := by
  obtain ⟨first, l, rfl, idle, run⟩ := h
  obtain ⟨base, n, b, events, after⟩ := returns _ _ run
  rw [List.map_append, List.append_assoc] at sparing
  obtain rfl := sparing.idle_eq_nil idle (by simp [events, Event.Works])
  obtain rfl : base = 0 := by
    rw [events, List.cons_append] at sparing
    generalize b ++ rest = l₀ at sparing
    cases sparing <;> omega
  refine ⟨⟨run, fun e head => ⟨n, ?_⟩⟩, after _ rfl sparing⟩
  have first := congrArg List.head? events
  rwa [List.head?_map, show l.head? = some e from head, Option.map_some, List.head?_cons, Option.some.injEq] at first

/-- An execution whose events are sparing shows nothing beside the records and the runs, of circuits or as in `B`. -/
theorem Alg.Shown.alone {S : Interface} {R : ∀ q, Set (InputTrial (S.Answer q))} {m : S.Query → ℕ}
    {read : ∀ q, BitVec (m q) → S.Answer q} {page} {B : ∀ q, Behavior (Sight ar) (S.Answer q)}
    (returns : ∀ q, (B q).Returns) {t : Alg S α} {l : List (Sight ar)} {a rest}
    (h : t.Shown ((Display.onInputs R read page).withCalls fun q l o =>
      (Display.onInputs R read page).call q l o ∨ (B q).framed l o) l (some a))
    (sparing : Sparing 0 (l.map (·.1) ++ rest)) :
    t.Shown ((Display.alone R read page).withCalls fun q l o => (Display.alone R read page).call q l o ∨
      B q l o ∧ ∀ e ∈ l.head?, ∃ n, e.1 = .act (.fresh 0 n)) l (some a) ∧ Sparing 0 rest := by
  induction t generalizing l rest with
  | pure => exact ⟨h, by simpa [h.1] using sparing⟩
  | ask q =>
    obtain ⟨first, l, rfl, idle, ⟨-, ⟨⟩⟩ | ⟨F, mem, run⟩⟩ | other := h
    · exact (InputTrial.returns_following.unframed ⟨first, l, rfl, idle, run⟩ sparing).imp_left
        fun run => .inl (.inr ⟨F, mem, run⟩)
    · exact ((returns q).unframed other sparing).imp_left .inr
  | note v =>
    obtain ⟨first, l, rfl, idle, ⟨-, ⟨⟩⟩ | ⟨_, events, same⟩⟩ := h
    rw [List.map_append, List.append_assoc, events] at sparing
    have words : wordsOf v ≠ [] := by
      cases v <;> simp [wordsOf, toWords, words, wordBits, bitSize, bitsOf, enc, BinaryTree.prefixCode]
    obtain ⟨x, xs, spelt⟩ := List.exists_cons_of_ne_nil words
    obtain rfl := sparing.idle_eq_nil idle (by simp [spelt, Event.Works])
    exact ⟨.inr ⟨_, events, same⟩, sparing.of_notes⟩
  | bind t k ih ih' =>
    obtain ⟨-, ⟨⟩⟩ | ⟨l₁, b, l₂, first, second, rfl⟩ := h
    rw [List.map_append, List.append_assoc] at sparing
    obtain ⟨first, sparing⟩ := ih first sparing
    exact (ih' b second sparing).imp_left fun second => .inr ⟨l₁, b, l₂, first, second, rfl⟩
  | loop b s ih =>
    change Behavior.Rounds _ s l _ at h
    generalize whole : some a = o at h
    induction h with
    | within | ended => cases whole
    | last one => exact (ih _ one sparing).imp_left .last
    | more one _ later =>
      rw [List.map_append, List.append_assoc] at sparing
      obtain ⟨one, sparing⟩ := ih _ one sparing
      exact (later sparing whole).imp_left (.more one)

/-! ## Computations and programs -/

namespace Machine

/-- The paths of a computation that begins with `w` qubits are sparing. -/
@[expose] def Spares (w : ℕ) (t : Comp (Rec ar) α) : Prop := ∀ p a, t.Path p a → Sparing w (eventsOf w p)

/-- The first effect is a gate or a measurement. -/
@[expose] def Starts {Θ : QSig Ω Empty} : Comp Θ α → Prop
  | .ask (.gate _) _ _ | .ask .measure _ _ => True
  | _ => False

section
variable {Θ : QSig Ω Empty} {t : Comp Θ α} (h : Starts t)
include h

theorem Starts.bind (k : α → Comp Θ β) : Starts (t.bind k) := by
  rcases t with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _, _, _⟩ <;> first | exact h | exact h.elim

theorem Starts.map (f : α → β) : Starts (t.map f) := by
  rcases t with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _, _, _⟩ <;> exact h

theorem Starts.rename (ρ : ℕ → ℕ) : Starts (rename ρ t) := by
  rcases t with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _, _, _⟩ <;> exact h

end

namespace Spares

theorem done (a : α) : Spares (ar := ar) 0 (.done a) := by
  rintro _ _ ⟨⟩
  exact .nil

theorem sent {t : Comp (Rec ar) α} (h : Spares 0 t) (l : List Word) : Spares 0 (sent l t) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    rintro _ a ⟨⟩
    exact .note (ih _ a ‹_›)

variable {φ : noOracle.Hom (Rec ar)} {u : Comp noOracle α} {k : α → Comp (Rec ar) β} {n w : ℕ}

private theorem inside (pos : 0 < n) (le : n ≤ w) (scope : ScopedFrom n w u) (h : ∀ a, Spares n (k a)) :
    Spares w ((mapNames φ u).bind k) := by
  induction u generalizing w with
  | done a => exact scope ▸ h a
  | ask e q f ih =>
    rcases e with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | g | _ | _ | _ | _ <;> rintro _ b ⟨⟩
    · exact .work (by omega) trivial (ih () le scope.2.2 _ b ‹_›)
    · exact .work (by omega) trivial (ih _ le (scope.2 _) _ b ‹_›)
    · exact .more (by omega) (ih () (le_add_right le) scope _ b ‹_›)
    · exact .give (by omega) (ih () (Nat.le_sub_of_add_le scope.1) scope.2 _ b ‹_›)
    · exact Empty.elim ‹_›

/-- A computation on new qubits that begins to work at once. -/
theorem run (pos : 0 < n) (scope : u.Scoped n) (begins : Starts u) (h : ∀ a, Spares 0 (k a)) :
    Spares 0 ((mapNames φ (withQubits n u)).bind k) := by
  have inner : Spares n ((mapNames φ u).bind fun a => .ask .free n fun _ => k a) := inside pos le_rfl scope fun a => by
    rintro _ b ⟨⟩
    exact .give pos (by simpa using h a _ b ‹_›)
  simp only [withQubits, Comp.alloc, free, pos.ne', ite_false, ask_bind, done_bind, mapNames_bind, mapNames,
    ITree.bind_assoc]
  rintro _ b ⟨⟩
  rename_i p _ path
  have later := inner p b path
  rcases u with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _, _, _⟩ <;> first | exact begins.elim | cases path
  all_goals exact .take trivial (by simpa [eventsOf] using later)

end Spares

end Machine

/-- On the branches that occur the events are sparing, wherever the records are made. -/
@[expose] def Frugal (P : Prog Empty Empty) (ps : List ℕ) (input : List Word) : Prop :=
  ∀ P', Voices P' P → ∀ m O (r : BitVec m) es, Occurs .empty ⊤ ps input P' O r es → Sparing 0 es

open Machine in
/-- A branch of `P'` that occurs is a path of every program that voices the same program. -/
theorem Occurs.path_of_silence [DecidableEq Ω] {P P' : Prog (Adjoin Ω) Empty} [own : Withheld none P]
    {fair ps input m O} {r : BitVec m} {es} (occurs : Occurs ar fair ps input P' O r es)
    (same : Voices P' (silence P)) :
    ∃ fuel p l, (P.tree (Rec ar) 0 0 (.start ps input) fuel).Path p l ∧ es = eventsOf 0 p := by
  obtain ⟨fuel, p, path, -, rfl⟩ := occurs.path
  obtain ⟨l, path, -⟩ := path_map.1 path
  obtain ⟨_, path, -⟩ := (rel_tree_louder_silence (ar := ar) same.2.withheld).flip.path path
  obtain ⟨_, path, -⟩ := (rel_tree_louder_silence (ar := ar) own).path (same.1 ▸ path)
  exact ⟨fuel, p, _, path, rfl⟩

open Machine in
theorem Frugal.of_spares {P : Prog (Adjoin Empty) Empty} [Withheld none P] {ps input N}
    (h : ∀ T ≥ N, Spares 0 (P.tree (Rec .empty) 0 0 (.start ps input) T)) : Frugal (silence P) ps input := by
  intro P' same m O r es occurs
  obtain ⟨fuel, p, _, path, rfl⟩ := occurs.path_of_silence same
  exact h _ (le_max_right fuel N) p _ (Prog.path_tree_mono path (le_max_left ..))

/-- A frugal program shows nothing beside the records and the runs of the circuits. -/
theorem Executes.alone {P : Prog Empty Empty} {ps input m} {B : Behavior (Sight .empty) α}
    {spells : BitVec m → α → Prop} (h : Executes .empty ⊤ ps input P B spells) (frugal : Frugal P ps input)
    {B' : Behavior (Sight .empty) β}
    (le : ∀ l a rest, B l (some a) → Sparing 0 (l.map (·.1) ++ rest) → (∃ b, B' l (some b)) ∧ Sparing 0 rest) :
    ∃ P', Voices P' P ∧ ∀ O (r : BitVec m) es, Occurs .empty ⊤ ps input P' O r es →
      ∃ b, B' (annotate {es | ∃ r : BitVec m, Occurs .empty ⊤ ps input P' O r es} es) (some b) := by
  obtain ⟨P', silent, h⟩ := h
  refine ⟨P', silent, fun O r es occurs => ?_⟩
  obtain ⟨l, last, a, seen, idle, run, -⟩ := h O r es occurs
  have sparing := frugal P' silent m O r es occurs
  rw [← Machine.map_fst_annotate _ es, seen, List.map_append] at sparing
  obtain ⟨shown, rest⟩ := le l a _ run sparing
  obtain rfl := Sparing.idle_eq_nil (l := []) idle (by simpa using rest) nofun
  simpa [seen] using shown

end QL
