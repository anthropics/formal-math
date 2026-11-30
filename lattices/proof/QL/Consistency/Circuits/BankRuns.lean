/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Consistency.Runs.Weights
public import QL.Consistency.Circuits.Banks
public import QLStatement.P01.Tables
public import QL.Quantum.Long.Closings.Written
import QL.P01.SharpEnds.Close
import QL.Close.Words.Shapes
import QL.Machine.Runs.Halting
import Mathlib.Data.List.DropRight

/-! # A quantum program that executes a text, and halts, has the law of the text

The calls of the text are runs of printed circuits on the qubits of the machine (`RunsOnInputs`, `WritesOnInput`). -/

public section

open scoped ENNReal ComplexOrder

namespace QL.Consistency

open Crypto QAct Machine Filter Topology

/-! ## Points: the events up to the last record -/

private def isAct : Event Arity.empty → Bool
  | .act _ => true
  | _ => false

/-- There are acts only. -/
private def Acts (l : Events) : Prop := ∀ e ∈ l, isAct e

private theorem Acts.append {l l'} (h : Acts l) (h' : Acts l') : Acts (l ++ l') := List.forall_mem_append.2 ⟨h, h'⟩

private theorem acts_map {ι : Type} (f : ι → QAct) (l : List ι) : Acts (l.map fun i => .act (f i)) :=
  List.forall_mem_map.2 fun _ _ => rfl

private theorem acts_of_idle {l : List (Sight .empty)} (h : Idle l) : Acts (l.map (·.1)) :=
  List.forall_mem_map.2 fun e mem => by obtain ⟨_, _, act | act⟩ := h e mem <;> rw [act] <;> rfl

/-- Without the acts at the end. -/
private def trim (v : Events) : Events := v.rdropWhile isAct

variable {α : Type} {T : Set Events} {u v A A' r : Events} {ws ws' : List Word}

private theorem exists_acts (v : Events) : ∃ A, Acts A ∧ v = trim v ++ A :=
  ⟨_, fun _ => List.mem_rtakeWhile_imp, List.rdropWhile_append_rtakeWhile.symm⟩

private theorem trim_append (h : Acts A) : trim (v ++ A) = trim v := by
  induction A using List.reverseRecOn with
  | nil => simp
  | append_singleton A e ih =>
    rw [← List.append_assoc, trim, List.rdropWhile_concat_pos _ _ _ (h e (by simp))]
    exact ih fun _ mem => h _ (by simp [mem])

private theorem trim_notes (ne : ws ≠ []) : trim (v ++ ws.map .note) = v ++ ws.map .note := by
  obtain ⟨ws, w, rfl⟩ := (List.eq_nil_or_concat' ws).resolve_left ne
  rw [List.map_append, ← List.append_assoc]
  exact List.rdropWhile_concat_neg _ _ _ (by simp [isAct])

private theorem trim_prefix (v l : Events) : trim v <+: trim (v ++ l) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l e ih =>
    rw [← List.append_assoc, trim, trim, List.rdropWhile_concat]
    split
    exacts [ih, (List.rdropWhile_prefix ..).trans (by simp)]

/-- The first record is found where the acts end. -/
private theorem eq_of_notes (h : Acts A) (h' : Acts A') (ne : ws ≠ []) (length : ws.length = ws'.length)
    (begins : A ++ ws.map .note <+: r) (begins' : A' ++ ws'.map .note <+: r) : A = A' ∧ ws = ws' := by
  have front {A ws} (h : Acts A) (ne : ws ≠ []) (begins : A ++ List.map .note ws <+: r) : r.takeWhile isAct = A := by
    obtain ⟨w, ws, rfl⟩ := List.exists_cons_of_ne_nil ne
    obtain ⟨_, rfl⟩ := begins
    simp [List.takeWhile_append_of_pos h, isAct]
  obtain rfl := (front h ne begins).symm.trans (front h' (by rintro rfl; simp_all) begins')
  have same := (List.prefix_of_prefix_length_le begins begins' (by simp [length])).eq_of_length (by simp [length])
  exact ⟨rfl, List.map_injective_iff.2 (fun _ _ => Event.note.inj) (List.append_cancel_left same)⟩

/-- A point weighs as much as the branches through it. -/
private noncomputable def Branching.ledger (h : Branching T) : Ledger (Sight .empty) Events where
  Seen l := ∃ r ∈ T, l <+: annotate T r
  point l := trim (l.map (·.1))
  weight := through T
  earlier _ _ := fun ⟨r, mem, begins⟩ => ⟨r, mem, (List.prefix_append ..).trans begins⟩
  finite _ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.through_le
  fades _ _ zero := le_zero_iff.1 ((through_anti (List.map_append ▸ trim_prefix ..)).trans_eq zero)

namespace Branching

variable (h : Branching T)

private theorem begins_of_seen {l} (seen : h.ledger.Seen l) : Begins T (l.map (·.1)) :=
  have ⟨r, mem, begins⟩ := seen; ⟨r, mem, map_fst_annotate T r ▸ begins.map _⟩

private theorem snd_of_seen {l e l'} (seen : h.ledger.Seen (l ++ e :: l')) : e.2 = {r | l.map (·.1) ++ r ∈ T} := by
  obtain ⟨r, -, rest, eq⟩ := seen
  have events : r = l.map (·.1) ++ e.1 :: (l' ++ rest).map (·.1) := by simpa [← eq] using (map_fst_annotate T r).symm
  rw [events, annotate_append, List.append_assoc] at eq
  have next := (List.append_inj eq (by simp [annotate])).2
  simp only [annotate, List.mapIdx_cons, List.cons_append, List.cons.injEq] at next
  simpa using congrArg Prod.snd next.1

/-- Idle events lead to a point `v₀`, from which `B` is executed. -/
private theorem of_framed {B : Behavior (Sight .empty) α} {a} (leads : h.ledger.Leads B.framed u v a) :
    ∃ past l, h.ledger.Seen (past ++ l) ∧ trim (past.map (·.1)) = u ∧ trim (past.map (·.1) ++ l.map (·.1)) = v ∧
      B l (some a) := by
  obtain ⟨past, _, seen, rfl, rfl, first, l, rfl, idle, run⟩ := leads
  refine ⟨past ++ first, l, List.append_assoc .. ▸ seen, ?_, by simp [ledger], run⟩
  rw [List.map_append, trim_append (acts_of_idle idle)]
  rfl

private theorem weighs_note (ws : List Word) :
    h.ledger.Weighs (Behavior.framed (.once fun _ l => l.map (·.1) = ws.map .note)) (· ()) := by
  intro u g
  have shape v (a : Unit)
      (leads : h.ledger.Leads (Behavior.framed (.once fun _ l => l.map (·.1) = ws.map .note)) u v a) : trim u = u ∧
      ∃ A, Acts A ∧ v = trim (u ++ A ++ ws.map .note) := by
    obtain ⟨past, l, -, rfl, rfl, ⟨-, ⟨⟩⟩ | ⟨_, words, -⟩⟩ := h.of_framed leads
    obtain ⟨A, acts, e⟩ := exists_acts (past.map (·.1))
    exact ⟨List.rdropWhile_idempotent .., A, acts, by rw [← e, words]⟩
  obtain rfl | ne := eq_or_ne ws []
  · refine total_le_of_eq fun v a leads => ?_
    obtain ⟨trimmed, A, acts, rfl⟩ := shape v a leads
    exact ⟨by simp [trim_append acts, trimmed], rfl⟩
  simp only [trim_notes ne] at shape
  refine total_through_le (fun v a leads => ?_) fun v a v' a' leads leads' le => ?_
  · obtain ⟨-, A, -, rfl⟩ := shape v a leads
    exact ⟨by simp, le_rfl⟩
  · obtain ⟨-, A, acts, rfl⟩ := shape v a leads
    obtain ⟨-, A', acts', rfl⟩ := shape v' a' leads'
    rw [(eq_of_notes acts acts' ne rfl (by simpa using le) List.prefix_rfl).1]

/-! ## A run of a circuit -/

variable {Y : Type} {R : Set (InputTrial Y)} {m : ℕ} {read : BitVec m → Y} {g : Y → ℝ≥0∞} {c : ℝ≥0∞}
  {book : Set (List Bool) → Set QAct.Plan}

/-- A call of `Display.onInputs`. -/
private abbrev oneOf (R : Set (InputTrial Y)) (read : BitVec m → Y) (book : Set (List Bool) → Set QAct.Plan) :
    Behavior (Sight .empty) Y :=
  .framed fun l o => l = [] ∧ o = none ∨ ∃ F ∈ R, F.following (F.lookUp book) read l o

/-- All branches through `v` go on with a run of one circuit in `R`. -/
private def Starts (T : Set Events) (R : Set (InputTrial Y)) (read : BitVec m → Y) (v : Events) : Prop :=
  ∃ F ∈ R, ∃ (base : ℕ) (p : BitVec m → Branches), F.RunBy (fun y => ⋃ s ∈ read ⁻¹' {y}, p s) ∧
    ∀ r, v ++ r ∈ T → ∃ s, ∃ b ∈ p s, b.map (fun a => .act (a.shift base)) ++ (toWords s).map .note <+: r

include h in
/-- Born's rule for the branches through `v`. -/
private theorem total_le_born (halts : 1 ≤ through T []) (begins : Begins T v) {F : InputTrial Y} {μ : PMF Y}
    (law : (F.R F.input).HasLaw μ) {p : Y → Branches} (run : F.RunBy p) (base : ℕ) :
    total (through T) (fun v' y => ∃ b ∈ p y, v' = v ++ b.map fun a => .act (a.shift base)) g ≤
      through T v * ∑' y, μ y * g y := by
  let weight (b : List QAct) := ENNReal.ofReal (after ⟨0, 1⟩ b).qs.trace.re
  have born y : ∑' b : p y, weight b ≤ μ y := by
    refine ENNReal.tsum_eq_iSup_sum.trans_le (iSup_le fun s => ?_)
    have le := weight_le_law law run y (T := s.map (.subtype _))
      fun _ mem => by simpa using Finset.property_of_mem_map_subtype s mem
    rw [Finset.sum_map] at le
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Complex.nonneg_iff.1 (trace_after_nonneg _)).1, ← Complex.re_sum]
    exact ENNReal.ofReal_le_of_le_toReal (Complex.le_def.1 le).1
  have one y (b : p y) : through T (v ++ b.1.map fun a => .act (a.shift base)) ≤ through T v * weight b := by
    by_cases seen : Begins T (v ++ b.1.map fun a => .act (a.shift base))
    · obtain ⟨n, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, paths⟩ := run
      obtain ⟨_, -, _, -, _, -, e⟩ := paths y _ b.2
      simp only [weight, e, List.cons_append] at seen ⊢
      exact h.through_le.trans ((h.weightAt_shift seen).trans_le (mul_le_mul_left (h.weightAt_le halts begins) _))
    · exact (ENNReal.tsum_eq_zero.2 fun r => ENNReal.iSup_eq_zero.2 fun mem => (seen ⟨_, mem⟩).elim).trans_le zero_le
  refine (tsum_le_of_cover (G := fun k : Σ y, p y => through T v * (weight k.2 * g k.1))
    (fun k => (v ++ k.2.1.map fun a => .act (a.shift base), k.1)) fun ⟨v', y⟩ => ?_).trans ?_
  · refine or_iff_not_imp_left.2 fun ne => ?_
    obtain ⟨b, mem, rfl⟩ := not_not.1 (mt (fun no => ENNReal.iSup_eq_zero.2 (no · |>.elim)) ne)
    exact ⟨⟨y, b, mem⟩, rfl, iSup_le fun _ => (mul_le_mul_left (one y ⟨b, mem⟩) _).trans_eq (mul_assoc ..)⟩
  · rw [ENNReal.tsum_mul_left, ENNReal.tsum_sigma']
    simp only [ENNReal.tsum_mul_right]
    exact mul_le_mul_right (ENNReal.tsum_le_tsum fun y => mul_le_mul_left (born y) _) _

/-- What is seen of a run of a circuit: from a point `v₀` on all branches run one circuit; acts and a record follow. -/
private theorem of_run {y} (leads : h.ledger.Leads (oneOf R read book) u v y) :
    ∃ v₀ A s, trim v₀ = u ∧ Starts T R read v₀ ∧ Acts A ∧ y = read s ∧
      Begins T (v₀ ++ A ++ (toWords s).map .note) ∧ v = trim (v₀ ++ A ++ (toWords s).map .note) := by
  obtain ⟨past, l, seen, rfl, rfl, ⟨-, ⟨⟩⟩ | ⟨F, mem, ⟨-, ⟨⟩⟩ | ⟨_, ⟨base, p, run, seenRun, all⟩, same⟩⟩⟩ :=
    h.of_framed leads
  obtain ⟨s, b, branch, rfl, events⟩ := seenRun
  have begins := h.begins_of_seen seen
  rw [List.map_append, events, ← List.append_assoc] at begins
  refine ⟨_, _, s, rfl, ⟨F, mem, base, p, run.mono (Set.subset_univ _), fun r later => ?_⟩, acts_map _ b, same _ rfl,
    begins, by simp [events]⟩
  obtain _ | ⟨e, l⟩ := l
  · obtain ⟨n, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, paths⟩ := run
    obtain ⟨_, -, _, -, _, -, rfl⟩ := paths _ b (Set.mem_biUnion rfl branch)
    simp at events
  · exact all e rfl r (h.snd_of_seen seen ▸ later)

private theorem exists_first {S : Events → Prop} (start : S v) :
    ∃ v₀, v₀ <+: v ∧ S v₀ ∧ ∀ v', S v' → v' <+: v₀ → v' = v₀ := by
  classical
  have starts : ∃ n, S (v.take n) := ⟨_, v.take_length.symm ▸ start⟩
  refine ⟨_, v.take_prefix _, Nat.find_spec starts, fun v' start' le => le.eq_of_length_le ?_⟩
  have least := Nat.find_min' starts (List.prefix_iff_eq_take.1 (le.trans (v.take_prefix _)) ▸ start')
  exact (List.length_take_le ..).trans least

private theorem toWords_ne_nil (pos : 0 < m) (s : BitVec m) : toWords s ≠ [] :=
  List.length_pos_iff.1 (by simp [words, wordBits]; omega)

variable (halts : 1 ≤ through T []) (laws : ∀ F ∈ R, ∃ μ, (F.R F.input).HasLaw μ ∧ ∑' y, μ y * g y ≤ c)
include h halts laws

/-- If nothing is recorded, the one output that can be read is certain. -/
private theorem le_of_unrecorded {read : BitVec 0 → Y} (begins : Begins T v) (start : Starts T R read v) :
    g (read 0) ≤ c := by
  obtain ⟨F, mem, base, p, run, all⟩ := start
  obtain ⟨μ, law, le⟩ := laws F mem
  refine (ENNReal.mul_le_mul_iff_right (h.through_ne_zero begins) (h.ledger.finite v)).1
    (le_trans ?_ ((h.total_le_born halts begins law run base).trans (mul_le_mul_right le _)))
  rw [through, total, ← ENNReal.tsum_mul_right]
  simp only [ENNReal.iSup_mul, Pi.one_apply, mul_one]
  refine total_le_total_through (Q := fun r _ => r ∈ T ∧ v <+: r) (f := fun _ : Unit => g (read 0))
    (fun _ _ _ _ _ => rfl) ?_
  rintro _ - ⟨branch, r, rfl⟩
  obtain ⟨s, b, mem, next⟩ := all r branch
  exact ⟨branch, _, _, ⟨b, Set.mem_biUnion rfl mem, rfl⟩, (List.prefix_append_right_inj _).2
    ((List.prefix_append ..).trans next), by rw [Subsingleton.elim s 0]⟩

/-- The first record after `v` is the word that the circuit started at `v` returns. -/
private theorem total_recorded_le (pos : 0 < m) (begins : Begins T v) (start : Starts T R read v) :
    total (through T) (fun v' y => (∃ A s, Acts A ∧ y = read s ∧ Begins T v' ∧
      v' = trim v ++ A ++ (toWords s).map .note) ∧ v <+: v') g ≤ through T v * c := by
  obtain ⟨F, mem, base, p, run, all⟩ := start
  obtain ⟨μ, law, le⟩ := laws F mem
  refine (total_seq (R' := fun v₁ y v' y' => y' = y ∧ ∃ s : BitVec m, v' = v₁ ++ (toWords s).map .note) ?_ ?_).trans
    ((h.total_le_born halts begins law run base).trans (mul_le_mul_right le _))
  · rintro _ _ ⟨⟨A, s, acts, rfl, ⟨_, branch, seen⟩, rfl⟩, later⟩
    obtain ⟨r, rfl⟩ := later.trans seen
    obtain ⟨s', b, mem, next⟩ := all r branch
    obtain ⟨A₀, acts₀, e⟩ := exists_acts v
    have own : A ++ (toWords s).map .note <+: A₀ ++ r :=
      (List.prefix_append_right_inj (trim v)).1 (by simpa only [← List.append_assoc, ← e] using seen)
    obtain ⟨same, words⟩ := eq_of_notes acts (acts₀.append (acts_map _ b)) (toWords_ne_nil pos s) (by simp) own
      (List.append_assoc .. ▸ (List.prefix_append_right_inj A₀).2 next)
    obtain rfl : s = s' := by rw [← wordsBits_toWords s, words, wordsBits_toWords]
    exact ⟨_, _, ⟨b, Set.mem_biUnion rfl mem, rfl⟩, rfl, s, by rw [same, ← List.append_assoc, ← e]⟩
  · refine fun v₁ y _ => total_through_le ?_ ?_
    · rintro _ _ ⟨rfl, s, rfl⟩
      exact ⟨by simp, le_rfl⟩
    · rintro _ _ _ _ ⟨rfl, s, rfl⟩ ⟨rfl, s', rfl⟩ le
      rw [le.eq_of_length (by simp)]

/-- Branches may differ in the point at which they see the run begin; the earliest such points bind all branches. -/
private theorem total_run_le : total (through T) (h.ledger.Leads (oneOf R read book) u) g ≤ through T u * c := by
  obtain rfl | pos := m.eq_zero_or_pos
  · by_cases reached : ∃ v y, h.ledger.Leads (oneOf R read book) u v y
    swap
    · exact (ENNReal.tsum_eq_zero.2 fun p => ENNReal.iSup_eq_zero.2 fun l => (reached ⟨_, _, l⟩).elim).trans_le zero_le
    obtain ⟨_, _, leads⟩ := reached
    obtain ⟨_, _, _, -, start, -, -, begins, -⟩ := h.of_run leads
    refine (total_le_of_eq (a := read 0) fun v y leads => ?_).trans
      (mul_le_mul_right (h.le_of_unrecorded halts laws begins.left.left start) _)
    obtain ⟨v₀, A, s, rfl, -, acts, rfl, -, rfl⟩ := h.of_run leads
    exact ⟨by simp [toWords, words, wordBits, trim_append acts], congrArg _ (Subsingleton.elim ..)⟩
  let S v := trim v = u ∧ Begins T v ∧ Starts T R read v
  refine (total_seq (R := fun v₀ (_ : Unit) => S v₀ ∧ ∀ v', S v' → v' <+: v₀ → v' = v₀) (g := fun _ => c) ?_
    fun v₀ _ first => h.total_recorded_le halts laws pos first.1.2.1 first.1.2.2).trans (total_through_le ?_ ?_)
  · intro v y leads
    obtain ⟨v₀, A, s, rfl, start, acts, rfl, begins, rfl⟩ := h.of_run leads
    obtain ⟨v₁, le, first⟩ := exists_first (S := S) ⟨rfl, begins.left.left, start⟩
    obtain ⟨A₀, acts₀, e⟩ := exists_acts v₀
    rw [trim_notes (toWords_ne_nil pos s)]
    exact ⟨v₁, (), first, ⟨A₀ ++ A, s, acts₀.append acts, rfl, begins, by rw [first.1.1, ← List.append_assoc, ← e]⟩,
      le.trans (by simp)⟩
  · rintro v₀ - ⟨⟨rfl, -⟩, -⟩
    exact ⟨List.rdropWhile_prefix .., le_rfl⟩
  · rintro v₀ _ v₁ _ first ⟨-, least⟩ le
    rw [least _ first.1 le]

end Branching

/-! ## Programs -/

variable {P : Prog Empty Empty} {ps : List ℕ} {input : List Word} {S : Interface}
  {R : ∀ q, Set (InputTrial (S.Answer q))} {L : Laws S} {t : Alg S α} {m N : ℕ} {spells : BitVec m → α → Prop}
  {good : BitVec m → Prop}

/-- The program halts with probability one (`LasVegasIn.terminates`). -/
abbrev Terminates (P : Prog Empty Empty) (ps : List ℕ) (input : List Word) (m : ℕ) : Prop :=
  Tendsto (fun N => outputWeight P ps N input fun _ : BitVec m => True) atTop (𝓝 1)

private theorem tendsto_of_haltsOn (h : HaltsOn P ps input N) (good : BitVec m → Prop) :
    Tendsto (outputWeight P ps · input good) atTop (𝓝 (outputWeight P ps N input good)) :=
  tendsto_atTop_of_eventually_const fun _ le => h.outputWeight_eq le good

theorem terminates_of_haltsOn (h : HaltsOn P ps input N) : Terminates P ps input m := by
  have ceases : Ceases .empty P ps N input := fun O r mem => h r (by
    convert mem using 1
    unfold runs runsWith
    congr 1 <;> exact funext nofun)
  have one : ENNReal.ofReal (outputWeight P ps N input fun _ : BitVec m => True) = 1 := by
    simpa [← emptyLaw_avg_ite] using Tape.avg_const ceases 1
  simpa only [ENNReal.ofReal_eq_one.1 one] using tendsto_of_haltsOn h fun _ : BitVec m => True

/-- CONSISTENCY of `RunsOnInputs`: if the program halts, the probability of an output is at most that for the text, the
answer to a call having the law of the output of a circuit for it. -/
theorem outputProb_le_prob {book kind} (runs : RunsOnInputs P ps input R t spells book kind)
    (halts : Terminates P ps input m)
    (laws : ∀ q, t.Asked L.ans q → ∀ F ∈ R q, ∃ μ ∈ L q, (F.R F.input).HasLaw μ) {A : α → Prop}
    (spelt : ∀ r a, spells r a → good r → A a) : .ofReal (outputWeight P ps N input good) ≤ t.prob L A := by
  classical
  obtain ⟨n, read, P, ⟨rfl, -⟩, shown⟩ := runs
  let T := {es | ∃ r : BitVec m, Occurs .empty ⊤ ps input P nofun r es}
  have tree : Branching T := branching_occurs
  have counted {β : Type} {R : Events → β → Prop} {g N} {good : BitVec m → Prop}
      (passes : ∀ es r, Occurs .empty ⊤ ps input P nofun r es → ∃ v b, R v b ∧ v <+: es ∧ ite (good r) 1 0 ≤ g b) :
      .ofReal (outputWeight (silence P) ps N input good) ≤ total (through T) R g :=
    (ofReal_outputProb_le N good).trans (total_le_total_through (fun _ _ _ h h' => output_eq_of_occurs h h')
      fun es r occurs => ⟨⟨r, occurs⟩, passes es r occurs⟩)
  have whole : 1 ≤ through T [] := le_of_tendsto' (ENNReal.ofReal_one ▸ ENNReal.tendsto_ofReal halts) fun N =>
    (counted (R := fun v (_ : Unit) => v = []) (g := 1) fun _ _ _ => ⟨[], (), rfl, List.nil_prefix, by simp⟩).trans
      ((total_le_of_eq (a := ()) fun _ _ e => ⟨e, rfl⟩).trans_eq (mul_one _))
  have call q :
      tree.ledger.Weighs ((Display.onInputs R read (book ∘ kind)).call q) ((L.fn 0).restrict (t.Asked L.ans) q) :=
    fun u g => Ledger.total_le_iInf fun asked => tree.total_run_le whole fun F mem =>
      have ⟨μ, allowed, law⟩ := laws q asked F mem; ⟨μ, law, le_add_self.trans (Laws.le_fn allowed)⟩
  have text := Ledger.Weighs.shown call (fun v => tree.weighs_note _) t [] fun a => if A a then 1 else 0
  refine (counted fun es r occurs => ?_).trans (text.trans ?_)
  · obtain ⟨l, last, a, e, -, run, out⟩ := shown _ r es occurs
    have seen : l <+: annotate T es := ⟨last, e.symm⟩
    refine ⟨_, a, ⟨[], l, ⟨es, ⟨r, occurs⟩, seen⟩, rfl, rfl, run⟩, (List.rdropWhile_prefix ..).trans ?_, ?_⟩
    · exact map_fst_annotate T es ▸ seen.map _
    · split <;> simp [spelt r a out, *]
  · grw [Alg.wp_restrict (L.good 0) fun _ => id,
      show tree.ledger.weight [] ≤ 1 from tree.through_le.trans_eq weightAt_nil, one_mul]
    rfl

/-- If the output of the text has the law `μ`, so has the output of the program. -/
theorem tendsto_outputProb {book kind} (runs : RunsOnInputs P ps input R t spells book kind)
    (halts : Terminates P ps input m)
    (laws : ∀ q, t.Asked L.ans q → ∀ F ∈ R q, ∃ μ ∈ L q, (F.R F.input).HasLaw μ) {μ : PMF α} (law : t.Dist L μ)
    {A : Set α} (spelt : ∀ r a, spells r a → (good r ↔ a ∈ A)) :
    Tendsto (outputWeight P ps · input good) atTop (𝓝 (μ.prob A)) := by
  classical
  have upper {good A} (spelt : ∀ r a, spells r a → good r → a ∈ A) (N) : outputWeight P ps N input good ≤ μ.prob A := by
    rw [← ENNReal.ofReal_le_ofReal_iff (μ.pr_nonneg A)]
    exact (outputProb_le_prob runs halts laws spelt).trans_eq ((law _).trans (μ.tsum_mul_ite (· ∈ A)))
  have split (N) : outputWeight P ps N input good =
      (outputWeight P ps N input fun _ : BitVec m => True) - outputWeight P ps N input (¬good ·) := by
    simp only [eq_sub_iff_add_eq, outputWeight, Prog.haltedPayoff, ← List.sum_map_add]
    exact congrArg _ (List.map_congr_left fun r _ => by by_cases good r.out <;> simp [*])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa [PMF.pr_compl] using halts.sub_const (μ.prob Aᶜ))
    tendsto_const_nhds (fun N => ?_) (upper fun r a e => (spelt r a e).1)
  have other := upper (good := (¬good ·)) (A := Aᶜ) (fun r a e => mt (spelt r a e).2) N
  rw [PMF.pr_compl] at other
  linarith [split N]

/-- CONSISTENCY of `WritesOnInput`: the matrix that is written has the law of the output of the circuit. -/
theorem outputProb_eq_of_writes {k r c : ℕ} {F : InputTrial (Matrix (Fin r) (Fin c) ℤ)} {μ plans}
    (writes : WritesOnInput P ps input k plans F) (halts : HaltsOn P ps input N) (law : (F.R F.input).HasLaw μ) (A) :
    (outputWeight P ps N input fun y : MatrixInMemory k r c => y.mat ∈ A) = μ.prob A := by
  obtain ⟨n, read, executes⟩ := writes
  let S : Interface := ⟨Unit, fun _ => Matrix (Fin r) (Fin c) ℤ⟩
  have runs : RunsOnInputs P ps input (S := S) (fun _ => {F}) (.ask ()) (writtenAs k id) fun _ _ => .univ :=
    ⟨fun _ => n, fun _ => read, executes.mono fun _ a _ ⟨first, l, e, idle, run⟩ spelt =>
      ⟨a, Behavior.to_loose ⟨first, l, e, idle, .inr ⟨F, rfl, InputTrial.following_mono (fun _ _ => .inr trivial) run⟩⟩,
        spelt⟩⟩
  exact tendsto_nhds_unique (tendsto_of_haltsOn halts _) (tendsto_outputProb (L := .one (S := S) fun _ => μ) runs
    (terminates_of_haltsOn halts) (fun _ _ _ e => ⟨μ, rfl, e ▸ law⟩) (.ask rfl) fun _ _ e => e ▸ .rfl)

section
open Program
variable {s : Setting α} {time qubits : ℝ} {Φ : PMF (Option α) → Prop}

/-- CONSISTENCY of `ReturnsWithin` with `Succeeds`: success with positive probability is a branch that halts in time and
writes a good output. -/
theorem exists_run_of_succeeds {good : α → Prop} {p : ℝ} (returns : ReturnsWithin s P time qubits (Succeeds good p))
    (pos : 0 < p) :
    ∃ (m T : ℕ), T ≤ time ∧ ∃ r ∈ runs P s.told T s.input m, r.weight ≠ 0 ∧ ∃ y, good y ∧ s.Reads r.out y := by
  obtain ⟨-, m, -, T, hT, -, μ, succeeds, law⟩ := returns
  refine ⟨m, T, hT, by_contra fun never => (pos.trans_le succeeds).ne' (PMF.pr_eq_zero ?_)⟩
  rintro _ possible ⟨y, rfl, fine⟩
  refine (PMF.real_pos possible).ne' ((law y).symm.trans (List.sum_eq_zero (List.forall_mem_map.2 fun r hr => ?_)))
  by_cases zero : r.weight = 0
  · simp [zero]
  · simp [show ¬s.Reads r.out y from fun reads => never ⟨r, hr, zero, y, fine, reads⟩]

/-- The zero word, and so a word without bits, spells no written object. -/
theorem not_reads_zero [Enc α] {κ : ℕ} (y : α) : ¬(written κ input α).Reads (0 : BitVec m) y := fun reads => by
  simpa using reads.subset List.mem_cons_self

open QL.Common (exists_gives) in
/-- CONSISTENCY of `OnWritten`: the clause is asked of some input in every number of words with room for the object. -/
theorem exists_of_onWritten {β : Type} [Enc α] [Enc β] {x : α} {clause} (h : OnWritten x β clause) {κ : ℕ}
    (room : (bitsOf x).length ≤ 64 * κ) : ∃ input, Gives κ input x ∧ clause (64 * κ) (written κ input β) :=
  (exists_gives room).imp fun _ given => ⟨given, h κ _ given⟩

/-- CONSISTENCY of `RunsCircuits` with `ReturnsWithin`: the law of the output lies below the law of the text. -/
theorem returns_le_prob {book kind} (runs : RunsCircuits s P R t book kind) (returns : ReturnsWithin s P time qubits Φ)
    (laws : ∀ q, t.Asked L.ans q → ∀ F ∈ R q, ∃ μ ∈ L q, (F.R F.input).HasLaw μ) :
    ∃ μ, Φ μ ∧ ∀ A : α → Prop, .ofReal (μ.prob {o | ∃ y ∈ o, A y}) ≤ t.prob L A := by
  obtain ⟨m₁, n, read, executes⟩ := runs
  obtain ⟨unique, m, space, T, hT, halts, μ, holds, law⟩ := returns
  refine ⟨μ, holds, fun A => ?_⟩
  obtain ⟨m₂, -, N, -, halts, le⟩ :=
    ReturnsWithin.within (good := A) ⟨unique, m, space, T, hT, halts, μ, le_rfl, law⟩
  have wide {m} (r : BitVec (max m₁ m₂)) (le : m ≤ max m₁ m₂) {y} (short : s.Reads (r.setWidth m) y) : s.Reads r y :=
    short.trans (List.prefix_iff_getElem.2 ⟨by simpa using le, fun j hj => by simp at hj; simp [bitList]⟩)
  refine (ENNReal.ofReal_le_ofReal (le.trans ?_)).trans (outputProb_le_prob (N := N) ⟨n, read, executes⟩
    (terminates_of_haltsOn halts) laws (good := fun r => ∀ y, s.Reads r y → A y) fun _ y reads all => all y reads)
  rw [outputWeight_setWidth (le_max_right m₁ m₂), outputWeight_setWidth (le_max_left m₁ m₂)]
  exact outputWeight_mono fun r ⟨y, good, reads⟩ z other =>
    unique _ _ _ (wide r (le_max_right ..) reads) (wide r (le_max_left ..) other) ▸ good

/-- CONSISTENCY of `RunsCircuit` with `ReturnsWithin`: the law of the output lies below the law `ν` of the circuit. -/
theorem returns_le_law {F : InputTrial α} {ν plans} (runs : RunsCircuit s P plans F)
    (returns : ReturnsWithin s P time qubits Φ) (law : (F.R F.input).HasLaw ν) :
    ∃ μ, Φ μ ∧ ∀ A : α → Prop, μ.prob {o | ∃ y ∈ o, A y} ≤ ν.prob {y | A y} := by
  classical
  obtain ⟨n, read, executes⟩ := runs
  let S : Interface := ⟨Unit, fun _ => α⟩
  have runs : RunsCircuits s P (S := S) (fun _ => {F}) (.ask ()) fun _ _ => .univ := by
    refine Program.Executes.runsCircuits (n := fun _ => n) (read := fun _ => read) (executes.mono ?_)
    exact fun _ _ ⟨first, l, e, idle, run⟩ =>
      ⟨first, l, e, idle, .inr ⟨F, rfl, InputTrial.following_mono (fun _ _ => .inr trivial) run⟩⟩
  obtain ⟨μ, holds, le⟩ := returns_le_prob (L := .one (S := S) fun _ => ν) runs returns
    fun _ _ _ e => ⟨ν, rfl, e ▸ law⟩
  refine ⟨μ, holds, fun A => (ENNReal.ofReal_le_ofReal_iff (ν.pr_nonneg _)).1 ((le A).trans_eq ?_)⟩
  exact (Alg.Law.ask (L := .one (S := S) fun _ => ν) rfl _).trans (ν.tsum_mul_ite A)

/-- It is the law of the circuit if there is always an output. -/
theorem returns_eq_law {F : InputTrial α} {ν plans} (runs : RunsCircuit s P plans F)
    (returns : ReturnsWithin s P time qubits Φ) (law : (F.R F.input).HasLaw ν) (always : ∀ μ, Φ μ → μ none = 0) :
    Φ (ν.map some) := by
  obtain ⟨μ, holds, le⟩ := returns_le_law runs returns law
  have below : ∀ o, μ.real o ≤ (ν.map some).real o
    | none => by simp [PMF.real, always μ holds]
    | some y => by
      have point := le (· = y)
      rw [show {o : Option α | ∃ z ∈ o, z = y} = {some y} by ext; simp] at point
      rw [← PMF.pr_singleton, ← PMF.pr_singleton, PMF.pr_map]
      exact point.trans_eq (congrArg _ (by ext; simp))
  exact PMF.eq_of_le (μ := ν.map some) (ν := μ) (fun o => (ENNReal.toReal_le_toReal (μ.apply_ne_top o)
    (PMF.apply_ne_top _ o)).1 (below o)) ▸ holds

end

open IntLat in
/-- Theorem 1.4 (b) of paper 1: the bound for the program is a bound for the printed circuit. -/
example [Means] [Elimination] {N} (h : ThmDecoder P N) {m κ} (hm : 1 ≤ m) {G X : Matrix (Fin m) (Fin m) ℤ} {ε t v}
    (valid : IsInput G X ε) (given : Gives κ input (G, X, ε, t)) (near : IntLat.IsNear G t v) :
    ∃ F ∈ decoding G X t ε pointOf, ∀ ν, (F.R F.input).HasLaw ν → 1 - (ε : ℝ) ≤ ν.prob {y | y = some v} := by
  obtain ⟨⟨F, mem, runs⟩, returns⟩ := h.choose_spec m hm G X ε t valid κ input given
  refine ⟨F, mem, fun ν law => ?_⟩
  obtain ⟨μ, ⟨-, finds⟩, le⟩ := returns_le_law runs returns law
  exact (finds v near).2.trans (le _)

/-- CONSISTENCY of `Book`. The plans for a call of Proposition 7.3 of paper 1 depend on the rank, the bit length and `ε`
only. -/
theorem lookUp_eq_of_draws [Means] [Elimination] {m ε} {d d' : Sampler.Draw.Data m} {F F'}
    (same : leafCount (Sampler.Draw.of ε d) = leafCount (Sampler.Draw.of ε d')) (h : F ∈ (Sampler.Draw.of ε d).runs)
    (h' : F' ∈ (Sampler.Draw.of ε d').runs) (book) : F.lookUp book = F'.lookUp book := by
  have contents : Set.range F.bits = Set.range F'.bits := by
    obtain ⟨_, _, _, _, _, _, _, _, -, rfl⟩ := h
    obtain ⟨_, _, _, _, _, _, _, _, -, rfl⟩ := h'
    ext l
    simp only [InputTrial.of, Set.mem_range, Subtype.exists, same]
    rfl
  rw [InputTrial.lookUp, InputTrial.lookUp, contents]

open IntLat in
/-- Theorem 1.1 of paper 1 on tables of words: the output of the program has the law of the output of the printed
algorithm. -/
example [Means] [Elimination] {N e} (h : RotationsOnTables P N e) {m κ} (hm : 1 ≤ m) (hκ : 1 ≤ κ)
    {G : MatrixInMemory κ m m} (rotation : ∃ B : Matrix (Fin m) (Fin m) ℤ, IsUnit B ∧ G.mat = B.transpose * B)
    {L : Laws (Sampler.drawSig ⊞ Sieve.unitsSig)}
    (draws : ∀ q, ∀ F ∈ Sampler.Draw.runs q, ∃ ν ∈ L (.inl q), (F.R F.input).HasLaw ν)
    (units : ∀ q, ∀ F ∈ amplifying q, ∃ ν ∈ L (.inr q), (F.R F.input).HasLaw ν) {μ}
    (law : (Sieve.frame G.mat).Dist L μ) (A) :
    Tendsto (outputWeight P [m, κ] · (toWords G) fun U : MatrixInMemory (bits (toWords G) ^ e) m m => U.mat ∈ A) atTop
      (𝓝 (μ.prob A)) :=
  have ⟨runs, vegas, _⟩ := h.choose_spec m κ hm hκ G rotation
  tendsto_outputProb runs vegas.terminates (fun | .inl q, _ => draws q | .inr q, _ => units q) law fun _ _ e => e ▸ .rfl

end QL.Consistency
