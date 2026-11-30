/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.OneCircuit.Written
public import QL.Machine.Table.Itinerary
public import QL.Close.Short.FP
import QL.Quantum.GateSets.Words.Machine
import QL.Data.Sizes.Rules
import QL.Machine.Runs.Halting
import Crypto.Machine.Paths
import Batteries.Data.BitVec.Lemmas
public import QL.Machine.Table.Cost
public import QL.Machine.Table.Linked
import Crypto.Machine.Sober
import QL.Poly.Given.Held
public import QLStatement.Base.Tie.Circuit.Single

/-! # P01 Lemma 13.1 for the programs of the machine

The classical control of a program is the interpreter; the fixed set of gates is that of the machine. The counts of
steps also serve the host for given programs (Corollary 9.9). -/

public section

namespace QL.CircuitSizes

/-- The number of bits of the input. -/
abbrev β (p : CircuitSizes) : ℕ := p.2.1.n

/-- The number of steps. -/
abbrev T (p : CircuitSizes) : ℕ := p.2.2.1.n

/-- The number of bits of the output. -/
abbrev m (p : CircuitSizes) : ℕ := p.2.2.2.n

theorem poly :
    Poly (.of CircuitSizes) (fun p => p.1.map (·.n)) ∧ PolyU (.of CircuitSizes) (fun p => (p.1.map (·.n)).sum) ∧
    PolyU (.of CircuitSizes) β ∧ PolyU (.of CircuitSizes) T ∧ PolyU (.of CircuitSizes) m :=
  ⟨Poly.self.fst.list_map (PolyU.toPoly .var), Poly.self.fst.un_sum .var, Poly.self.snd.fst, Poly.self.snd.snd.fst,
    Poly.self.snd.snd.snd⟩

end QL.CircuitSizes

namespace QL

open Crypto hiding qubits
open Crypto.Quantum Matrix Ket Part1 ProgramTable Gates ITree Tape
open Prog (wt)
open scoped ENNReal

open Classical in
/-- `OracleLaw.prob` for programs that need not be classical. -/
@[expose] noncomputable def Deferred.odds {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} (K : OracleLaw ar)
    (P : Prog Ω Empty) (ps : List ℕ) (T : ℕ) (input : List Word) {m : ℕ} (A : RunOutcome ar m → Prop) : ℝ≥0∞ :=
  K.avg P ps T input fun r => if A r then 1 else 0

open Deferred in
/-- A program all of whose branches halt within `T` steps ends within `T` steps. -/
theorem HaltsOn.endsWithin {A : Prog Empty Empty} {ps input T} (h : HaltsOn A ps input T) :
    EndsWithin A ps input T := by
  have one : odds (m := 0) emptyLaw A ps T input (fun _ => True) = 1 := by
    simpa [odds] using Tape.avg_const (K := emptyLaw) (m := 0) (haltsOn_iff_ceases.1 h) 1
  exact ENNReal.ofReal_eq_one.1 ((emptyLaw_avg_ite _).symm.trans one)

open scoped Classical in
theorem outputWeight_eq_sum {P : Prog Empty Empty} {ps T input m} (good : BitVec m → Prop) :
    outputWeight P ps T input good = ∑ y, if good y then outputWeight P ps T input (· = y) else 0 := by
  simp only [outputWeight, Prog.haltedPayoff]
  induction runs P ps T input m with
  | nil => simp
  | cons r l ih =>
    have split (y) (a b : ℝ) : (if good y then a + b else 0) = (if good y then a else 0) + if good y then b else 0 := by
      split <;> simp
    simp only [List.map_cons, List.sum_cons, ih, split, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single r.out (fun y _ ne => by simp [ne.symm]) (by simp)]
    simp

namespace Deferred

/-! ## The gates of the machine -/

instance : Enumeration Crypto.Gate := ⟨[.x, .h, .s, .t, .cnot, .ccx], by decide, fun g => by cases g <;> decide⟩

/-! ## The program is stopped after `T` steps -/

section
variable {Ω : Type} {ar : Arity Ω Empty} {K : OracleLaw ar}

private theorem val_eq_zero {α : Type*} {t : Comp ar.qsig α} {f : α → Seen ar → ℝ≥0∞}
    (h : ∀ es a, t.Path es a → ∀ μ, f a μ = 0) (μ) : val (drawn K) t f μ = 0 := by
  induction t generalizing μ with
  | done a => exact h _ a (.done a) μ
  | ask e q k ih =>
    replace ih r := ih r fun _ _ p => h _ _ (.ask r p)
    cases e <;> simp [val, drawn, ih]

open Classical in
/-- The run of the interpreter, stopped after `n` transitions or when the tolls of the transitions exceed `b`. -/
@[expose] noncomputable def stopped (T : Table) (next : Config → Comp ar.qsig Config) (toll : Config → ℕ) :
    (n b : ℕ) → Config → Comp ar.qsig Config
  | 0, _, s => if s.Fin T then .done s else Comp.abort
  | n + 1, b, s => if s.Fin T then .done s else
      if toll s ≤ b then (next s).bind (stopped T next toll n (b - toll s)) else Comp.abort

variable [DecidableEq Ω] {P : Prog Ω Empty} {ps : List ℕ} {N m : ℕ} {input : List Word}

/-- If the program halts within `N` steps, a control that follows these executions has the law of its output. -/
theorem weight_eq_odds {G σ : Type} [Gates G] [Matrices G] [Lawful G] {D : Driver G σ} {j v : ℕ} {s : σ}
    {out : σ → BitVec m} (le : ∀ good : BitVec m → Prop, odds K P ps N input (fun r => good r.out) ≤
      .ofReal (D.weight (fun s => good (out s)) j s (Ket.zero v)))
    (ends : odds (m := 0) K P ps N input (fun _ => True) = 1) (good : BitVec m → Prop) :
    D.weight (fun s => good (out s)) j s (Ket.zero v) = (odds K P ps N input fun r => good r.out).toReal := by
  classical
  have program : 1 ≤ (odds K P ps N input fun r => good r.out) + odds K P ps N input fun r => ¬good r.out := by
    refine (ends.symm.trans (OracleLaw.avg_side fun _ _ => @ite _ True (Classical.propDecidable _) 1 0)).trans_le
      (le_trans (OracleLaw.avg_mono fun r => ?_) OracleLaw.avg_add_le)
    by_cases good r.out <;> simp [*]
  have control : ENNReal.ofReal (D.weight (fun s => good (out s)) j s (Ket.zero v)) +
      .ofReal (D.weight (fun s => ¬good (out s)) j s (Ket.zero v)) = 1 := by
    rw [← ENNReal.ofReal_add (D.weight_nonneg _) (D.weight_nonneg _), D.weight_add_weight_not, Ket.zero, nsq_pi_single,
      ENNReal.ofReal_one]
  have ge := ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top
    (control.trans_le (program.trans (add_le_add le_rfl (le (¬good ·)))))
  rw [(le good).antisymm ge, ENNReal.toReal_ofReal (D.weight_nonneg _)]

end

/-! ## Step 1 -/

theorem out_eq {T : Table} {s : Config} {C : Prog.Store} (store : s.S.Is C) (fin : s.Fin T) {m : ℕ} :
    s.out T m = C.result m := by
  simp only [Config.out, fin, ite_true, Prog.Store.result, store.a, store.m]

open Classical in
/-- The interpreter as a classical control that knows how many steps are left. It rests forever at the end and at a
transition that takes more steps. -/
@[expose] noncomputable def interpreter (T : Table) (M : ℕ) : Driver Crypto.Gate (Config × ℕ) where
  action p := if p.1.cost T ≤ p.2 then p.1.action T else none
  next p b := if ¬p.1.Fin T ∧ p.1.cost T ≤ p.2 then (step T M (0, if b then [1] else []) p.1, p.2 - p.1.cost T) else p

open Classical in
/-- The output, if the program has ended and the `told` steps at its start are at most `N`. -/
@[expose] noncomputable def answer (T : Table) (told N m : ℕ) (s : Config) : Option (BitVec m) :=
  if s.Fin T ∧ told ≤ N then some (s.out T m) else none

/-- Proof of 13.1, Step 1: the program `A`, told `ps`, on an input of `β` bits, stopped after `T` steps, as a sequence
of operations on `3 T` cells; all states are written down, and `write` spells the answer in `o` bits. -/
@[expose] noncomputable def execution (A : Prog Empty Empty) (ps : List ℕ) (β T o : ℕ) {m : ℕ}
    (write : Option (BitVec m) → ℕ → Bool) : Adaptive Crypto.Gate β (3 * T) o :=
  (interpreter (table nofun A).1 (ps.sum + T * 128)).adaptive (fun _ _ => true)
    (fun L => bitsOf (L.map (·.1.snapshot)))
    (fun t => (.start (table nofun A).2 ps (toWords (.ofFnLE t)), T - (A.length + (ps.map wt).sum)))
    (fun p k => write (answer (table nofun A).1 (A.length + (ps.map wt).sum) T m p.1) k) 0 3 T

section
variable {T : Table} {M b : ℕ} {s : Config}

theorem step_measure {q} (h : s.action T = some (.measure q)) : step T M (0, [0]) s = step T M (0, []) s := by
  unfold Config.action at h
  split at h
  · next i ins =>
    have kind : i.kind = .measure := by
      unfold Instruction.action at h
      grind
    simp [step, ins, kind]
  · simp [Option.bind_eq_some_iff] at h

theorem rests (h : s.Fin T ∨ b < s.cost T) :
    (interpreter T M).action (s, b) = none ∧ (interpreter T M).next (s, b) false = (s, b) := by
  obtain fin | late := h
  · simp [interpreter, action_fin fin, fin]
  · simp [interpreter, late.not_ge]

private theorem weight_rest (h : s.Fin T ∨ b < s.cost T) {good : Config × ℕ → Prop} [Decidable (good (s, b))] (k : ℕ)
    {n : ℕ} (ψ : Ket n) : (interpreter T M).weight good k (s, b) ψ = if good (s, b) then nsq ψ else 0 := by
  induction k with
  | zero => simp [Driver.weight]
  | succ k ih => simpa [Driver.weight, rests h] using ih

section Left

variable {good : Config → Prop} {d k k' n : ℕ} {ψ : Ket n}

/-- The number of steps that are left does not grow. -/
private theorem weight_of_lt (short : b < d) :
    (interpreter T M).weight (fun p => good p.1 ∧ d ≤ p.2) k (s, b) ψ = 0 := by
  induction k generalizing s b n with
  | zero => simp [Driver.weight, short.not_ge]
  | succ k ih =>
    have later (o) {n} (φ : Ket n) : (interpreter T M).weight (fun p => good p.1 ∧ d ≤ p.2) k
        ((interpreter T M).next (s, b) o) φ = 0 := by
      have fewer : ((interpreter T M).next (s, b) o).2 ≤ b := by
        dsimp only [interpreter]
        split_ifs <;> simp
      exact ih (fewer.trans_lt short)
    unfold Driver.weight
    split <;> simp [later]

/-- To end with `d` of `b` steps left is to end within `b - d` steps. -/
private theorem weight_left (ended : ∀ s, good s → s.Fin T) (le : d ≤ b) (fuel : b - d ≤ k') (more : k' ≤ k) :
    (interpreter T M).weight (fun p => good p.1 ∧ d ≤ p.2) k (s, b) ψ =
      (interpreter T M).weight (fun p => good p.1) k' (s, b - d) ψ := by
  classical
  induction k generalizing s b n k' with | zero => ?_ | succ k ih => ?_
  all_goals
    by_cases fin : s.Fin T
    · simp [weight_rest (.inl fin), le]
    have bad : ¬good s := mt (ended s) fin
    have pos := s.cost_pos T
  · obtain rfl := Nat.le_zero.1 more
    simp [Driver.weight, bad]
  by_cases late : b < s.cost T
  · simp [weight_rest (.inr late), weight_rest (.inr ((Nat.sub_le b d).trans_lt late)), bad]
  have after {b} (paid : s.cost T ≤ b) : (interpreter T M).action (s, b) = s.action T ∧ ∀ o,
      (interpreter T M).next (s, b) o = (step T M (0, if o then [1] else []) s, b - s.cost T) :=
    ⟨ite_eq_left paid, fun _ => ite_eq_left ⟨fin, paid⟩⟩
  by_cases cut : b - d < s.cost T
  · rw [weight_rest (.inr cut), ite_eq_right bad, Driver.weight]
    split <;> simp [(after (not_lt.1 late)).2, weight_of_lt (show b - s.cost T < d by omega)]
  obtain ⟨k', rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
  have later {s' n} (φ : Ket n) := ih (s := s') (b := b - s.cost T) (k' := k') (ψ := φ) (by omega) (by omega) (by omega)
  simp only [Driver.weight, after (not_lt.1 late), after (not_lt.1 cut), later, Nat.sub_right_comm b d]

end Left

open Classical in
private theorem worth_stopped_mul (good : Config → Prop) (k : ℕ) (x) {n : ℕ} (ψ : Ket n) :
    worth emptyLaw (stopped T (qnext _ (fun _ => none) T M) (·.cost T) k b s) (fun s _ => if good s then 1 else 0) x ψ *
      .ofReal (nsq ψ) = .ofReal ((interpreter T M).weight (fun p => p.1.Fin T ∧ good p.1) k (s, b) ψ) := by
  induction k generalizing s b n with
  | zero => by_cases h : s.Fin T <;> by_cases good s <;> simp [stopped, Driver.weight, *]
  | succ k ih =>
    by_cases h : s.Fin T
    · by_cases good s <;> simp [stopped, weight_rest (.inl h), *]
    by_cases paid : s.cost T ≤ b
    case neg => simp [stopped, weight_rest (.inr (not_le.1 paid)), h, paid]
    by_cases zero : nsq ψ = 0
    · simp [nsq_eq_zero_iff.1 zero, nsq_zero, Driver.weight_zero]
    have part {m} (φ : Ket m) (a : ℝ≥0∞) : share φ ψ * a * .ofReal (nsq ψ) = a * .ofReal (nsq φ) := by
      rw [mul_right_comm, share, ← ENNReal.ofReal_mul (div_nonneg (nsq_nonneg _) (nsq_nonneg _)),
        div_mul_cancel₀ _ zero, mul_comm]
    have alive : live ψ = ψ := ite_eq_right zero
    rw [stopped, ite_eq_right h, ite_eq_left paid, qnext, Driver.weight]
    simp only [worth] at ih ⊢
    rcases act : s.action T with _ | ⟨g, qs⟩ | q | m | m <;>
      simp only [interpreter, h, not_false_eq_true, paid, and_self, ite_true, act, ask_bind, done_bind, val, drawn,
        alive, Finset.sum_mul, part] at ih ⊢
    · simpa [inext] using ih ψ
    · exact nsq_onWires_gate g _ ψ ▸ ih _
    · rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Driver.weight_nonneg ..]
      refine Finset.sum_congr rfl fun b _ => (ih _).trans ?_
      cases b
      exacts [congrArg (fun s => ENNReal.ofReal (Driver.weight _ _ k (s, _) _)) (step_measure act), rfl]
    · exact nsq_extendK_mulVec n m ψ ▸ ih _
    · rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Driver.weight_nonneg ..]
      exact Finset.sum_congr rfl fun _ _ => ih _

variable {num : Empty → ℕ} {base : ℕ} {c : Prog.Control Empty Empty Unit}

/-- The interpreter counts the steps of a program without oracles. -/
theorem steps_eq (h : ProgramTable.Sim T num base c s (.laid T)) (busy : ¬c.Final) {es r}
    (path : (c.next noOracle base).Path es r) : r.2 = s.cost T := by
  refine h.cost busy (Option.eq_none_iff_forall_ne_some.2 fun _ pending => ?_) path
  obtain ⟨i, ins, outer⟩ := Option.bind_eq_some_iff.1 pending
  obtain ⟨⟨kind, -⟩, -⟩ := Option.ite_none_right_eq_some.1 outer
  have ⟨num', act, _⟩ := h
  have line := act.ins
  rcases e : c.a.prog.at? s.a.pc with _ | i' <;> rw [e] at line
  · cases ins.symm.trans line
  obtain ⟨_, _, ins', -⟩ := line
  obtain rfl := Option.some.inj (ins.symm.trans ins')
  rcases i' with u | _ | ⟨o | _, _⟩ | _ | _ | _ | _ | _
  case name =>
    obtain ⟨n, call, reaches⟩ := h.reaches (act.pc ▸ e : c.a.prog.at? c.a.pc = _)
    generalize c.a.names o = entry at reaches
    cases reaches with
    | @outside o => exact o.elim
    | handler port => simp [Config.pending, call, port] at pending
  case atom => cases u <;> cases kind
  all_goals cases kind

open Classical in
/-- The interpreter completes the executions of at most `b` steps, and no others. -/
private theorem val_stopped {good : Prog.Store → Prop} {good' : Config → Prop}
    (same : ∀ C s, s.S.Is C → s.Fin T → (good' s ↔ good C)) {n : ℕ} (h : ProgramTable.Sim T num base c s (.laid T))
    (hM : 64 * b ≤ M) (due : s.due ≤ M) (μ) :
    val (drawn emptyLaw) (stopped T (qnext _ (fun _ => none) T M) (·.cost T) n b s)
        (fun s _ => if good' s then 1 else 0) μ =
      val (drawn emptyLaw) (c.tree noOracle base n) (fun l _ => if l.2.steps ≤ b ∧ good l.1 then 1 else 0) μ := by
  induction n generalizing b c s μ with | zero => ?_ | succ n ih => ?_
  all_goals
    by_cases hc : c.Final
    · have ⟨_, _, _, store, _⟩ := h
      rw [Prog.Control.tree_final hc, stopped, ite_eq_left (h.final.1 hc)]
      simp [val, same _ _ store (h.final.1 hc)]
    rw [stopped, ite_eq_right (mt h.final.2 hc)]
  · rw [Prog.Control.tree_zero hc]
    rfl
  rw [Prog.Control.tree_succ hc, val_bind]
  split
  case isFalse =>
    refine .symm (val_eq_zero (fun _ r path μ => ?_) μ)
    have := steps_eq h hc path
    rw [val_map]
    exact val_eq_zero (fun _ l _ _ => ite_eq_right fun yes => by have : r.2 + l.2.steps ≤ b := yes.1; omega) μ
  obtain ⟨_, _, path⟩ := (Prog.Control.steps_next (Θ := noOracle) (base := base) hc).exists_path
  have need : s.need T ≤ M := (h.need_le path).trans (by have := steps_eq h hc path; omega)
  have turn := (h.next (Θ := noOracle) (dec := fun _ => none) nofun due need).of_path
    fun _ r s' path path' h' => And.intro (steps_eq h hc path)
      (ih (b := b - s.cost T) h' (by omega) ((qnext_due due need).path path'))
  have later {k : ℕ} (cost : k = s.cost T) (l : Prog.Store × Cost) :
      l.2.steps ≤ b - s.cost T ↔ (⟨k, c.fp⟩ + l.2 : Cost).steps ≤ b := by
    simp only [Cost.add_steps]
    omega
  rw [val_bind]
  refine le_antisymm (val_le_of_rel good_drawn (turn.flip.mono fun _ _ e μ => ?_) μ)
    (val_le_of_rel good_drawn (turn.mono fun _ _ e μ => ?_) μ)
  all_goals simp only [e.2, val_map, later e.1, le_refl]

end

section
variable {A : Prog Empty Empty} {ps : List ℕ} {T M m : ℕ} {input : List Word} (hM : T * 128 ≤ M)
include hM

/-- The interpreter completes the executions of at most `T` steps, and no others. -/
theorem weight_answer (good : BitVec m → Prop) : (interpreter (table nofun A).1 M).weight
    (fun p => ∃ y ∈ answer (table nofun A).1 (A.length + (ps.map wt).sum) T m p.1, good y) T
      (.start (table nofun A).2 ps input, T - (A.length + (ps.map wt).sum)) (Ket.zero 0) =
    outputWeight A ps T input good := by
  classical
  let told := A.length + (ps.map wt).sum
  have ended : (fun p : Config × ℕ => ∃ y ∈ answer (table nofun A).1 told T m p.1, good y) =
      fun p => p.1.Fin (table nofun A).1 ∧ told ≤ T ∧ good (p.1.out (table nofun A).1 m) := by
    simp [answer, and_assoc]
  have run := worth_stopped_mul (T := (table nofun A).1) (M := M) (b := T - told)
    (s := .start (table nofun A).2 ps input) (fun s => told ≤ T ∧ good (s.out (table nofun A).1 m)) T [] (Ket.zero 0)
  rw [nsq_pi_single, ENNReal.ofReal_one, mul_one] at run
  rw [← ENNReal.ofReal_eq_ofReal_iff (Driver.weight_nonneg ..) (outputWeight_nonneg _), ended, ← run,
    ← emptyLaw_avg_ite, avg_eq_timely fun r _ _ _ => if good r then 1 else 0]
  refine (val_stopped (good := fun C => told ≤ T ∧ good (C.result m)) (fun _ _ store fin => ?_)
    ((Plan.laid _).start (laid_table nofun A) ps input) (show 64 * (T - told) ≤ M by omega) (Nat.zero_le _) _).trans ?_
  · rw [out_eq store fin]
  refine congrArg (val _ _ · _) (funext₂ fun l μ => ?_)
  have free : price μ.1 = 0 := by
    obtain _ | ⟨e, _⟩ := μ.1
    exacts [rfl, e.name.elim]
  simp only [← ite_and]
  congr 1
  rw [← and_assoc, show (l.2.steps ≤ T - told ∧ told ≤ T) = (told + l.2.steps + price μ.1 ≤ T) from propext (by omega)]

/-- The interpreter counts the steps of the executions that it completes. -/
theorem weight_answer_within (good : BitVec m → Prop) (j : ℕ) : (interpreter (table nofun A).1 M).weight
    (fun p => (∃ y ∈ answer (table nofun A).1 (A.length + (ps.map wt).sum) T m p.1, good y) ∧ T - p.2 ≤ j) T
      (.start (table nofun A).2 ps input, T - (A.length + (ps.map wt).sum)) (Ket.zero 0) =
    outputWeight A ps (min j T) input good := by
  classical
  rw [← weight_answer (M := M) (by omega)]
  generalize A.length + (ps.map wt).sum = told
  have left (i : ℕ) : T - i ≤ j ↔ T - min j T ≤ i := by omega
  simp only [left]
  obtain paid | unpaid := le_or_gt told (min j T)
  · have same : answer (table nofun A).1 told (min j T) m = answer (table nofun A).1 told T m :=
      funext fun _ => ite_congr (by simp [le_min_iff.1 paid]) (fun _ => rfl) fun _ => rfl
    rw [same, show min j T - told = T - told - (T - min j T) by omega]
    refine weight_left (good := fun s => ∃ y ∈ answer _ told T m s, good y) ?_ (by omega) (by omega) (min_le_right ..)
    exact fun s ⟨_, ended, _⟩ => (Option.ite_none_right_eq_some.1 ended).1.1
  · have never (s) : answer (table nofun A).1 told (min j T) m s = none := ite_eq_right fun h => h.2.not_gt unpaid
    have nothing {k s b} : (interpreter (table nofun A).1 M).weight (fun _ => False) k (s, b) (Ket.zero 0) = 0 := by
      simpa using weight_of_lt (good := fun _ => False) b.lt_succ_self
    simp only [never, Option.not_mem_none, false_and, exists_false, nothing]
    obtain early | late := le_or_gt told T
    · exact weight_of_lt (good := fun s => ∃ y ∈ answer _ told T m s, good y) (d := T - min j T) (by omega)
    · simp [answer, late.not_ge, nothing]

/-- If the program halts within `T` steps, the interpreter ends with the law of its output. -/
private theorem weight_interpreter (ends : EndsWithin A ps input T) (good : BitVec m → Prop) :
    (interpreter (table nofun A).1 M).weight
      (fun p => good ((answer (table nofun A).1 (A.length + (ps.map wt).sum) T m p.1).getD 0)) T
      (.start (table nofun A).2 ps input, T - (A.length + (ps.map wt).sum)) (Ket.zero 0) =
    outputWeight A ps T input good := by
  rw [weight_eq_odds (K := emptyLaw) (fun good => ?_)
    ((emptyLaw_avg_ite _).trans (ENNReal.ofReal_eq_one.2 ends)), odds, emptyLaw_avg_ite,
    ENNReal.toReal_ofReal (outputWeight_nonneg _)]
  refine (emptyLaw_avg_ite good).trans_le (ENNReal.ofReal_le_ofReal ((weight_answer hM good).ge.trans ?_))
  exact Driver.weight_mono _ (fun _ ⟨_, answered, right⟩ => Option.mem_def.1 answered ▸ right) _

end

/-! ## The circuit -/

theorem map_n_map_mk (ps : List ℕ) : (ps.map UnaryNumber.mk).map (·.n) = ps := by simp [Function.comp_def]

theorem poly_snapshots {Γ : Ctx} {L : Γ.ι → List Config} (h : Poly Γ L) :
    Poly Γ fun i => bitsOf ((L i).map Config.snapshot) :=
  have states : Poly Γ fun i => (L i).map Config.snapshot := by poly [Config.snapshot]
  states.bitsOf

/-- The steps of the interpreter take polynomial time. -/
theorem fast_interpreter {Γ : Ctx} {T : Γ.ι → Table} {M k : Γ.ι → ℕ} {s : Γ.ι → Config} (hT : Poly Γ T) (hM : Poly Γ M)
    (hM' : PBd Γ M) (hk : PolyU Γ k) (hs : Poly Γ s) (room : ∀ i, (s i).peak + k i * 128 ≤ M i) :
    Driver.Fast Γ k (fun i => interpreter (T i) (M i)) fun i j x => Grown (T i) (M i) (s i) j x.1 ∧ x.2 ≤ k i := by
  classical
  exact {
    step i j hj x b := fun ⟨grown, left⟩ =>
      iteInduction (motive := fun x : Config × ℕ => Grown _ _ _ _ x.1 ∧ x.2 ≤ _)
        (fun _ => ⟨grown.step hj (room i) zero_le (by have := room i; cases b <;> simp; omega),
          (Nat.sub_le ..).trans left⟩)
        fun _ => ⟨⟨grown.peak.trans (by gcongr; omega), grown.size.trans (by gcongr; omega)⟩, left⟩
    small := ((small_grown hT hM' hk.bd hs).prod (Small.nat_le hk.toPoly)).mono
      fun _ _ ⟨j, hj, grown, left⟩ => ⟨⟨j, hj, grown⟩, left⟩
    action := by poly [interpreter]
    next := by poly [interpreter] }

/-- The table and the length of `A` are computed from its text. -/
theorem exists_texts {A : Prog Empty Empty} (text : Listed (numbers nofun) A) (Γ : Ctx) :
    ∃ L : Γ.ι → (Table × ℕ) × ℕ, Poly Γ L ∧ L = fun _ => (table nofun A, A.length) :=
  ⟨_, text.table _, rfl⟩

/-- A polynomial bound for the numbers of elementary operations, in the words of the statement. -/
theorem fewSteps {G : Type} [Gates G] {D : CircuitSizes → Common.QuantumCircuit G}
    (few : PBd (.of CircuitSizes) fun p => (D p).steps.length) : FewSteps D :=
  have ⟨d, le⟩ := few.exists_le
  ⟨d, le⟩

/-- The circuits for the program `A`, in a context in which its table `L` is known. -/
private theorem exists_follows_table {A : Prog Empty Empty} {Γ : Ctx} (hsz : PolyU Γ Γ.sz) (hinp : PolyT Γ Γ.inp)
    {L : Γ.ι → (Table × ℕ) × ℕ} (hL : Poly Γ L) (same : L = fun _ => (table nofun A, A.length))
    {told : Γ.ι → List ℕ} (hps : Poly Γ told) (sum : PolyU Γ fun p => (told p).sum) {β T m o : Γ.ι → ℕ}
    (hβ : PolyU Γ β) (hT : PolyU Γ T) (hm : PolyU Γ m) (ho : PolyU Γ o) {write : ∀ p, Option (BitVec (m p)) → ℕ → Bool}
    (writes : Poly (Γ.all fun p => Option (BitVec (m p))) fun p (k : Fin (o p.1)) => write p.1 p.2.1 k) :
    ∃ D : Γ.ι → Common.QuantumCircuit, Poly Γ D ∧ (PBd Γ fun p => (D p).steps.length) ∧ ∀ p, (D p).inputQubits = β p ∧
      (D p).outputQubits = o p ∧
        Follows (D p) (execution A (told p) (D p).inputQubits (T p) (D p).outputQubits (write p)) (T p) := by
  classical
  let room p := (told p).sum + T p * 128
  let paid p := (L p).2 + ((told p).map wt).sum
  let Δ := Γ.all fun p => Fin (β p) → Bool
  let start p (t : Fin (β p) → Bool) := Config.start (L p).1.2 (told p) (toWords (.ofFnLE t))
  have hs : Poly Δ fun p => start p.1 p.2.1 := by unfold start Δ; poly
  have hM : Poly Δ fun p => room p.1 := by unfold room Δ; poly
  have hM' : PBd Δ fun p => room p.1 := by unfold room Δ; size
  have hpaid : Poly Γ paid := hL.snd.nat_add (hps.list_map (poly_wt .var)).nat_list_sum
  have fast := fast_interpreter hL.fst.fst.weaken hM hM' hT.weaken hs fun _ => Nat.add_le_add_right (peak_start ..) _
  have answered : Poly (Γ.all fun _ => Config × ℕ) fun p => answer (L p.1).1.1 (paid p.1) (T p.1) (m p.1) p.2.1.1 := by
    poly [answer]
  obtain ⟨v, steps, written, few, follows⟩ := Driver.exists_follows (Γ := Γ) (m := o)
    (D := fun p => interpreter (L p).1.1 (room p)) (start := fun p t => (start p t, T p - paid p))
    (out := fun p s k => write p (answer (L p).1.1 (paid p) (T p) (m p) s.1) k)
    (.const .x) (.const .cnot) (.const .ccx) (.const Enumeration.list) (fun _ => Enumeration.complete)
      (fun _ => Enumeration.nodup)
    ((polyU_arity fun _ => rfl).call .var) (.un_const 3) (by norm_num) (fun _ => arity_gate_le) hsz
    hinp hβ ho (.const 0) hT fast (fun _ => ⟨.refl, Nat.sub_le ..⟩)
    (hs.mk (hT.toPoly.nat_sub hpaid).weaken) (writes.le (Ctx.Le.refl.ext.cut answered fun _ => trivial))
    (keep := fun _ _ _ => true) (note := fun _ L => bitsOf (L.map (·.1.snapshot))) (.const true)
    ((poly_snapshots (Poly.var.list_map Poly.var.fst)).congr fun _ => by rw [List.map_map]; rfl)
  refine ⟨_, written, few, fun p => ⟨rfl, rfl, ?_⟩⟩
  subst same
  exact follows p ⟨gateOf_x, gateOf_cnot, gateOf_ccx⟩

/-- Proof of 13.1, Step 2: the circuits have polynomial size and are constructed in polynomial time. The table of `A`
is written once and held. -/
theorem exists_follows_execution {A : Prog Empty Empty} (text : Listed (numbers nofun) A) {o : CircuitSizes → ℕ}
    (ho : PolyU (.of CircuitSizes) o) {write : ∀ p : CircuitSizes, Option (BitVec p.m) → ℕ → Bool}
    (writes : Poly ((Ctx.of CircuitSizes).all fun p => Option (BitVec p.m)) fun p (k : Fin (o p.1)) =>
      write p.1 p.2.1 k) :
    ∃ D : CircuitSizes → Common.QuantumCircuit, Poly (.of CircuitSizes) D ∧ FewSteps D ∧ ∀ p, (D p).inputQubits = p.β ∧
      (D p).outputQubits = o p ∧
        Follows (D p) (execution A (p.1.map (·.n)) (D p).inputQubits p.T (D p).outputQubits (write p)) p.T := by
  obtain ⟨L, hL, same⟩ := exists_texts text (.of CircuitSizes)
  obtain ⟨hps, sum, hβ, hT, hm⟩ := CircuitSizes.poly
  have down : ((Ctx.of CircuitSizes).holding fun p => enc (L p)).Le (.of CircuitSizes) fun p => p := .holding
  have up : (Ctx.of CircuitSizes).Le ((Ctx.of CircuitSizes).holding fun p => enc (L p)) fun p => p :=
    .on (Computes.inp.cons hL.computes)
  obtain ⟨D, written, few, follows⟩ := exists_follows_table (A := A) (Poly.self.un_leafCount.le down)
    ⟨.inp, PBd.sz.add hL.held.size⟩ hL.held same (hps.le down) (sum.le down) (hβ.le down) (hT.le down) (hm.le down)
    (ho.le down) (write := write) (writes.le down.all)
  exact ⟨D, written.le up, fewSteps (few.le up), follows⟩

/-- Proof of 13.1, Step 3: the output of the circuit is read off the configuration in which the run is stopped. -/
theorem Follows.wf_prob {A : Prog Empty Empty} {ps T m} {C : Common.QuantumCircuit}
    {write : Option (BitVec m) → ℕ → Bool} (h : Follows C (execution A ps C.inputQubits T C.outputQubits write) T) :
    C.WellFormed ∧ ∀ (x : BitVec C.inputQubits) y, C.prob (x.getLsbD ·) y =
      (interpreter (table nofun A).1 (ps.sum + T * 128)).weight
        (fun p => (write (answer (table nofun A).1 (A.length + (ps.map wt).sum) T m p.1) ·.1) = y) T
        (.start (table nofun A).2 ps (toWords x), T - (A.length + (ps.map wt).sum)) (Ket.zero 0) := by
  refine ⟨h.wf fun g j => (GateSet.control_iff_keeps g j).2, fun x y => ?_⟩
  rw [h.prob, execution, Driver.law_adaptive _ _ _ (by norm_num) arity_gate_le, BitVec.ofFnLE_getLsbD]

/-- The circuits `D` are those of the printed proof for the program `A`. -/
@[expose] def Printed (A : Prog Empty Empty) (D : CircuitSizes → Common.QuantumCircuit) : Prop :=
  FewSteps D ∧ ∀ p, Follows (D p) (execution A (p.1.map (·.n)) (D p).inputQubits p.T (D p).outputQubits
    fun o : Option (BitVec (D p).outputQubits) => (o.getD 0).getLsbD) p.T

/-- Proof of 13.1, Steps 2 and 3. -/
theorem exists_printed {A : Prog Empty Empty} (text : Listed (numbers nofun) A) :
    ∃ D : CircuitSizes → Common.QuantumCircuit, Poly (.of CircuitSizes) D ∧ Printed A D ∧ Simulates A D := by
  obtain ⟨-, -, -, -, hm⟩ := CircuitSizes.poly
  obtain ⟨D, written, few, follows⟩ :=
    exists_follows_execution text hm (write := fun _ o => (o.getD 0).getLsbD) (by poly)
  refine ⟨D, written, ⟨few, fun p => ?_⟩, fun ps β T m => ?_⟩
  · obtain ⟨-, output, follows⟩ := follows p
    rwa [← output] at follows
  obtain ⟨input, output, follows⟩ := follows (ps.map .mk, ⟨β⟩, ⟨T⟩, ⟨m⟩)
  generalize D (ps.map .mk, ⟨β⟩, ⟨T⟩, ⟨m⟩) = C at *
  obtain rfl : C.inputQubits = β := input
  obtain rfl : C.outputQubits = m := output
  refine ⟨follows.wf_prob.1, rfl, rfl, fun x halts y => ?_⟩
  refine (follows.wf_prob.2 x _).trans (.trans ?_ (weight_interpreter (M := ps.sum + T * 128) le_add_self halts _))
  simp only [map_n_map_mk, funext_iff, BitVec.eq_of_getLsbD_eq_iff, Fin.forall_iff]

end Deferred

end QL
