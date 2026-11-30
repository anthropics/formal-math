/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.OneCircuit.Program
import QL.Quantum.Ops.Placed
import QL.Machine.Events.Acts
import QL.Machine.Runs.Halting

/-! # The acts of a classical control, operations on cells, branches (proof of P01 Lemma 13.1) -/

public section

namespace QL.Deferred

open Crypto hiding qubits
open Part1 ProgramTable Gates
open Prog (wt)

/-! ## The acts of a classical control and the operations on cells (proof of Lemma 13.1, Step 1) -/

section Drives

variable {G σ : Type} [Gates G] [Matrices G]

/-- In `k` steps from `s`, on `top` qubits, the control performs the given acts and reaches the given state. To ask for
a qubit that is not there is no act; the control is told `0`. -/
inductive Drives (D : Driver G σ) : ℕ → σ → ℕ → List Act → σ → Prop
  | stop s top : Drives D 0 s top [] s
  | idle {k s top l s'} : D.action s = none → Drives D k (D.next s false) top l s' → Drives D (k + 1) s top l s'
  | gate {k s top l s' g qs} : D.action s = some (.gate g qs) → qs.length = arity g → qs.Nodup → (∀ q ∈ qs, q < top) →
      Drives D k (D.next s false) top l s' → Drives D (k + 1) s top (.gate ⟨_, Matrices.mat g⟩ qs :: l) s'
  | read {k s top l s' q b} : D.action s = some (.measure q) → q < top → Drives D k (D.next s b) top l s' →
      Drives D (k + 1) s top (.read q b :: l) s'
  | beyond {k s top l s' q} : D.action s = some (.measure q) → top ≤ q → Drives D k (D.next s false) top l s' →
      Drives D (k + 1) s top l s'
  | fresh {k s top l s' n} : D.action s = some (.alloc n) → Drives D k (D.next s false) (top + n) l s' →
      Drives D (k + 1) s top (.fresh n :: l) s'
  | free {k s top l s' n} : D.action s = some (.free n) → Drives D k (D.next s false) (top - n) l s' →
      Drives D (k + 1) s top (.free n :: l) s'

/-- The outcomes of the measurements. -/
@[expose] def outcomes (l : List Act) : List Bool := l.filterMap fun | .read _ b => some b | _ => none

private theorem record_cons (o : Operation × Bool) (l j) : record (o :: l) (j + 1) = o.2 :: record l j := by
  simp [record, List.ofFn_succ]

variable {D : Driver G σ} {K k top : ℕ} {s s' : σ} {l : List Act}

/-- A control that rests. -/
theorem Drives.rest (idle : D.action s = none) (same : D.next s false = s) : Drives D k s top [] s := by
  induction k with
  | zero => exact .stop ..
  | succ k ih => exact .idle idle (same.symm ▸ ih)

/-- Proof of 13.1, Step 1: `k` steps of the control are at most `k` quantum operations. -/
theorem Drives.length_le (h : Drives D k s top l s') (cells) : (operations top cells l).length ≤ k := by
  induction h generalizing cells with
  | stop => exact le_rfl
  | idle _ _ ih | beyond _ _ _ ih | fresh _ _ ih | free _ _ ih => exact (ih _).trans (Nat.le_succ _)
  | gate _ _ _ _ _ ih | read _ _ _ ih => exact Nat.succ_le_succ (ih _)

/-- On no qubit, the first step is no operation. -/
private theorem Drives.length_lt (h : Drives D k s 0 l s')
    (first : ∀ g qs, D.action s = some (.gate g qs) → 0 < arity g) : (operations 0 [] l).length < max k 1 := by
  cases h with
  | stop => simp [operations]
  | idle _ h | beyond _ _ h | fresh _ h | free _ h => exact lt_max_of_lt_left (Nat.lt_succ_of_le (h.length_le _))
  | gate act length _ below _ =>
    obtain ⟨q, mem⟩ := List.exists_mem_of_length_pos (length ▸ first _ _ act)
    exact absurd (below q mem) q.not_lt_zero
  | read _ below _ => exact absurd below (Nat.not_lt_zero _)

/-- The control with a log performs the same acts; `I n` is an invariant of the state with the log after `n` steps. -/
theorem Drives.logged {keep : σ → σ → Bool} {I : ℕ → σ × List σ → Prop} (h : Drives D k s top l s')
    (step : ∀ n s b, I n s → I (n + 1) ((D.logged keep).next s b)) {n L} (first : I n (s, L)) :
    ∃ L', Drives (D.logged keep) k (s, L) top l (s', L') ∧ I (n + k) (s', L') := by
  induction h generalizing n L
  case stop => exact ⟨L, .stop .., first⟩
  all_goals next ih =>
    obtain ⟨L', run, last⟩ := ih (step _ _ _ first)
    refine ⟨L', ?_, by rwa [← add_assoc, add_right_comm]⟩
    first
      | exact .idle ‹_› run | exact .gate ‹_› ‹_› ‹_› ‹_› run | exact .read ‹_› ‹_› run | exact .fresh ‹_› run
      | exact .free ‹_› run | exact .beyond ‹_› ‹_› run

private theorem operations_append (l' : List Act) (cells) :
    ∃ more, operations top cells (l ++ l') = operations top cells l ++ more := by
  induction l generalizing top cells with
  | nil => exact ⟨_, rfl⟩
  | cons a l ih => cases a <;> simp only [List.cons_append, operations, List.cons.injEq, true_and] <;> exact ih _

omit [Matrices G] in
/-- The log only grows. -/
private theorem log_prefix {keep : σ → σ → Bool} (p : Held (σ × List σ) × List Bool × Bool) (n : ℕ) :
    p.1.state.2 <+: ((feed (D.logged keep).cellOrder (D.logged keep).cellNext)^[n] p).1.state.2 := by
  have next (h : Held (σ × List σ)) (b) : h.state.2 <+: ((D.logged keep).cellNext h b).state.2 := by
    have grows : h.state.2 <+: ((D.logged keep).next h.state b).2 := by
      dsimp only [Driver.logged]
      split
      exacts [List.prefix_append .., List.prefix_rfl]
    unfold Driver.cellNext
    split <;> exact grows
  induction n generalizing p with
  | zero => exact List.prefix_rfl
  | succ n ih =>
    refine .trans ?_ (ih _)
    unfold feed
    split_ifs
    exacts [next .., List.prefix_rfl, next ..]

omit [Matrices G] in
/-- A gate on distinct qubits in use is a gate on their cells. -/
theorem Driver.cell_gate {g qs cells} (act : D.action s = some (.gate g qs)) (length : qs.length = arity g)
    (distinct : qs.Nodup) (below : ∀ q ∈ qs, q < top) :
    D.cellOrder ⟨s, top, cells⟩ = some (.inl (g, qs.map ((house cells qs).idxOf <| some ·))) ∧
      D.cellNext ⟨s, top, cells⟩ false = ⟨D.next s false, top, house cells qs⟩ := by
  have listed : (List.ofFn fun j : Fin (arity g) => qs.getD j 0) = qs :=
    List.ext_getElem (by simp [length]) fun _ _ lt => by simp [lt]
  have order : D.order ⟨s, top, cells⟩ = some (.inl (g, qs)) := by
    simp only [Driver.order, act, listed]
    exact ite_eq_left ⟨distinct, below⟩
  have housed : D.housed ⟨s, top, cells⟩ = house cells qs := by rw [Driver.housed, order]; rfl
  exact ⟨by rw [Driver.cellOrder, order, housed]; rfl, by simp only [Driver.cellNext, housed, act]⟩

omit [Matrices G] in
/-- The measurement of a qubit in use is the measurement of its cell. -/
theorem Driver.cell_read {q cells} (act : D.action s = some (.measure q)) (below : q < top) :
    D.cellOrder ⟨s, top, cells⟩ = some (.inr ((house cells [q]).idxOf (some q))) ∧
      ∀ b, D.cellNext ⟨s, top, cells⟩ b = ⟨D.next s b, top, house cells [q]⟩ := by
  have order : D.order ⟨s, top, cells⟩ = some (.inr q) := by simp [Driver.order, act, below]
  have housed : D.housed ⟨s, top, cells⟩ = house cells [q] := by rw [Driver.housed, order]; rfl
  exact ⟨by rw [Driver.cellOrder, order, housed]; rfl, fun b => by simp only [Driver.cellNext, housed, act]⟩

variable (pos : 1 ≤ K) (arity_le : ∀ g : G, arity g ≤ K)
include pos arity_le

/-- Given the outcomes, the control on cells tells the operations and reaches the same state. -/
private theorem Drives.replay (h : Drives D k s top l s') {N : ℕ} {cells : List (Option ℕ)}
    (room : cells.length + K * k ≤ N) (more : List (Operation × Bool)) (j : ℕ) :
    let R := replay D.cellOrder D.cellNext k ⟨s, top, cells⟩ (record (operations top cells l ++ more) j)
    ((due D.cellOrder R).bind (Order.elem N)).map operation = (operations top cells l)[j]?.map (·.1) ∧
      ((operations top cells l).length ≤ j → R.1.state = s') := by
  induction h generalizing cells j with
  | stop => exact ⟨by simp [Deferred.replay, due, operations], fun _ => rfl⟩
  | @idle k s top l s' act _ ih =>
    have idle : D.order ⟨s, top, cells⟩ = none := by simp [Driver.order, act]
    have moved : D.cellNext ⟨s, top, cells⟩ false = ⟨D.next s false, top, cells⟩ := by
      simp [Driver.cellNext, Driver.housed, idle, act]
    rw [replay_skip (by simp [Driver.cellOrder, idle]), moved]
    exact ih (by rw [mul_add_one] at room; omega) j
  | @beyond k s top l s' q act above _ ih =>
    have idle : D.order ⟨s, top, cells⟩ = none := by simp [Driver.order, act, above]
    have moved : D.cellNext ⟨s, top, cells⟩ false = ⟨D.next s false, top, cells⟩ := by
      simp [Driver.cellNext, Driver.housed, idle, act]
    rw [replay_skip (by simp [Driver.cellOrder, idle]), moved]
    exact ih (by rw [mul_add_one] at room; omega) j
  | @gate k s top l s' g qs act length distinct below _ ih =>
    obtain ⟨placed, moved⟩ := Driver.cell_gate (cells := cells) act length distinct below
    have left : (house cells qs).length + K * k ≤ N := by
      have := length_house (cells := cells) (qs := qs)
      have := arity_le g
      rw [mul_add_one] at room
      omega
    obtain _ | j := j
    · have fits := fits_house (N := N) length distinct (le_of_add_le_left left)
      refine ⟨?_, nofun⟩
      simp only [record, List.ofFn_zero, replay_wait placed, due, placed, ite_true, Option.bind_some, Order.elem,
        dite_eq_left fits, Option.map_some, operation, operator_gateOf, operations, List.getElem?_cons_zero]
      exact congrArg (fun c => some (Sum.inl (_, c)))
        (List.ext_getElem (List.length_ofFn.trans fits.1.symm) fun _ _ _ => List.getElem_ofFn _)
    · simp only [operations, List.cons_append, record_cons, replay_read placed, moved, List.getElem?_cons_succ]
      exact (ih left j).imp_right fun h le => h (Nat.le_of_succ_le_succ le)
  | @read k s top l s' q b act below _ ih =>
    obtain ⟨placed, moved⟩ := Driver.cell_read (cells := cells) act below
    have left : (house cells [q]).length + K * k ≤ N := by
      have := length_house (cells := cells) (qs := [q])
      rw [mul_add_one] at room
      simp only [List.length_singleton] at this
      omega
    obtain _ | j := j
    · have fits : (house cells [q]).idxOf (some q) < N := (idxOf_house_lt (by simp)).trans_le (by omega)
      exact ⟨by simp [record, replay_wait placed, due, placed, Order.elem, fits, operation, operations], nofun⟩
    · simp only [operations, List.cons_append, record_cons, replay_read placed, moved, List.getElem?_cons_succ]
      exact (ih left j).imp_right fun h le => h (Nat.le_of_succ_le_succ le)
  | fresh act _ ih | free act _ ih =>
    rw [replay_skip (by simp [Driver.cellOrder, Driver.order, act])]
    simp only [Driver.cellNext, act]
    exact ih (by rw [mul_add_one] at room; simpa using le_trans (by omega) room) j

variable {β m : ℕ} {keep : σ → σ → Bool} {note : List σ → List Bool} {start : (Fin β → Bool) → σ}
  {out : σ → Fin m → Bool} {x : BitVec β}

/-- Proof of 13.1, Step 1: the sequence of operations on cells is that of the acts of the control. -/
theorem Drives.performs {y : BitVec m} (h : Drives D k (start (x.getLsbD ·)) 0 l s')
    (first : ∀ g qs, D.action (start (x.getLsbD ·)) = some (.gate g qs) → 0 < arity g)
    (result : out s' = fun i : Fin m => y.getLsbD i) :
    (D.adaptive keep note start out 0 K k).Performs k x (operations 0 [] l) y := by
  obtain ⟨L, logged, -⟩ := h.logged (keep := keep) (I := ⊤) (n := 0) (L := [start (x.getLsbD ·)]) (by simp) trivial
  have replayed := logged.replay pos arity_le (cells := []) (N := K * k) (by simp) []
  simp only [List.append_nil] at replayed
  exact ⟨h.length_lt first, fun j _ => (replayed j).1,
    (congrArg (fun s : σ × List σ => out s.1) ((replayed k).2 (h.length_le _))).trans result⟩

/-- What the control has logged when it has performed the first acts `l₀`, which are at most `j` operations, is in the
log of the round `j`. -/
theorem Drives.log_prefix {i j : ℕ} {l₀ L} (h : Drives (D.logged keep) i (s, [s]) top l₀ (s', L)) (le : i ≤ k)
    (first : l₀ <+: l) (few : (operations top [] l₀).length ≤ j) :
    L <+: (D.reached keep k s top (record (operations top [] l) j)).1.state.2 := by
  obtain ⟨l', rfl⟩ := first
  obtain ⟨more, split⟩ := operations_append (top := top) (l := l₀) l' []
  have reached := (h.replay pos arity_le (cells := []) (N := K * i) (by simp) more j).2 few
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' le
  rw [split, Driver.reached, Deferred.replay, Function.iterate_add_apply]
  exact .trans (by rw [← Deferred.replay, reached]) (Deferred.log_prefix _ n)

end Drives

/-! ## The operations that the circuit describes are those of the branches (proof of Lemma 13.1, Step 1) -/

open Crypto.Quantum Matrix Ket ITree Comp Tape
open Machine (actOf stepActs_next)
open scoped ENNReal

/-! ### The run that is stopped -/

section
variable {T : Table} {M b : ℕ} {num : Empty → ℕ} {c : Prog.Control Empty Empty Unit} {s : Config} {K : QBank}
  {x : Transcript .empty} {O : Oracle .empty} {R : QOracle .empty}

/-- The width of the bank follows the effect of a transition. -/
private theorem width_next {t} (shape : Prog.Transition.Shape True 0 K.W t) {r} (mem : r ∈ t.branches O R K x) :
    r.bank.W = r.events.foldl (fun top e => topAfter top e.1 e.2) K.W := by
  cases shape
  case call | qcall | idle => exact ‹Empty›.elim
  case measure =>
    obtain ⟨_, outcome, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨_, measured, outcome⟩ := List.mem_flatMap.1 outcome
    obtain rfl := List.mem_singleton.1 outcome
    exact List.mem_singleton.1 mem ▸ QBank.measure_W measured
  case gate => exact List.mem_singleton.1 mem ▸ QBank.applyGate_W ..
  all_goals exact List.mem_singleton.1 mem ▸ rfl

/-- A transition of the machine is a path of the computation. -/
private theorem exists_path_next (h : c.WellFormed True 0 K.W) {r} (mem : r ∈ Prog.step .empty O R (c.cfg K x)) :
    ∃ p c₁ K₁ x₁, (c.next noOracle 0).Path p (c₁, r.2.own) ∧ r.1 = c₁.cfg K₁ x₁ ∧ c₁.WellFormed True 0 K₁.W ∧
      stepActs (c.cfg K x) r.1 = p.filterMap (actOf K.W) ∧ K₁.W = p.foldl (fun top e => topAfter top e.1 e.2) K.W := by
  obtain ⟨⟨p, c₁, k, K₁, x₁⟩, branch, state, charge⟩ := forall₂_mem_left (Prog.matches_step h) mem
  obtain ⟨path, layout⟩ := h.next.of_mem_branches branch
  exact ⟨p, c₁, K₁, x₁, by rwa [charge.own, weight_empty], state, layout, state ▸ stepActs_next h branch,
    width_next h.next branch⟩

/-- There is always a next transition, and a measurement may have any outcome. -/
private theorem exists_mem_step (h : c.WellFormed True 0 K.W) (z : Bool) :
    ∃ r ∈ Prog.step .empty O R (c.cfg K x), outcomes ((stepActs (c.cfg K x) r.1).map .of) <+: [z] := by
  suffices ∃ r ∈ (c.next noOracle 0).branches O R K x, outcomes ((r.events.filterMap (actOf K.W)).map .of) <+: [z] by
    obtain ⟨r', branch, reads⟩ := this
    obtain ⟨r, mem, state, -⟩ := forall₂_mem_right (Prog.matches_step h) branch
    exact ⟨r, mem, state ▸ stepActs_next h branch ▸ reads⟩
  have shape := h.next (Θ := noOracle)
  generalize c.next noOracle 0 = t at shape
  cases shape
  case measure valid _ =>
    cases z <;> simp [Prog.Transition.branches, branches, QBank.measure, valid trivial, actOf, outcomes, Act.of]
  case call | qcall | idle => exact ‹Empty›.elim
  all_goals simp [Prog.Transition.branches, branches, actOf, outcomes, Act.of, List.filterMap_cons]

variable (T M num) in
/-- The interpreter is in the state of the machine. -/
private def Abreast (c : State .empty) (s : Config) : Prop :=
  ∃ (c₀ : Prog.Control Empty Empty Unit) (K : QBank) (x : _), c = c₀.cfg K x ∧ c₀.WellFormed True 0 K.W ∧
    ProgramTable.Sim T num 0 c₀ s (.laid T) ∧ s.due ≤ M

private theorem abreast_start {A : Prog Empty Empty} {ps input} : Abreast (table nofun A).1 M nofun
    ((Prog.Control.root A 0 id 0 (.start ps input)).cfg ⟨0, .basis 0⟩ []) (.start (table nofun A).2 ps input) :=
  ⟨_, _, _, rfl, Prog.Control.wellFormed_whole, (Plan.laid _).start (laid_table ..) .., Nat.zero_le _⟩

variable {c : State .empty}

private theorem Abreast.final (h : Abreast T M num c s) : c.Final ↔ s.Fin T :=
  have ⟨_, _, _, same, _, sim, _⟩ := h
  same ▸ Prog.Control.final_cfg.trans sim.final

private theorem Abreast.snapshot (h : Abreast T M num c s) : s.snapshot.Of c := by
  obtain ⟨_, _, _, rfl, -, ⟨_, act, -, store, -⟩, -⟩ := h
  exact ⟨act.pc, fun a => ⟨congrFun store.r a, congrFun store.a a, congrFun store.m a⟩⟩

private theorem Abreast.answer (h : Abreast T M num c s) (told N m : ℕ) : answer T told N m s =
    if c.Final ∧ told ≤ N then some (readBits c.C.mem (c.C.aregs 0) m) else none := by
  have final := h.final
  obtain ⟨_, _, _, rfl, -, ⟨_, -, -, store, -⟩, -⟩ := h
  exact ite_congr (by rw [final]) (fun ended => congrArg some (out_eq store (final.1 ended.1))) fun _ => rfl

private theorem Abreast.steps (h : Abreast T M num c s) (busy : ¬c.Final) {r}
    (mem : r ∈ Prog.step .empty O R c) : r.2.own = s.cost T := by
  obtain ⟨_, _, _, rfl, layout, sim, -⟩ := h
  obtain ⟨_, _, _, _, path, -⟩ := exists_path_next layout mem
  exact steps_eq sim (mt Prog.Control.final_cfg.2 busy) path

/-- A path of a tree that is related to a single question is this question with its answer. -/
private theorem path_of_rel_ask {S α β} {R : α → β → Prop} {t : ITree S α} {e q} {f : S.Out e → β} {p a}
    (rel : Rel R t (.ask e q fun o => .done (f o))) (path : t.Path p a) :
    ∃ o, p = [⟨e, q, o⟩] ∧ R a (f o) ∧ ∃ k, t = .ask e q k := by
  obtain ⟨b, path', related⟩ := rel.path path
  obtain ⟨o, _, rfl, rest⟩ := path_ask.1 path'
  obtain ⟨rfl, rfl⟩ := path_done.1 rest
  cases rel
  exact ⟨o, rfl, related, _, rfl⟩

/-- The qubits of a gate or a measurement are there, and those of a gate are distinct. -/
private def Valid (top : ℕ) : Prog.Transition noOracle → Prop
  | .ask (.gate _) q _ => (∀ j, q j < top) ∧ Function.Injective q
  | .ask .measure (q : ℕ) _ => q < top
  | _ => True

/-- A transition of the shape that the layout guarantees has valid qubits. -/
private theorem valid_of_shape {top t} (shape : Prog.Transition.Shape True 0 top t) : Valid top t := by
  cases shape
  case gate valid _ | measure valid _ => exact valid trivial
  all_goals trivial

/-- A transition that is paid for is a transition of the interpreter, with the same act. -/
private theorem Abreast.next (h : Abreast T M num c s) (hM : 64 * b ≤ M) (busy : ¬c.Final) {r}
    (mem : r ∈ Prog.step .empty O R c) (paid : r.2.own ≤ b) : ∃ s₁, Abreast T M num r.1 s₁ ∧ ∀ {k l p},
      Drives (interpreter T M) k (s₁, b - r.2.own) r.1.bank.W l p →
        Drives (interpreter T M) (k + 1) (s, b) c.bank.W ((stepActs c r.1).map .of ++ l) p := by
  have cost := h.steps busy mem
  have running := mt h.final.2 busy
  obtain ⟨c, K, x, rfl, layout, sim, due⟩ := h
  obtain ⟨p, c₁, K₁, x₁, path, state, layout₁, acts, width⟩ := exists_path_next layout mem
  have need : s.need T ≤ M := (sim.need_le path).trans (by omega)
  have next := (sim.next (Θ := noOracle) (dec := fun _ => none) nofun due need).of_path
    fun _ _ _ _ path h₁ => And.intro h₁ ((qnext_due due need).path path)
  have shape := layout.next (Θ := noOracle)
  have action : (interpreter T M).action (s, b) = s.action T := ite_eq_left (cost ▸ paid)
  have after (o) : (interpreter T M).next (s, b) o = (step T M (0, if o then [1] else []) s, b - r.2.own) :=
    cost ▸ ite_eq_left ⟨running, cost ▸ paid⟩
  have shown {l} (e : p.filterMap (actOf K.W) = l) : stepActs (c.cfg K x) r.1 = l := acts.trans e
  rw [state] at shown ⊢
  generalize c.next noOracle 0 = t at path next shape
  suffices ∃ s₁, (ProgramTable.Sim T num 0 c₁ s₁ (.laid T) ∧ s₁.due ≤ M) ∧ _ from
    have ⟨s₁, same, drives⟩ := this
    ⟨s₁, ⟨c₁, K₁, x₁, rfl, layout₁, same⟩, drives⟩
  unfold qnext at next
  rcases act : s.action T with _ | ⟨g, qs⟩ | q | m | m <;> rw [act] at next action
  · simp only [inext, Option.map_none, Option.bind_fun_none] at next
    obtain ⟨_, last, same⟩ := next.path path
    obtain ⟨rfl, rfl⟩ := path_done.1 last
    rw [show (c₁.cfg K₁ x₁).bank.W = K.W from width]
    exact ⟨_, same, fun rest => shown (l := []) rfl ▸ .idle action (after false ▸ rest)⟩
  all_goals
    obtain ⟨o, rfl, same, _, asked⟩ := path_of_rel_ask next path
    refine ⟨_, same, fun rest => ?_⟩
    rw [width] at rest
  · have valid := asked ▸ valid_of_shape shape
    have length := length_of_action_gate act
    have listed : (List.ofFn fun j : Fin g.numQubits => qs.getD j 0) = qs :=
      List.ext_getElem (by simp [length]) fun _ _ lt => by simp [lt]
    rw [shown (l := [.gate g _]) rfl, List.map_singleton, Act.of, listed]
    exact .gate action length (listed ▸ List.nodup_ofFn.2 valid.2)
      (listed ▸ List.forall_mem_ofFn_iff.2 valid.1) (after false ▸ rest)
  · have valid : q < K.W := (asked ▸ valid_of_shape shape :)
    have read : (step T M (0, [if o then 1 else 0]) s, b - r.2.own) = (interpreter T M).next (s, b) o := by
      cases o
      exacts [(congrArg (·, _) (step_measure act)).trans (after false).symm, (after true).symm]
    exact shown (l := [.read q o]) rfl ▸ .read action valid (read ▸ rest)
  · exact shown (l := [.fresh _ m]) rfl ▸ .fresh action (after false ▸ rest)
  · exact shown (l := [.free m]) rfl ▸ .free action (after false ▸ rest)

/-- The branch takes `t` steps: it is completed within `t` steps, if at all, and cut off within fewer. -/
private structure Takes (O : Oracle .empty) (t : ℕ) (c : State .empty) (run : List (State .empty × List Act))
    (c' : State .empty) : Prop where
  enough : c'.Final → Stopped O Acts t c run c'
  fewer : ∀ i < t, ∃ run' c'', run' <+: run ∧ ¬c''.Final ∧ Stopped O Acts i c run' c''

/-- The interpreter passes through the states of a branch, counts its steps and rests where the branch ends. -/
private theorem Abreast.drives {run c'} (stopped : Stopped O Acts b c run c') (h : Abreast T M num c s)
    (hM : 64 * b ≤ M) :
    run.length ≤ b ∧
      (∃ p, Abreast T M num c' p.1 ∧ (p.2 ≤ b ∧ Takes O (b - p.2) c run c') ∧ ∀ k, run.length ≤ k →
        Drives (interpreter T M) k (s, b) c.bank.W (run.flatMap (·.2)) p) ∧
      ∀ j, ∀ c₀ ∈ (run.map (·.1) ++ [c'])[j]?, ∃ p, Abreast T M num c₀ p.1 ∧
        Drives (interpreter T M) j (s, b) c.bank.W ((run.take j).flatMap (·.2)) p := by
  induction stopped generalizing s with
  | @stop b c last =>
    have resting : s.Fin T ∨ b < s.cost T := by
      refine (em c.Final).imp h.final.1 fun busy => ?_
      have ⟨_, _, _, state, layout, _⟩ := h
      obtain ⟨r, mem, -⟩ := state ▸ exists_mem_step layout false
      exact h.steps busy mem ▸ last.resolve_left busy r mem
    refine ⟨le_rfl.trans b.zero_le, ⟨(s, b), h, ⟨le_rfl, fun ended => .stop (.inl ended), by simp⟩,
      fun _ _ => .rest (rests resting).1 (rests resting).2⟩, ?_⟩
    rintro (_ | j) _ ⟨⟩
    exact ⟨(s, b), h, .stop ..⟩
  | @go b c r _ run c' busy mem paid acts _ ih =>
    subst acts
    obtain ⟨s₁, h₁, step⟩ := h.next hM busy mem paid
    obtain ⟨short, ⟨p, last, ⟨left, takes⟩, whole⟩, earlier⟩ := ih h₁ (by omega)
    have pos : 0 < r.2.own := h.steps busy mem ▸ s.cost_pos T
    refine ⟨by rw [List.length_cons]; omega, ⟨p, last, ⟨by omega, fun ended => ?_, fun i fewer => ?_⟩, ?_⟩, ?_⟩
    · exact .go busy mem (by omega) rfl (Nat.sub_right_comm .. ▸ takes.enough ended)
    · obtain unpaid | paid := lt_or_ge i r.2.own
      · exact ⟨[], c, List.nil_prefix, busy,
          .stop (.inr fun r' mem' => unpaid.trans_eq ((h.steps busy mem).trans (h.steps busy mem').symm))⟩
      · obtain ⟨run', c'', begins, cut, stopped⟩ := takes.fewer (i - r.2.own) (by omega)
        exact ⟨_, c'', (List.prefix_cons_inj _).2 begins, cut, .go busy mem paid rfl stopped⟩
    · rintro (_ | k) le
      exacts [absurd le (by simp), step (whole k (Nat.le_of_succ_le_succ le))]
    rintro (_ | j) c₀ mem₀
    · exact ⟨(s, b), Option.some.inj mem₀ ▸ h, .stop ..⟩
    · exact (earlier j c₀ mem₀).imp fun _ => .imp_right step

/-- If some transition is paid for, then one with the outcome `z` is. -/
private theorem Abreast.exists_paid (h : Abreast T M num c s) (busy : ¬c.Final)
    (cheap : ¬∀ r ∈ Prog.step .empty O R c, b < r.2.own) (z : Bool) :
    ∃ r ∈ Prog.step .empty O R c, r.2.own ≤ b ∧ outcomes ((stepActs c r.1).map .of) <+: [z] := by
  have ⟨_, _, _, state, layout, _⟩ := h
  subst state
  obtain ⟨r, mem, reads⟩ := exists_mem_step layout z
  exact ⟨r, mem, not_lt.1 fun late => cheap fun _ mem' => h.steps busy mem' ▸ h.steps busy mem ▸ late, reads⟩

/-- There is a branch whose measurements have the outcomes `z`, as far as both go. -/
private theorem Abreast.exists_stopped (h : Abreast T M num c s) (hM : 64 * b ≤ M) (z : List Bool) :
    ∃ run c', Stopped O Acts b c run c' ∧
      (outcomes (run.flatMap (·.2)) <+: z ∨ z <+: outcomes (run.flatMap (·.2))) := by
  induction b using Nat.strong_induction_on generalizing c s z with | _ b ih =>
  refine (em _).elim (fun last => ⟨[], c, .stop last, .inl List.nil_prefix⟩) fun going => ?_
  obtain ⟨busy, cheap⟩ := not_or.1 going
  obtain ⟨r, mem, paid, reads⟩ := h.exists_paid busy cheap (z.headD false)
  have pos : 0 < r.2.own := h.steps busy mem ▸ s.cost_pos T
  obtain ⟨s₁, h₁, -⟩ := h.next hM busy mem paid
  generalize e : outcomes ((stepActs c r.1).map .of) = first at reads
  obtain ⟨run, c', stopped, agree⟩ := ih (b - r.2.own) (by omega) h₁ (by omega) (z.drop first.length)
  refine ⟨_, c', .go busy mem paid rfl stopped, ?_⟩
  rw [List.flatMap_cons, outcomes, List.filterMap_append, ← outcomes, ← outcomes, e]
  obtain rfl | rfl : first = [] ∨ first = [z.headD false] := by simpa [List.prefix_cons_iff] using reads
  · exact agree
  cases z
  exacts [.inr List.nil_prefix, by simpa using agree]

end

theorem getElem?_of_prefix {α : Type} {L L' : List α} {a : α} {j : ℕ} (begins : L <+: L') (length : L.length = j + 1)
    (last : L.getLast? = some a) : L'[j]? = some a := by
  obtain ⟨rest, rfl⟩ := begins
  rw [List.getElem?_append_left (by omega), ← last, List.getLast?_eq_getElem?, length, Nat.add_sub_cancel]

/-- The state after `j` transitions, with at most `r` operations, is written down in the log of the round `r`. -/
private theorem Abreast.noted {T M num c} {p s : Config × ℕ} {j k r l₀ l} (state : Abreast T M num c p.1)
    (run : Drives (interpreter T M) j s 0 l₀ p) (le : j ≤ k) (first : l₀ <+: l)
    (few : (operations 0 [] l₀).length ≤ r) :
    ∃ a ∈ (((interpreter T M).reached (fun _ _ => true) k s 0 (record (operations 0 [] l) r)).1.state.2.map
      (·.1.snapshot))[j]?, a.Of c := by
  obtain ⟨L, logged, length, newest⟩ := run.logged (keep := fun _ _ => true) (n := 0) (L := [s])
    (I := fun n s => s.2.length = n + 1 ∧ s.2.getLast? = some s.1) (fun _ _ _ inv => by simp [Driver.logged, inv.1])
    ⟨rfl, rfl⟩
  have noted := logged.log_prefix (by norm_num) arity_gate_le le first few
  refine ⟨_, ?_, state.snapshot⟩
  rw [List.getElem?_map]
  exact Option.mem_map_of_mem _ (getElem?_of_prefix noted (by simpa using length) newest)

/-- Proof of 13.1, Step 1: the operations on cells, the states that are written down and the answer are those of the
branches of the program, stopped after `T` steps. -/
theorem Timed.performs {A : Prog Empty Empty} {ps β T o m l past} {x : BitVec β} {y : Option (BitVec m)}
    (h : Timed A ps (toWords x) T l past y) {write : Option (BitVec m) → ℕ → Bool} {z : BitVec o}
    (written : ∀ k < o, write y k = z.getLsbD k) :
    (execution A ps β T o write).Performs T x l z ∧ (execution A ps β T o write).Notes T x l past := by
  obtain ⟨run, c, stopped, rfl, rfl, rfl⟩ := h
  obtain ⟨short, ⟨p, last, -, whole⟩, earlier⟩ :=
    Abreast.drives stopped (abreast_start (M := ps.sum + T * 128)) (by omega)
  simp only [List.take_length]
  refine ⟨Drives.performs (by norm_num) arity_gate_le (s' := p)
    (by simpa only [BitVec.ofFnLE_getLsbD] using! whole T (by omega))
    (fun g _ _ => by cases g <;> decide) (funext fun k => last.answer .. ▸ written k k.2),
    fun r _ => ⟨_, fun j c₀ mem few => ?_, rfl⟩⟩
  obtain ⟨p₀, state, run₀⟩ := earlier j c₀ mem
  have inside : j ≤ run.length := by simpa [Nat.lt_succ_iff] using (List.getElem?_eq_some_iff.1 mem).1
  simpa only [BitVec.ofFnLE_getLsbD] using!
    state.noted (k := T) run₀ (by omega) ((List.take_prefix j run).flatMap _) few

/-- The interpreter performs the acts of every branch and finds its answer. -/
theorem Timed.drives {A : Prog Empty Empty} {ps input T m l past} {y : Option (BitVec m)}
    (h : Timed A ps input T l past y) : ∃ acts p, l = operations 0 [] acts ∧
      Drives (interpreter (table nofun A).1 (T * 128)) T
        (.start (table nofun A).2 ps input, T - (A.length + (ps.map wt).sum)) 0 acts p ∧
      y = answer (table nofun A).1 (A.length + (ps.map wt).sum) T m p.1 := by
  obtain ⟨run, c, stopped, rfl, -, rfl⟩ := h
  obtain ⟨short, ⟨p, last, -, whole⟩, -⟩ := Abreast.drives stopped (abreast_start (M := T * 128)) (by omega)
  exact ⟨_, p, by simp only [List.take_length], whole T (by omega), (last.answer ..).symm⟩

/-- There is a branch of the program whose measurements have the outcomes `z`, as far as both go. The interpreter
performs its acts, writes its states down, finds its answer and counts its steps. -/
theorem exists_timed (A : Prog Empty Empty) (ps input T m) (z : List Bool) :
    let start := (Config.start (table nofun A).2 ps input, T - (A.length + (ps.map wt).sum))
    ∃ l past p, (outcomes l <+: z ∨ z <+: outcomes l) ∧
      Drives ((interpreter (table nofun A).1 (ps.sum + T * 128)).logged fun _ _ => true) T (start, [start]) 0 l p ∧
      Timed A ps input T (operations 0 [] l) past (answer (table nofun A).1 (A.length + (ps.map wt).sum) T m p.1.1) ∧
      past (operations 0 [] l).length (p.2.map (·.1.snapshot)) ∧
      ∀ y ∈ answer (table nofun A).1 (A.length + (ps.map wt).sum) T m p.1.1,
        Timed A ps input (T - p.1.2) (operations 0 [] l) past (some y) ∧ ∀ i < T - p.1.2, ∃ l' past',
          l' <+: operations 0 [] l ∧ Timed A ps input i l' past' (none : Option (BitVec m)) := by
  intro start
  have begin := abreast_start (A := A) (ps := ps) (input := input) (M := ps.sum + T * 128)
  obtain ⟨run, c, stopped, agree⟩ := begin.exists_stopped (O := nofun) (b := start.2) (by unfold start; omega) z
  obtain ⟨short, ⟨p, last, ⟨left, takes⟩, whole⟩, earlier⟩ := begin.drives stopped (by unfold start; omega)
  replace short : run.length ≤ T := short.trans (Nat.sub_le ..)
  obtain ⟨L, logged, -⟩ := (whole T short).logged (keep := fun _ _ => true) (I := ⊤) (n := 0) (L := [start])
    (by simp) trivial
  replace logged : Drives _ T (start, [start]) 0 _ _ := logged
  refine ⟨_, _, _, agree, logged, ⟨run, c, stopped, by simp only [List.take_length], rfl, last.answer ..⟩,
    fun j c₀ mem few => ?_, fun y ended => ?ended⟩
  case ended =>
    obtain ⟨⟨final, paid⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 (last.answer .. ▸ ended)
    have steps : T - p.2 - (A.length + (ps.map wt).sum) = start.2 - p.2 := Nat.sub_right_comm ..
    have enough := takes.enough final
    have budget : start.2 = T - (A.length + (ps.map wt).sum) := rfl
    have inside : A.length + (ps.map wt).sum ≤ T - p.2 := by omega
    refine ⟨⟨run, c, steps ▸ enough, by simp only [List.take_length], rfl, (ite_eq_left ⟨final, inside⟩).symm⟩,
      fun i (fewer : i < T - p.2) => ?_⟩
    obtain cut | unpaid := lt_or_ge (i - (A.length + (ps.map wt).sum)) (start.2 - p.2)
    · obtain ⟨run', c', ⟨more, rfl⟩, busy, stopped'⟩ := takes.fewer _ cut
      refine ⟨_, _, ?_, run', c', stopped', rfl, rfl, (ite_eq_right fun h => busy h.1).symm⟩
      obtain ⟨_, split⟩ := operations_append (top := 0) (l := run'.flatMap (·.2)) (more.flatMap (·.2)) []
      simp only [List.take_length, List.flatMap_append, split, List.prefix_append]
    · have none : i - (A.length + (ps.map wt).sum) = start.2 - p.2 := by omega
      have early : i < A.length + (ps.map wt).sum := by omega
      exact ⟨_, _, by simp only [List.take_length, List.prefix_rfl], run, c, none ▸ enough, rfl, rfl,
        (ite_eq_right fun h => h.2.not_gt early).symm⟩
  have all := logged.length_le []
  have reached := (logged.replay (by norm_num) arity_gate_le (cells := []) (N := 3 * T) (by simp) [] T).2 all
  obtain ⟨p₀, state, run₀⟩ := earlier j c₀ mem
  have inside : j ≤ run.length := by simpa [Nat.lt_succ_iff] using (List.getElem?_eq_some_iff.1 mem).1
  have noted := state.noted (s := start) run₀ (inside.trans short) ((List.take_prefix j run).flatMap _) (few.trans all)
  rwa [Driver.reached, ← List.append_nil (operations ..), reached] at noted

private theorem Printed.asPrinted {A D} (h : Printed A D) : AsPrinted A D := by
  refine ⟨h.1, fun ps β T m => (h.2 _).swapping.mono ?_⟩
  rintro x _ _ _ ⟨o, timed, rfl⟩
  simpa only [map_n_map_mk] using timed.performs fun _ _ => rfl

/-- P01 Lemma 13.1, for the programs and gates of the machine. The circuit is constructed from the told parameters `ps`,
`β`, `T` and the length `m` of the output, all in unary. The hypothesis says how the text of the program is obtained; it
holds of every program (`Listed.const`). -/
theorem oneCircuit {A : Prog Empty Empty} (text : Listed (numbers nofun) A) :
    ∃ D : CircuitSizes → Common.QuantumCircuit, Poly (.of CircuitSizes) D ∧ AsPrinted A D ∧ Simulates A D := by
  obtain ⟨D, written, printed, simulates⟩ := exists_printed text
  exact ⟨D, written, printed.asPrinted, simulates⟩

/-- One program writes the circuits of Lemma 13.1. -/
theorem exists_oneCircuit (A : Prog Empty Empty) : ∃ᵈ (s : Machine.Source) (C : ℕ), OneCircuit A s.plain C := by
  obtain ⟨D, written, printed, simulates⟩ := oneCircuit (.const _ A)
  obtain ⟨s, C, computes⟩ := Poly.exists_fp (x := id) written
  exact ⟨s, C, D, computes C le_rfl, printed, simulates⟩

end QL.Deferred
