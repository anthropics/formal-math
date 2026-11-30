/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.OneCircuit.Branch
public import QL.Quantum.Built.OneCircuit.Queue
import QL.Quantum.GateSets.Elementary
import QL.Quantum.Texts.Calls.Trusted
import QL.Quantum.GateSets.Templates.Letters
import QL.Data.Sizes.Rules
import Batteries.Data.BitVec.Lemmas
import Crypto.Machine.Paths
import Crypto.Probability.Uniform
import Crypto.Quantum.Definite

/-! # P01 Lemma 13.1 for the quantum algorithms of Definition A.8

A classical program with a coin executes circuits over a fixed set of gates. Its classical control is the interpreter
with a queue of the quantum operations of the circuit that is being executed. -/

public section

namespace QL.Deferred

open Crypto hiding qubits
open Crypto.Quantum Matrix Ket Part1 ProgramTable Gates ITree Common
open Machine (Names askSig)
open Prog (wt)
open scoped ENNReal

variable {G : Type}

/-! ## The quantum operations of a call -/

/-- The random bits of a word. -/
@[expose, irreducible] def coinTasks (h : G) : List (Task G) := bitTasks h wordBits

private theorem length_coinTasks (h : G) : (coinTasks h).length = 256 := by
  simp [coinTasks, bitTasks, wordBits, -List.reduceReplicate]

variable [Gates G]

/-- A step of a circuit. -/
@[expose] def stepTask {n : ℕ} : Placed n G ⊕ Fin n → Task G :=
  Sum.elim (fun p => (.gate p.gate ((List.ofFn p.qubit).map (·.1)), false)) fun q => (.measure q, false)

/-- The qubit that is asked for the bit `k` of the output: its own if a gate acts on it, else one that is not there. -/
@[expose] def asked (C : Common.QuantumCircuit G) (k : ℕ) : ℕ := if acted C (C.inputQubits + k) then C.inputQubits + k
  else C.inputQubits + C.outputQubits + C.otherQubits

/-- The execution of the circuit `p.1` on the input `p.2`: fresh qubits, the gates `x` that write the input, the steps,
and the measurements of the output register. -/
@[expose] def circuitTasks (x : G) (p : Common.QuantumCircuit G × List Bool) : List (Task G) :=
  (.alloc (p.1.inputQubits + p.1.outputQubits + p.1.otherQubits), false) ::
    (((List.range p.1.inputQubits).filter (p.2.getD · false)).map (.gate x [·], false) ++
    (p.1.steps.map stepTask ++ ((List.range p.1.outputQubits).map (fun k => (.measure (asked p.1 k), true)) ++
      [(.free (p.1.inputQubits + p.1.outputQubits + p.1.otherQubits), false)])))

open Classical in
/-- The operations for a query. -/
@[expose] noncomputable def queryTasks [Enc G] (x : G) {W : ℕ} (q : BitVec W) : List (Task G) :=
  if h : ∃ p : Common.QuantumCircuit G × List Bool, IsQuery q p then circuitTasks x h.choose else []

private theorem length_queryTasks [Enc G] (x : G) {W : ℕ} (q : BitVec W) : (queryTasks x q).length ≤ W + 2 := by
  unfold queryTasks
  split
  · next h =>
    have fits := h.choose_spec.1
    generalize h.choose = p at fits
    have bits := length_bitsOf p
    have parts :
        leafCount p = leafCount (unary p.1.inputQubits) +
          (leafCount (unary p.1.outputQubits) +
      (leafCount (unary p.1.otherQubits) + leafCount p.1.steps)) + leafCount p.2 := rfl
    have ones := List.length_filter_le (p.2.getD · false) (List.range p.1.inputQubits)
    have input := length_lt_leafCount (unary p.1.inputQubits)
    have output := length_lt_leafCount (unary p.1.outputQubits)
    have steps := length_lt_leafCount p.1.steps
    simp only [circuitTasks, List.length_cons, List.length_append, List.length_map, List.length_range,
      length_unary, List.length_nil] at *
    omega
  · simp

/-- The interpreter, the transitions and the steps that are left, and whether a call is being answered. -/
structure Running : Type where
  config : Config
  left : ℕ × ℕ
  busy : Bool
  deriving Enc

section
variable [Enc G] (x h : G) (T : Table) (M W : ℕ)

/-- The answer to the pending call. -/
@[expose] def reply (s : Config) (read : List Bool) : ℕ × List Word :=
  if (s.pending T).map (·.1) = some 0 then (words 0, toWords (word wordBits read)) else (words W, toWords (word W read))

/-- The steps of the next transition; a call of the coin takes 3 steps. -/
@[expose] def charge (s : Config) : ℕ := (s.pending T).elim (s.cost T) fun p => if p.1 = 0 then 3 else 2 * words W + 2

/-- A step when no operation is due: the call is answered, or a transition is made, or a call is begun. The control
rests forever at a transition that takes more steps than are left. -/
@[expose] noncomputable def Running.proceed (s : Running) (read : List Bool) : Running × List (Task G) :=
  let left := (s.left.1 - 1, s.left.2 - charge T W s.config)
  if s.busy then (⟨step T M (reply T W s.config read) s.config, s.left, false⟩, []) else
  if s.left.1 = 0 ∨ s.left.2 < charge T W s.config then (s, []) else
    (s.config.pending T).elim (⟨step T M (0, []) s.config, left, false⟩, []) fun p =>
      (⟨s.config, left, true⟩, if p.1 = 0 then coinTasks h else queryTasks x (readBits s.config.S.word p.2 W))

/-- The classical control; `x` is the NOT gate, `h` the Hadamard gate, and queries have `W` bits. -/
noncomputable abbrev executing : Driver G (Running × List (Task G) × List Bool) := .queued (Running.proceed x h T M W)

variable {x h T M W} {c : Config} {o v : ℕ}

private theorem charge_pos : 0 < charge T W c := by
  unfold charge
  rcases c.pending T with _ | p
  · exact c.cost_pos T
  · dsimp only [Option.elim]
    split <;> omega

/-- The operations for a query are at most 64 for each step of the call. -/
private theorem length_queryTasks_le (pending : c.pending T = some (o + 1, v)) (q : BitVec W) :
    (queryTasks x q).length ≤ 64 * charge T W c := by
  have := length_queryTasks x q
  simp only [charge, pending, Option.elim_some, o.succ_ne_zero, ite_false, words, wordBits]
  omega

/-- A call is begun. -/
private theorem next_pending {n b : ℕ} (pending : c.pending T = some (o, v)) (paid : charge T W c ≤ b) (a) :
    (executing x h T M W).next (⟨c, (n + 1, b), false⟩, [], []) a = (⟨c, (n, b - charge T W c), true⟩,
      if o = 0 then coinTasks h else queryTasks x (readBits c.S.word v W), []) := by
  simp [Driver.queued, Running.proceed, pending, paid.not_gt]

/-- A silent transition is made. -/
private theorem next_silent {n b : ℕ} (pending : c.pending T = none) (paid : charge T W c ≤ b) (a) :
    (executing x h T M W).next (⟨c, (n + 1, b), false⟩, [], []) a =
      (⟨step T M (0, []) c, (n, b - charge T W c), false⟩, [], []) := by
  simp [Driver.queued, Running.proceed, pending, paid.not_gt]

end

/-! ## Step 1 -/

section
variable [Matrices G]

section
variable {C : Type} {proceed : C → List Bool → C × List (Task G)} {good : C × List (Task G) × List Bool → Prop} {x : G}
  {k n : ℕ} {c : C} {rest : List (Task G)} {read : List Bool}

local notation "𝐰" => Driver.weight (Driver.queued proceed) good

/-- Proof of 13.1, Step 1: the NOT gates write the input into fresh qubits. -/
theorem weight_nots (hx : gateOf (Matrices.mat x) = .not) {l : List ℕ} (nodup : l.Nodup) (lt : ∀ i ∈ l, i < n)
    (u v : BitVec n) (flipped : ∀ i < n, v.getLsbD i = (u.getLsbD i ^^ decide (i ∈ l))) :
    𝐰 (k + l.length) (c, l.map (.gate x [·], false) ++ rest, read) (Pi.single u 1 : Ket n) =
      𝐰 k (c, rest, read) (Pi.single v 1 : Ket n) := by
  induction l generalizing u with
  | nil => rw [show u = v from BitVec.eq_of_getLsbD_eq fun i hi => by simpa using (flipped i hi).symm]; rfl
  | cons i l ih =>
    obtain ⟨new, nodup⟩ := List.nodup_cons.1 nodup
    obtain ⟨first, lt⟩ := List.forall_mem_cons.1 lt
    have flip : onWires (Matrices.mat x) ([i].getD · 0) n *ᵥ (Pi.single u 1 : Ket n) =
        Pi.single (flipIf true ⟨i, first⟩ u) 1 := by
      have wire : (fun j : Fin 1 => [i].getD j 0) = fun _ => i := funext fun j => by fin_cases j; rfl
      have gate := (congrArg (onWires Crypto.Gate.x.mat · n) wire).trans
        ((onWires_eq _ (fun _ => first) fun _ _ _ => Subsingleton.elim (α := Fin 1) ..).trans
          (onQubits_gateMap (.inl rfl) fun _ _ _ => Subsingleton.elim (α := Fin 1) ..))
      rw [onWires_congr (U' := Crypto.Gate.x.mat) (hx.trans gateOf_x.symm)]
      exact (congrArg (· *ᵥ _) gate).trans (funMatrix_mulVec_single ..)
    refine .trans ?_ (ih nodup lt (flipIf true ⟨i, first⟩ u) fun j hj => ?_)
    · rw [← flip]
      rfl
    · rw [flipped j hj, getLsbD_flipIf]
      by_cases same : j = i <;> simp [same, new, first]

private theorem weight_steps (l : List (Placed n G ⊕ Fin n)) (ψ : Ket n) :
    𝐰 (k + l.length) (c, l.map stepTask ++ rest, read) ψ =
      ((Common.QuantumCircuit.branches l ψ).map (𝐰 k (c, rest, read))).sum := by
  induction l generalizing ψ with
  | nil => simp [Common.QuantumCircuit.branches]
  | cons s l ih =>
    obtain p | q := s
    · have wires : (fun j : Fin (arity p.gate) => ((List.ofFn p.qubit).map (·.1)).getD j 0) = fun j => (p.qubit j).1 :=
        funext (by simp)
      refine .trans ?_ (ih _)
      rw [Placed.operator, ← onWires_eq _ (fun j => (p.qubit j).2) (Fin.val_injective.comp p.distinct), ← wires]
      rfl
    · refine (Finset.sum_congr rfl fun b _ => ih _).trans ?_
      simp [Common.QuantumCircuit.branches, measP_mulVec, add_comm]

private theorem weight_outputs (a : ℕ → ℕ) (o : ℕ) (ψ : Ket n) :
    𝐰 (k + o) (c, (List.range o).map (fun j => (.measure (a j), true)) ++ rest, read) ψ =
      ∑ y : Fin o → Bool, 𝐰 k (c, rest, read ++ .ofFn y)
        fun z => if ∀ j : Fin o, z.getLsbD (a j) = y j then ψ z else 0 := by
  induction o generalizing k rest with
  | zero => simp
  | succ o ih =>
    rw [List.range_succ, List.map_append, List.append_assoc, show k + (o + 1) = k + 1 + o by omega, ih,
      ← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    · simp [Driver.queued, List.ofFn_succ', -List.ofFn_succ]
    · funext z
      simp [measP_mulVec, Fin.forall_fin_succ', ← ite_and, and_comm]

/-- A qubit on which no gate acts keeps the value zero. -/
private theorem branches_idle {q : ℕ} {l : List (Placed n G ⊕ Fin n)} (idle : ∀ p, .inl p ∈ l → ∀ j, (p.qubit j).1 ≠ q)
    {ψ : Ket n} (zero : Definite ψ q false) : ∀ φ ∈ Common.QuantumCircuit.branches l ψ, Definite φ q false := by
  induction l generalizing ψ with
  | nil => simpa [Common.QuantumCircuit.branches] using zero
  | cons s l ih =>
    replace ih {ψ} := ih (ψ := ψ) fun p hp => idle p (.tail _ hp)
    obtain p | i := s
    · have kept := zero.onWires (Matrices.mat p.gate) (idle p (.head _))
      rw [onWires_eq _ (fun j => (p.qubit j).2) (Fin.val_injective.comp p.distinct)] at kept
      exact ih kept
    · exact List.forall_mem_flatMap.2 fun b _ => ih fun z set => ite_eq_right_iff.2 fun _ => zero z set

/-- Proof of 13.1, Step 1: only the qubits of the output register on which a gate acts have to be measured; the others
hold zero at the end. -/
theorem getLsbD_asked {C : Common.QuantumCircuit G} {x : List Bool} {k : ℕ} (lt : k < C.outputQubits) {φ}
    (final : φ ∈ Common.QuantumCircuit.branches C.steps (Pi.single (C.join x [] 0) 1)) {z} (occurs : φ z ≠ 0) :
    z.getLsbD (asked C k) = z.getLsbD (C.inputQubits + k) := by
  unfold asked
  split
  · rfl
  next idle =>
    refine (BitVec.getLsbD_of_ge _ _ le_rfl).trans
      (not_not.1 (mt (branches_idle (fun p hp j same => idle ?_) ?_ φ final z) occurs)).symm
    · exact List.any_eq_true.2 ⟨_, hp, decide_eq_true (List.mem_ofFn.2 ⟨j, same⟩)⟩
    · refine fun z set => Pi.single_eq_of_ne (fun start => set ?_) _
      have inside : C.inputQubits + k < C.inputQubits + C.outputQubits + C.otherQubits := by omega
      simp [start, getLsbD_join _ _ _ inside, lt]

/-- Proof of 13.1, Step 1: the operations of a call execute the circuit on fresh qubits. -/
theorem weight_circuit (hx : gateOf (Matrices.mat x) = .not) (p : Common.QuantumCircuit G × List Bool) :
    𝐰 (k + (circuitTasks x p).length) (c, circuitTasks x p, []) (Ket.zero 0) =
      ∑ y, p.1.prob (p.2.getD · false) y * 𝐰 k (c, [], .ofFn y) (Ket.zero 0) := by
  obtain ⟨C, t⟩ := p
  let ones := (List.range C.inputQubits).filter (t.getD · false)
  have length : k + (circuitTasks x (C, t)).length = k + 1 + C.outputQubits + C.steps.length + ones.length + 1 := by
    simp [circuitTasks, ones]
    omega
  rw [length, circuitTasks, Driver.weight_alloc, weight_nots hx (List.nodup_range.filter _)
    (fun i hi => by have := List.mem_range.1 (List.mem_of_mem_filter hi); omega) 0
    (C.join (.ofFn fun i : Fin C.inputQubits => t.getD i false) [] 0) fun i hi => by
      by_cases lt : i < C.inputQubits <;> simp [getLsbD_join _ _ _ hi, lt], weight_steps]
  simp only [Common.QuantumCircuit.prob]
  have reads (φ : Ket _) (final : φ ∈ Common.QuantumCircuit.branches C.steps
      (Pi.single (C.join (.ofFn fun i : Fin C.inputQubits => t.getD i false) [] 0) 1)) (y : Fin C.outputQubits → Bool)
        (z : BitVec _) :
      (if ∀ j : Fin C.outputQubits, z.getLsbD (asked C j) = y j then φ z else 0) =
        if ∀ j : Fin C.outputQubits, z.getLsbD (C.inputQubits + j) = y j then φ z else 0 := by
    by_cases zero : φ z = 0
    · simp [zero]
    · simp only [getLsbD_asked (Fin.is_lt _) final zero]
  generalize Common.QuantumCircuit.branches C.steps _ = ends at reads
  induction ends with
  | nil => simp
  | cons ψ l ih =>
    simp only [List.map_cons, List.sum_cons, ih fun φ final => reads φ (.tail _ final), add_mul,
      Finset.sum_add_distrib, weight_outputs, reads ψ (.head _), Driver.weight_free, List.nil_append,
      sum_join _ fun z => ‖ψ z‖ ^ 2, nsq]
    simp [apply_ite]

end

/-- The probabilities of the outputs of a circuit add up to one. -/
private theorem sum_prob [Lawful G] (C : Common.QuantumCircuit G) (t : Fin C.inputQubits → Bool) :
    ∑ y, C.prob t y = 1 := by
  have total {n} (l : List (Placed n G ⊕ Fin n)) (ψ : Ket n) : ((Common.QuantumCircuit.branches l ψ).map nsq).sum =
      nsq ψ := by
    induction l generalizing ψ with
    | nil => simp [Common.QuantumCircuit.branches]
    | cons s l ih =>
      obtain p | q := s
      · exact (ih _).trans (nsq_mulVec_of_isometry _ p.isUnitary _)
      · simp only [Common.QuantumCircuit.branches, List.flatMap_cons, List.flatMap_nil, List.map_append,
          List.sum_append, ih, List.append_nil]
        exact (add_comm ..).trans ((Fintype.sum_bool _).symm.trans (sum_nsq_sift (fun z : BitVec n => z[q]) ψ))
  rw [← nsq_pi_single (C.join (.ofFn t) [] 0), ← total C.steps]
  have split (ψ : Ket _) (y) := sum_join (C := C) y fun z => ‖ψ z‖ ^ 2
  simp only [Common.QuantumCircuit.prob, split]
  refine (List.sum_map_finsetSum ..).symm.trans (congrArg _ (List.map_congr_left fun ψ _ => ?_))
  rw [Finset.sum_comm, nsq]
  simp [← funext_iff (f := fun k : Fin C.outputQubits => BitVec.getLsbD _ (C.inputQubits + k))]

private theorem prob_nonneg (C : Common.QuantumCircuit G) (t y) : 0 ≤ C.prob t y :=
  List.sum_nonneg (List.forall_mem_map.2 fun _ _ => by positivity)

variable [Enc G] {x h : G} {T : Table} {M W m : ℕ} (hx : gateOf (Matrices.mat x) = .not)
  (hh : gateOf (Matrices.mat h) = gateOf Crypto.Gate.h.mat)

/-- The name with a given number: the coin, or the oracle. -/
private def nameOf : ℕ → Names
  | 0 => none
  | _ + 1 => some none

variable {good : Config → Prop} {c : Config} {o v k : ℕ} {f : ℕ × ℕ}

local notation "𝐰" => Driver.weight (executing x h T M W) fun s => good (Running.config (Prod.fst s))

include hh in
/-- The operations for the coin give a uniform word. -/
private theorem weight_coin (pending : c.pending T = some (0, v)) :
    .ofReal (𝐰 (k + 1 + (coinTasks h).length) (⟨c, f, true⟩, coinTasks h, []) (Ket.zero 0)) =
      ∑ r : Word, PMF.uniformOfFintype Word r *
        .ofReal (𝐰 k (⟨step T M (words 0, toWords r) c, f, false⟩, [], []) (Ket.zero 0)) := by
  rw [length_coinTasks, coinTasks, show 256 = 4 * wordBits from rfl, ← List.append_nil (bitTasks ..),
    Driver.weight_bits hh,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (by positivity) (Driver.weight_nonneg ..)]
  refine Fintype.sum_equiv (bitsEquiv wordBits).symm _ _ fun y => ?_
  have value : word wordBits (List.ofFn y) = (bitsEquiv wordBits).symm y :=
    congrArg BitVec.ofFnLE (funext fun i => by simp [-List.ofFn_succ])
  have answer : reply T W c (List.ofFn y) = (words 0, toWords (word wordBits (List.ofFn y))) := by simp [reply, pending]
  have uniform (r : Word) : PMF.uniformOfFintype Word r = .ofReal (2⁻¹ ^ wordBits) := by
    simp [ENNReal.ofReal_pow, ENNReal.ofReal_inv_of_pos, ENNReal.inv_pow]
  rw [ENNReal.ofReal_mul (by positivity), ← value, ← answer, uniform]
  rfl

include hx in
/-- The operations for a query give the answer of the oracle. -/
private theorem weight_query [Lawful G] (pending : c.pending T = some (o + 1, v)) (q : BitVec W) (t) :
    .ofReal (𝐰 (k + 1 + (queryTasks x q).length) (⟨c, f, true⟩, queryTasks x q, []) (Ket.zero 0)) =
      ∑ r, executor G W t q r * .ofReal (𝐰 k (⟨step T M (words W, toWords r) c, f, false⟩, [], []) (Ket.zero 0)) := by
  have answered (read) : 𝐰 (k + 1) (⟨c, f, true⟩, [], read) (Ket.zero 0) =
      𝐰 k (⟨step T M (words W, toWords (word W read)) c, f, false⟩, [], []) (Ket.zero 0) := by
    rw [← show reply T W c read = (words W, toWords (word W read)) by simp [reply, pending]]
    rfl
  rw [← tsum_fintype (L := .unconditional _)]
  unfold queryTasks executor
  split
  · next asked =>
    have one := sum_prob asked.choose.1 (asked.choose.2.getD · false)
    rw [weight_circuit hx, PMF.tsum_map_mul, tsum_fintype, Common.QuantumCircuit.law, Common.QuantumCircuit.lawWith,
      dite_eq_left (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => prob_nonneg .., one, ENNReal.ofReal_one]),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (prob_nonneg ..) (Driver.weight_nonneg ..)]
    exact Finset.sum_congr rfl fun y _ => by rw [ENNReal.ofReal_mul (prob_nonneg ..), answered, PMF.ofFintype_apply]
  · rw [PMF.tsum_pure_mul, ← show word W [] = 0 by ext; simp [word]]
    exact congrArg _ (answered [])

private theorem weight_fin (fin : c.Fin T) [Decidable (good c)] (k : ℕ) :
    𝐰 k (⟨c, f, false⟩, [], []) (Ket.zero 0) = if good c then 1 else 0 := by
  induction k generalizing f with
  | zero => simp [Driver.weight]
  | succ k ih =>
    simp only [Driver.weight, Driver.queued, Running.proceed, Config.pending, fin.1, step_fin fin, List.head?_nil,
      Option.map_none, Option.elim_none, Option.bind_none, Bool.false_eq_true, ite_false]
    split <;> exact ih

/-- The interpreter is in the state of the classical program. -/
private structure Beside (T : Table) (M : ℕ) (c₀ : Prog.Control Names Empty Unit) (c : Config) : Prop where
  sober : Prog.Sober c₀
  sim : ProgramTable.Sim T (·.elim 0 fun _ => 1) 0 c₀ c (.laid T)
  due : c.due ≤ M

variable {c₀ : Prog.Control Names Empty Unit}

private theorem beside_start {A : Prog Names Empty} (plain : A.Classical) (ps input) :
    Beside (table (·.elim 0 fun _ => 1) A).1 M (.root A 0 id 0 (.start ps input))
      (.start (table (·.elim 0 fun _ => 1) A).2 ps input) :=
  ⟨.root plain _, (Plan.laid _).start (laid_table ..) .., Nat.zero_le _⟩

/-- A transition is silent or a call; the interpreter counts its steps and follows it. -/
private theorem Beside.next (W : ℕ) (beside : Beside T M c₀ c) (busy : ¬c₀.Final) :
    (∃ r, c₀.next (askSig W) 0 = .done r ∧ c.pending T = none ∧ r.2 = charge T W c ∧
      (64 * r.2 ≤ M → Beside T M r.1 (step T M (0, []) c))) ∨
    ∃ (o v : ℕ) (k : _ → _), c.pending T = some (o, v) ∧
      c₀.next (askSig W) 0 = .ask (.call (nameOf o)) (readBits c.S.word v _) (fun a => .done (k a)) ∧
      ∀ a, (k a).2 + (oracleAndCoin W).price (nameOf o) = charge T W c ∧
        Beside T M (k a).1 (step T M (words ((oracleAndCoin W).inLen (nameOf o)), toWords a) c) := by
  have names : ∀ o : Names, nameOf (o.elim 0 fun _ => 1) = o := by rintro (_ | _ | ⟨⟨⟩⟩) <;> rfl
  obtain ⟨r, next, sober⟩ | ⟨o, q, k, next, sober⟩ := beside.sober.next (ar := oracleAndCoin W)
  · obtain ⟨pending, sim⟩ := beside.sim.silent names beside.due next
    have path : (c₀.next (askSig W) 0).Path [] r := next ▸ .done r
    refine .inl ⟨r, next, pending, by simp [charge, pending, beside.sim.cost busy pending path], fun paid => ?_⟩
    have need := (beside.sim.need_le path).trans paid
    exact ⟨sober, sim need, due_step beside.due need⟩
  · obtain ⟨o, v, pending, rfl, rfl, need, sim⟩ := beside.sim.asked names beside.due next
    refine .inr ⟨o, v, k, pending, next, fun a => ⟨?_, sober a, sim a, due_step beside.due (need.trans_le zero_le)⟩⟩
    rw [(Prog.steps_of_call next a).path (.done _), charge, pending]
    cases o
    · exact show words 0 + words wordBits + 1 + 1 = 3 by simp [words, wordBits]
    · exact congrArg (· + 2) (two_mul _).symm

include hx hh in
open Classical Tape in
/-- Proof of 13.1, Step 1: the control carries out the executions of at most `b` steps and `n` transitions in
`258 n + 64 b` steps: 256 for a coin (four for each bit) and two for each call, 64 for each step of a query. -/
private theorem val_le_weight [Lawful G] {ends : Prog.Store → Prop}
    (imp : ∀ C s, s.S.Is C → s.Fin T → ends C → good s) {n b : ℕ} (beside : Beside T M c₀ c) (hM : 64 * b ≤ M)
    (enough : 258 * n + 64 * b ≤ k) (t) :
    val (drawn (executor G W).law) (c₀.tree (askSig W) 0 n)
      (fun l ν => if l.2.steps + price ν.1 ≤ b + price t ∧ ends l.1 then 1 else 0) (t, ⟨0, Ket.zero 0⟩) ≤
      .ofReal (𝐰 k (⟨c, (n, b), false⟩, [], []) (Ket.zero 0)) := by
  induction n generalizing k b c c₀ t with | zero => ?_ | succ n ih => ?_
  all_goals
    by_cases final : c₀.Final
    · have ⟨_, _, _, store, _⟩ := beside.sim
      have fin := beside.sim.final.1 final
      rw [Prog.Control.tree_final final, weight_fin fin, val]
      split_ifs with yes no <;> simp
      exact no (imp _ _ store fin yes.2)
  · rw [Prog.Control.tree_zero final]
    exact zero_le
  have rest {c₁ : Prog.Control Names Empty Unit} {s j t' k'} (steps : j + price t' = charge T W c + price t)
      (next : charge T W c ≤ b → Beside T M c₁ s ∧ 258 * n + 64 * (b - charge T W c) ≤ k') :
      val (drawn (executor G W).law) ((c₁.tree (askSig W) 0 n).map fun l => (l.1, ⟨j, c₀.fp⟩ + l.2))
        (fun l ν => if l.2.steps + price ν.1 ≤ b + price t ∧ ends l.1 then 1 else 0) (t', ⟨0, Ket.zero 0⟩) ≤
        if charge T W c ≤ b then .ofReal (𝐰 k' (⟨s, (n, b - charge T W c), false⟩, [], []) (Ket.zero 0)) else 0 := by
    rw [val_map]
    split
    · next paid =>
      refine le_trans (le_of_eq ?_) (ih (b := b - charge T W c) (next paid).1 (by omega) (next paid).2 t')
      exact congrArg (val _ _ · _) (funext₂ fun l ν =>
        if_congr (and_congr_left' (by simp only [Cost.add_steps]; omega)) rfl rfl)
    · refine (val_drawn_mono_of_price (g := 0) fun _ l _ _ paid => (ite_eq_right fun yes => ?_).le).trans
        (averages_drawn.val_le_const fun _ _ _ _ => le_rfl)
      have := yes.1
      simp only [Cost.add_steps] at this paid
      omega
  have pos := charge_pos (T := T) (W := W) (c := c)
  rw [Prog.Control.tree_succ final]
  obtain ⟨r, next, pending, cost, follows⟩ | ⟨o, v, k₁, pending, next, follows⟩ := beside.next W final <;> rw [next]
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine (rest (k' := k) (congrArg (· + _) cost) fun paid => ⟨follows (by omega), by omega⟩).trans ?_
    split
    · next paid => exact (congrArg (ENNReal.ofReal <| 𝐰 k · _) (next_silent pending paid false)).ge
    · exact zero_le
  have later (a k') (room : charge T W c ≤ b → 258 * n + 64 * (b - charge T W c) ≤ k') :=
    rest (t' := ⟨nameOf o, readBits c.S.word v _, a⟩ :: t) (k' := k') (j := (k₁ a).2)
      (by rw [price_cons, ← add_assoc, (follows a).1]) fun paid => ⟨(follows a).2, room paid⟩
  simp only [ask_bind, done_bind, val, drawn]
  by_cases paid : charge T W c ≤ b
  case neg =>
    simp only [paid, ite_false] at later
    exact (Finset.sum_nonpos fun a _ => mul_nonpos_of_nonneg_of_nonpos zero_le (later a 0 nofun)).trans zero_le
  simp only [paid, ite_true] at later
  have begin (j) : 𝐰 (j + 1) (⟨c, (n + 1, b), false⟩, [], []) (Ket.zero 0) = 𝐰 j _ (Ket.zero 0) :=
    congrArg (𝐰 j · _) (next_pending pending paid false)
  obtain _ | o := o
  · have := length_coinTasks h
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 + (coinTasks h).length + 1 := ⟨k - 258, by omega⟩
    rw [begin, ite_eq_left rfl, weight_coin hh pending]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_right (later a k fun _ => by omega) _
  · have short := length_queryTasks_le (x := x) pending (readBits c.S.word v W)
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 + (queryTasks x (readBits c.S.word v W)).length + 1 :=
      ⟨k - ((queryTasks x (readBits c.S.word v W)).length + 2), by omega⟩
    rw [begin, ite_eq_right o.succ_ne_zero, weight_query hx pending _ t]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_right (later a k fun _ => by omega) _

/-! ## The acts behind the transitions -/

variable {n : ℕ} {rest : List (Task G)} {read : List Bool} {l : List Act} {s : Running × List (Task G) × List Bool}

local notation "𝐃" => Drives (executing x h T M W)

section
variable {c : Running}

include hh in
private theorem drives_bits (bits : List Bool) (next : 𝐃 k (c, rest, read ++ bits) 0 l s) :
    𝐃 (k + 4 * bits.length) (c, bitTasks h bits.length ++ rest, read) 0
      (bits.flatMap bitActs ++ l) s := by
  have same : (⟨_, Crypto.Gate.h.mat⟩ : Operator) = ⟨_, Matrices.mat h⟩ := by
    rw [← operator_gateOf, ← hh, operator_gateOf]
  induction bits generalizing read with
  | nil => simpa [bitTasks] using next
  | cons b bits ih =>
    simp only [List.flatMap_cons, bitActs, same]
    exact .fresh rfl (.gate rfl (congrArg QGate.k hh).symm (by simp) (by simp) (.read rfl one_pos (.free rfl
      (ih (read := read ++ [b]) (by simpa using next)))))

include hx in
private theorem drives_nots (L : List ℕ) (lt : ∀ i ∈ L, i < n) (next : 𝐃 k (c, rest, read) n l s) :
    𝐃 (k + L.length) (c, L.map (.gate x [·], false) ++ rest, read) n
      (L.map (.gate ⟨_, Crypto.Gate.x.mat⟩ [·]) ++ l) s := by
  have same : (⟨_, Crypto.Gate.x.mat⟩ : Operator) = ⟨_, Matrices.mat x⟩ := by
    rw [← operator_gateOf, gateOf_x, ← hx, operator_gateOf]
  rw [same]
  induction L with
  | nil => exact next
  | cons i L ih =>
    exact .gate rfl (congrArg QGate.k hx).symm (by simp) (by simpa using lt i (by simp))
      (ih fun j hj => lt j (.tail _ hj))

private theorem drives_steps (L : List (Placed n G ⊕ Fin n)) (i : ℕ) (mid : ℕ → Bool)
    (next : 𝐃 k (c, rest, read) n l s) :
    𝐃 (k + L.length) (c, L.map stepTask ++ rest, read) n ((L.zipIdx i).map (fun (u, j) =>
      u.elim (fun p => .gate ⟨_, Matrices.mat p.gate⟩ (.ofFn (p.qubit ·))) fun q => .read q.1 (mid j)) ++ l) s := by
  induction L generalizing i with
  | nil => exact next
  | cons u L ih =>
    obtain p | q := u
    · refine .gate (congrArg (some <| Action.gate p.gate ·) List.map_ofFn) List.length_ofFn
        (List.nodup_ofFn.2 (Fin.val_injective.comp p.distinct)) (List.forall_mem_ofFn_iff.2 fun j => (p.qubit j).2)
        (ih _)
    · exact .read rfl q.2 (ih _)

private theorem drives_outputs (C : Common.QuantumCircuit G) (L : List ℕ) (lt : ∀ i ∈ L, i < C.outputQubits)
    (out : ℕ → Bool)
    (next : 𝐃 k (c, rest, read ++ L.map fun i => acted C (C.inputQubits + i) && out i)
      (C.inputQubits + C.outputQubits + C.otherQubits) l s) :
    𝐃 (k + L.length) (c, L.map (fun i => (.measure (asked C i), true)) ++ rest, read)
    (C.inputQubits + C.outputQubits + C.otherQubits)
      ((L.filter fun i => acted C (C.inputQubits + i)).map (fun i => .read (C.inputQubits + i) (out i)) ++ l) s := by
  induction L generalizing read with
  | nil => simpa using next
  | cons i L ih =>
    obtain ⟨inside, lt⟩ := List.forall_mem_cons.1 lt
    by_cases touched : acted C (C.inputQubits + i)
    · simp only [List.map_cons, List.filter_cons, asked, touched, ite_true]
      exact .read rfl (by omega) (ih lt (by simpa [touched] using next))
    · simp only [List.map_cons, List.filter_cons, asked, touched, ite_false, Bool.false_eq_true]
      exact .beyond rfl le_rfl (ih lt (by simpa [touched] using next))

include hx in
private theorem drives_circuit (p : Common.QuantumCircuit G × List Bool) (mid out : ℕ → Bool)
    (next : 𝐃 k (c, [], (List.range p.1.outputQubits).map fun i => acted p.1 (p.1.inputQubits + i) && out i) 0 l s) :
    𝐃 (k + (circuitTasks x p).length) (c, circuitTasks x p, []) 0 (circuitActs p.1 p.2 mid out ++ l) s := by
  have freed : 𝐃 (k + 1) (c, [(.free (p.1.inputQubits + p.1.outputQubits + p.1.otherQubits), false)],
      [] ++ (List.range p.1.outputQubits).map fun i => acted p.1 (p.1.inputQubits + i) && out i)
        (p.1.inputQubits + p.1.outputQubits + p.1.otherQubits)
      (.free (p.1.inputQubits + p.1.outputQubits + p.1.otherQubits) :: l) s := .free rfl ((Nat.sub_self _).symm ▸ next)
  have run := drives_nots hx ((List.range p.1.inputQubits).filter (p.2.getD · false))
    (fun i hi => by have := List.mem_range.1 (List.mem_of_mem_filter hi); omega) (drives_steps p.1.steps 0 mid
      (drives_outputs p.1 _ (fun _ => List.mem_range.1) out freed))
  have fresh : 𝐃 _ (c, circuitTasks x p, []) 0 _ s := .fresh rfl (by rwa [Nat.zero_add])
  convert fresh using 1
  · simp only [circuitTasks, List.length_cons, List.length_append, List.length_map, List.length_nil]
    omega
  · simp [circuitActs]

end

/-- At the end, and at a transition that takes more steps than are left, no operation is due. -/
private theorem drives_rest (last : c.Fin T ∨ f.2 < charge T W c) :
    ∃ f', 𝐃 k (⟨c, f, false⟩, [], []) 0 [] (⟨c, f', false⟩, [], []) := by
  replace last := last.symm
  obtain late | fin := last
  · exact ⟨f, .rest rfl (by simp [Driver.queued, Running.proceed, late])⟩
  induction k generalizing f with
  | zero => exact ⟨f, .stop ..⟩
  | succ k ih =>
    obtain ⟨f₁, moved⟩ : ∃ f₁, (executing x h T M W).next (⟨c, f, false⟩, [], []) false = (⟨c, f₁, false⟩, [], []) := by
      simp only [Driver.queued, Running.proceed, Config.pending, fin.1, step_fin fin, List.head?_nil, Option.elim_none,
        Option.bind_none, Bool.false_eq_true, ite_false]
      split <;> exact ⟨_, rfl⟩
    exact (ih (f := f₁)).imp fun _ next => .idle rfl (moved ▸ next)

include hx hh in
/-- The control performs the acts behind a call. -/
private theorem drives_call {b : ℕ} (pending : c.pending T = some (o, v)) (paid : charge T W c ≤ b)
    {u u' : State (oracleAndCoin W)} {a acts} (heard : u'.side = ⟨nameOf o, readBits c.S.word v _, a⟩ :: u.side)
    (unfolds : Unfolds G u u' acts) : ∃ i ≤ 258 + 64 * charge T W c, ∀ {n k l s},
      𝐃 k (⟨step T M (words ((oracleAndCoin W).inLen (nameOf o)), toWords a) c, (n, b - charge T W c), false⟩, [],
        []) 0 l s → 𝐃 (k + i) (⟨c, (n + 1, b), false⟩, [], []) 0 (acts ++ l) s := by
  have answered {k f read l s} (next : 𝐃 k (⟨step T M (reply T W c read) c, f, false⟩, [], []) 0 l s) :
      𝐃 (k + 1) (⟨c, f, true⟩, [], read) 0 l s := .idle rfl next
  simp only [Unfolds, heard, List.length_cons, Nat.add_sub_cancel_left, List.take_succ_cons, List.take_zero] at unfolds
  obtain _ | o := o
  · change Word at a
    refine ⟨1 + 4 * wordBits + 1, by simp only [wordBits]; omega, fun next => .idle rfl ?_⟩
    have value : word wordBits ((List.range wordBits).map a.getLsbD) = a := by ext; simp [word]
    have run := drives_bits hh (rest := []) (read := []) ((List.range wordBits).map a.getLsbD)
      (answered (by simpa only [reply, pending, Option.map_some, ite_true, List.nil_append, value] using! next))
    obtain rfl := unfolds
    rw [next_pending pending paid]
    simpa only [ite_true, coinTasks, List.length_map, List.length_range, List.append_nil,
      List.flatMap_map, add_assoc] using! run
  · have short := length_queryTasks_le (x := x) pending (readBits c.S.word v W)
    refine ⟨1 + (queryTasks x (readBits c.S.word v W)).length + 1, by omega, fun next => .idle rfl ?_⟩
    have answer (read) : reply T W c read = (words W, toWords (word W read)) := by simp [reply, pending]
    rw [next_pending pending paid, ite_eq_right o.succ_ne_zero, Nat.add_eq, ← add_assoc, queryTasks]
    simp only [nameOf] at unfolds
    split at unfolds
    · next asked =>
      obtain ⟨mid, out, rfl, rfl⟩ := unfolds
      rw [dite_eq_left asked]
      exact drives_circuit hx _ mid out (answered (answer _ ▸ next))
    · next other =>
      obtain ⟨rfl, rfl⟩ := unfolds
      rw [dite_eq_right other]
      exact answered (by rwa [answer, show word W [] = 0 by ext; simp [word]])

/-- The interpreter is in the state of the machine. -/
private def Along (T : Table) (M : ℕ) (u : State (oracleAndCoin W)) (c : Config) : Prop :=
  ∃ c₀ t, u = Prog.Control.cfg c₀ ⟨0, .basis 0⟩ t ∧ Beside T M c₀ c

variable {u : State (oracleAndCoin W)} {O : Oracle (oracleAndCoin W)} {R : QOracle (oracleAndCoin W)} {b : ℕ}

private theorem Along.final (along : Along T M u c) : u.Final ↔ c.Fin T :=
  have ⟨_, _, same, beside⟩ := along
  same ▸ Prog.Control.final_cfg.trans beside.sim.final

private theorem Along.snapshot (along : Along T M u c) : c.snapshot.Of u := by
  obtain ⟨_, _, rfl, -, ⟨_, act, -, store, -⟩, -⟩ := along
  exact ⟨act.pc, fun a => ⟨congrFun store.r a, congrFun store.a a, congrFun store.m a⟩⟩

private theorem Along.answer (along : Along T M u c) (told N m : ℕ) : answer T told N m c =
    if u.Final ∧ told ≤ N then some (readBits u.C.mem (u.C.aregs 0) m) else none := by
  have final := along.final
  obtain ⟨_, _, rfl, -, ⟨_, -, -, store, -⟩, -⟩ := along
  exact ite_congr (by rw [final]) (fun ended => congrArg some (out_eq store (final.1 ended.1))) fun _ => rfl

include hx hh in
/-- There is one transition. The control counts its steps; if they are paid for, it performs the acts behind it. -/
private theorem Along.next (along : Along T M u c) (hM : 64 * b ≤ M) (busy : ¬u.Final) :
    ∃ r, Prog.step _ O R u = [r] ∧ r.2.own = charge T W c ∧ (r.2.own ≤ b → ∀ acts, Unfolds G u r.1 acts →
      ∃ c₁, Along T M r.1 c₁ ∧ ∃ i ≤ 258 + 64 * r.2.own, ∀ {n k l s},
        𝐃 k (⟨c₁, (n, b - r.2.own), false⟩, [], []) 0 l s →
          𝐃 (k + i) (⟨c, (n + 1, b), false⟩, [], []) 0 (acts ++ l) s) := by
  obtain ⟨c₀, t, rfl, beside⟩ := along
  obtain ⟨r, next, pending, cost, follows⟩ | ⟨o, v, k, pending, next, follows⟩ :=
    beside.next W (mt Prog.Control.final_cfg.2 busy)
  · obtain ⟨τ, first, own⟩ := beside.sober.step_silent O R t next
    refine ⟨_, first, own.trans cost, fun paid acts unfolds =>
      ⟨_, ⟨_, _, rfl, follows (by rw [own] at paid; omega)⟩, 1, by omega, ?_⟩⟩
    obtain rfl : acts = [] := by simpa [Unfolds, Prog.Control.cfg] using unfolds
    rw [own.trans cost] at paid ⊢
    exact fun rest => .idle rfl (next_silent (G := G) pending paid false ▸ rest)
  · obtain ⟨τ, first, own⟩ := beside.sober.step_call O R t next
    replace own := own.trans (follows _).1
    refine ⟨_, first, own, fun paid acts unfolds => ⟨_, ⟨_, _, rfl, (follows _).2⟩, ?_⟩⟩
    rw [own] at paid ⊢
    exact drives_call hx hh pending paid rfl unfolds

include hx hh in
/-- Proof of 13.1, Step 1: the control passes through the states of a branch and rests where the branch ends. -/
private theorem Along.drives {run u'} (stopped : Stopped O (Unfolds G) b u run u') (along : Along T M u c)
    (hM : 64 * b ≤ M) : run.length ≤ b ∧
      (∃ c', Along T M u' c' ∧ ∀ n k, run.length ≤ n → 258 * n + 64 * b ≤ k →
        ∃ f, 𝐃 k (⟨c, (n, b), false⟩, [], []) 0 (run.flatMap (·.2)) (⟨c', f, false⟩, [], [])) ∧
      ∀ j, ∀ u₀ ∈ (run.map (·.1) ++ [u'])[j]?, ∃ c', Along T M u₀ c' ∧ ∀ n, ∃ i b', i + 64 * b' ≤ 258 * j + 64 * b ∧
        𝐃 i (⟨c, (n + j, b), false⟩, [], []) 0 ((run.take j).flatMap (·.2)) (⟨c', (n, b'), false⟩, [], []) := by
  induction stopped generalizing c with
  | @stop b u last =>
    have resting : c.Fin T ∨ b < charge T W c := by
      refine (em u.Final).imp along.final.1 fun busy => ?_
      obtain ⟨r, only, cost, -⟩ := along.next hx hh (O := O) hM busy
      exact cost ▸ last.resolve_left busy r (only ▸ .head _)
    refine ⟨b.zero_le, ⟨c, along, fun _ _ _ _ => drives_rest resting⟩, ?_⟩
    rintro (_ | j) _ ⟨⟩
    exact ⟨c, along, fun _ => ⟨0, b, by omega, .stop ..⟩⟩
  | @go b u r acts run u' busy mem paid unfolds _ ih =>
    obtain ⟨_, only, cost, turn⟩ := along.next hx hh (O := O) hM busy
    obtain rfl := List.mem_singleton.1 (only ▸ mem)
    obtain ⟨c₁, along₁, i, le, step⟩ := turn paid acts unfolds
    obtain ⟨short, ⟨c', last, whole⟩, earlier⟩ := ih along₁ (by omega)
    have pos : 0 < r.2.own := cost ▸ charge_pos
    refine ⟨by rw [List.length_cons]; omega, ⟨c', last, ?_⟩, ?_⟩
    · rintro (_ | n) k long enough
      · exact absurd long (by simp)
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + i := ⟨k - i, by omega⟩
      exact (whole n k (Nat.le_of_succ_le_succ long) (by omega)).imp fun _ => step
    rintro (_ | j) u₀ mem₀
    · exact ⟨c, Option.some.inj mem₀ ▸ along, fun _ => ⟨0, b, by omega, .stop ..⟩⟩
    · obtain ⟨c', along', run⟩ := earlier j u₀ mem₀
      refine ⟨c', along', fun n => ?_⟩
      obtain ⟨i', b', le', next⟩ := run n
      exact ⟨i' + i, b', by omega, step next⟩

end

/-! ## The circuit -/

section
variable [Enc G] {Γ : Ctx}

private theorem poly_stepTasks {n : Γ.ι → ℕ} {l : ∀ i, List (Placed (n i) G ⊕ Fin (n i))} (hl : Poly Γ l) :
    Poly Γ fun i => (l i).map stepTask := by
  have wires : Poly (Γ.all fun i => Placed (n i) G) fun p => List.ofFn p.2.1.qubit := PolyT.tl Poly.var
  poly [stepTask]

variable [Enc.Injective G] [Enumeration G] (arities : PolyU (.of G) arity)
include arities

private theorem reads_circuit : Reads Γ fun _ => Common.QuantumCircuit G := by
  let Raw := Σ a o w : List Unit,
    List (Placed (a.length + o.length + w.length) G ⊕ Fin (a.length + o.length + w.length))
  have : Gates.Readable G := ⟨fun _ => .enum .const, fun h => PolyU.toPoly (arities.call h)⟩
  have raw : Reads Γ fun _ => Raw :=
    Reads.unit.list.sigma (Reads.unit.list.sigma
      (Reads.unit.list.sigma ((Readable.placed (by poly)).sum (.fin (by poly))).list))
  have units (x : List Unit) : unary x.length = x := (List.eq_replicate_length.2 fun _ _ => rfl).symm
  refine raw.of_codes (P := fun _ _ => True) (.const _)
    (fun _ ⟨a, o, w, l⟩ _ => ⟨⟨_, _, _, l⟩, congr(enc $(units a) ⫶ enc $(units o) ⫶ enc $(units w) ⫶ enc l)⟩) ?_
  rintro - ⟨a, o, w, l⟩
  obtain ⟨⟨a, rfl⟩, ⟨o, rfl⟩, w, rfl⟩ : (∃ u : List Unit, u.length = a) ∧ (∃ u : List Unit, u.length = o) ∧
      ∃ u : List Unit, u.length = w := ⟨⟨_, length_unary _⟩, ⟨_, length_unary _⟩, _, length_unary _⟩
  exact ⟨⟨a, o, w, l⟩, trivial, congr(enc $((units a).symm) ⫶ enc $((units o).symm) ⫶ enc $((units w).symm) ⫶ enc l)⟩

private theorem poly_queryTasks (x : G) {W : Γ.ι → ℕ} {q : ∀ i, BitVec (W i)} (hW : PolyU Γ W) (hq : Poly Γ q) :
    Poly Γ fun i => queryTasks x (q i) := by
  have tree : Poly Γ fun i => BinaryTree.parse (bitList (q i)) := by poly
  have spelled {i} {p : Common.QuantumCircuit G × List Bool} (h : IsQuery (q i) p) :
      enc p = BinaryTree.parse (bitList (q i)) := by
    obtain ⟨l, e⟩ := h.2 ▸ holds_word h.1
    rw [← e, bitsOf_eq, BinaryTree.parse_prefixCode_append]
  have padded : Poly (Γ.all fun _ => Common.QuantumCircuit G × List Bool) fun p => word (W p.1) (bitsOf p.2.1) := by
    poly [word]
  have test := (((reads_circuit arities).prod .bits).test (P := fun i p => IsQuery (q i) p) (by poly [IsQuery])).feed
    (f := fun i v => Spells v (IsQuery (q i))) .refl tree fun _ => trivial
  have tasks : Poly (.of (Common.QuantumCircuit G × List Bool)) (circuitTasks x) := by
    have a := Poly.circuit_a (Poly.self (δ := Common.QuantumCircuit G × List Bool)).fst
    have o := Poly.circuit_o (Poly.self (δ := Common.QuantumCircuit G × List Bool)).fst
    have w := Poly.circuit_w (Poly.self (δ := Common.QuantumCircuit G × List Bool)).fst
    have listed := Poly.circuit_steps (Poly.self (δ := Common.QuantumCircuit G × List Bool)).fst
    have steps := poly_stepTasks listed
    let Δ := (Ctx.of (Common.QuantumCircuit G × List Bool)).all fun p =>
      Placed (p.1.inputQubits + p.1.outputQubits + p.1.otherQubits) G
    have places : Poly Δ fun p => List.ofFn p.2.1.qubit := PolyT.tl Poly.var
    have wires : Poly Δ fun p => List.ofFn fun j => (p.2.1.qubit j).1 :=
      (places.list_map (f := fun _ j => j.1) (by poly)).congr fun _ => List.map_ofFn
    poly [circuitTasks, asked, acted]
  classical
  exact .dite (test.congr_iff fun i => ⟨fun ⟨p, _, h⟩ => ⟨p, h⟩, fun ⟨p, h⟩ => ⟨p, spelled h, h⟩⟩)
    (tasks.call (tree.weakenSub.of_enc fun p => (spelled p.2.choose_spec).symm)) .nil

variable {T : Γ.ι → Table} {M W f : Γ.ι → ℕ} {c : Γ.ι → Config}

/-- The steps of the control take polynomial time. -/
private theorem exists_fast (x h : G) (hT : Poly Γ T) (hM : Poly Γ M) (hM' : PBd Γ M) (hW : PolyU Γ W) (hf : PolyU Γ f)
    (hc : Poly Γ c) (room : ∀ i, (c i).peak + f i * 128 ≤ M i) (wide : ∀ i, W i ≤ M i) {k : Γ.ι → ℕ} (hk : PolyU Γ k) :
    ∃ I, Driver.Fast Γ k (fun i => executing x h (T i) (M i) (W i)) I ∧ ∀ i, ∀ b ≤ f i,
      I i 0 (⟨c i, (f i, b), false⟩, [], []) := by
  have tasks : Poly (Γ.all fun i => BitVec (W i)) fun p => queryTasks x p.2.1 :=
    poly_queryTasks arities x hW.weaken .var
  let J i (_ : ℕ) (s : Running) : Prop :=
    (∃ j, j + s.left.1 + s.busy.toNat ≤ f i ∧ Grown (T i) (M i) (c i) j s.config) ∧ s.left.2 ≤ f i
  have step i s read (inv : J i 0 s) : J i 0 (s.proceed x h (T i) (M i) (W i) read).1 := by
    obtain ⟨c', ⟨f', b'⟩, busy⟩ := s
    obtain ⟨⟨j, left, grown⟩, budget⟩ := inv
    dsimp only at left grown budget
    have few : words (W i) ≤ M i := le_trans (by simp only [words, wordBits]; omega) (wide i)
    simp only [Running.proceed]
    split_ifs with answer stopped
    · replace left : j + f' + 1 ≤ f i := by simpa [answer] using left
      have one : 1 ≤ M i := by have := room i; omega
      refine ⟨⟨j + 1, by simp; omega, grown.step (n := f i) (by omega) (room i) ?_ ?_⟩, budget⟩ <;>
        unfold reply <;> split
      exacts [zero_le, few, one, (length_toWords _).trans_le few]
    · exact ⟨⟨j, left, grown⟩, budget⟩
    · have less := (Nat.sub_le b' (charge (T i) (W i) c')).trans budget
      rcases c'.pending (T i) with _ | ⟨o, v⟩
      · exact ⟨⟨j + 1, by simp; omega, grown.step (n := f i) (by omega) (room i) zero_le zero_le⟩, less⟩
      · exact ⟨⟨j, by simp; omega, grown⟩, less⟩
  have small : Small Γ (fun _ => Running) fun i s => ∃ j ≤ k i, J i j s := by
    have configs := small_grown hT hM' hf.bd hc
    refine (by size : Small Γ _ fun i (s : Running) => (∃ j ≤ f i, Grown (T i) (M i) (c i) j s.config) ∧
      s.left.1 ≤ f i ∧ s.left.2 ≤ f i).mono ?_
    exact fun i s ⟨_, _, ⟨j, left, grown⟩, budget⟩ => ⟨⟨j, by omega, grown⟩, by omega, budget⟩
  obtain ⟨I, fast, first⟩ := Driver.fast_queued hk (fun _ _ _ => id) (fun i _ _ s read _ => step i s read) small
    (by poly [Running.proceed, charge, reply, word]) .nil
  exact ⟨I, fast, fun i _ le => first i _ ⟨⟨0, by simp, .refl⟩, le⟩⟩

end

/-- The step from `s` to `s'` completes a transition. -/
@[expose] def completes (s s' : Running × List (Task G) × List Bool) : Bool :=
  s'.1.left.1 + s'.1.busy.toNat < s.1.left.1 + s.1.busy.toNat

/-- The log has one state for each transition that has been completed, and the last one is the present one. -/
private def Complete {α : Type} (n : ℕ) (s : (Running × α) × List (Running × α)) : Prop :=
  s.2.length + s.1.1.left.1 + s.1.1.busy.toNat = n ∧ s.2.getLast?.map (·.1.config) = some s.1.1.config

private theorem logged_next [Enc G] {x h : G} {T M W n} {s} (b : Bool) (inv : Complete n s) :
    Complete n (((executing x h T M W).logged completes).next s b) := by
  obtain ⟨⟨⟨c, ⟨f, f'⟩, _ | _⟩, _ | _, read⟩, L⟩ := s <;>
    simp only [Complete, Driver.logged, Driver.queued, Running.proceed, completes] at inv ⊢
  · rcases c.pending T with _ | _ <;> grind
  all_goals grind

variable [Matrices G]

/-- Proof of 13.1, Step 1: the program `A`, told `ps`, on an input of `β` bits, stopped after `T` steps, as a sequence
of operations with gates on at most `K` qubits; there are at most `322 T` operations. The states are written down. -/
@[expose] noncomputable def algorithm [Enc G] (x h : G) (K : ℕ) (A : Prog Names Empty) (ps : List ℕ) (β T m : ℕ) :
    Adaptive G β (K * (322 * T)) m :=
  let code := table (·.elim 0 fun _ => 1) A
  let told := A.length + (ps.map wt).sum
  (executing x h code.1 (ps.sum + T * 128) (ps.headD 0)).adaptive completes
    (fun L => bitsOf ((L.map (·.1.config)).map Config.snapshot))
    (fun t => (⟨.start code.2 ps (toWords (.ofFnLE t)), (T, T - told), false⟩, [], []))
    (fun s k => ((answer code.1 told T m s.1.config).getD 0).getLsbD k) 0 K (322 * T)

private theorem asPrintedOver [Enc G] {x h : G} (hx : gateOf (Matrices.mat x) = .not)
    (hh : gateOf (Matrices.mat h) = gateOf Crypto.Gate.h.mat) {K : ℕ} (pos : 1 ≤ K)
    (arity_le : ∀ g : G, arity g ≤ K) {A} {D : CircuitSizes → Common.QuantumCircuit G} (few : FewSteps D)
      (follows : ∀ p, Follows (D p) (algorithm x h K A (p.1.map (·.n)) (D p).inputQubits p.T (D p).outputQubits)
        (322 * p.T)) :
    AsPrintedOver A D := by
  refine ⟨few, K * 322, 322, by omega, fun ps β T m => mul_assoc K 322 T ▸ (follows _).swapping.mono ?_⟩
  rintro u _ _ _ ⟨plain, O, _, ⟨run, c, stopped, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨short, ⟨s, last, whole⟩, earlier⟩ := Along.drives hx hh stopped
    ⟨_, _, rfl, beside_start (M := ps.sum + T * 128) plain ..⟩ (by omega)
  obtain ⟨f, drives⟩ := whole T (322 * T) (by omega) (by omega)
  simp only [algorithm, map_n_map_mk, List.take_length]
  refine ⟨Drives.performs pos arity_le (s' := (⟨s, f, false⟩, [], []))
    (by simpa only [BitVec.ofFnLE_getLsbD] using! drives) nofun (funext fun _ => last.answer .. ▸ rfl),
    fun r _ => ⟨_, fun j c₀ mem few => ?_, rfl⟩⟩
  have inside : j ≤ run.length := by simpa [Nat.lt_succ_iff] using (List.getElem?_eq_some_iff.1 mem).1
  obtain ⟨s₀, state, run₀⟩ := earlier j c₀ mem
  obtain ⟨i, b, le, drives₀⟩ := run₀ (T - j)
  rw [Nat.sub_add_cancel (by omega)] at drives₀
  obtain ⟨L, logged, length, newest⟩ := drives₀.logged (keep := completes) (n := 0) (L := [_])
    (I := fun _ => Complete (1 + T)) (fun _ _ => logged_next) ⟨rfl, rfl⟩
  have noted := logged.log_prefix pos arity_le (k := 322 * T) (by omega) (l := run.flatMap (·.2))
    ((List.take_prefix j run).flatMap _) few
  refine ⟨_, ?_, state.snapshot⟩
  simp only [BitVec.ofFnLE_getLsbD, List.getElem?_map (f := Config.snapshot)]
  exact Option.mem_map_of_mem _
    (getElem?_of_prefix (noted.map _) (by simp at length ⊢; omega) (List.getLast?_map.trans newest))

/-- Proof of 13.1, Step 1: the executions of at most `T` steps are completed by the control. -/
private theorem odds_le_weight [Enc G] [Lawful G] {x h : G} (hx : gateOf (Matrices.mat x) = .not)
    (hh : gateOf (Matrices.mat h) = gateOf Crypto.Gate.h.mat) {A : Prog Names Empty} (plain : A.Classical) (ps input)
    (T W m : ℕ) (good : BitVec m → Prop) : let code := table (·.elim 0 fun _ => 1) A
    odds (executor G W).law A ps T input (fun r => good r.out) ≤ .ofReal
      ((executing x h code.1 (ps.sum + T * 128) W).weight
        (fun s => good ((answer code.1 (A.length + (ps.map wt).sum) T m s.1.config).getD 0)) (322 * T)
        (⟨.start code.2 ps input, (T, T - (A.length + (ps.map wt).sum)), false⟩, [], []) (Ket.zero 0)) := by
  intro code
  have run := val_le_weight hx hh (W := W) (ends := fun C => A.length + (ps.map wt).sum ≤ T ∧ good (C.result m))
    (good := fun s => good ((answer code.1 (A.length + (ps.map wt).sum) T m s).getD 0))
    (fun _ _ store fin ended => by rw [answer, ite_eq_left ⟨fin, ended.1⟩, out_eq store fin]; exact ended.2)
    (beside_start (M := ps.sum + T * 128) plain ps input) (n := T) (b := T - (A.length + (ps.map wt).sum))
    (k := 322 * T) (by omega) (by omega) []
  refine (Tape.avg_eq_timely fun r _ _ _ => @ite _ (good r) (Classical.propDecidable _) 1 0).trans_le (le_trans ?_ run)
  refine Tape.val_mono Tape.good_drawn (fun _ l _ μ => ?_) _
  beta_reduce
  split_ifs with timely right wrong <;> try simp
  exact wrong ⟨by rw [Tape.price_nil]; omega, by omega, right⟩

private theorem exists_simulate [Enc G] [Enc.Injective G] [Enumeration G] [DecidableEq G] [Lawful G] {x cnot ccx : G}
    (B : Basic x cnot ccx) (tight : Tight G) {width : G → ℕ} (arity_eq : ∀ g, arity g = width g)
    {h : G} (hh : gateOf (Matrices.mat h) = gateOf Crypto.Gate.h.mat) {K : ℕ} (pos : 1 ≤ K)
    (arity_le : ∀ g : G, arity g ≤ K) (A : Prog Names Empty) :
    ∃ D : CircuitSizes → Common.QuantumCircuit G, Poly (.of CircuitSizes) D ∧
      AsPrintedOver A D ∧ Simulate D (EndsOver G A)
        fun ps T input _ y => ((executor G (ps.headD 0)).law.prob A ps T input (·.out = y)).toReal := by
  let code := table (·.elim 0 fun _ => 1) A
  let told (p : CircuitSizes) := p.1.map (·.n)
  let room (p : CircuitSizes) := (told p).sum + p.T * 128
  let paid (p : CircuitSizes) := A.length + ((told p).map wt).sum
  let Γ := (Ctx.of CircuitSizes).all fun p => Fin p.β → Bool
  let start (p : CircuitSizes) (t : Fin p.β → Bool) := Config.start code.2 (told p) (toWords (.ofFnLE t))
  obtain ⟨hps, sum, hβ, hT, hm⟩ := CircuitSizes.poly
  have wide (l : List ℕ) : l.headD 0 ≤ l.sum := by cases l <;> simp
  have hW : PolyU (.of CircuitSizes) fun p => (told p).headD 0 :=
    (Poly.self.fst.list_headD (.const ⟨0⟩)).congr fun p => by cases e : p.1 <;> simp [told, e]
  have hs : Poly Γ fun p => start p.1 p.2.1 := by unfold start told Γ; poly
  have hpaid : Poly (.of CircuitSizes) paid := (Poly.const _).nat_add (hps.list_map (poly_wt .var)).nat_list_sum
  obtain ⟨I, fast, first⟩ := exists_fast (Γ := Γ) (polyU_arity arity_eq) x h (.const code.1) (M := fun p => room p.1)
    (by unfold room told Γ; poly) (by unfold room told Γ; size) hW.weaken hT.weaken hs
    (fun _ => Nat.add_le_add_right (peak_start ..) _) (fun _ => le_add_right (wide _))
    ((Poly.un_const 322).un_mul hT.weaken)
  obtain ⟨v, steps, written, few, follows⟩ := Driver.exists_follows (Γ := .of CircuitSizes) (m := fun p => p.m)
    (D := fun p => executing x h code.1 (room p) ((told p).headD 0))
    (start := fun p t => (⟨start p t, (p.T, p.T - paid p), false⟩, [], []))
    (out := fun p s k => ((answer code.1 (paid p) p.T p.m s.1.config).getD 0).getLsbD k)
    (.const x) (.const cnot) (.const ccx) (.const Enumeration.list) (fun _ => Enumeration.complete)
      (fun _ => Enumeration.nodup)
    ((polyU_arity arity_eq).call .var) (.un_const K) (fun _ => pos) (fun _ => arity_le) Poly.self.un_leafCount
    ⟨.inp, .sz⟩ hβ hm
    (.const 0) ((Poly.un_const 322).un_mul hT) fast (fun _ => first _ _ (Nat.sub_le ..)) (by poly) (by poly [answer])
    (keep := fun _ => completes) (note := fun _ L => bitsOf ((L.map (·.1.config)).map Config.snapshot))
    (by poly [completes]) (poly_snapshots (by poly))
  replace follows p := follows p B
  refine ⟨_, written, asPrintedOver B.not_eq hh pos arity_le (fewSteps few) follows,
    fun ps β T m => ⟨(follows _).wf tight, rfl, rfl, fun u halts y => ?_⟩⟩
  have hA : A.Classical := OracleLaw.classical_of_mean_ne_zero (halts.trans_ne one_ne_zero)
  refine .trans ?_ ((weight_eq_odds (odds_le_weight B.not_eq hh hA ps _ T _ m)
    ((OracleLaw.mean_eq_avg hA).symm.trans halts) (· = y)).trans (congrArg _ (OracleLaw.mean_eq_avg hA).symm))
  rw [(follows _).prob, Driver.law_adaptive _ _ _ pos arity_le]
  simp only [start, room, paid, told, map_n_map_mk, BitVec.ofFnLE_getLsbD]
  congr
  funext s
  simp only [funext_iff, BitVec.eq_of_getLsbD_eq_iff, Fin.forall_iff, code]

/-- The gates of `𝒢` with these numbers are the NOT, Hadamard, controlled-NOT and Toffoli gates. -/
structure Finds (𝒢 : GateSet) (x h cnot ccx : 𝒢.Gate) : Prop extends Basic x cnot ccx where
  hadamard_eq : gateOf (Matrices.mat h) = gateOf Crypto.Gate.h.mat

theorem exists_finds {𝒢 : GateSet} (h𝒢 : 𝒢.Elementary) : ∃ x h cnot ccx, Finds 𝒢 x h cnot ccx := by
  obtain ⟨x, hx⟩ := GateSet.has_iff_mem.1 (h𝒢.basic .x (by simp))
  obtain ⟨h, hh⟩ := GateSet.has_iff_mem.1 (h𝒢.basic .h (by simp))
  obtain ⟨cnot, hc⟩ := GateSet.has_iff_mem.1 (h𝒢.basic .cnot (by simp))
  obtain ⟨ccx, ht⟩ := GateSet.has_iff_mem.1 (h𝒢.basic .ccx (by simp))
  exact ⟨x, h, cnot, ccx, ⟨hx.trans gateOf_x, hc.trans gateOf_cnot, ht.trans gateOf_ccx⟩, hh⟩

/-- A positive bound for the numbers of qubits of the gates. -/
private def room (𝒢 : GateSet) : ℕ := (List.ofFn 𝒢.arity).sum + 1

local instance (𝒢 : GateSet) : Enumeration 𝒢.Gate := inferInstanceAs (Enumeration (Fin 𝒢.card))
local instance (𝒢 : GateSet) : DecidableEq 𝒢.Gate := inferInstanceAs (DecidableEq (Fin 𝒢.card))

/-- P01 Lemma 13.1, for the quantum algorithms and the sets of gates of Definition A.8: one program writes the circuits
of the printed proof. -/
theorem exists_oneCircuitOver (𝒢 : GateSet) (x h cnot ccx : 𝒢.Gate) (gates : Finds 𝒢 x h cnot ccx)
    (A : Prog Names Empty) : ∃ᵈ (s : Machine.Source) (C : ℕ), OneCircuitOver 𝒢 A s.plain C := by
  obtain ⟨D, written, printed, simulate⟩ := exists_simulate gates.toBasic (fun _ _ => @decide_eq_true _ (_))
    (width := 𝒢.arity) (fun _ => rfl) gates.hadamard_eq (K := room 𝒢) le_add_self
    (fun g => le_add_right (List.le_sum_of_mem (List.mem_ofFn.2 ⟨g, rfl⟩))) A
  obtain ⟨s, C, computes⟩ := Poly.exists_fp (x := id) written
  exact ⟨s, C, D, computes C le_rfl, printed, simulate⟩

end QL.Deferred
