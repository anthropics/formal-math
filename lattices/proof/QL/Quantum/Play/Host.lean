/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Play.Steps
public import QL.Quantum.Expand.Host
public import QL.Machine.Runs.Halting
import Crypto.Machine.Paths
import Crypto.Lang.Program.ReductionSound
import Crypto.Machine.Width

/-! # The host that applies listed circuits to its qubits: a classical program with an oracle for circuits becomes a
program of the quantum machine -/

public section

namespace QL.Play

open Crypto Crypto.Lang Crypto.Comp Crypto.Quantum Machine Tape Expand
open scoped ENNReal

variable {L : Level} {x C C' Λ : ℕ} {D : Dims} (h : Reads L x C C' Λ D) {c : BinaryTree} {tab : List (List ℕ)}

variable (D c tab) in
/-- The program `c` writes the table, whose rows name gates of the machine. -/
structure Writes : Prop where
  text : textSize (c ⫶ c ⫶ .nil) ≤ D.J
  run : answer c D.J (tableInput D.n D.π D.ω) = spelt (5 + 1) D.ω D.S tab
  codes : ∀ row ∈ tab, row.getD 2 0 ≤ 6

private theorem den_tabulate (w : Writes D c tab) (table) :
    ⟦tabulate D (Machine.load _ (c ⫶ c ⫶ .nil))⟧ {} { table } = .done { table := rows _ _ tab } := by
  obtain ⟨codes, top, A, B, held, lib⟩ := den_libOf (Θ := sig) (J := D.J) (loads_load (c ⫶ c ⫶ .nil))
    (show _ ≤ 256 * D.J by have := D.facts; have := w.text; have := textSize_pos (c ⫶ c ⫶ .nil); omega)
    (c := fun _ : Fin 2 => c) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have ones (k) : splice 0 (fun _ => (0 : Word)) (fun _ : Fin k => (1 : Word)) = spread D.n (.replicate k true) :=
    funext fun j => by by_cases hj : j.1 < k <;> simp [splice, Expand.spread, padTo, hj, bitW]
  have run := held.small (Θ := sig) D.rows_le 0 (.replicate D.π true) [] [] (.replicate D.ω true) fun _ => 0
  rw [show spread D.n [] = fun _ => 0 from funext fun _ => by simp [Expand.spread, padTo, bitW]] at run
  run_proc [tabulate, lib, ones]
  rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl, run, ITree.done_bind]
  exact congrArg (ITree.map _) (w.run ▸ den_packSpelt (x := 1) tab _ table :)

/-- The input, filled up with zeros. -/
private def padded (ℓ : ℕ) (input : List Word) : List Word := List.ofFn fun i : Fin ℓ => input.getD i 0

private theorem start_padded {ℓ : ℕ} {input : List Word} (len : input.length ≤ ℓ) (ps) :
    Prog.Store.start ps (padded ℓ input) = .start ps input := by
  refine Expand.start_of_getD (fun a => ?_) ps
  by_cases inside : a < ℓ
  · simp [padded, inside]
  · rw [List.getD_eq_default _ _ (by simpa [padded] using inside), List.getD_eq_default _ _ (by omega)]

private theorem exists_start (w : Writes D c tab) (input : List Word) :
    let X := wrapAt h c
    let μ := memOf input
    ∃ r s, State.Val.table s = rows _ _ tab ∧
      ((X.start μ).All fun _ y => List.ofFn (X.host.input.get y) = padded D.ℓ input) ∧
      ∀ t, X.den t μ = (simulate ((serve D).handler r) 0 (t (padded D.ℓ input)) s).map (·.1) := by
  intro X μ
  have read : X.layout.readR μ = ({ inp := fun i => input.getD i 0 } : Input.Val D) := by
    simp only [X, μ, wrapAt, wrapOf, Reads.laid, Layout.readR, Homes.read, Home.read, Shape.read]
    congr 17
    funext i
    simp [memOf]
  obtain ⟨s, start⟩ : ∃ s : State.Val D, X.layout.readW μ = s := ⟨_, rfl⟩
  unpack s
  have pre : X.start μ =
      .done (fun i => input.getD i 0, gout, qa, ans, toss, tape, coins, outs, rows _ _ tab, ()) := by
    rw [Reduction.start, Reduction.read, toldVal, read, start]
    run_proc [X, wrapAt, wrapOf, preP, den_tabulate w]
  refine ⟨X.layout.readR μ, (fun i => input.getD i 0, gout, qa, ans, toss, tape, coins, outs, rows _ _ tab, ()), rfl,
    pre ▸ .done rfl, fun t => ?_⟩
  rw [X.den_eq_denOn, Reduction.denOn, X.denAround_of_start pre]
  exact (congrArg _ (ITree.bind_done _)).trans (ITree.map_map ..)

private theorem serves (codes : ∀ row ∈ tab, row.getD 2 0 ≤ 6) (r) :
    Serves (64 * D.U) (D.gates tab) D.reads ((serve D).handler r) fun s => State.Val.table s = rows _ _ tab where
  note q s held := by
    unpack s
    refine ⟨_, fun _ => ?_, (serve D).call_forward (o := none) (hb := rfl) rfl rfl ..⟩
    exact held
  coin q s held := by
    obtain ⟨s', each, run⟩ := den_runCoin r ((serve D).receive q s)
    refine ⟨s', fun y => (each y).1.trans held, ?_⟩
    simp only [← (each _).2]
    exact (congrArg (ITree.map fun w : State.Val D => (bitsOfWords 64 w.toss, w)) run).trans (ITree.map_map ..)
  ask q s held := by
    obtain ⟨s', each, run⟩ := den_runQuery codes r s held q
    refine ⟨s', fun y => (each y).1.trans held, ?_⟩
    simp only [← (each _).2]
    exact (congrArg (ITree.map fun w : State.Val D => (bitsOfWords (64 * D.total) w.ans, w)) run).trans
      (ITree.map_map ..)

/-- The host holds the qubits for one circuit at a time. -/
private theorem qubitsWithin_serve {α : Type} {t : Comp _ α} (ht : t.Classical) (r s) :
    Comp.QubitsWithin (max D.q 64 : ℕ) 0 (simulate ((serve D).handler r) 0 t s) := by
  refine (Comp.QubitsWithin.simulate (N := 0) (e := max D.q 64) ((serve D).scoped_handler r) (fun o q s => ?_) nofun
    (ht.qubitsWithin le_rfl) s nofun).mono ((zero_add _).trans (congrArg _ (Nat.zero_add _))).le
  rcases o with _ | _ | _ | _ | _
  all_goals refine qubitsWithin_map.2 ((Stmt.behaves ..).qubitsWithin.mono (Nat.cast_le.2 (Nat.add_le_add_left ?_ _)))
  exacts [Nat.zero_le _, Eq.trans_le (b := max (max 64 0) 0) (by kernel_rfl) (by omega),
    Eq.trans_le (b := max (max D.q 0) 0) (by kernel_rfl) (by omega)]

/-- A query costs its `W` words, so that at most `2 T / W` queries are asked. -/
private theorem queries_le {W P ps T input} (halts : HaltsWith (oracleAndCoin (64 * W)) P ps T input)
    (pos : 0 < W) {es l} (path : ((louder P).tree (Rec (oracleAndCoin (64 * W))) 0 0 (.start ps input) T).Path es l) :
    (logOf (eventsOf 0 es)).length ≤ 2 * T / W := by
  have paid {V} (es : Trace (Rec (oracleAndCoin V))) (w) : (logOf (eventsOf w es)).length * words V ≤
      Trace.weight (Eff.charge (Rec (oracleAndCoin V)).callSteps) es := by
    induction es generalizing w with
    | nil => simp [logOf, eventsOf, exchanges, Transcript.base, Transcript.log]
    | cons e es ih =>
      have := ih (topAfter w e.1 e.2)
      obtain ⟨e, _, a⟩ := e
      rcases e with (_ | _ | _ | _ | _) | (_ | _) | (_ | _) | _ | _ | _ | _
      case abort => exact a.elim
      all_goals
        simp [logOf, eventsOf, eventOf, Event.ofExchange, exchanges, Transcript.base, Transcript.log, Eff.charge,
          QSig.callSteps, Nat.add_mul] at this ⊢
        omega
  obtain ⟨l₀, ⟨-, twice, -⟩, silent⟩ := (all_tree_louder (Φ := fun l => l.2.steps ≤ T)
    ((Tape.haltsWith_iff.1 halts).2.mono fun _ _ _ => by omega)).path path
  have paid := (paid es 0).trans (Prog.weight_callSteps_le path)
  rw [show words (64 * W) = W from words_mul W] at paid
  exact (Nat.le_div_iff_mul_le pos).2 (paid.trans (by omega))

include h in
attribute [local irreducible] Reduction.text Reads.fixed Dims.time Reduction.time Reduction.den in
/-- The host around a classical program `P`. It halts in time, holds the qubits for one circuit at a time, returns what
`P` returns with the oracle that runs the circuits, and carries out what `P` does. -/
theorem exists_run {Λ₀ D₀} (h₀ : Reads L x C C' Λ₀ D₀) (w : Writes D c tab) {P T₀ T} {input : List Word}
    (halts : HaltsWith (oracleAndCoin (64 * D.total)) P [Λ] T₀ input) (len : input.length ≤ D.ℓ)
    (fast : D.time (h₀.fixed c) (2 * T₀ + Prog.wt Λ) (2 * T₀ / D.total) ≤ T) :
    let H := silence ((wrapAt h₀ c).text.plug (louder P))
    HaltsOn H [Λ] input T ∧ QubitsOn H [Λ] input (max D.q 64 : ℕ) ∧
    (∀ m ≤ 64 * D.V, ∀ good : BitVec m → Prop, .ofReal (outputWeight H [Λ] T input good) =
      (kernel (64 * D.U) (D.gates tab) D.reads).law.prob P [Λ] T₀ input fun r => good r.out) ∧
    ∀ m ≤ 64 * D.V, ∀ {β : Type} {B : Behavior (Sight (oracleAndCoin (64 * D.total))) β} {spells : BitVec m → β → Prop},
      Executes _ ⊤ [Λ] input P B spells → Executes .empty ⊤ [Λ] input H (fun l o => ∃ l₀,
        Grouped (Performed (64 * D.U) (D.gates tab) D.reads) (l₀.map (·.1)) (l.map (·.1)) ∧ B l₀ o) spells := by
  classical
  rw [← (text_wrapAt h h₀ c).1]
  intro H
  obtain ⟨r, s, held, start, run⟩ := exists_start h w input
  have guest : (louder P).Computes (Rec (oracleAndCoin (64 * D.total))) [Λ] 0
      (fun _ => (louder P).outputWords _ [Λ] 0 T₀ D.V input) (askingTime (2 * T₀ + Prog.wt Λ) (2 * T₀ / D.total))
      (· = padded D.ℓ input) := by
    have plain :=
      computes_louder halts (T' := 2 * T₀ + Prog.wt Λ) le_rfl (.inr fun _ _ => queries_le halts D.total_pos) D.V
    refine ⟨plain.width_le, ?_⟩
    rintro p _ rfl
    exact start_padded len _ ▸ plain.runs p _ rfl
  have prices : (recording .empty).prices = 1 := funext fun o => by rcases o with (_ | _ | _) | _ | _; rfl
  have time := (time_wrapAt h w.text (text_wrapAt h h₀ c).2.le ..).trans fast
  have hosting : Prog.Computes _ (recording .empty).qsig [Λ] 0 _ _ (· = input) Eff.charge :=
    (wrapAt h c).computes guest (by rintro _ rfl; exact start)
  have later {T'} (le : T ≤ T') := hosting.at (T' := T') (prices ▸ time.trans le)
  have halted : HaltsOn H [Λ] input T := haltsOn_iff_ceases.2 (stops_silence fun O => (later le_rfl).1 O _ _ rfl)
  have words {m} (hm : m ≤ 64 * D.V) : words m ≤ D.V := by simp only [Crypto.words, wordBits]; omega
  have tree := guest.classical rfl (classical_louder halts.1)
  have loud {m} (hm : m ≤ 64 * D.V) := ((louder P).map_outputWords (Θ := Rec (oracleAndCoin (64 * D.total))) (ps := [Λ])
    (w := 0) (fuel := T₀) (words hm) input).symm
  have output {m} (hm : m ≤ 64 * D.V) T' (le : T ≤ T') := ((later le).2 _ rfl _ (words hm)).trans (congrArg _ (run _))
  generalize (louder P).outputWords _ [Λ] 0 T₀ D.V input = t at tree loud output
  have pass := serves w.codes r
  refine ⟨halted, qubitsOn_iff.2 fun T' => (rel_tree_silence T').qubitsWithin (qubitsWithin_mute ?_),
    fun m hm good => ?_, fun m hm _ B spells executes => ?_⟩
  · have whole := output (Nat.zero_le _) _ (le_max_right T' T) ▸
      qubitsWithin_map.2 (qubitsWithin_map.2 (qubitsWithin_serve tree r s))
    exact Prog.qubitsWithin_of_le (le_max_left T' T) (qubitsWithin_map.1 whole)
  · rw [← emptyLaw_avg_ite, avg_output (fun es l path => by
      simpa [Tape.weight_empty] using (haltsOn_iff.1 halted).path path) fun o _ => if good o then 1 else 0,
      output_silence, output hm T le_rfl, mute_map, mute_map, worth_map, worth_map,
      pass.worth_eq tree held (fun b => if good (bitsOfWords m b) then 1 else 0) []]
    refine .trans ?_ (mean_output halts.1 halts.timely fun o _ => if good o then 1 else 0).symm
    rw [← silence_louder P, output_silence, loud hm, mute_map, worth_map]
  · have : Withheld none ((wrapAt h c).text.plug (louder P)) :=
      .reduction _ _ (by rintro (_ | _ | _ | _ | _) <;> nofun)
    refine executes.of_paths (N := T₀) halts.1 (output hm) fun p' _ spelt => ?_
    obtain ⟨_, words, rfl⟩ := ITree.path_map.1 spelt
    obtain ⟨b, hosting, rfl⟩ := ITree.path_map.1 words
    obtain ⟨p, path, passed⟩ := pass.exists_path tree held D.pos.2.2 hosting
    exact ⟨p, _, loud hm ▸ ITree.path_map.2 ⟨_, path, rfl⟩, fun _ _ => trivial, passed, fun _ => id⟩

/-! ## The sizes for the host that writes templates out as the guest -/

/-- The sizes for the circuits that the host with the sizes `L` writes: its input, its answer, the records of a query,
`64 U + 1` qubits for each record of the given circuit, and `64 κ + 128 ω` digits. -/
@[expose] def over (L : Expand.Level) (x : ℕ) : Level where
  input := .add L.words (.mul L.given (.mul (.const (5 + x)) L.number))
  output := L.query
  seen := L.seen
  number := L.number
  records := .mul L.rounds (.add (.add (.mul (.const 3) (.add (.add (.mul (.const 64) L.seen) L.spare)
    (.mul (.add L.words (.const 1)) (.mul (.const (5 + x)) (.mul (.const 64) L.number))))) (.const 1))
    (.mul (.const 3) L.given))
  qubits := .mul L.given (.add (.mul (.const 64) L.seen) (.const 1))
  precision := .add (.mul (.const 64) L.words) (.mul (.const 128) L.number)

/-- The same as numbers. -/
@[expose] def dimsOver (E : Expand.Dims) (C C' : ℕ) (small : 3 + E.x ≤ 2 ^ (64 * E.ω)) : Dims where
  ℓ := E.κ + E.G * ((5 + E.x) * E.ω)
  V := E.V
  U := E.U
  x := E.x
  ω := E.ω
  N := E.N * (E.L + 3 * E.G)
  q := E.G * (64 * E.U + 1)
  π := 64 * E.κ + 128 * E.ω
  S := (64 * E.κ + 128 * E.ω + E.ω + 2) ^ C
  J := (64 * (64 * E.κ + 128 * E.ω + E.ω + E.U + E.V + (E.x + 6))) ^ (C + C' + 2)
  pos := ⟨E.number_pos, Nat.mul_pos E.rounds_pos (Nat.add_pos_left (Nat.succ_pos _) _),
    Nat.mul_pos (Nat.zero_lt_of_lt E.pos.2.2.1) (Nat.succ_pos _)⟩
  small
  seen := by
    obtain ⟨-, -, -, -, -, seen, -⟩ := E.facts
    exact seen.trans_eq (by simp only [Expand.Dims.total]; ring)
  room := by
    obtain ⟨n, hn⟩ : ∃ n, n = 64 * E.κ + 128 * E.ω + E.ω := ⟨_, rfl⟩
    have one : 1 ≤ (n + 2) ^ C := Nat.one_le_pow _ _ (by omega)
    rw [← hn]
    calc _ ≤ (n + 2) ^ C * (384 * n) + (n + 2) ^ C * (n * 4) := by
          exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.le_mul_of_pos_left _ one)
      _ ≤ (n + 2) ^ C * (64 * (n + E.U + E.V + (E.x + 6))) ^ 2 := by
          rw [← mul_add]
          exact Nat.mul_le_mul_left _ ((by omega : _ ≤ 64 * (n + E.U + E.V + (E.x + 6)) * 384).trans
            (sq (_ : ℕ) ▸ Nat.mul_le_mul_left _ (by omega)))
      _ ≤ (64 * (n + E.U + E.V + (E.x + 6))) ^ (C + 2) := by
          rw [pow_add]
          gcongr
          omega
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

/-- The sizes that are literals depend on the exponents only through their being zero. -/
theorem like_over {L L₀ : Expand.Level} (like : L.Like L₀) (x C : ℕ) : (over L x).Like C (over L₀ x) (min C 1) := by
  have none {e : LenExpr} (read : e.reads) : e.literal = none := ite_eq_left read
  have words : L.words.literal = .none ∧ L₀.words.literal = .none := like.words.imp none none
  have number : L.number.literal = .none ∧ L₀.number.literal = .none := like.number.imp none none
  refine ⟨like.number, ?_, like.query, like.seen, ?_, ?_, ?_, ?_⟩
  iterate 4
    simp only [over, LenExpr.literal_add, LenExpr.literal_mul, words, number, like.seen, like.spare, like.given,
      like.rounds]
  cases C <;> simp [Level.rows, Level.row, over, LenExpr.literal, LenExpr.reads, LenExpr.eval, like.number]

theorem total_dimsOver (E : Expand.Dims) (small) : (dimsOver E C C' small).total = E.total := by
  simp only [Dims.total, dimsOver, Expand.Dims.total]
  ring

/-- The steps of the tree machine exceed those in the guest. -/
private theorem steps_over {C₀ : ℕ} {E : Expand.Dims} (steps : E.J = (E.n + 2) ^ (C₀ + 4) + 64 * E.V) (small)
    (spare : E.P = 0) (more : 4 * (C₀ + 4) ≤ C') : 64 * E.J ≤ (dimsOver E C C' small).J := by
  obtain ⟨y, hy⟩ : ∃ y, y = 64 * (64 * E.κ + 128 * E.ω + E.ω + E.U + E.V + (E.x + 6)) := ⟨_, rfl⟩
  have row : E.n + 2 ≤ y ^ 4 :=
    calc _ ≤ y + y * (y * y) := by
          have : (E.κ + 1) * ((5 + E.x) * (64 * E.ω)) ≤ y * (y * y) := by gcongr <;> omega
          unfold Expand.Dims.n
          omega
      _ ≤ y * (y * y) + y * (y * y) := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by rw [hy]; positivity)) _
      _ ≤ y * (y * y) * y := by
        rw [← mul_two]
        gcongr
        omega
      _ = _ := by ring
  have power : (E.n + 2) ^ (C₀ + 4) ≤ y ^ (C + C') :=
    (Nat.pow_le_pow_left row _).trans ((pow_mul ..).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have long : y ≤ y ^ (C + C') := Nat.le_self_pow (by omega) _
  calc 64 * E.J ≤ y ^ (C + C') * 128 := by omega
    _ ≤ y ^ (C + C') * y ^ 2 := Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.le_self_pow two_ne_zero y))
    _ = _ := hy ▸ (pow_add ..).symm

/-- The sizes are read off the level of the guest. -/
theorem reads_over {L : Expand.Level} {C₀ : ℕ} {E : Expand.Dims} (h : Expand.Reads L x C₀ Λ E) (small)
    (spare : E.P = 0) (more : 4 * (C₀ + 4) ≤ C') : Reads (over L x) x C C' Λ (dimsOver E C C' small) := by
  obtain rfl : x = E.x := h.extra
  have facts := E.facts
  have steps := steps_over (C := C) h.steps_eq small spare more
  have level := h.level
  have reach := h.reach
  have rounds : E.N ≤ E.N * (E.L + 3 * E.G) := Nat.le_mul_of_pos_right _ (Nat.add_pos_left (Nat.succ_pos _) _)
  have part : E.L + 3 * E.G ≤ E.N * (E.L + 3 * E.G) := Nat.le_mul_of_pos_left _ E.rounds_pos
  have given : E.G ≤ E.G * (64 * E.U + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have numbers : 5 + E.x ≤ (5 + E.x) * E.ω ∧ (5 + E.x) * E.ω ≤ (5 + E.x) * (64 * E.ω) ∧
      (5 + E.x) * (64 * E.ω) ≤ (E.κ + 1) * ((5 + E.x) * (64 * E.ω)) ∧ E.κ + 1 ≤ (E.κ + 1) * ((5 + E.x) * (64 * E.ω)) :=
    ⟨Nat.le_mul_of_pos_right _ E.number_pos, by gcongr; omega, Nat.le_mul_of_pos_left _ E.κ.succ_pos,
      Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))⟩
  have bulk : (dimsOver E C C' small).bulk * 64 + (dimsOver E C C' small).J ≤
      2 * ((dimsOver E C C' small).bulk * (dimsOver E C C' small).J) :=
    Nat.two_mul _ ▸ Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have sum : (dimsOver E C C' small).bulk =
    E.N * (E.L + 3 * E.G) + E.G * (64 * E.U + 1) + (E.κ + E.G * ((5 + E.x) * E.ω)) + 1 := rfl
  have row : 64 * E.U + E.P + (E.κ + 1) * ((5 + E.x) * (64 * E.ω)) = E.n := rfl
  have short : 3 * E.n + 1 = E.L := rfl
  refine ⟨?_, h.query, h.seen, rfl, h.number, ?_, ?_, ?_, rfl, rfl, ?_, by omega⟩
  iterate 4 simp only [over, LenExpr.eval, h.words, h.seen, h.spare, h.number, h.given, h.rounds]; rfl
  simp only [List.forall_mem_cons, over, LenExpr.reach, LenExpr.eval, h.words, h.seen, h.spare, h.number, h.given,
    h.rounds, row, short, Nat.max_le] at reach ⊢
  simp only [List.not_mem_nil, false_imp_iff, implies_true, and_true] at reach ⊢
  omega

end QL.Play
