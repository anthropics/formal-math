/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Play.Text
public import QL.Quantum.Play.Law
import Batteries.Data.BitVec.Lemmas

/-! # The host that applies listed circuits to its qubits: the tapes that it writes -/

public section

namespace QL.Play

open Crypto Crypto.Lang Crypto.Comp Machine Expand Common

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {x ω k S : ℕ}

/-! ## One order -/

private theorem valid_iff (o : Order) : o.Valid k ↔ (∀ j, o.qubit j < k) ∧ (o.kind = 5 → o.qubit 0 ≠ o.qubit 1) ∧
    (o.kind = 6 → o.qubit 0 ≠ o.qubit 1 ∧ o.qubit 0 ≠ o.qubit 2 ∧ o.qubit 1 ≠ o.qubit 2) := by
  refine ⟨fun h => ⟨h.lt, fun e same => ?_, fun e => ⟨fun same => ?_, fun same => ?_, fun same => ?_⟩⟩,
    fun ⟨lt, two, three⟩ => ⟨lt, fun g e => ?_⟩⟩
  · exact nomatch h.distinct .cnot e (a₁ := ⟨0, by decide⟩) (a₂ := ⟨1, by decide⟩) same
  · exact nomatch h.distinct .ccx e (a₁ := ⟨0, by decide⟩) (a₂ := ⟨1, by decide⟩) same
  · exact nomatch h.distinct .ccx e (a₁ := ⟨0, by decide⟩) (a₂ := ⟨2, by decide⟩) same
  · exact nomatch h.distinct .ccx e (a₁ := ⟨1, by decide⟩) (a₂ := ⟨2, by decide⟩) same
  cases g
  case cnot =>
    have := two e
    rintro ⟨_ | _ | _, _⟩ ⟨_ | _ | _, _⟩ same <;> first | rfl | contradiction | exact (this same.symm).elim
  case ccx =>
    obtain ⟨_, _, _⟩ := three e
    rintro ⟨_ | _ | _ | _, _⟩ ⟨_ | _ | _ | _, _⟩ same <;>
      first | rfl | contradiction | exact absurd same.symm ‹_›
  all_goals exact Function.injective_of_subsingleton (α := Fin 1) _

private theorem kind_eq (pos : 0 < ω) (o : Cells 4 ω) : (orderOf o).kind = o 0 ⟨0, pos⟩ := by
  obtain ⟨ω, rfl⟩ := Nat.exists_eq_add_one.2 pos
  refine BitVec.eq_of_toNat_eq ?_
  rw [orderOf, natOfWords_succ]
  simp [wordBits]
  exact (o 0 0).isLt

open Classical in
/-- The order, if it is valid for `k` qubits. -/
private noncomputable def checked (k : ℕ) (o : Cells 4 ω) : Cells 4 ω := if (orderOf o).Valid k then o else fun _ _ => 0

/-- `lim` and `full` tell which numbers of `ω` words are below `k`. -/
private def Limits (k : ℕ) (lim : Fin ω → Word) (full : Word) : Prop :=
  ∃ β, full = bitW β ∧ ∀ v : Fin ω → Word, natOfWords v < k ↔ β ∨ natOfWords v < natOfWords lim

private theorem den_check (pos) {lim : Fin ω → Word} {full} (h : Limits k lim full) (o : Cells 4 ω) :
    ⟦check (Θ := Θ) pos⟧ { lim, full } { o } = .done { o := checked k o } := by
  have bits : ∀ a b c f ab ac bc u v : Bool, (bitW a &&& bitW b &&& bitW c ||| bitW f) &&& ~~~(bitW ab &&& bitW u |||
      (bitW ab ||| bitW ac ||| bitW bc) &&& bitW v) = 0 ↔
      ¬(((f ∨ a) ∧ (f ∨ b) ∧ (f ∨ c)) ∧ (u → ¬ab) ∧ (v → ¬ab ∧ ¬ac ∧ ¬bc)) := by
    set_option synthInstance.maxSize 512 in decide
  obtain ⟨β, rfl, below⟩ := h
  have valid := valid_iff (k := k) (orderOf o)
  simp only [kind_eq pos, Fin.forall_fin_succ] at valid
  simp only [orderOf, ne_eq, natOfWords_inj, below, IsEmpty.forall_iff, and_true] at valid
  run_proc [check]
  split <;> rename_i test <;> simp only [bits, decide_eq_true_eq, beq_iff_eq, not_not] at test
  · exact congrArg (fun o => ITree.done (o, ())) (ite_eq_right (mt valid.1 test)).symm
  · exact congrArg (fun o => ITree.done (o, ())) (ite_eq_left (valid.2 test)).symm

private theorem valid_checked (pos : 0 < k) (o : Cells 4 ω) : (orderOf (checked k o)).Valid k := by
  unfold checked
  split
  · assumption
  · exact valid_iff _ |>.2 (by simpa [orderOf] using ⟨pos, by decide, by decide⟩)

/-- The number at the place `2 + p`, if `p < k`, or zero. -/
private def picked (k : ℕ) (p : Fin ω → Word) (a : Cells (5 + x) ω) : Fin ω → Word :=
  if h : natOfWords p < min k (3 + x) then a ⟨2 + natOfWords p, by omega⟩ else fun _ => 0

private theorem wordsOfNat_succ (k : ℕ) : wordsOfNat ω (natOfWords (wordsOfNat ω k) + 1) = wordsOfNat ω (k + 1) := by
  rw [natOfWords_wordsOfNat, ← wordsOfNat_mod, Nat.mod_add_mod, wordsOfNat_mod]

private theorem den_pick (pos) (few : 3 + x ≤ 2 ^ (64 * ω)) (p : Fin ω → Word) (a : Cells (5 + x) ω) :
    ⟦pick (Θ := Θ) pos⟧ { p, a } { z := fun _ => 0 } = .done { z := picked (3 + x) p a } := by
  run_proc [pick, pick.place]
  refine congrArg ITree.done (foldl_inv (fun k (s : _ × _ × _ × _ × Unit) => s.2.1 = wordsOfNat ω k ∧
    natOfWords s.2.2.1 = 1 ∧ s.2.2.2 = (picked k p a, ())) ⟨by simp, natOfWords_unit pos, by simp [picked]⟩
    fun i s ⟨count, unit, found⟩ => ?_).2.2
  have here : wordsOfNat ω i = p ↔ natOfWords p = i := by
    rw [← natOfWords_inj, natOfWords_wordsOfNat, Nat.mod_eq_of_lt (i.2.trans_le few), eq_comm]
  have inside := i.2
  by_cases same : natOfWords p = i
  · simp [count, unit, found, here, same, wordsOfNat_succ, picked, slice, bitW, -natOfWords_wordsOfNat]
  · have : natOfWords p < min (i.1 + 1) (3 + x) ↔ natOfWords p < min i.1 (3 + x) := by omega
    simp only [count, unit, found, here, same, picked, bitW, this]
    simp [wordsOfNat_succ, -natOfWords_wordsOfNat]

/-- What the row gives for the record `a`, before it is checked. -/
private def emitted (pos : 0 < ω) (a : Cells (5 + x) ω) (row : Cells (5 + 1) ω) : Cells 4 ω :=
  if a ⟨0, by omega⟩ = row 0 ∧ a ⟨1, by omega⟩ = row 1 then
    ![Function.update (fun _ => 0) ⟨0, pos⟩ (row 2 ⟨0, pos⟩), picked (3 + x) (row 3) a, picked (3 + x) (row 4) a,
      picked (3 + x) (row 5) a]
  else fun _ _ => 0

private theorem four (u v w z : Fin ω → Word) (h₀ h₁ h₂ h₃) : Function.update (Function.update (Function.update
    (Function.update (fun _ _ => 0) ⟨0, h₀⟩ u) ⟨1, h₁⟩ v) ⟨2, h₂⟩ w) ⟨3, h₃⟩ z = ![u, v, w, z] :=
  funext fun i => by rcases i with ⟨_ | _ | _ | _ | _, hi⟩ <;> first | rfl | omega

private theorem den_emit (pos) (few : 3 + x ≤ 2 ^ (64 * ω)) {lim : Fin ω → Word} {full} (h : Limits k lim full)
    (a : Cells (5 + x) ω)
    (row : Cells (5 + 1) ω) (o : Cells 4 ω) :
    ⟦emit (Θ := Θ) pos⟧ { lim, full, a, row } { o } = .done { o := checked k (emitted pos a row) } := by
  have bits : ∀ c e : Bool, bitW c &&& bitW e = 0 ↔ ¬(c ∧ e) := by decide
  run_proc [emit, den_check _ h, bits, emitted]
  simp only [ne_eq, Fin.mk.injEq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, den_pick _ few, four,
    ITree.done_bind, ITree.map_done, decide_eq_true_eq]
  split <;> simp_all [-not_and]

/-- What a record gives for the measurements, before it is checked. -/
private def watched (pos : 0 < ω) (a : Cells (5 + x) ω) : Cells 4 ω :=
  if first pos a = 5 then ![Function.update (fun _ => 0) ⟨0, pos⟩ 7, a ⟨2, by omega⟩, a ⟨2, by omega⟩, a ⟨2, by omega⟩]
  else fun _ _ => 0

private theorem den_watch (pos) {lim : Fin ω → Word} {full} (h : Limits k lim full)
    (a : Cells (5 + x) ω) (o : Cells 4 ω) :
    ⟦watch (Θ := Θ) pos⟧ { lim, full, a } { o } = .done { o := checked k (watched pos a) } := by
  by_cases five : first pos a = 5 <;> unfold first at five <;> run_proc [watch, den_check _ h, watched, first, five,
    four, xor_eq_zero, ite_false]

private theorem den_scan (pos) (few : 3 + x ≤ 2 ^ (64 * ω)) {lim : Fin ω → Word} {full} (h : Limits k lim full)
    (a : Cells (5 + x) ω)
    (table : Fin S → Cells (5 + 1) ω) (os) :
    ⟦scan (Θ := Θ) pos⟧ { lim, full, a, table } { os } =
      .done { os := fun s => checked k (emitted pos a (table s)) } := by
  run_proc [scan, den_emit _ few h]

private theorem den_sweep (kind : Word) (pos : 0 < ω) (os : Fin 64 → Cells 4 ω) : ∃ os',
    ⟦sweep (Θ := Θ) kind pos⟧ {} { os } = .done { os := os' } ∧ ∀ i, orderOf (os' i) = ⟨kind, ![i, 0, 0]⟩ := by
  run_proc [sweep, sweep.one]
  refine ⟨_, rfl, fun i => ?_⟩
  obtain ⟨ω, rfl⟩ := Nat.exists_eq_add_one.2 pos
  refine congrArg₂ Order.mk (kind_eq pos _) (funext fun j => ?_)
  have small : i.1 < 2 ^ 64 := by omega
  rcases j with ⟨_ | _ | _ | _, hj⟩ <;> simp [natOfWords_succ, wordBits]
  omega

variable {D : Dims}

private theorem den_limit : ∃ lim full, Limits D.q lim full ∧
    ⟦limit D⟧ {} { lim := fun _ => 0, full := 0 } = .done { lim, full } := by
  have or : ∀ a b : Bool, bitW a ||| bitW b = bitW (a || b) := by decide
  refine ⟨wordsOfNat D.ω D.q, bitW (2 ^ (64 * D.ω) ≤ D.q), ⟨_, rfl, fun v => ?_⟩, ?_⟩
  · have := natOfWords_lt v
    by_cases many : 2 ^ (64 * D.ω) ≤ D.q
    · simp [many, this.trans_le many]
    · simp [many, Nat.mod_eq_of_lt (not_le.1 many)]
  run_proc [limit, limit.round]
  refine congrArg ITree.done (And.right (foldl_inv (fun k (s : _ × _ × _ × _ × Unit) => natOfWords s.2.1 = 1 ∧
    s.2.2 = (wordsOfNat D.ω k, bitW (2 ^ (64 * D.ω) ≤ k), ())) ⟨natOfWords_unit D.number_pos, by simp [bitW]⟩
    fun i s ⟨unit, count⟩ => ⟨unit, ?_⟩))
  have carry : 2 ^ (64 * D.ω) ≤ i.1 ∨ 2 ^ (64 * D.ω) ≤ i.1 % 2 ^ (64 * D.ω) + 1 ↔ 2 ^ (64 * D.ω) ≤ i.1 + 1 := by
    have := Nat.mod_le i.1 (2 ^ (64 * D.ω))
    by_cases many : 2 ^ (64 * D.ω) ≤ i.1
    · omega
    · rw [Nat.mod_eq_of_lt (not_le.1 many)]
      omega
  simp only [unit, count, wordsOfNat_succ, or]
  simp only [natOfWords_wordsOfNat, ← Bool.decide_or, carry]

/-- An eliminator that names the fields of the input and of the state, in place of `unpack`. -/
@[elab_as_elim] private theorem by_variables {motive : Input.Val D → State.Val D → Prop}
    (all : ∀ inp gin gout qa ans toss tape coins outs table,
      motive { inp } { gin, gout, qa, ans, toss, tape, coins, outs, table }) (r s) : motive r s :=
  all r.inp s.gin s.gout s.qa s.ans s.toss s.tape s.coins s.outs s.table

private theorem den_compile (r : Input.Val D) (s : State.Val D) : ⟦compile D⟧ r s = .done { s with
    tape := Fin.append (fun k : Fin (D.N * D.S) => checked D.q
        (emitted D.number_pos (D.records.hom s.qa k.divNat) (s.table k.modNat)))
      fun i => checked D.q (watched D.number_pos (D.records.hom s.qa i))
    outs := splice 0 s.outs fun _ : Fin (64 * D.U) => 0 } := by
  induction r, s using by_variables with | _ inp gin gout qa ans toss tape coins outs table => ?_
  obtain ⟨lim, full, limits, counted⟩ := den_limit (D := D)
  run_proc [compile, counted, scanAll, watchAll, den_scan _ D.small limits, den_watch _ limits]
  simp
  rfl

private theorem ofFn_append {α β : Type} {m n : ℕ} (f : α → β) (u : Fin m → α) (v : Fin n → α) :
    (List.ofFn fun i => f (Fin.append u v i)) = (List.ofFn fun i => f (u i)) ++ List.ofFn fun i => f (v i) := by
  simp [List.ofFn_add, Fin.castLE, ← Fin.castAdd_mk]

/-! ## The circuit of a query -/

section
variable (D) (tab : List (List ℕ)) (q : BitVec (64 * D.total))

/-- The records of the query. -/
private def asked : Fin D.N → Cells (5 + D.x) D.ω := D.records.hom (wordsOfBits D.total q)

/-- The orders that the table gives, record by record. -/
private noncomputable def gateOrders : List Order := List.ofFn fun k : Fin (D.N * D.S) =>
  orderOf (checked D.q (emitted D.number_pos (asked D q k.divNat) (rows (n := D.S) (5 + 1) D.ω tab k.modNat)))

/-- The orders to measure. -/
private noncomputable def readOrders : List Order :=
  List.ofFn fun i => orderOf (checked D.q (watched D.number_pos (asked D q i)))

/-- The gates that are applied for the query `q`, with the table `tab`. -/
noncomputable def Dims.gates : List (Placed D.q) := (gateOrders D tab q).filterMap (·.gate? D.q)

/-- The qubits that are measured. -/
noncomputable def Dims.reads : List (Fin D.q) := (readOrders D q).filterMap (·.read? D.q)

end

private theorem kind_checked (pos : 0 < ω) (o : Cells 4 ω) :
    (orderOf (checked k o)).kind = o 0 ⟨0, pos⟩ ∨ (orderOf (checked k o)).kind = 0 := by
  rw [kind_eq pos, checked]
  split
  exacts [.inl rfl, .inr rfl]

private theorem low_word (pos : 0 < ω) (v : ℕ) : wordsOfNat ω v ⟨0, pos⟩ = .ofNat _ v :=
  BitVec.eq_of_toNat_eq (by simp [toNat_wordsOfNat, wordBits])

private theorem playing_orders {tab : List (List ℕ)} (codes : ∀ row ∈ tab, row.getD 2 0 ≤ 6) (q) :
    playing (Θ := Θ) (gateOrders D tab q ++ readOrders D q) = applying (reading (D.reads q)) (D.gates tab q) := by
  refine playing_append ?_ (List.forall_mem_ofFn_iff.2 fun k => ?_) (List.forall_mem_ofFn_iff.2 fun i g => ?_)
  · simp only [gateOrders, readOrders, List.forall_mem_append, List.forall_mem_ofFn_iff]
    exact ⟨fun _ => valid_checked D.pos.2.2 _, fun _ => valid_checked D.pos.2.2 _⟩
  · have code : (tab.getD k.modNat []).getD 2 0 ≤ 6 := List.getD_of_forall codes (Nat.zero_le _) _
    refine (kind_checked D.number_pos _).elim (fun e => e ▸ ?_) fun e => e ▸ by decide
    unfold emitted
    split
    · simp only [Expand.rows, cells, Matrix.cons_val, Function.update_self, show ((2 : Fin (5 + 1)) : ℕ) = 2 from rfl]
      generalize (tab.getD k.modNat []).getD 2 0 = c at code
      rw [low_word]
      revert c
      decide
    · exact (by decide : (0 : Word) ≠ 7)
  · refine (kind_checked D.number_pos _).elim (fun e => e ▸ ?_) fun e => e ▸ by cases g <;> decide
    unfold watched
    split <;> cases g <;> simp only [Matrix.cons_val, Function.update_self] <;> decide

/-! ## The answers -/

variable (D)

/-- The circuit of the query is run. -/
@[expose] def runQuery : Stmt sig (Input D) (State D) unwired :=
  play (k := D.q) (var% tape) (var% outs) (by size_arg) (by size_arg) (by size_arg) (compile D) D.pos.2.2
    D.number_pos (le_add_right (Nat.le_add_right ..)) nofun fun r s => by
      refine ⟨_, den_compile r s, List.forall_mem_ofFn_iff.2 fun i => ?_⟩
      induction i using Fin.addCases <;> simpa using valid_checked D.pos.2.2 _

private theorem den_prepare (r : Input.Val D) (s : State.Val D) : ∃ coins, ⟦prepare D⟧ r s =
    .done { s with coins, outs := splice 0 s.outs fun _ : Fin 64 => 0 } ∧ (List.ofFn fun i => orderOf (coins i)) =
      (List.ofFn fun i : Fin 64 => ⟨2, ![i, 0, 0]⟩) ++ List.ofFn fun i : Fin 64 => ⟨7, ![i, 0, 0]⟩ := by
  induction r, s using by_variables with | _ inp gin gout qa ans toss tape coins outs table => ?_
  obtain ⟨u, first, hu⟩ := den_sweep (Θ := sig) 2 D.number_pos fun i => coins (i.castAdd 64)
  obtain ⟨v, second, hv⟩ := den_sweep (Θ := sig) 7 D.number_pos fun i => coins (i.natAdd 64)
  refine ⟨Fin.append u v, ?_, by simp only [ofFn_append, hu, hv]⟩
  run_proc [prepare, first, Fin.append_right, second, Fin.append_left]
  rfl

private theorem valid_sweep {kind : Word} (h : kind = 2 ∨ kind = 7) (i : Fin 64) : Order.Valid ⟨kind, ![i, 0, 0]⟩ 64 :=
  (valid_iff _).2 ⟨by simp [Fin.forall_fin_succ], by obtain rfl | rfl := h <;> exact ⟨nofun, nofun⟩⟩

/-- The coin is tossed. -/
@[expose] def runCoin : Stmt sig (Input D) (State D) unwired :=
  play (var% coins) (var% outs) (.lit 64) (by size_arg) (by size_arg) (prepare D) (by decide)
    D.number_pos (Nat.le_add_left ..) nofun fun r s => by
      obtain ⟨_, run, orders⟩ := den_prepare D r s
      refine ⟨_, run, (orders ▸ List.forall_mem_append.2 ?_ :)⟩
      exact ⟨List.forall_mem_ofFn_iff.2 (valid_sweep (.inl rfl)), List.forall_mem_ofFn_iff.2 (valid_sweep (.inr rfl))⟩

/-- The answers; records are passed on. -/
@[expose] def serve : Lang.Host (recording (oracleAndCoin (64 * D.total))) sig (Input D) (State D) D.ℓ D.V unwired where
  input := var% gin
  output := var% gout
  query := var% qa
  fits := by rintro (_ | _ | _ | _ | _) <;> index_bound
  call
    | none => .forward (var% qa) none
    | some none => .code (.seq (runCoin D) (land D)) (.w (.var (var% toss))) (by index_bound)
    | some (some none) => .code (.seq (runQuery D) (reply D)) (.w (.var (var% ans))) (by index_bound)
    | some (some (some o)) => o.elim
  qcall o := o.elim

variable {D}

private theorem slice_noted {B m : ℕ} (h) (outs : Fin B → Word) (y : List Bool) :
    slice 0 m h (splice 0 (splice 0 outs fun _ : Fin m => 0) fun i : Fin y.length => bitW y[i]) =
      fun i : Fin m => bitW (y.getD i false) := funext fun i => by
  by_cases inside : i.1 < y.length <;> simp [slice, splice, inside, bitW]

/-- The answer to a query: its circuit is run, and the outcomes are packed. -/
theorem den_runQuery {tab : List (List ℕ)} (codes : ∀ row ∈ tab, row.getD 2 0 ≤ 6) (r : Input.Val D) (s : State.Val D)
    (held : s.table = rows _ _ tab) (q : BitVec (64 * D.total)) : ∃ s' : List Bool → State.Val D,
    (∀ y, (s' y).table = s.table ∧ bitsOfWords _ (s' y).ans = answerOf (64 * D.total) (64 * D.U) y) ∧
    (⟦runQuery D⟧ r ((serve D).receive q s)).bind (⟦reply D⟧ r) =
      (trial (D.gates tab q) (D.reads q)).map s' := by
  induction r, s using by_variables with | _ inp gin gout qa ans toss tape coins outs table => ?_
  obtain rfl : table = _ := held
  have received : splice 0 qa (wordsOfBits (words (64 * D.total)) q) = wordsOfBits D.total q := funext fun i => by
    simp [splice, show i.1 < words (64 * D.total) by simp only [words, wordBits]; omega]; rfl
  have played := playing_orders (Θ := sig) codes q
  rw [gateOrders, readOrders, ← ofFn_append orderOf] at played
  simp only [runQuery, den_play, den_compile, ITree.done_bind, ITree.bind_map, Lang.Host.receive, serve,
    ordersOn, noted]
  run_proc [received, reply, slice_noted, den_packBits]
  refine ⟨_, fun y => ?_, congrArg _ (funext fun _ => congrArg (ITree.bind · _) played)⟩
  refine ⟨rfl, BitVec.eq_of_getLsbD_eq fun i hi => ?_⟩
  rw [getLsbD_bitsOfWords, testBit_natOfWords_splice _ ((Nat.zero_add _).trans_le D.seen)]
  by_cases seen : i < 64 * D.U <;> simp [answerOf, Common.word, hi, seen]

/-- A coin: it is tossed, and the outcomes are packed. -/
theorem den_runCoin (r : Input.Val D) (s : State.Val D) : ∃ s' : List Bool → State.Val D,
    (∀ y, (s' y).table = s.table ∧ bitsOfWords _ (s' y).toss = Common.word 64 y) ∧
    (⟦runCoin D⟧ r s).bind (⟦land D⟧ r) = (trial (hadamards 64) (List.finRange 64)).map s' := by
  obtain ⟨tosses, run, orders⟩ := den_prepare D r s
  have played := orders ▸ playing_append (Θ := sig) (n := 64) (List.forall_mem_append.2
    ⟨List.forall_mem_ofFn_iff.2 (valid_sweep (.inl rfl)), List.forall_mem_ofFn_iff.2 (valid_sweep (.inr rfl))⟩)
    (List.forall_mem_ofFn_iff.2 fun _ => (by decide : (2 : Word) ≠ 7))
    (List.forall_mem_ofFn_iff.2 fun _ g => (by cases g <;> decide : (7 : Word) ≠ gateKind g))
  have gates (i : Fin 64) : Order.gate? 64 ⟨2, ![i, 0, 0]⟩ =
      some ⟨.h, fun _ => i, Function.injective_of_subsingleton (α := Fin 1) _⟩ :=
    Order.gate?_eq (valid_sweep (.inl rfl) i) rfl fun j => by rw [Subsingleton.elim (α := Fin 1) j 0]; rfl
  have reads (i : Fin 64) : Order.read? 64 ⟨7, ![i, 0, 0]⟩ = some i := dite_eq_left ⟨valid_sweep (.inr rfl) i, rfl⟩
  simp only [List.ofFn_eq_map, List.filterMap_map, Function.comp_def, gates, reads, List.filterMap_some,
    List.filterMap_eq_map'] at played
  induction r, s using by_variables with | _ inp gin gout qa ans toss tape coins outs table => ?_
  simp only [runCoin, den_play, run, ITree.done_bind, ITree.bind_map, ordersOn, noted, List.ofFn_eq_map]
  run_proc [land, slice_noted, den_packBits]
  refine ⟨_, fun y => ?_, congrArg _ (funext fun _ => congrArg (ITree.bind · _) played)⟩
  exact ⟨rfl, bitsOfWords_words _⟩

/-! ## The circuit of a listing -/

/-- The row `[kind, number, code, p₁, p₂, p₃]` gives the gate `g` for the line `v`. -/
structure Gives {n : ℕ} (v row : List ℕ) (g : Placed n) : Prop where
  code : row.getD 2 0 = Gates.number g.gate + 1
  inside : ∀ j < 3, 2 + row.getD (3 + j) 0 < v.length ∧ v.getD (2 + row.getD (3 + j) 0) 0 < n
  qubit : ∀ j : Fin g.gate.numQubits, v.getD (2 + row.getD (3 + j) 0) 0 = g.qubit j

/-- The rows of the table that begin like the line `v` give the gates `w`. -/
@[expose] def Tabled {n : ℕ} (tab : List (List ℕ)) (v : List ℕ) (w : List (Placed n)) : Prop :=
  2 ≤ v.length ∧ List.Forall₂ (Gives v) (tab.filter fun row => row.getD 0 0 = v.getD 0 0 ∧ row.getD 1 0 = v.getD 1 0) w

/-- The line names the qubits `u` to be measured: one if its kind is `5`, else none. -/
@[expose] def Watched {n : ℕ} (v : List ℕ) (u : List (Fin n)) : Prop :=
  0 < v.length ∧ v.getD 0 0 < 2 ^ 64 ∧ if v.getD 0 0 = 5 then 2 < v.length ∧ u.map (·.1) = [v.getD 2 0] else u = []

/-- The record begins with the numbers `v`. -/
private def Begins {ρ : ℕ} (a : Cells ρ ω) (v : List ℕ) : Prop :=
  v.length ≤ ρ ∧ ∀ s : Fin ρ, s.1 < v.length → natOfWords (a s) = v.getD s 0

private theorem begins_of_prefix {ρ : ℕ} (pos : 0 < ω) {a : Cells ρ ω} {v : List ℕ} (h : numbers ω v <+: flat a)
    (small : ∀ x ∈ v, x < 2 ^ (64 * ω)) : Begins a v := by
  induction ρ generalizing v with
  | zero =>
    obtain _ | ⟨x, v⟩ := v
    · exact ⟨le_rfl, nofun⟩
    · have := h.length_le
      simp [numbers_eq, length_flat] at this
      omega
  | succ ρ ih =>
    obtain _ | ⟨x, v⟩ := v
    · exact ⟨Nat.zero_le _, fun _ => nofun⟩
    simp only [numbers_eq, Expand.flat, List.finRange_succ, List.flatMap_cons, List.flatMap_map] at h ih
    obtain ⟨t, e⟩ := h
    obtain ⟨head, tail⟩ := List.append_inj (List.append_assoc .. ▸ e) (by simp)
    obtain ⟨short, rest⟩ := ih (a := fun s => a s.succ) ⟨t, tail⟩ fun x hx => small x (.tail _ hx)
    refine ⟨Nat.succ_le_succ short, Fin.forall_fin_succ.2 ⟨fun _ => ?_, fun s hs => rest s (by simpa using hs)⟩⟩
    simp [← List.ofFn_injective head, Nat.mod_eq_of_lt (small x (.head _))]

/-- What holds of the records that are skipped and of those that hold a line holds of all. -/
private theorem flatMap_of_lists {ρ n : ℕ} {β : Type} (pos : 0 < ω) (some : 0 < ρ) {F : Cells ρ ω → List β}
    {Z : List ℕ → List β → Prop} (skip : ∀ a, Begins a [0] → F a = []) (line : ∀ a v w, Begins a v → Z v w → F a = w)
    {a : Fin n → Cells ρ ω} {l ws} (lists : Lists ρ ω (flats a) l) (each : List.Forall₂ Z l ws) :
    (List.finRange n).flatMap (fun i => F (a i)) = ws.flatten := by
  have size : 0 < ρ * ω := Nat.mul_pos some pos
  induction n generalizing l ws with
  | zero =>
    generalize e : flats a = u at lists
    cases lists with
    | nil => cases each; rfl
    | skip len | line len => exact absurd (congrArg List.length e) (by simp [flats, len]; omega)
  | succ n ih =>
    have split : flats a = flat (a 0) ++ flats fun i => a i.succ := by
      simp [flats, List.finRange_succ, List.flatMap_map]
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    generalize e : flats a = u at lists
    rw [split] at e
    cases lists with
    | nil => exact absurd (congrArg List.length e) (by simp [length_flat]; omega)
    | skip len zero rest =>
      obtain ⟨rfl, rfl⟩ := List.append_inj e ((length_flat _).trans len.symm)
      rw [skip _ (begins_of_prefix pos zero (by simp)), ih rest each, List.nil_append]
    | line len first small rest =>
      obtain ⟨rfl, rfl⟩ := List.append_inj e ((length_flat _).trans len.symm)
      cases each with | cons one more => rw [line _ _ _ (begins_of_prefix pos first small) one, ih rest more]; rfl

private theorem gate?_of_zero {n : ℕ} (pos : 0 < ω) {o : Cells 4 ω} (zero : o 0 ⟨0, pos⟩ = 0) :
    (orderOf (checked k o)).gate? n = none := by
  have kind : (orderOf (checked k o)).kind = 0 := (kind_checked pos o).elim (·.trans zero) id
  refine dite_eq_right fun ⟨_, g, e⟩ => absurd (kind.symm.trans e) ?_
  cases g <;> decide

private theorem number_cells {ρ : ℕ} {row : List ℕ} (small : ∀ x ∈ row, x < 2 ^ (64 * ω)) (s : Fin ρ) :
    natOfWords (cells ρ ω row s) = row.getD s 0 :=
  (natOfWords_wordsOfNat _).trans (Nat.mod_eq_of_lt (List.getD_of_forall small (Nat.two_pow_pos _) _))

section
variable {n : ℕ} {pos : 0 < ω} {a : Cells (5 + x) ω} {v row : List ℕ}

private theorem matches_iff (begins : Begins a v) (small : ∀ x ∈ row, x < 2 ^ (64 * ω)) (long : 2 ≤ v.length) :
    a ⟨0, by omega⟩ = cells (5 + 1) ω row 0 ∧
    a ⟨1, by omega⟩ = cells (5 + 1) ω row 1 ↔ row.getD 0 0 = v.getD 0 0 ∧ row.getD 1 0 = v.getD 1 0 := by
  rw [← natOfWords_inj, ← natOfWords_inj, number_cells small, number_cells small, begins.2 _ (by simp; omega),
    begins.2 _ (by simp; omega), eq_comm, eq_comm (a := v.getD _ 0)]
  rfl

private theorem Gives.gate? {g : Placed n} (h : Gives v row g) (begins : Begins a v)
    (small : ∀ x ∈ row, x < 2 ^ (64 * ω)) (long : 2 ≤ v.length)
    (same : row.getD 0 0 = v.getD 0 0 ∧ row.getD 1 0 = v.getD 1 0) :
    (orderOf (checked n (emitted pos a (cells (5 + 1) ω row)))).gate? n = some g := by
  have place (j) (hj : j < 3) : natOfWords (picked (3 + x) (cells (5 + 1) ω row ⟨3 + j, Nat.add_lt_add_left hj 3⟩) a) =
      v.getD (2 + row.getD (3 + j) 0) 0 := by
    have inside := (h.inside j hj).1
    have := begins.1
    simp only [picked, number_cells small]
    rw [dite_eq_left (by omega), begins.2 _ inside]
  have order : orderOf (emitted pos a (cells (5 + 1) ω row)) =
      ⟨gateKind g.gate, fun j => v.getD (2 + row.getD (3 + j) 0) 0⟩ := by
    rw [emitted, ite_eq_left ((matches_iff begins small long).2 same)]
    refine congrArg₂ Order.mk ((kind_eq pos _).trans ?_) (funext fun j => ?_)
    · rw [Matrix.cons_val_zero, Function.update_self]
      exact (low_word pos _).trans (congrArg _ h.code)
    · rcases j with ⟨_ | _ | _ | _, hj⟩
      exacts [place 0 hj, place 1 hj, place 2 hj, by omega]
  have valid : (orderOf (emitted pos a (cells (5 + 1) ω row))).Valid n := by
    refine order ▸ ⟨fun j => (h.inside j j.2).2, fun γ kind i j e => ?_⟩
    obtain rfl := gateKind_inj kind
    exact g.distinct (Fin.ext ((h.qubit i).symm.trans (e.trans (h.qubit j))))
  rw [checked, ite_eq_left valid]
  exact Order.gate?_eq valid (order ▸ rfl) (order ▸ h.qubit)

end

private theorem read?_watched {n : ℕ} (pos : 0 < ω) {a : Cells (5 + x) ω} {v : List ℕ} {u : List (Fin n)}
    (begins : Begins a v) (h : Watched v u) : ((orderOf (checked n (watched pos a))).read? n).toList = u := by
  obtain ⟨some, small, named⟩ := h
  have kind : first pos a = .ofNat _ (v.getD 0 0) := by
    rw [← low_word pos, ← begins.2 ⟨0, by omega⟩ some, wordsOfNat_natOfWords, first]
  split at named
  · next five =>
    have order : orderOf (watched pos a) = ⟨7, fun _ => v.getD 2 0⟩ := by
      rw [watched, ite_eq_left (by rw [kind, five]; rfl)]
      refine congrArg₂ Order.mk ((kind_eq pos _).trans (by simp)) (funext fun j => ?_)
      rcases j with ⟨_ | _ | _ | _, hj⟩ <;> first | exact begins.2 _ named.1 | omega
    obtain ⟨i, rfl, e⟩ := List.map_eq_singleton_iff.1 named.2
    have valid : (orderOf (watched pos a)).Valid n := order ▸ (valid_iff _).2 ⟨fun _ => e ▸ i.2, nofun, nofun⟩
    rw [checked, ite_eq_left valid, Order.read?, dite_eq_left ⟨valid, order ▸ rfl⟩]
    exact congrArg (fun i => [i]) (Fin.ext ((congrArg (·.qubit 0) order).trans e.symm))
  · next other =>
    have ne : first pos a ≠ 5 := fun e => other
      ((Nat.mod_eq_of_lt small).symm.trans (congrArg BitVec.toNat (kind.symm.trans e)))
    have zero : (orderOf (checked n (watched pos a))).kind = 0 :=
      (kind_checked pos _).elim (fun e => by rw [e, watched, ite_eq_right ne]) id
    rw [named, Order.read?, dite_eq_right fun e => absurd (zero.symm.trans e.2) (by decide)]
    rfl

private theorem filterMap_rows {β : Type} {tab : List (List ℕ)} (short : tab.length ≤ S) {F : List ℕ → Option β}
    (none : F [] = none) : (List.finRange S).filterMap (fun s : Fin S => F (tab.getD s [])) = tab.filterMap F := by
  induction S generalizing tab with
  | zero => rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 short)]; rfl
  | succ S ih =>
    rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map]
    cases tab with
    | nil => simp [none]
    | cons row tab => rw [List.filterMap_cons, ← ih (Nat.le_of_succ_le_succ short)]; rfl

private theorem flats_asked (q : BitVec (64 * D.total)) : flats (asked D q) = toWords q := by
  rw [← ofFn_words, ← D.records.inv_hom (wordsOfBits D.total q)]
  change _ = cellList (.vec D.N (record D.x D.ω)) (asked D q)
  simp only [cellList_vec _ (.vec ..), cellList_vec_one]
  rfl

/-- If the query lists the lines `l`, the gates are those that the table gives, and the qubits named are measured. -/
theorem circuit_of_lists {tab l : List (List ℕ)} (fit : Expand.Fit (5 + 1) D.ω tab) (short : tab.length ≤ D.S)
    (kinds : ∀ row ∈ tab, row.getD 0 0 ≠ 0) {q : BitVec (64 * D.total)} (lists : Lists (5 + D.x) D.ω (toWords q) l)
    {ws us} (gates : List.Forall₂ (Tabled tab) l ws) (reads : List.Forall₂ Watched l us) :
    D.gates tab q = ws.flatten ∧ D.reads q = us.flatten := by
  have pos := D.number_pos
  rw [← flats_asked] at lists
  let one (a : Cells (5 + D.x) D.ω) row := (orderOf (checked D.q (emitted pos a (cells (5 + 1) D.ω row)))).gate? D.q
  have other {a row} (ne : ¬(a ⟨0, by omega⟩ = cells (5 + 1) D.ω row 0 ∧ a ⟨1, by omega⟩ = cells (5 + 1) D.ω row 1)) :
    one a row = none := gate?_of_zero pos (by rw [emitted, ite_eq_right ne])
  have empty (a) : one a [] = none := gate?_of_zero pos (by unfold emitted; split <;> simp [cells])
  constructor
  · rw [← flatMap_of_lists pos (by omega) (F := fun a => tab.filterMap (one a)) (fun a zero => ?_)
      (fun a v w begins tabled => ?_) lists gates]
    · simp only [Dims.gates, gateOrders, List.ofFn_mul, List.filterMap_flatten, ← filterMap_rows short (empty _),
        List.ofFn_eq_map, List.map_map, List.flatMap_def, Function.comp_def, List.filterMap_map]
      refine congrArg _ (List.map_congr_left fun i _ => List.filterMap_congr fun s _ => ?_)
      have : 0 < D.S := s.pos
      simp [one, Expand.rows, Fin.divNat, Fin.modNat, Nat.mod_eq_of_lt s.2, Nat.add_div_of_dvd_right,
        Nat.div_eq_of_lt s.2, *]
    · refine List.filterMap_eq_nil_iff.2 fun row mem => other fun same => kinds row mem ?_
      exact (number_cells (fit row mem).2 0).symm.trans (same.1 ▸ zero.2 _ Nat.one_pos)
    · obtain ⟨long, given⟩ := tabled
      clear kinds short gates
      induction tab generalizing w with
      | nil => cases given; rfl
      | cons row tab ih =>
        obtain ⟨first, rest⟩ := List.forall_mem_cons.1 fit
        rw [List.filter_cons] at given
        split at given
        · next same =>
          cases given with | cons gives more =>
          rw [List.filterMap_cons_some (f := one a) (gives.gate? begins first.2 long (of_decide_eq_true same)),
            ih rest @other _ more]
        · next ne =>
          rw [List.filterMap_cons_none (other (mt (matches_iff begins first.2 long).1 fun e => ne (decide_eq_true e))),
            ih rest @other _ given]
  · rw [← flatMap_of_lists pos (by omega) (F := fun a => ((orderOf (checked D.q (watched pos a))).read? D.q).toList)
      (fun a zero => read?_watched pos zero ⟨by simp, by simp⟩) (fun a v u => read?_watched pos) lists reads]
    simp [Dims.reads, readOrders, List.ofFn_eq_map, List.filterMap_eq_flatMap_toList, List.flatMap_map]

/-- What the program that writes the table is given, in four rows of `n` bits: the precision `π` in the first and the
length `ω` of a number in the last, in unary. -/
@[expose] def tableInput (n π ω : ℕ) : List Bool :=
  List.ofFn (padTo n (.replicate π true)) ++ List.ofFn (padTo n []) ++ List.ofFn (padTo n []) ++
    List.ofFn (padTo n (.replicate ω true))

end QL.Play
