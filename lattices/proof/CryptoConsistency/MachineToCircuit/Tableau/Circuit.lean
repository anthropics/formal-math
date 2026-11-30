/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Stacks.Machine
public import ConsistencyDefs.Circuits
public import Crypto.World.Close
import CryptoConsistency.MachineToCircuit.Plans.Printer
import CryptoConsistency.MachineToCircuit.Tableau.Round
import Batteries.Data.BitVec.Lemmas

/-! # The circuits of a stack machine

Round by round, the circuit gives an output at least as often as the machine does (`value_le_weight`): the two states
after a round differ on its record wire, which no later gate writes, so they do not interfere. -/

namespace Crypto.Complexity.Tableau

open ITree Crypto.Comp Quantum Stacks StackMachine Requests Formulas Gates Controlled

/-- The first `m` bits of the output of a configuration. -/
@[expose] public def outWord {M : StackMachine} (m : ℕ) (c : M.Config) : BitVec m :=
  .ofFnLE fun i => c.2.out.getD i false

/-- A machine that has put out the bits of a word holds the word. -/
public theorem outWord_final {M : StackMachine} {m : ℕ} (y : BitVec m) : outWord m (M.final (bitList y)) = y :=
  BitVec.eq_of_getElem_eq fun i hi => by simp [outWord, bitList]

namespace Spec

variable {S : Spec} {n t m : ℕ}

/-! ## The output -/

theorem answer_bounds {i : ℕ} (hi : i < S.size.eval n) :
    S.cfgBase n (S.size.eval n) ≤ S.answer n i ∧ S.answer n i < S.Nc n :=
  ⟨le_of_add_le_left (le_of_add_le_left (Plans.Grid.le_wire ..)),
    (Plans.Grid.wire_lt hi _).trans_le (le_of_add_le_left rows_add.le)⟩

theorem fits_deliver : ∀ f ∈ S.deliver n, Gates.Fits 0 (S.Nc n) f.raw ∧
    (target f.raw < S.size.eval n ∨ S.cfgBase n (S.size.eval n) ≤ target f.raw) :=
  List.forall_mem_flatMap.2 fun i hi => by
    have := answer_bounds (List.mem_range.1 hi); have := S.order n (S.size.eval n)
    simp [Gates.Fits, Flip.raw, Gate.numQubits] at hi ⊢; omega

/-- Values are brought from distinct wires `a j` above the wires `j`. -/
theorem run_bring {a : ℕ → ℕ} (inj : a.Injective) {l : List ℕ} (nodup : l.Nodup) {i : ℕ}
    (low : ∀ j ∈ i :: l, ∀ j', j ≠ a j') (V : ℕ → Bool) :
    (l.flatMap fun j => bring j (a j)).foldl Flip.run V i = V (if i ∈ l then a i else i) := by
  induction l generalizing V with
  | nil => rfl
  | cons j l ih =>
    have ⟨hi, hj⟩ : (∀ j', i ≠ a j') ∧ ∀ j', j ≠ a j' := ⟨low _ (by simp), low _ (by simp)⟩
    rw [List.flatMap_cons, List.foldl_append, ih nodup.of_cons (by grind)]
    obtain rfl | ne := eq_or_ne i j
    · simp [Flip.run, Flip.xorAt, nodup.notMem, hi, Bool.xor_left_comm (V i)]
    · by_cases h : i ∈ l <;> simp [Flip.run, Flip.xorAt, h, ne, hi, (hj _).symm, inj.ne ne]

theorem run_deliver (V : ℕ → Bool) {i : ℕ} (hi : i < S.size.eval n) :
    (S.deliver n).foldl Flip.run V i = V (S.answer n i) := by
  refine (run_bring (fun i j => ?_) List.nodup_range (fun j hj j' => ?_) V).trans (by simp [hi])
  · simp [Plans.Grid.wire, (Fintype.card_pos_iff.2 ⟨(.output true : RowBit S.M)⟩).ne']
  · have := S.order n (S.size.eval n)
    have : j < S.size.eval n := by grind
    simp only [Plans.Grid.wire, rows]; omega

/-! ## The rounds -/

variable (S n) in
/-- The gates of `k` rounds from round `t` on, and the output. -/
noncomputable abbrev rest (t k : ℕ) : List RawGate :=
  (List.range' t k).flatMap (gates n · S.round) ++ (S.deliver n).map Flip.raw

/-- These gates fit, and they leave the record wires of earlier rounds alone. -/
theorem fits_rest {k : ℕ} (le : t + k ≤ S.size.eval n) : ∀ G ∈ S.rest n t k,
    Gates.Fits 0 (S.Nc n + S.Nq n) G ∧ ∀ t' < t, target G ≠ S.record n t' := by
  refine List.forall_mem_append.2 ⟨List.forall_mem_flatMap.2 fun i hi G hG => ?_, List.forall_mem_map.2 fun f hf => ?_⟩
  · obtain ⟨low, high⟩ := List.mem_range'_1.1 hi
    have fits := fits_round (high.trans_le le) G hG
    refine ⟨fits.mono (Nat.zero_le _) le_rfl, fun t' lt => ?_⟩
    have := fits.2.2.2; have := S.order n i; have := record_lt (S := S) (n := n) (lt.trans_le low); omega
  · refine ⟨(fits_deliver f hf).1.mono le_rfl le_self_add, fun t' lt => ?_⟩
    have := (fits_deliver f hf).2; have := S.order n t'
    have := record_lt (S := S) (n := n) (lt.trans_le (le_of_add_le_left le)); omega

theorem value_le_weight (hm : m ≤ S.size.eval n) (y : BitVec m) (k : ℕ) {t W V c} {φ : Ket (S.Nq n)}
    (left : t + k = S.size.eval n) (le : W ≤ S.size.eval n) (holds : S.Holds n t V c) (zero : ZeroFrom (S.base n t) V)
    (idle : Idle W (S.size.eval n) (S.fresh n t) φ) :
    value ((rounds (S.size.eval n) k c W).map fun c => if outWord m c = y then 1 else 0) W φ ≤
      weight (·.setWidth m = y) (run (S.rest n t k) (held (S.Nc n) V φ)) := by
  induction k generalizing t W V c φ with
  | zero =>
    obtain rfl : t = S.size.eval n := left
    have low := S.order n (S.size.eval n)
    have same : word m ((S.deliver n).foldl Flip.run V) = outWord m c := by
      refine congrArg BitVec.ofFnLE (funext fun i => ?_)
      have row := holds (1 + i) (by omega) (.output true)
      rw [Plans.Grid.wire_add, Nat.mul_one] at row
      rw [run_deliver V (i.2.trans_le hm), row, rowBit]
      cases e : c.2.out[i.1]? <;> simp [e]; omega
    rw [rounds, map_done, value_done (le.trans (le_add_right le_self_add)), rest, List.range'_zero, List.flatMap_nil,
      List.nil_append, run_flips fun f hf => (fits_deliver f hf).1, weight_held (by unfold Nc; omega), same]
    simp
  | succ k ih =>
    rw [rounds]
    split
    case isFalse => exact value_abort.trans_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    next good =>
    have ht : t < S.size.eval n := by omega
    obtain ⟨V', φ', round, next, values⟩ := run_round ht le good.1 good.2 holds zero idle
    have apart b : Definite (run (S.rest n (t + 1) k) (held (S.Nc n) (V' b) (φ' b))) (S.record n t) b :=
      definite_run (definite_held (record_lt_Nc ht) (next b).1) fun G hG =>
        (fits_rest (by omega) G hG).imp_right (· t t.lt_succ_self)
    have wide := widthAfter_request_le good.1 le
    rw [map_bind, values, rest, List.range'_succ, List.flatMap_cons, List.append_assoc, run_append, round, run_add,
      weight_add (apart false) (apart true)]
    exact add_le_add (ih (by omega) wide (next _).2.1 (next _).2.2.1 (next _).2.2.2)
      (ih (by omega) wide (next _).2.1 (next _).2.2.1 (next _).2.2.2)

theorem exists_gates (n : ℕ) : ∃ ps : List (Placed (S.Nc n + S.Nq n)), ps.map Placed.raw = S.plan.raw n := by
  refine exists_placed (lo := 0) (raw_plan ▸ List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun f hf => ?_, ?_⟩)
  · exact (fits_opening f hf).mono le_rfl (le_add_right (base_mono (Nat.zero_le _)))
  · exact List.range_eq_range' ▸ fun G hG => (fits_rest (Nat.zero_add _).le G hG).1

end Spec

/-- A uniform family follows the machine. Circuit `n` is for inputs of `len.eval n` bits; it has `size.eval n` rounds,
rows and qubits, and gives each output of up to that many bits at least as often as the machine. -/
public theorem exists_circuits (M : StackMachine) (len size : LenExpr) :
    ∃ C, TM2.Uniform C ∧ (∀ n, 0 < (C n).width) ∧ ∀ {n m} {x : List Bool}, x.length = len.eval n →
      m ≤ size.eval n → ∀ y : BitVec m,
        val (close (Empty.rec _) ((rounds (size.eval n) (size.eval n) (M.start x) 0).map fun c =>
          if outWord m c = y then 1 else 0)) (Ket.zero 0) ≤ (C n).outProb x y := by
  let S : Spec := ⟨M, len, size⟩
  choose ps raw using S.exists_gates
  refine ⟨fun n => ⟨_, ps n⟩, S.plan.uniform (fun _ => rfl) fun n => (raw n).symm,
    fun n => Nat.add_pos_right _ (Nat.add_pos_left (Nat.succ_pos _) _), fun {n m x} hx hm y => ?_⟩
  have low := Spec.base_mono (S := S) (n := n) (S.size.eval n).zero_le
  have order := S.order n 0
  obtain ⟨holds, zero⟩ := Spec.run_opening (S := S) hx
  refine (value_start ▸ Spec.value_le_weight hm y _ (Nat.zero_add _) (Nat.zero_le _) holds zero .start).trans_eq ?_
  rw [← run_flips fun f hf => (Spec.fits_opening f hf).mono le_rfl low, ← run_append, Spec.rest, ← List.range_eq_range',
    ← Spec.raw_plan, ← raw, run_raw, ← held_single fun i hi => List.getD_eq_default _ _ (by simp only [S] at *; omega)]
  rfl

end Crypto.Complexity.Tableau
