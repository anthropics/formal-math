/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.MachineToCircuit.Gates.Pool
public import CryptoConsistency.MachineToCircuit.Tableau.Plan

/-! # What a round does

Its gates fit their wires (`fits_round`). From a state that holds a configuration and a bank they lead to the sum of two
such states, one for each reply, and the value of the request is the sum of the values from these (`run_round`). -/

namespace Crypto.Complexity.Tableau.Spec

open ITree Matrix Quantum Stacks Requests Formulas Gates Controlled

variable {S : Spec} {n t W : ℕ} {V : ℕ → Bool} {φ : Ket (S.Nq n)} (ht : t < S.size.eval n)

theorem pool_ne_slot (j : Fin 3) (e) : S.pool n e ≠ S.slot n j := Fin.ne_of_val_ne (show e.1 ≠ _ + _ by omega)

include ht

theorem pool_ne_trash (e) : S.pool n e ≠ S.trash n ht e := Fin.ne_of_val_ne (show e.1 ≠ _ + _ + _ + _ by omega)

/-- The record wire is a classical wire. -/
public theorem record_lt_Nc : S.record n t < S.Nc n := (record_lt ht).trans_le (le_of_add_le_left (S.order n _).2.1.le)

theorem sel_lt_Nc (s : Selector) : ∀ e < S.size.eval n, S.sel n t s e < S.Nc n :=
  fun _ he => (sel_lt s he).trans (record_lt_Nc ht)

theorem fits_select : ∀ f ∈ S.selectGrid.flips n t (S.base n t), Fits (S.base n t) (S.Nc n) f.raw :=
  Plans.Grid.fits_flips reads_select le_rfl ((S.order n t).2.2.1.trans_le (record_lt_Nc ht).le)

theorem fits_next : ∀ f ∈ S.nextGrid.flips n t (S.rows n (t + 1)), Fits (S.base n t) (S.Nc n) f.raw :=
  have := S.order n t
  Plans.Grid.fits_flips reads_next (by unfold rows; omega) ((le_of_add_le_left rows_add.le).trans (base_mono ht))

/-- The gates of a round fit, and write above what came before. -/
public theorem fits_round : ∀ G ∈ gates n t S.round, Fits (S.base n t) (S.Nc n + S.Nq n) G := by
  have low : S.base n t ≤ S.Nc n := base_mono ht.le
  have order := S.order n t
  have move s j := fits_exchange (sel_lt_Nc ht s) (pool_ne_slot j) low
  simp only [gates_round, gates_request ht, Controlled.record, gates_gateRow, List.forall_mem_append,
    List.forall_mem_map, List.forall_mem_flatMap]
  refine ⟨⟨fun f hf => (fits_select ht f hf).mono le_rfl le_self_add, ⟨fun g _ =>
    forall_mem_around (fun _ => move _ _) (List.forall_mem_singleton.2 ?_),
    fits_exchange (sel_lt_Nc ht _) (pool_ne_trash ht) low⟩, fun e _ => ?_⟩,
    fun f hf => (fits_next ht f hf).mono le_rfl le_self_add⟩
  · cases g <;> simp [Fits, Gate.numQubits, List.ofFn_succ, Nq, fresh] <;> omega
  · have := sel_lt (t := t) .measured e.2; have := record_lt_Nc ht
    simp [Fits, Flip.raw, Gate.numQubits, Nq, fresh]; omega

/-! ## The request is carried out -/

variable (le : W ≤ S.size.eval n)
include le

/-- Gates with nothing selected are spent on the slots. -/
theorem run_gateRows_idle {gs : List Gate}
    (h : ∀ g ∈ gs, ∀ j, ∀ e < S.size.eval n, V (S.sel n t (.operand g j) e) = false)
    (idle : Idle W (S.size.eval n) (S.fresh n t) φ) :
    ∃ φ', run (gs.flatMap fun g => gates n t (S.gateRow g)) (held (S.Nc n) V φ) = held (S.Nc n) V φ' ∧
      Idle W (S.size.eval n) (S.fresh n t) φ' ∧ ∀ k, value k W φ' = value k W φ := by
  induction gs generalizing φ with
  | nil => exact ⟨φ, rfl, idle, fun _ => rfl⟩
  | cons g gs ih =>
    obtain ⟨hg, h⟩ := List.forall_mem_cons.1 h
    rw [List.flatMap_cons, run_append, gates_gateRow,
      run_around_idle (S.onSlots n g) fun j _ => run_exchange_none (sel_lt_Nc ht _) (pool_ne_slot _) (hg j)]
    obtain ⟨φ', run, idle', same⟩ := ih h (idle.apply (S.onSlots n g) fun j =>
      .inr ⟨Nat.le_add_right .., (Nat.add_lt_add_left (Fin.isLt _) _).trans_le le_self_add⟩)
    exact ⟨φ', run, idle', fun k => (same k).trans
      (value_apply_off (le.trans (le_add_right le_self_add)) _ fun _ => le_add_right le)⟩

/-- The gate asked for acts on the bank. -/
theorem run_gateRows {g : Gate} {q : Fin g.numQubits → ℕ} (inj : q.Injective) (lt : ∀ j, q j < W)
    (h : ∀ s, ∀ e < S.size.eval n, V (S.sel n t s e) = selects (.gate g q) s e)
    (idle : Idle W (S.size.eval n) (S.fresh n t) φ) :
    ∃ φ', run (Finset.univ.toList.flatMap fun g => gates n t (S.gateRow g)) (held (S.Nc n) V φ) = held (S.Nc n) V φ' ∧
      Idle W (S.size.eval n) (S.fresh n t) φ' ∧ ∀ k, value (.ask (.gate g) q fun _ => k) W φ = value k W φ' := by
  obtain ⟨pre, post, e, before, after⟩ := exists_split (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ g))
  have other g' (ne : g' ≠ g) j e he : V (S.sel n t (.operand g' j) e) = false := (h _ e he).trans (dite_eq_right ne)
  let p : Placed (S.Nq n) := ⟨g, fun j => S.pool n ⟨q j, (lt j).trans_le le⟩, fun _ _ e => inj (congrArg Fin.val e)⟩
  obtain ⟨φ₁, run₁, idle₁, same₁⟩ := run_gateRows_idle ht le (fun g' hg' => other g' (before g' hg')) idle
  obtain ⟨φ₂, run₂, idle₂, same₂⟩ := run_gateRows_idle ht le (fun g' hg' => other g' (after g' hg'))
    (idle₁.apply p fun j => .inl (lt j))
  refine ⟨φ₂, ?_, idle₂, fun k => by rw [← same₁, same₂, ← value_gate (le.trans (le_add_right le_self_add)) p lt]⟩
  rw [e, List.flatMap_append, List.flatMap_cons, run_append, run₁, run_append, gates_gateRow,
    run_around (S.onSlots n g) p.inj (fun _ _ => pool_ne_slot _ _) fun j _ =>
      run_exchange_one (sel_lt_Nc ht _) (pool_ne_slot _) _ fun e he => by simp [h _ e he, selects], run₂]

/-- The state splits by the reply, which is added to the record wire. -/
theorem run_request {ρ : Request ℕ} (fits : ρ.Fits W) (after : ρ.widthAfter W ≤ S.size.eval n)
    (h : ∀ s, ∀ e < S.size.eval n, V (S.sel n t s e) = selects ρ s e) (idle : Idle W (S.size.eval n) (S.fresh n t) φ) :
    ∃ φ' : Bool → Ket (S.Nq n), run (gates n t S.request) (held (S.Nc n) V φ) =
        held (S.Nc n) V (φ' false) + held (S.Nc n) (Flip.xorAt (S.record n t) true V) (φ' true) ∧
      (∀ m, Idle (ρ.widthAfter W) (S.size.eval n) (S.fresh n (t + 1)) (φ' m)) ∧ ∀ k : Bool → _,
        value ((ρ.perform W).bind k) W φ =
          value (k false) (ρ.widthAfter W) (φ' false) + value (k true) (ρ.widthAfter W) (φ' true) := by
  have later : S.fresh n (t + 1) = S.fresh n t + S.size.eval n := (Nat.add_assoc ..).symm
  have room : S.size.eval n ≤ S.Nq n := le_add_right le_self_add
  have keep {ψ} := run_exchange_none (V := V) (φ := ψ) (sel_lt_Nc ht .dropped) (pool_ne_trash ht)
  have skip {ψ} (quiet : ∀ e < S.size.eval n, V (S.sel n t .measured e) = false) := run_record_none (φ := ψ)
    (a := S.pool n) (l := .finRange _) (fun _ => sel_lt .measured) (record_lt_Nc ht) fun e _ => quiet e e.2
  rw [gates_request ht, run_append, run_append]
  cases ρ
  case gate g q =>
    obtain ⟨φ', run, idle', same⟩ := run_gateRows ht le fits.1 fits.2 h idle
    exact ⟨(cond · 0 φ'), by simp [run, keep (h _), skip (h _)],
      Bool.rec (idle'.mono (later ▸ le_self_add)) .zero, fun k => by simpa [value_zero] using! same _⟩
  all_goals obtain ⟨φ', run, idle', same⟩ := run_gateRows_idle ht le (fun _ _ _ => h _) idle; rw [run]
  case none =>
    exact ⟨(cond · 0 φ'), by simp [keep (h _), skip (h _)],
      Bool.rec (idle'.mono (later ▸ le_self_add)) .zero, fun k => by simpa [value_zero] using! (same _).symm⟩
  case meas q =>
    exact ⟨(measP q · *ᵥ φ'), (keep (h _)).symm ▸ run_record_one (fun _ => sel_lt _) (record_lt_Nc ht)
      ⟨q, fits.trans_le le⟩ (h _),
      fun m => (idle'.measure q m).mono (later ▸ le_self_add),
      fun k => (same _).symm.trans (value_measure (le.trans room) fits k)⟩
  case resize w =>
    replace after : w ≤ _ := after
    have wide : W + (w - W) ≤ S.size.eval n := by omega
    rw [run_exchange (sel_lt_Nc ht _) (pool_ne_trash ht), skip (h _)]
    generalize e : List.reverse _ = l
    have mem e' : e' ∈ l ↔ w ≤ e' := by simp [← e, h _ _ e'.2, selects]
    refine ⟨(cond · 0 (permute (swaps (l.map fun e => (S.pool n e, S.trash n ht e))) φ')), by simp,
      Bool.rec (later ▸ idle'.cut (fun _ => rfl) (fun _ => rfl) le (le_add_right le_self_add)
        (e ▸ List.nodup_reverse.2 ((List.nodup_finRange _).filter _)) mem) .zero, fun k => ?_⟩
    simp only [Request.perform, ITree.bind_assoc, bind_map, Request.widthAfter, cond, value_zero, add_zero]
    rw [← same, idle'.value_alloc wide room, value_free (wide.trans room), show W + (w - W) - (W - w) = w by omega,
      value_swaps (after.trans room) (List.forall_mem_map.2 fun e' he => ⟨pool_ne_trash ht e', (mem e').1 he,
        after.trans (le_add_right (le_add_right le_self_add))⟩)]

/-! ## The round -/

/-- One round of the circuit is one round of the machine, reply by reply. -/
public theorem run_round {c : S.M.Config} (low : c.2.HeightLe (S.size.eval n))
    (fits : (StackMachine.request c).Fits W) (holds : S.Holds n t V c) (zero : ZeroFrom (S.base n t) V)
    (idle : Idle W (S.size.eval n) (S.fresh n t) φ) : let ρ := StackMachine.request c
    ∃ (V' : Bool → ℕ → Bool) (φ' : Bool → Ket (S.Nq n)), run (gates n t S.round) (held (S.Nc n) V φ) =
        held (S.Nc n) (V' false) (φ' false) + held (S.Nc n) (V' true) (φ' true) ∧
      (∀ m, V' m (S.record n t) = m ∧ S.Holds n (t + 1) (V' m) (StackMachine.next c m) ∧
        ZeroFrom (S.base n (t + 1)) (V' m) ∧ Idle (ρ.widthAfter W) (S.size.eval n) (S.fresh n (t + 1)) (φ' m)) ∧
      ∀ k : Bool → _, value ((ρ.perform W).bind k) W φ =
        value (k false) (ρ.widthAfter W) (φ' false) + value (k true) (ρ.widthAfter W) (φ' true) := by
  have order := S.order n t
  obtain ⟨frame, selected⟩ := run_select holds low zero
  obtain ⟨φ', request, idle', values⟩ := run_request ht le fits (StackMachine.widthAfter_request_le low le)
    selected idle
  refine ⟨fun m => (S.nextGrid.flips n t (S.rows n (t + 1))).foldl Flip.run (Flip.xorAt (S.record n t) m
    ((S.selectGrid.flips n t (S.base n t)).foldl Flip.run V)), φ', ?_, fun m => ?_, values⟩
  · rw [gates_round, run_append, run_append, run_flips (fits_select ht), request, run_add]
    simp only [run_flips (fits_next ht), Flip.xorAt_false]
  · obtain ⟨recorded, reply⟩ := frame.above.xorAt m
    obtain ⟨outcome, next, above⟩ := run_next
      (holds.congr fun i hi => (recorded.below i (by omega)).trans (frame.below i hi)) low
      (order.2.2.2 ▸ recorded.above)
    rw [reply] at outcome next
    exact ⟨outcome, next, above, idle' m⟩

end Crypto.Complexity.Tableau.Spec
