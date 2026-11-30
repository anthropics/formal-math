/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.OneCircuit.SwapCircuit
public import QL.Machine.Table.Action
import Batteries.Data.BitVec.Lemmas
import Crypto.Probability.Uniform
import QL.Text.Walk.Basic

/-! # An algorithm with fresh and discarded qubits as operations on cells (proof of P01 Lemma 13.1, Step 1)

A classical control acts on a stack of qubits. A qubit gets a cell when an operation first acts on it. The next
operation is found by carrying out the steps of the control up to this point. -/

public section

namespace QL.Deferred

open Crypto hiding qubits
open Crypto.Quantum Matrix Ket Part1 Elem ProgramTable Gates

/-! ## Cells that represent the qubits of an algorithm (proof of Lemma 13.1, Step 2)
An algorithm takes fresh qubits and discards qubits; some of its qubits have a cell. A state of the cells is cut into
slices, one for each content of the other cells; each slice is a state of the qubits of the algorithm. -/

section
variable {ι : Type} {n : ℕ}

/-- The cell `c` represents the qubit `home c`, one of `n` qubits; no qubit has two cells. -/
structure Housing (home : ι → Option ℕ) (n : ℕ) : Prop where
  lt : ∀ {c p}, home c = some p → p < n
  inj : ∀ {c c' p}, home c = some p → home c' = some p → c = c'

/-- The qubits that hold a one have cells. -/
@[expose] def Housed (home : ι → Option ℕ) (x : BitVec n) : Prop := ∀ p, x.getLsbD p → ∃ c, home c = some p

/-- The cells that hold a one represent no qubit. -/
@[expose] def Vacant (home : ι → Option ℕ) (z : ι → Bool) : Prop := ∀ c, z c → home c = none

/-- The content of the cells if the qubits hold `x` and the cells that represent no qubit hold `z`. -/
@[expose]
def assemble (home : ι → Option ℕ) (x : BitVec n) (z : ι → Bool) : ι → Bool := fun c => (home c).elim (z c) x.getLsbD

open Classical in
/-- The part of `Φ` in which the cells that represent no qubit hold `z`, as a state of the qubits; a qubit without a
cell is in the state `|0⟩`. -/
@[expose] noncomputable def slice (home : ι → Option ℕ) (n : ℕ) (Φ : (ι → Bool) → ℂ) (z : ι → Bool) : Ket n :=
  fun x => if Housed home x ∧ Vacant home z then Φ (assemble home x z) else 0

variable {home : ι → Option ℕ} {Φ : (ι → Bool) → ℂ} {z : ι → Bool} {c : ι} {p : ℕ}

private theorem slice_congr {home' : ι → Option ℕ} {n' : ℕ} {x : BitVec n} {x' : BitVec n'} {z' : ι → Bool}
    (housed : Housed home x ↔ Housed home' x') (vacant : Vacant home z ↔ Vacant home' z')
    (same : assemble home x z = assemble home' x' z') : slice home n Φ z x = slice home' n' Φ z' x' := by
  classical exact if_congr (and_congr housed vacant) (congrArg Φ same) rfl

theorem slice_of_not_vacant (h : ¬Vacant home z) : slice home n Φ z = 0 := funext fun _ => by simp [slice, h]

/-- Qubits without cells get cells that are in the state `|0⟩`. -/
theorem slice_of_new {home' : ι → Option ℕ}
    (new : ∀ c, home' c ≠ home c → home c = none ∧ Has Φ c false ∧ ∀ c', home c' ≠ home' c) :
    slice home' n Φ z = slice home n Φ z := by
  funext x
  have zero (c) (ne : home' c ≠ home c) (y : ι → Bool) (one : y c = true) : Φ y = 0 :=
    not_not.1 fun h => by simp [(new c ne).2.1 y h] at one
  by_cases hz : ∃ c, home' c ≠ home c ∧ z c = true
  · obtain ⟨c, ne, one⟩ := hz
    have taken : ¬Vacant home' z := fun h => ne ((h c one).trans (new c ne).1.symm)
    simp [slice, taken, zero c ne (assemble home x z) (by simp [assemble, (new c ne).1, one])]
  by_cases hx : ∃ c p, home' c ≠ home c ∧ home' c = some p ∧ x.getLsbD p = true
  · obtain ⟨c, p, ne, at_p, one⟩ := hx
    have homeless : ¬Housed home x := fun h => (h p one).elim fun c' e => (new c ne).2.2 c' (e.trans at_p.symm)
    simp [slice, homeless, zero c ne (assemble home' x z) (by simp [assemble, at_p, one])]
  refine slice_congr (forall₂_congr fun q one => exists_congr fun c => ?_) (forall₂_congr fun c one => ?_)
    (funext fun c => ?_)
  · grind
  · grind
  · by_cases same : home' c = home c
    · rw [assemble, assemble, same]
    · have blank : z c = false := by grind
      rcases e : home' c with _ | q <;> simp only [assemble, e, (new c same).1, Option.elim, blank]
      grind

/-- Fresh qubits have no cells. -/
theorem extendK_slice (h : Housing home n) (k : ℕ) : extendK n k *ᵥ slice home n Φ z = slice home (n + k) Φ z := by
  funext x
  obtain ⟨x, y, rfl⟩ := exists_glue x
  rw [extendK]
  obtain rfl | ne := eq_or_ne y 0#k
  · have same : (glue x 0#k).getLsbD = x.getLsbD := funext fun q => by
      by_cases lt : q < n <;> simp [getLsbD_glue, lt, BitVec.getLsbD_of_ge, not_lt.1]
    refine (funMatrix_mulVec_apply (fun _ _ e => (glue_inj.1 e).1) _ x).trans (slice_congr ?_ .rfl ?_)
    · rw [Housed, Housed, same]
    · exact funext fun _ => congrArg _ same.symm
  · refine (funMatrix_mulVec_of_ne (fun _ e => ne (glue_inj.1 e).2) _).trans (ite_eq_right fun fits => ne ?_).symm
    refine BitVec.eq_of_getLsbD_eq fun i _ => BitVec.getLsbD_zero ▸ Bool.eq_false_iff.2 fun one => ?_
    obtain ⟨_, housed⟩ := fits.1 (n + i) (by simpa [getLsbD_glue] using one)
    exact (h.lt housed).not_ge (Nat.le_add_right ..)

/-- A measurement of the cell is a measurement of its qubit. -/
theorem measP_slice (hc : home c = some p) (b : Bool) :
    measP p b *ᵥ slice home n Φ z = slice home n (sift (· c) b Φ) z := funext fun x => by
  by_cases e : x.getLsbD p = b <;> simp [measP_mulVec, slice, sift, assemble, hc, e]

variable [Fintype ι] [DecidableEq ι]

/-- A gate on the cells is the gate on their qubits. -/
theorem onWires_slice (h : Housing home n) {k : ℕ} (U : Matrix (BitVec k) (BitVec k) ℂ) {q : Fin k → ℕ} {e : Fin k ↪ ι}
    (he : ∀ j, home (e j) = some (q j)) :
    onWires U q n *ᵥ slice home n Φ z = slice home n ((gateOf U).on e *ᵥ Φ) z := by
  have inj : q.Injective := fun j j' same => e.injective (h.inj (he j) (same ▸ he j'))
  let w (j) : Fin n := ⟨q j, h.lt (he j)⟩
  have winj : w.Injective := fun _ _ same => inj (congrArg Fin.val same)
  funext x
  have at_wire (u j) : (setBits w u x).getLsbD (q j) = u[j] := by
    rw [BitVec.getLsbD_eq_getElem (h.lt (he j))]
    exact getElem_setBits_at winj u x j rfl
  have housed (u) : Housed home (setBits w u x) ↔ Housed home x := forall_congr' fun r => by
    by_cases hr : ∀ j, q j ≠ r
    · rw [getLsbD_setBits_off w u x hr]
    · obtain ⟨j, rfl⟩ : ∃ j, q j = r := by simpa using hr
      simp [show ∃ c, home c = some (q j) from ⟨_, he j⟩]
  have put (u) : assemble home (setBits w u x) z = (qubits e).put (assemble home x z) (bitsEquiv _ u) := by
    refine (extend_eq (fun j => by simp [assemble, he, at_wire]) fun c hc => ?_).symm
    rcases hr : home c with _ | r <;> simp only [assemble, hr, Option.elim]
    exact getLsbD_setBits_off w u x fun j same => hc j (h.inj (he j) (hr.trans (congrArg some same.symm)))
  have get : (bitsEquiv k).symm ((qubits e).get (assemble home x z)) = pick w x := by
    refine (Equiv.symm_apply_eq _).2 (funext fun j => ?_)
    simp [qubits, assemble, he, bitsEquiv, getElem_pick', w, BitVec.getLsbD_eq_getElem (h.lt (he j))]
  rw [onWires_eq U (fun j => h.lt (he j)) inj, onQubits_mulVec_apply winj]
  by_cases fits : Housed home x ∧ Vacant home z
  · simp only [slice, housed, put, fits, QGate.on, Lens.lift_mulVec, and_self, ite_true]
    exact Fintype.sum_equiv (bitsEquiv k) _ _ fun u => by
      simp only [gateOf, submatrix_apply, get, Equiv.symm_apply_apply]
  · simp [slice, housed, fits]

/-- The cells of the qubits from `m` on are given up. -/
@[expose] def below (m : ℕ) (home : ι → Option ℕ) : ι → Option ℕ := fun c => (home c).filter (· < m)

open Classical in
/-- Discarded qubits stay in their cells, which represent no qubit any more. -/
theorem sum_traceK_slice (h : Housing home n) {m : ℕ} (le : m ≤ n) {F : Ket m → ℝ} (zero : F 0 = 0) :
    ∑ z, ∑ y, F (traceK m n y *ᵥ slice home n Φ z) = ∑ z, F (slice (below m home) m Φ z) := by
  let high (z : ι → Bool) : BitVec (n - m) := .ofFnLE fun i => decide (∃ c, home c = some (m + i) ∧ z c)
  let rest (z : ι → Bool) : ι → Bool := fun c => z c && (home c).isNone
  have read (z) {c r} (hc : home c = some r) (ge : ¬r < m) : (high z).getLsbD (r - m) = z c := by
    have lt : r - m < n - m := by have := h.lt hc; omega
    simp only [high, BitVec.getLsbD_ofFnLE, lt, dite_true, show m + (r - m) = r by omega]
    exact Bool.eq_iff_iff.2 (by simpa using ⟨fun ⟨c', e, one⟩ => h.inj e hc ▸ one, fun one => ⟨c, hc, one⟩⟩)
  have housed_high (z r) (one : (high z).getLsbD (r - m)) (ge : ¬r < m) : ∃ c, home c = some r := by
    have lt := BitVec.lt_of_getLsbD one
    simp only [high, BitVec.getLsbD_ofFnLE, lt, dite_true, show m + (r - m) = r by omega, decide_eq_true_eq] at one
    exact one.imp fun _ => And.left
  have part (z) (hz : Vacant (below m home) z) :
      traceK m n (high z) *ᵥ slice home n Φ (rest z) = slice (below m home) m Φ z := by
    funext x
    have vacant : Vacant home (rest z) := fun c hc => by simp_all [rest]
    have housed : Housed home ((glue x (high z)).cast (Nat.add_sub_cancel' le)) ↔ Housed (below m home) x := by
      refine ⟨fun H r one => ?_, fun H r one => ?_⟩
      · have lt := BitVec.lt_of_getLsbD one
        exact (H r (by simp [getLsbD_glue, lt, one])).imp fun c e => by simp [below, e, lt]
      · rw [BitVec.getLsbD_cast, getLsbD_glue] at one
        split at one
        exacts [(H r one).imp fun c e => (Option.filter_eq_some_iff.1 e).1, housed_high z r one ‹_›]
    have same : assemble home ((glue x (high z)).cast (Nat.add_sub_cancel' le)) (rest z) =
        assemble (below m home) x z := by
      funext c
      rcases hc : home c with _ | r
      · simp [assemble, below, rest, hc]
      · by_cases lt : r < m
        · simp [assemble, below, hc, lt, getLsbD_glue, Option.filter]
        · simp [assemble, below, hc, lt, getLsbD_glue, read z hc lt, Option.filter]
    rw [traceK_eq le, conjTranspose_funMatrix_mulVec]
    exact slice_congr housed (iff_of_true vacant hz) same
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter_of_ne (p := Vacant (below m home))
    fun z _ ne => not_not.1 fun hz => ne (by rw [slice_of_not_vacant hz, zero])]
  symm
  refine Finset.sum_of_injOn (fun z => (rest z, high z)) (fun z hz z' hz' same => funext fun c => ?_) (by simp)
    (fun ⟨z, y⟩ _ out => ?_) fun z hz => by rw [part z (by simpa using hz)]
  · obtain ⟨same_rest, same_high⟩ := Prod.ext_iff.1 same
    rcases hc : home c with _ | r
    · simpa [rest, hc] using congrFun same_rest c
    · by_cases lt : r < m
      · have blank (z) (hz : Vacant (below m home) z) : z c = false :=
          Bool.eq_false_iff.2 fun one => by simpa [below, hc, lt, Option.filter] using hz c one
        rw [blank z (by simpa using hz), blank z' (by simpa using hz')]
      · rw [← read z hc lt, ← read z' hc lt, show high z = high z' from same_high]
  · refine (congrArg F (funext fun x => ?_)).trans zero
    rw [traceK_eq le, conjTranspose_funMatrix_mulVec]
    refine ite_eq_right fun ⟨housed, vacant⟩ => out ?_
    let whole (c) : Bool := (home c).elim (z c) fun r => if r < m then false else y.getLsbD (r - m)
    refine ⟨whole, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun c one => ?_⟩, Prod.ext (funext fun c => ?_) ?_⟩
    · rcases hc : home c with _ | r <;> simp_all [whole, below]
    · rcases hc : home c with _ | r
      · simp [rest, whole, hc]
      · have blank : z c = false := Bool.eq_false_iff.2 fun one => by simpa [hc] using vacant c one
        simp [rest, hc, blank]
    · refine BitVec.eq_of_getLsbD_eq fun i hi => Bool.eq_iff_iff.2 ⟨fun one => ?_, fun one => ?_⟩
      · obtain ⟨c, hc⟩ := housed_high whole (m + i) (by simpa using one) (by omega)
        simpa [whole, hc] using (read whole hc (by omega)).symm.trans (by simpa using one)
      · obtain ⟨c, hc⟩ := housed (m + i) (by simpa [getLsbD_glue] using one)
        simpa [whole, hc, one] using read whole hc (by omega)

/-- The slices have the squared norm of the state. -/
theorem sum_nsq_slice (h : Housing home n) : ∑ z, nsq (slice home n Φ z) = nsq Φ := by
  have all := sum_traceK_slice (Φ := Φ) h n.zero_le (F := nsq) nsq_zero
  have none : below 0 home = fun _ => none := funext fun c => by simp [below]
  simp only [nsq_traceK_sum n.zero_le, none] at all
  rw [all, nsq]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [nsq, slice, Housed, Vacant, show ∀ x : BitVec 0, assemble (fun _ => .none) x z = z from fun _ => rfl]

/-- At the beginning no qubit has a cell. -/
theorem sum_slice_start {F : Ket n → ℝ} (zero : F 0 = 0) :
    ∑ z : ι → Bool, F (slice (fun _ => none) n (ket fun _ => false) z) = F (Ket.zero n) := by
  rw [Finset.sum_eq_single (fun _ => false) (fun z _ ne => ?_) (by simp)]
  · refine congrArg F (funext fun x => ?_)
    have housed : Housed (fun _ : ι => none) x ↔ x = 0 :=
      ⟨fun H => BitVec.eq_of_getLsbD_eq fun i _ => by simpa using H i, fun e p => by simp [e]⟩
    simp [slice, housed, Vacant, Pi.single_apply, funext_iff, assemble]
  · refine (congrArg F (funext fun x => ?_)).trans zero
    simp [slice, show assemble (fun _ => none) x z = z from rfl, ne]

end

/-! ## The next operation is computed from the record -/

section
variable {𝒢 : Set QGate} {κ S X M : Type} [Fintype κ] [DecidableEq κ] [AddCommMonoid M]

private theorem rounds_cons {next : List Bool → Option (Elem 𝒢 κ)} {F : List Bool → _ → M} (r b l) :
    rounds next F r (b :: l) = rounds (fun l => next (b :: l)) (fun l => F (b :: l)) r l := by
  induction r generalizing l with
  | zero => rfl
  | succ r ih => simp only [rounds, List.cons_append, ih]

variable (op : S → Option X) (next : S → Bool → S)

/-- One step of the control, the outcomes being read from the record. The flag says that the record is used up and an
operation is due. -/
@[expose] def feed (p : S × List Bool × Bool) : S × List Bool × Bool :=
  if (op p.1).isNone then (next p.1 false, p.2.1, false) else
    if p.2.1 = [] then (p.1, [], true) else (next p.1 (p.2.1.headD false), p.2.1.tail, false)

/-- The control after at most `k` steps from `s` with the record `l`. -/
@[expose] def replay (k : ℕ) (s : S) (l : List Bool) : S × List Bool × Bool := (feed op next)^[k] (s, l, false)

/-- The next operation; there is none if the control has been stopped. -/
@[expose] def due (p : S × List Bool × Bool) : Option X := if p.2.2 then op p.1 else none

section
variable {op next} {k : ℕ} {s : S}

theorem replay_skip (e : op s = none) (l) : replay op next (k + 1) s l = replay op next k (next s false) l := by
  simp [replay, feed, e]

theorem replay_wait {x} (e : op s = some x) : replay op next (k + 1) s [] = (s, [], true) := by
  rw [replay, Function.iterate_succ_apply, show feed op next (s, [], false) = (s, [], true) by simp [feed, e]]
  exact Function.iterate_fixed (by simp [feed, e]) k

theorem replay_read {x} (e : op s = some x) (b l) :
    replay op next (k + 1) s (b :: l) = replay op next k (next s b) l := by
  simp [replay, feed, e]

end

variable (elem : X → Option (Elem 𝒢 κ)) (F : S → ((κ → Bool) → ℂ) → M)

/-- `k` steps of the control, the operations being carried out: the sum of `F` over the states of the control and of the
qubits at the end. -/
@[expose] noncomputable def walk : ℕ → S → ((κ → Bool) → ℂ) → M
  | 0, s => F s
  | k + 1, s => perform ((op s).bind elem) fun b => walk k (next s b)

/-- Proof of 13.1, Step 1: the input and the outcomes of the preceding measurements determine the next operation. -/
theorem rounds_replay {k r : ℕ} (le : k ≤ r) (s : S) :
    rounds (fun l => (due op (replay op next k s l)).bind elem) (fun l => F (replay op next k s l).1) r [] =
      walk op next elem F k s := by
  induction k generalizing r s with
  | zero =>
    have idle (l) : rounds (𝒢 := 𝒢) (fun _ => none) (fun _ => F s) r l = F s := by
      induction r generalizing l with
      | zero => rfl
      | succ r ih => exact ih zero_le _
    exact idle []
  | succ k ih =>
    rcases e : op s with _ | x
    · simp only [replay_skip e, ih (Nat.le_of_succ_le le), walk, e]
      rfl
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt le)
      simp only [rounds, walk, replay_wait e, List.nil_append, rounds_cons, replay_read e,
        ih (Nat.le_of_succ_le_succ le)]
      rfl

end

/-! ## Qubits get cells -/

section
variable {cells : List (Option ℕ)} {qs : List ℕ}

@[simp] theorem house_nil : house cells [] = cells := List.append_nil _

theorem idxOf_house_lt {q} (hq : q ∈ qs) : (house cells qs).idxOf (some q) < (house cells qs).length :=
  List.idxOf_lt_length_of_mem (by by_cases some q ∈ cells <;> simp [house, *])

theorem length_house : (house cells qs).length ≤ cells.length + qs.length := by
  simpa [house] using (List.length_filter_le ..).trans_eq (List.length_map _)

/-- Distinct qubits have distinct cells. -/
theorem fits_house {k N : ℕ} (length : qs.length = k) (nodup : qs.Nodup) (room : (house cells qs).length ≤ N) :
    let l := qs.map ((house cells qs).idxOf <| some ·)
    l.length = k ∧ l.Nodup ∧ ∀ c ∈ l, c < N :=
  ⟨by simpa, nodup.map_on fun _ ha _ _ e => Option.some.inj
    ((List.idxOf_inj (List.idxOf_lt_length_iff.1 (idxOf_house_lt ha))).1 e),
    List.forall_mem_map.2 fun _ ha => (idxOf_house_lt ha).trans_le room⟩

end

/-! ## A control that acts on a stack of qubits -/

variable {G σ : Type} [Gates G]

/-- A classical control with the states `σ` and gates from `G`. -/
structure Driver (G σ : Type) : Type where
  /-- what the next step does to the qubits -/
  action : σ → Option (Action G)
  /-- the next state, given the outcome if the step is a measurement -/
  next : σ → Bool → σ

/-- The state of the control, the number of its qubits, and for each cell in use the qubit that it represents. -/
structure Held (σ : Type) : Type where
  state : σ
  top : ℕ
  cells : List (Option ℕ)
  deriving Enc

namespace Driver

variable (D : Driver G σ) (h : Held σ)

/-- The next operation, on the qubits of the control. -/
@[expose] def order : Option (Order G) :=
  match D.action h.state with
  | some (.gate g qs) =>
    let l := List.ofFn fun j : Fin (arity g) => qs.getD j 0
    if l.Nodup ∧ ∀ q ∈ l, q < h.top then some (.inl (g, l)) else none
  | some (.measure q) => if q < h.top then some (.inr q) else none
  | _ => none

/-- The cells after the qubits of the next operation have got cells. -/
@[expose] def housed : List (Option ℕ) := house h.cells ((D.order h).elim [] (Sum.elim (·.2) ([·])))

/-- The next operation, on the cells. -/
@[expose] def cellOrder : Option (Order G) :=
  (D.order h).map (Sum.map (fun x => (x.1, x.2.map fun q => (D.housed h).idxOf (some q))) fun q =>
    (D.housed h).idxOf (some q))

/-- One step, with the outcome `b`. -/
@[expose] def cellNext (b : Bool) : Held σ :=
  match D.action h.state with
  | some (.alloc k) => ⟨D.next h.state b, h.top + k, h.cells⟩
  | some (.free k) => ⟨D.next h.state b, h.top - k, h.cells.map (·.filter (· < h.top - k))⟩
  | _ => ⟨D.next h.state b, h.top, D.housed h⟩

variable [Matrices G]

open Classical in
/-- The probability of a `good` state after `k` steps, times the squared norm of the state `ψ` of the qubits. -/
@[expose] noncomputable def weight (good : σ → Prop) : ℕ → σ → {n : ℕ} → Ket n → ℝ
  | 0, s, _, ψ => if good s then nsq ψ else 0
  | k + 1, s, n, ψ =>
    match D.action s with
    | none => weight good k (D.next s false) ψ
    | some (.gate g qs) => weight good k (D.next s false) (onWires (Matrices.mat g) (qs.getD · 0) n *ᵥ ψ)
    | some (.measure q) => ∑ b, weight good k (D.next s b) (measP q b *ᵥ ψ)
    | some (.alloc m) => weight good k (D.next s false) (extendK n m *ᵥ ψ)
    | some (.free m) => ∑ z, weight good k (D.next s false) (traceK (n - m) n z *ᵥ ψ)

variable {good : σ → Prop} {k n : ℕ} {s : σ}

theorem weight_smul (c : ℂ) (ψ : Ket n) : D.weight good k s (c • ψ) = ‖c‖ ^ 2 * D.weight good k s ψ := by
  induction k generalizing s n with
  | zero => simp [weight, nsq_smul]
  | succ k ih =>
    unfold weight
    split <;> simp only [mulVec_smul, ih, Finset.mul_sum]

theorem weight_nonneg (ψ : Ket n) : 0 ≤ D.weight good k s ψ := by
  induction k generalizing s n with
  | zero => classical exact ite_nonneg (nsq_nonneg ψ) le_rfl
  | succ k ih =>
    unfold weight
    split <;> first | exact ih _ | exact Finset.sum_nonneg fun _ _ => ih _

theorem weight_mono {good' : σ → Prop} (h : ∀ s, good s → good' s) (ψ : Ket n) :
    D.weight good k s ψ ≤ D.weight good' k s ψ := by
  induction k generalizing s n with
  | zero => by_cases end_good : good s <;> simp [weight, end_good, h s, ite_nonneg, nsq_nonneg]
  | succ k ih =>
    unfold weight
    split <;> first | exact ih _ | exact Finset.sum_le_sum fun _ _ => ih _

theorem weight_zero : D.weight good k s (0 : Ket n) = 0 := by simpa using D.weight_smul 0 (0 : Ket n)

variable {D} in
theorem weight_true [Lawful G] (ψ : Ket n) : D.weight (fun _ => True) k s ψ = nsq ψ := by
  induction k generalizing s n with
  | zero => simp [weight]
  | succ k ih =>
    unfold weight
    split <;> simp only [ih]
    exacts [nsq_mulVec_of_isometry _ (onWires_unitary (Lawful.unitary _).1 _) _, nsq_measP_sum ..,
      nsq_extendK_mulVec ..,
      nsq_traceK_sum (Nat.sub_le ..) _]

/-- The weights of an event and of its complement add up to the squared norm of the state. -/
theorem weight_add_weight_not [Lawful G] (ψ : Ket n) : D.weight good k s ψ + D.weight (¬good ·) k s ψ = nsq ψ := by
  rw [← weight_true (D := D) (k := k) (s := s)]
  induction k generalizing s n with
  | zero => by_cases end_good : good s <;> simp [weight, end_good]
  | succ k ih =>
    unfold weight
    split <;> simp only [← Finset.sum_add_distrib, ih]

end Driver

variable [Matrices G]

/-! ## The cells represent the qubits -/

variable {N K k : ℕ} {Φ : (Fin N → Bool) → ℂ} {top : ℕ} {cells : List (Option ℕ)}

/-- The qubit that a cell represents. -/
abbrev home (N : ℕ) (cells : List (Option ℕ)) (c : Fin N) : Option ℕ := cells.getD c none

/-- The cells in use represent distinct qubits, the others are fresh, and `room` of them are left. -/
structure Sound (Φ : (Fin N → Bool) → ℂ) (top : ℕ) (cells : List (Option ℕ)) (room : ℕ) : Prop where
  lt : ∀ p, some p ∈ cells → p < top
  apart : cells.Pairwise fun a b => a = b → a = none
  room : cells.length + room ≤ N
  fresh : ∀ c : Fin N, cells.length ≤ c → Has Φ c false

private theorem Sound.housing {room} (h : Sound Φ top cells room) : Housing (home N cells) top := by
  have entry {c : Fin N} {p} (e : home N cells c = some p) : ∃ lt : c.1 < cells.length, cells[c.1] = some p := by
    rcases lt_or_ge c.1 cells.length with lt | ge
    exacts [⟨lt, by simpa [lt] using e⟩, by simp [ge] at e]
  refine ⟨fun e => have ⟨_, e⟩ := entry e; h.lt _ (e ▸ List.getElem_mem _), fun {c c' p} e e' => ?_⟩
  obtain ⟨⟨lt, e⟩, lt', e'⟩ := And.intro (entry e) (entry e')
  have apart := List.pairwise_iff_getElem.1 h.apart
  rcases lt_trichotomy c.1 c'.1 with before | same | after
  · simpa [e, e'] using apart _ _ lt lt' before
  · exact Fin.ext same
  · simpa [e, e'] using apart _ _ lt' lt after

/-- The qubits `l` get cells. -/
private theorem Sound.house (h : Sound Φ top cells (K * (k + 1))) {l : List ℕ} (nodup : l.Nodup) (lt : ∀ q ∈ l, q < top)
    (short : l.length ≤ K) : Sound Φ top (house cells l) (K * k) ∧
      ∀ z, slice (home N (house cells l)) top Φ z = slice (home N cells) top Φ z := by
  have more := length_house (cells := cells) (qs := l)
  generalize e : Deferred.house cells l = cells' at more
  replace e : cells' = cells ++ (l.map some).filter (· ∉ cells) := e.symm
  refine ⟨⟨fun p hp => ?_, ?_, ?_, fun c le => h.fresh c (le_trans (by simp [e]) le)⟩,
    fun z => slice_of_new fun c ne => ?_⟩
  · obtain old | new := List.mem_append.1 (e ▸ hp)
    exacts [h.lt p old, lt p (by simpa using List.mem_of_mem_filter new)]
  · refine e ▸ List.pairwise_append.2
      ⟨h.apart, ((nodup.map (Option.some_injective _)).filter _).imp fun ne e => absurd e ne, ?_⟩
    rintro a old _ new rfl
    simp [old] at new
  · have := h.room
    rw [mul_add_one] at this
    omega
  · have ge : cells.length ≤ c := not_lt.1 fun lt => ne (by simp [e, List.getElem?_append_left lt])
    have old : home N cells c = none := by simp [ge]
    refine ⟨old, h.fresh c ge, fun c' same => ?_⟩
    obtain ⟨q, new⟩ := Option.ne_none_iff_exists'.1 (old ▸ ne)
    have unused : some q ∉ cells := by
      rw [home, e, List.getD_eq_getElem?_getD, List.getElem?_append_right ge, Option.getD_eq_iff] at new
      simpa using (List.mem_filter.1 (List.mem_of_getElem? (new.resolve_right (by simp)))).2
    rw [new, home, List.getD_eq_getElem?_getD, Option.getD_eq_iff] at same
    exact unused (List.mem_of_getElem? (same.resolve_right (by simp)))

private theorem Sound.less (h : Sound Φ top cells (K * (k + 1))) : Sound Φ top cells (K * k) :=
  { h with room := le_trans (by gcongr; omega) h.room }

/-- An operation on cells in use leaves the other cells fresh. -/
private theorem Sound.mulVec {room} (h : Sound Φ top cells room) {g : QGate} {e : Fin g.k ↪ Fin N}
    (used : ∀ j, (e j).1 < cells.length) : Sound (g.on e *ᵥ Φ) top cells room :=
  { h with fresh := fun c le => (h.fresh c le).mulVec (controls_lift_of_ne _ fun j same => (same ▸ used j).not_ge le) }

namespace Driver

variable (D : Driver G σ) {good : σ → Prop} (pos : 1 ≤ K) (arity_le : ∀ g : G, arity g ≤ K)

open Classical in
/-- The probability of a `good` state after `k` steps on `N` cells, times the squared norm of the state. -/
noncomputable abbrev cellWeight (good : σ → Prop) (N k : ℕ) : Held σ → ((Fin N → Bool) → ℂ) → ℝ :=
  walk D.cellOrder D.cellNext (Order.elem N) (fun h ψ => if good h.state then nsq ψ else 0) k

/-- The statement of `cellWeight_eq` for `k` steps. -/
@[expose] def Represents (good : σ → Prop) (N K k : ℕ) : Prop :=
  ∀ (h : Held σ) (Φ : (Fin N → Bool) → ℂ), Sound Φ h.top h.cells (K * k) →
    D.cellWeight good N k h Φ = ∑ z, D.weight good k h.state (slice (home N h.cells) h.top Φ z)

variable {D}

section
variable (ih : D.Represents good N K k) {h : Held σ} (sound : Sound Φ h.top h.cells (K * (k + 1)))
include ih

/-- A step without an operation on cells. -/
private theorem pr_idle (idle : D.order h = none) {top cells}
    (next : D.cellNext h false = ⟨D.next h.state false, top, cells⟩) (sound' : Sound Φ top cells (K * k)) :
    D.cellWeight good N (k + 1) h Φ = ∑ z, D.weight good k (D.next h.state false) (slice (home N cells) top Φ z) := by
  rw [cellWeight, walk, cellOrder, idle, Option.map_none, Option.bind_none, perform, next]
  exact ih _ Φ sound'

include sound arity_le in
private theorem pr_gate {g qs} (act : D.action h.state = some (.gate g qs)) :
    D.cellWeight good N (k + 1) h Φ = ∑ z, D.weight good k
      (D.next h.state false) (onWires (Matrices.mat g) (qs.getD · 0) h.top *ᵥ slice (home N h.cells) h.top Φ z) := by
  let l := List.ofFn fun j : Fin (arity g) => qs.getD j 0
  by_cases valid : l.Nodup ∧ ∀ q ∈ l, q < h.top
  · have order : D.order h = some (.inl (g, l)) := by simp only [Driver.order, act]; exact ite_eq_left valid
    have housed : D.housed h = house h.cells l := by rw [Driver.housed, order]; rfl
    obtain ⟨sound', same⟩ := sound.house valid.1 valid.2 (by simpa [l] using arity_le g)
    have fits := fits_house (qs := l) List.length_ofFn valid.1 (le_of_add_le_left sound'.room)
    have cell (j : Fin (arity g)) := idxOf_house_lt (cells := h.cells) (qs := l) (List.mem_ofFn.2 ⟨j, rfl⟩)
    simp only [walk, cellOrder, order, housed, Option.map_some, Sum.map_inl, Option.bind_some, Order.elem,
      dite_eq_left fits, perform, cellNext, act]
    refine (ih _ _ (sound'.mulVec fun j => by simpa [l] using cell j)).trans (Finset.sum_congr rfl fun z _ => ?_)
    rw [← same]
    exact congrArg _ (onWires_slice sound'.housing _ fun j => (congrArg ((house h.cells l).getD · none)
      (by simp [l]; rfl)).trans ((List.getD_eq_getElem _ _ (cell j)).trans (List.getElem_idxOf _))).symm
  · have idle : D.order h = none := by simp only [Driver.order, act]; exact ite_eq_right valid
    have off : onWires (Matrices.mat g) (fun j => qs.getD j 0) h.top = 1 :=
      dite_eq_right fun on => valid ⟨List.nodup_ofFn.2 on.2, List.forall_mem_ofFn_iff.2 on.1⟩
    simp only [off, one_mulVec]
    exact pr_idle ih idle (by simp [cellNext, act, housed, idle]) sound.less

include sound pos in
private theorem pr_measure {q} (act : D.action h.state = some (.measure q)) :
    D.cellWeight good N (k + 1) h Φ =
      ∑ z, ∑ b, D.weight good k (D.next h.state b) (measP q b *ᵥ slice (home N h.cells) h.top Φ z) := by
  by_cases valid : q < h.top
  · have order : D.order h = some (.inr q) := by simp [Driver.order, act, valid]
    have housed : D.housed h = house h.cells [q] := by rw [Driver.housed, order]; rfl
    obtain ⟨sound', same⟩ := sound.house (l := [q]) (by simp) (by simpa) pos
    have used := idxOf_house_lt (cells := h.cells) (List.mem_singleton_self q)
    have inside := used.trans_le (le_of_add_le_left sound'.room)
    simp only [walk, cellOrder, order, housed, Option.map_some, Sum.map_inr, Option.bind_some, Order.elem,
      dite_eq_left inside, perform, cellNext, act]
    simp only [← same, measP_slice (home := home N (house h.cells [q])) (c := ⟨_, inside⟩) (p := q) (by simp [used])]
    exact (Finset.sum_congr rfl fun b _ =>
      ih ⟨_, _, _⟩ _ { sound' with fresh := fun c' le => (sound'.fresh c' le).sifted _ b }).trans Finset.sum_comm
  · have idle : D.order h = none := by simp [Driver.order, act, valid]
    have reads_zero (b) : measP (W := h.top) q b = if b then 0 else 1 := by
      cases b <;> simp [measP, BitVec.getLsbD_of_ge _ _ (not_lt.1 valid)]
    simp only [reads_zero, Fintype.sum_bool, ite_true, zero_mulVec, weight_zero, zero_add, Bool.false_eq_true,
      ite_false, one_mulVec]
    exact pr_idle ih idle (by simp [cellNext, act, housed, idle]) sound.less

end

include pos arity_le

private theorem represents (k : ℕ) : D.Represents good N K k := by
  induction k with
  | zero =>
    intro h Φ sound
    by_cases end_good : good h.state <;> simp [walk, weight, end_good, sum_nsq_slice sound.housing]
  | succ k ih =>
    intro h Φ sound
    rcases act : D.action h.state with _ | ⟨g, qs⟩ | q | m | m <;> simp only [weight, act]
    · have idle : D.order h = none := by simp [order, act]
      exact pr_idle ih idle (by simp [cellNext, act, housed, idle]) sound.less
    · exact pr_gate arity_le ih sound act
    · exact pr_measure pos ih sound act
    · simp only [extendK_slice sound.housing]
      exact pr_idle ih (by simp [order, act]) (by simp [cellNext, act])
        { sound.less with lt := fun p hp => (sound.lt p hp).trans_le (Nat.le_add_right ..) }
    · have given_up : below (h.top - m) (home N h.cells) = home N (h.cells.map (·.filter (· < h.top - m))) :=
        funext fun c => by cases e : h.cells[c.1]? <;> simp [below, e]
      rw [sum_traceK_slice sound.housing (Nat.sub_le ..) D.weight_zero, given_up]
      refine pr_idle ih (by simp [order, act]) (by simp [cellNext, act])
        ⟨fun p hp => ?_, List.pairwise_map.2 (sound.apart.imp fun {a b} apart same => ?_),
          by simpa using sound.less.room, by simpa using sound.fresh⟩
      · obtain ⟨_, -, e⟩ := List.mem_map.1 hp
        simpa using (Option.filter_eq_some_iff.1 e).2
      · cases a <;> cases b <;> grind [Option.filter]

/-- Proof of 13.1, Step 2: `K k` cells represent the qubits of a control that makes `k` steps with gates on at most `K`
qubits. The control starts with `w` qubits. -/
theorem cellWeight_eq (s : σ) (w : ℕ) :
    D.cellWeight good (K * k) k ⟨s, w, []⟩ (ket fun _ => false) = D.weight good k s (Ket.zero w) := by
  rw [represents pos arity_le k _ _ ⟨by simp, .nil, by simp, fun c _ => has_ket (fun _ => false) c⟩,
    ← sum_slice_start (ι := Fin (K * k)) D.weight_zero]
  rfl

end Driver

end QL.Deferred
