/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.OneCircuit.SwapCircuit
import QL.Comb.List.Blocks

/-! # The circuit of a plan has the printed form (proof of P01 Lemma 13.1, Step 2) -/

public section

namespace QL.Deferred

open Crypto hiding qubits
open Matrix Gates Qubit
open Part1 hiding fresh

variable {G : Type} [Gates G] {β n m : ℕ}

/-! ## The text of the circuit -/

section
variable (x cnot ccx : G)

/-- NOT, controlled-NOT and Toffoli gates. -/
@[expose] def flipped (l : List Flip) : List (Order G Qubit) :=
  l.map fun f => .inl ([x, cnot].getD f.1.length ccx, f.1 ++ [f.2])

/-- The orders `l` between controlled swaps and the swaps back. -/
@[expose] def swapped (L : List (Qubit × Qubit × Qubit)) (l : List (Order G Qubit)) : List (Order G Qubit) :=
  let gates (L : List (Qubit × Qubit × Qubit)) : List (Order G Qubit) := L.flatMap fun z =>
    [.inl (cnot, [z.2.2, z.2.1]), .inl (ccx, [z.1, z.2.1, z.2.2]), .inl (cnot, [z.2.2, z.2.1])]
  gates L ++ (l ++ gates L.reverse)

/-- The orders of the circuit; they name the gates. -/
@[expose] def Sketch.text (P : Sketch G β n m) : List (Order G Qubit) :=
  (List.range P.N).flatMap (fun r => flipped x cnot ccx (P.compute r) ++ (P.γ.zipIdx.flatMap (fun g => swapped cnot ccx
      ((List.range (arity g.1) ×ˢ List.range n).map fun z => (fresh r (P.δ g.2 z.1 z.2), cell z.2, pos r g.2 z.1))
      [.inl (g.1, (List.range (arity g.1)).map (pos r g.2))]) ++
    swapped cnot ccx ((List.range n).map fun i => (fresh r (P.δ' i), cell i, spot r))
      [.inl (cnot, [spot r, outcome r]), .inr (outcome r)])) ++ flipped x cnot ccx P.finish

omit [Gates G] in
/-- A controlled swap and the swap back are six gates. -/
private theorem length_swapped (L l) : (swapped cnot ccx L l).length = 6 * L.length + l.length := by
  simp [swapped, List.length_flatMap]
  omega

/-- Proof of 13.1, Step 2: the number of elementary operations, if a reversible computation has at most `B` gates. -/
theorem Plan.length_text (P : Plan G β n m) {B : ℕ} (compute : ∀ r, (P.compute r).length ≤ B)
    (finish : P.finish.length ≤ B) :
    (P.text x cnot ccx).length ≤ P.N * (B + (P.γ.length * (6 * (P.K * n) + 1) + (6 * n + 2))) + B := by
  rw [Sketch.text, List.length_append, flipped, List.length_map]
  refine Nat.add_le_add ((List.length_flatMap_le_mul fun r _ => ?_).trans_eq (by rw [List.length_range])) finish
  simp only [List.length_append, flipped, length_swapped, List.length_map, List.length_range, List.length_cons,
    List.length_nil]
  refine Nat.add_le_add (compute r) (Nat.add_le_add_right
    ((List.length_flatMap_le_mul fun g _ => ?_).trans_eq (by rw [List.length_zipIdx])) _)
  simp only [length_swapped, List.length_map, List.length_product, List.length_range, List.length_singleton]
  gcongr
  exact P.arity_le _

end

variable [Matrices G]

/-- The order with the operator in the place of the gate. -/
@[expose] def Order.operation {ι : Type} : Order G ι → Operator × List ι ⊕ ι :=
  Sum.map (Prod.map (fun g => ⟨_, Matrices.mat g⟩) id) id

omit [Matrices G] in
/-- The order names as many distinct cells below `N` as it needs. -/
@[expose] def Order.valid (N : ℕ) : Order G → Bool :=
  Sum.elim (fun x => x.2.length = arity x.1 ∧ x.2.Nodup ∧ ∀ c ∈ x.2, c < N) (· < N)

/-- A valid order is an operation on the cells, and no other order is. -/
theorem Order.map_elem (N : ℕ) (o : Option (Order G)) :
    (o.bind (elem N)).map Deferred.operation = (o.filter (valid N)).map operation := by
  obtain _ | ⟨g, l⟩ | c := o
  · rfl
  · by_cases fits : l.length = arity g ∧ l.Nodup ∧ ∀ c ∈ l, c < N
    · simp only [Option.bind_some, elem, dite_eq_left fits, Option.filter, valid, Sum.elim_inl, decide_eq_true fits,
        ite_true, Option.map_some, Deferred.operation, operator_gateOf]
      exact congrArg (fun l => some (Sum.inl (_, l)))
        (List.ext_getElem (List.length_ofFn.trans fits.1.symm) fun _ _ _ => List.getElem_ofFn _)
    · simp [elem, valid, fits, Option.filter]
  · by_cases fits : c < N <;> simp [elem, valid, fits, Option.filter, Deferred.operation, operation]

/-- These are the NOT, controlled-NOT and Toffoli gates. -/
structure Basic (x cnot ccx : G) : Prop where
  not_eq : gateOf (Matrices.mat x) = .not
  cnot_eq : gateOf (Matrices.mat cnot) = .cnot
  toffoli_eq : gateOf (Matrices.mat ccx) = .toffoli

theorem Basic.reversible {x cnot ccx : G} (B : Basic x cnot ccx) : QGate.reversible ⊆ gateSet G := by
  rintro _ (rfl | rfl | rfl)
  exacts [⟨_, B.not_eq⟩, ⟨_, B.cnot_eq⟩, ⟨_, B.toffoli_eq⟩]

private theorem operator_flip (k : ℕ) : operator (.flip k) = ⟨_, ([.x, .cnot].getD k Crypto.Gate.ccx).mat⟩ := by
  refine .trans (congrArg _ ?_) (operator_gateOf _)
  rcases k with _ | _ | _
  exacts [gateOf_x.symm, gateOf_cnot.symm, gateOf_ccx.symm]

/-- The instructions of the printed circuit. -/
@[expose] noncomputable def Plan.printed (P : Plan G β n m) : List Instruction :=
  (List.range P.N).flatMap (fun r => (P.compute r).map Flip.gate ++
    (P.operators.zipIdx.flatMap (fun U => applying n r P.δ U.1 U.2) ++ measuring n r P.δ')) ++ P.finish.map Flip.gate

theorem Plan.map_text {x cnot ccx : G} (B : Basic x cnot ccx) (P : Plan G β n m) :
    (P.text x cnot ccx).map Order.operation = P.printed := by
  have named (k) :
      (⟨_, Matrices.mat ([x, cnot].getD k ccx)⟩ : Operator) = ⟨_, ([.x, .cnot].getD k Crypto.Gate.ccx).mat⟩ := by
    rw [← operator_flip, ← operator_gateOf]
    rcases k with _ | _ | _
    exacts [congrArg _ B.not_eq, congrArg _ B.cnot_eq, congrArg _ B.toffoli_eq]
  have gates (l) : (flipped x cnot ccx l).map Order.operation = l.map Flip.gate :=
    List.map_map.trans (List.map_congr_left fun f _ => congrArg (fun U => Sum.inl (U, _)) (named _))
  have copies : (⟨_, Matrices.mat cnot⟩ : Operator) = ⟨_, Crypto.Gate.cnot.mat⟩ := named 1
  have adds : (⟨_, Matrices.mat ccx⟩ : Operator) = ⟨_, Crypto.Gate.ccx.mat⟩ := named 2
  simp only [Sketch.text, List.map_append, List.map_flatMap, gates]
  simp [printed, swapped, applying, measuring, fredkins, basic, List.map_flatMap, List.zipIdx_map, List.flatMap_map,
    Order.operation, copies, adds]

/-! ## The operations of the circuit -/

section
variable {𝒢 : Set QGate} {ι : Type} (label : ι → Qubit)

/-- The instruction that an operation carries out. -/
@[expose] def instruction : Elem 𝒢 ι → Instruction
  | .gate g e => .inl (operator g.1, List.ofFn (label ∘ e))
  | .measure i => .inr (label i)

private theorem instruction_map {κ : Type} (f : κ ↪ ι) (o : Elem 𝒢 κ) :
    instruction label (o.map f) = instruction (label ∘ f) o := by
  cases o <;> rfl

variable (h : QGate.reversible ⊆ 𝒢)

private theorem instruction_cnot (e : Fin 2 ↪ ι) :
    instruction label (cnot h e) = basic .cnot [label (e 0), label (e 1)] :=
  congrArg Sum.inl (Prod.ext (operator_flip 1) rfl)

private theorem instruction_toffoli (e : Fin 3 ↪ ι) :
    instruction label (toffoli h e) = basic .ccx [label (e 0), label (e 1), label (e 2)] :=
  congrArg Sum.inl (Prod.ext (operator_flip 2) rfl)

private theorem map_swaps (L : List (Fin 3 ↪ ι)) : (swaps h L).map (instruction label) =
    fredkins (L.map fun φ => (label (φ 0), label (φ 1), label (φ 2))) := by
  simp [swaps, fredkins, fredkin, List.map_flatMap, List.flatMap_map, instruction_map, instruction_cnot,
    instruction_toffoli]

private theorem map_flips [Fintype ι] [DecidableEq ι] {l : Toff ι} (wf : l.WF) :
    (Elem.flips h l wf).map (instruction label) = (l.on label).map Flip.gate := by
  rw [Toff.on, List.map_map, eq_comm, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine Elem.forall₂_flips.imp ?_
  rintro f _ ⟨e, rfl, wires, -⟩
  rw [instruction, operator_flip, ← List.map_ofFn, wires, Function.comp, Flip.gate, List.length_map, List.map_append]
  rfl

end

namespace Plan

variable (P : Plan G β n m) (h : QGate.reversible ⊆ gateSet G) (r : Fin P.N)

private theorem map_computing {ok : Qubit → Prop} {l} (wf : Toff.WF l ∧ Reversible (fun a => ok a ∧ P.Uses a) l) :
    (computing h wf).map (instruction P.label) = l.map Flip.gate := by
  rw [computing, List.map_map]
  exact (List.map_congr_left fun o _ => instruction_map ..).trans
    ((map_flips _ h _).trans (congrArg _ Toff.on_within))

private theorem map_apply (q : Fin P.γ.length) :
    (P.apply r q h).map (instruction P.label) = applying n r P.δ ⟨_, Matrices.mat P.γ[q]⟩ q := by
  have controls : (P.gateSwaps r q).map (fun φ => (P.label (φ 0), P.label (φ 1), P.label (φ 2))) =
      (List.range (arity P.γ[q]) ×ˢ List.range n).map fun (j, i) => (fresh r (P.δ q j i), cell i, .pos r q j) := by
    rw [gateSwaps, ← List.map_coe_finRange_eq_range, ← List.map_coe_finRange_eq_range (n := n)]
    simp only [List.map_map, List.product, SProd.sprod, List.map_flatMap, List.flatMap_map]
    rfl
  have places : List.ofFn (P.label ∘ (P.pos r q).trans .inr) = (List.range (arity P.γ[q])).map (.pos r q) := by
    rw [← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
    rfl
  simp only [apply, applying, List.map_append, List.map_cons, map_swaps, List.map_reverse, controls, instruction,
    places, operator_gateOf]

private theorem map_measure : (P.measure r h).map (instruction P.label) = measuring n r P.δ' := by
  have controls : (P.measureSwaps r).map (fun φ => (P.label (φ 0), P.label (φ 1), P.label (φ 2))) =
      (List.range n).map fun i => (fresh r (P.δ' i), cell i, .spot r) := by
    rw [measureSwaps, ← List.map_coe_finRange_eq_range, List.map_map, List.map_map]
    rfl
  simp only [measure, measuring, List.map_append, List.map_cons, map_swaps, List.map_reverse, controls,
    instruction_cnot]
  rfl

theorem map_ops : (P.circuit h).ops.map (instruction P.label) = P.printed := by
  have numbered : P.operators.zipIdx = (List.finRange _).map fun q => (⟨_, Matrices.mat P.γ[q]⟩, q.1) :=
    List.ext_getElem (by simp) fun _ _ _ => by
      rw [List.getElem_map, List.getElem_finRange]
      simp
  simp only [circuit, printed, round, ← List.map_coe_finRange_eq_range (n := P.N), List.map_append, List.map_flatMap,
    List.flatMap_map, numbered, map_apply, map_measure, map_computing]

end Plan

/-! ## The branches of an algorithm -/

/-- The record of the first `r` rounds. -/
@[expose]
def record (l : List (Operation × Bool)) (r : ℕ) : List Bool := List.ofFn fun i : Fin r => (l.map (·.2)).getD i false

/-- On the input `x` the algorithm `A` performs the operations `l` in `r` rounds, given their outcomes, and
returns `y`. -/
structure Adaptive.Performs (A : Adaptive G β n m) (r : ℕ) (x : BitVec β)
    (l : List (Operation × Bool)) (y : BitVec m) : Prop where
  length : l.length < max r 1
  next : ∀ j < r, (A.next (x.getLsbD ·) (record l j)).map operation = l[j]?.map (·.1)
  out : A.out (x.getLsbD ·) (record l r) = fun k : Fin m => y.getLsbD k

omit [Gates G] [Matrices G] in
/-- In each of `r` rounds the note is a list of states as `past` says. -/
@[expose] def Adaptive.Notes (A : Adaptive G β n m) (r : ℕ) (x : BitVec β)
    (l : List (Operation × Bool)) (past : ℕ → List Snapshot → Prop) : Prop :=
  ∀ j < r, ∃ L, past j L ∧ A.note (x.getLsbD ·) (record l j) = bitsOf L

theorem Adaptive.Performs.cells {r : ℕ} {A : Adaptive G β n m} {x l y} (h : A.Performs r x l y) :
    ∀ o ∈ l, ∀ i ∈ o.1.elim (·.2) ([·]), i < n := by
  intro o ho
  obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem ho
  have next := h.next j (by have := h.length; omega)
  rw [List.getElem?_eq_getElem lt, Option.map_some] at next
  obtain ⟨⟨g, e⟩ | i, -, same⟩ := Option.map_eq_some_iff.1 next <;> simp [← same, operation]

omit [Gates G] [Matrices G] in
theorem known_eq_held (x : BitVec β) (l : List (Operation × Bool)) :
    known x l = Plan.held (β := β) (x.getLsbD ·) (l.map (·.2)) := by
  funext a
  obtain _ | k | _ | _ | _ | _ | _ | _ := a <;> try rfl
  by_cases lt : k < β <;> simp [known, Plan.held, lt, not_lt.1]

omit [Gates G] [Matrices G] in
theorem shows_known (x : BitVec β) (l : List (Operation × Bool)) (r : ℕ) :
    Shows (β := β) (known x l) (x.getLsbD ·) (record l r) :=
  have whole : Shows (β := β) (known x l) (x.getLsbD ·) (l.map (·.2)) := known_eq_held x l ▸ Plan.shows_held ..
  { whole with outcome := fun j lt => by simp [known, record, show j < r by simpa [record] using lt] }

theorem Swapping.mono {C : Common.QuantumCircuit G} {n N B B'} (h : Swapping C n N B)
    (le : ∀ x l past y, B' x l past y → B x l past y) : Swapping C n N B' :=
  have ⟨name, γ, δ, δ', compute, finish, inj, ends, all, first, last, steps, tells⟩ := h
  ⟨name, γ, δ, δ', compute, finish, inj, ends, all, first, last, steps,
    fun x l past y hB => tells x l past y (le x l past y hB)⟩

end QL.Deferred
