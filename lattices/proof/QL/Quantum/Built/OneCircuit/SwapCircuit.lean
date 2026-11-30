/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.OneCircuit.Swap
public import QL.Quantum.Listing.Reversible.Typed
public import QL.Quantum.Ops.Typed.Elementary
public import QLStatement.Base.Tie.Circuit.Swaps

/-! # The circuit of the printed proof of P01 Lemma 13.1 (Steps 2 and 3)

An algorithm applies gates and measurements to its qubits; the input and the outcomes so far determine the next
operation. The circuit computes a description of the next operation, swaps the cells on which it acts to fixed positions
by Fredkin gates, and measures copies. Here it acts on states (`Plan.circuit`); the file `Shape` compares it with the
text that a program writes (`Sketch.text`) and with the printed instructions (`Plan.printed`). -/

public section

namespace QL.Deferred

open Crypto hiding qubits
open Crypto.Quantum Matrix Ket Gates Qubit
open Part1 hiding fresh

section
variable {𝒢 : Set QGate} {κ M : Type} [Fintype κ] [DecidableEq κ] [AddCommMonoid M]

/-- One round of the algorithm: the sum of `F b φ`, where `b` is the bit for the record and `φ` is the new state. -/
@[expose] noncomputable def perform : Option (Elem 𝒢 κ) → (Bool → ((κ → Bool) → ℂ) → M) → ((κ → Bool) → ℂ) → M
  | none, F, ψ => F false ψ
  | some (.gate g e), F, ψ => F false (g.1.on e *ᵥ ψ)
  | some (.measure i), F, ψ => ∑ b, F b (sift (· i) b ψ)

/-- Further rounds after the record `l`, if `next` tells the operation from the record: the sum of `F` over the records
and the states at the end. -/
@[expose] noncomputable def rounds (next : List Bool → Option (Elem 𝒢 κ)) (F : List Bool → ((κ → Bool) → ℂ) → M) :
    ℕ → List Bool → ((κ → Bool) → ℂ) → M
  | 0, l => F l
  | r + 1, l => perform (next l) fun b => rounds next F r (l ++ [b])

/-- A gate on qubits as an operator on words. -/
@[expose] def operator (g : QGate) : Operator := ⟨g.k, g.U.submatrix (bitsEquiv _) (bitsEquiv _)⟩

theorem operator_gateOf {k : ℕ} (U : Matrix (BitVec k) (BitVec k) ℂ) : operator (gateOf U) = ⟨k, U⟩ :=
  congrArg (Sigma.mk k) (ext fun x y =>
    congrArg₂ U ((bitsEquiv k).left_inv x) ((bitsEquiv k).left_inv y))

theorem operator_injective : operator.Injective :=
  Function.LeftInverse.injective (g := fun U : Operator => gateOf U.2) gateOf_submatrix

/-- An operation on cells, by numbers. -/
@[expose] def operation {n : ℕ} : Elem 𝒢 (Fin n) → Operation
  | .gate g e => .inl (operator g.1, List.ofFn fun j => e j)
  | .measure i => .inr i

end

variable {G : Type} [Gates G] {β n m : ℕ}

/-- A gate with its qubits, or a qubit that is measured. -/
abbrev Order (G : Type) (ι : Type := ℕ) : Type := G × List ι ⊕ ι

/-- The operation on `N` cells. -/
@[expose] def Order.elem [Matrices G] (N : ℕ) : Order G → Option (Elem (gateSet G) (Fin N))
  | .inl (g, l) =>
    if h : l.length = arity g ∧ l.Nodup ∧ ∀ c ∈ l, c < N then
      some (.gate ⟨_, g, rfl⟩ ⟨fun j => ⟨l[j.1]'(h.1 ▸ j.2), h.2.2 _ (List.getElem_mem _)⟩, fun _ _ e =>
        Fin.ext ((h.2.1.getElem_inj_iff).1 (congrArg Fin.val e))⟩)
    else none
  | .inr c => if h : c < N then some (.measure ⟨c, h⟩) else none

theorem isUnitary_gateSet [Matrices G] [Lawful G] : ∀ g ∈ gateSet G, IsUnitary g.U := by
  rintro _ ⟨g, rfl⟩
  exact IsUnitary.submatrix (Lawful.unitary g).1 _

/-- Proof of 13.1, Step 1: an execution as a sequence of operations on `n` qubits. The record has one bit for each
preceding round: the outcome if the operation was a measurement, else `0`. -/
structure Adaptive (G : Type) (β n m : ℕ) : Type where
  /-- the order for the next quantum operation, if there is one, from the input and the record -/
  order : (Fin β → Bool) → List Bool → Option (Order G)
  /-- the output, from the input and the record -/
  out : (Fin β → Bool) → List Bool → Fin m → Bool
  /-- what the computation of the next operation writes down -/
  note : (Fin β → Bool) → List Bool → List Bool

namespace Adaptive

variable [Matrices G] (A : Adaptive G β n m) (t : Fin β → Bool)

/-- The next operation. -/
@[expose] def next (l : List Bool) : Option (Elem (gateSet G) (Fin n)) := (A.order t l).bind (Order.elem n)

open Classical in
/-- `r` further rounds after the record `l`: the probability of the event `E` for the record and the output at the end,
times the squared norm of the state. -/
@[expose] noncomputable def weight (E : List Bool → (Fin m → Bool) → Prop) (r : ℕ) (l : List Bool) :
    ((Fin n → Bool) → ℂ) → ℝ :=
  rounds (A.next t) (fun l ψ => if E l (A.out t l) then nsq ψ else 0) r l

end Adaptive

/-- The data of the circuit, as in `Swapping`. -/
structure Sketch (G : Type) (β n m : ℕ) : Type where
  /-- the number of rounds -/
  N : ℕ
  /-- a bound for the numbers of qubits of the gates -/
  K : ℕ
  /-- the number of fresh qubits for a reversible computation -/
  F : ℕ
  /-- the gates in turn -/
  γ : List G
  /-- the places of the bits that describe a gate -/
  δ : ℕ → ℕ → ℕ → ℕ
  /-- the places of the bits that describe a measurement -/
  δ' : ℕ → ℕ
  /-- instruction 1 -/
  compute : ℕ → List Flip
  /-- the computation of the output -/
  finish : List Flip

/-- The qubits other than the cells. -/
@[expose] def Sketch.Uses (P : Sketch G β n m) : Qubit → Prop
  | cell _ => False
  | input k => k < β
  | output k => k < m
  | spare k => k < P.F
  | outcome r | spot r => r < P.N
  | fresh r k => r < P.N ∧ k < P.F
  | pos r q j => r < P.N ∧ q < P.γ.length ∧ j < P.K

/-- Their list; the input register comes first, the output register second. -/
@[expose] def Sketch.rest (P : Sketch G β n m) : List Qubit :=
  (List.range β).map input ++ ((List.range m).map output ++ ((List.range P.F).map spare ++
    (List.range P.N).flatMap fun r => outcome r :: spot r :: ((List.range P.F).map (fresh r) ++
      (List.range P.γ.length ×ˢ List.range P.K).map fun x => pos r x.1 x.2)))

omit [Gates G] in
theorem Sketch.mem_rest {P : Sketch G β n m} {a} : a ∈ P.rest ↔ P.Uses a := by
  cases a <;> simp [rest, Uses]

/-- The data fit together. -/
structure Plan (G : Type) [Gates G] (β n m : ℕ) : Type extends Sketch G β n m where
  arity_le : ∀ g : G, arity g ≤ K
  complete : ∀ g, g ∈ γ
  nodup : γ.Nodup
  δ_lt : ∀ q < γ.length, ∀ j < K, ∀ i < n, δ q j i < F
  δ'_lt : ∀ i < n, δ' i < F
  compute_wf : ∀ r < N, Toff.WF (compute r) ∧ Reversible (fun a => InRound r a ∧ toSketch.Uses a) (compute r)
  finish_wf : Toff.WF finish ∧ Reversible (fun a => AtEnd a ∧ toSketch.Uses a) finish

/-- The bits `v` are the input `t`, the record `l`, and zeros. -/
structure Shows (v : Qubit → Bool) (t : Fin β → Bool) (l : List Bool) : Prop where
  input : ∀ k : Fin β, v (input k) = t k
  outcome : ∀ j < l.length, v (.outcome j) = l.getD j false
  blank : ∀ a, (∀ k, a ≠ .input k ∧ a ≠ .outcome k) → v a = false

namespace Plan

variable (P : Plan G β n m)

/-- The qubits other than the cells. -/
abbrev Rest : Type := Subtype P.Uses

noncomputable instance : Fintype P.Rest :=
  have : Finite P.Rest := P.rest.finite_toSet.subset fun _ => Sketch.mem_rest.2
  .ofFinite _

/-- The cells and the other qubits. -/
abbrev Wire : Type := Fin n ⊕ P.Rest

/-- What the qubits are. -/
@[expose] def label : P.Wire → Qubit := Sum.elim (cell ·) (·.1)

attribute [local simp] Subtype.ext_iff

variable (r : Fin P.N) (q : Fin P.γ.length)

/-- The fixed position for the measurement in the round `r`. -/
abbrev spot : P.Rest := ⟨.spot r, r.2⟩

/-- The qubit for the outcome of the round `r`. -/
abbrev outcome : P.Rest := ⟨.outcome r, r.2⟩

/-- The swap of the cell `i` with the position for the measurement. -/
@[expose] def measureSwap (i : Fin n) : Fin 3 ↪ P.Wire :=
  ⟨![.inr ⟨fresh r (P.δ' i), r.2, P.δ'_lt _ i.2⟩, .inl i, .inr (P.spot r)], List.nodup_ofFn.1 (by simp)⟩

/-- The swaps for the measurement. -/
@[expose] def measureSwaps : List (Fin 3 ↪ P.Wire) := (List.finRange n).map (P.measureSwap r)

/-- The position for the measurement and the qubit for the outcome. -/
@[expose] def copy : Fin 2 ↪ P.Wire := ⟨![.inr (P.spot r), .inr (P.outcome r)], List.nodup_ofFn.1 (by simp)⟩

/-- The input register. -/
@[expose] def inp : Fin β ↪ P.Wire := ⟨fun k => .inr ⟨input k, k.2⟩, fun _ _ => by simp [Fin.ext_iff]⟩

/-- The output register. -/
@[expose] def outp : Fin m ↪ P.Wire := ⟨fun k => .inr ⟨output k, k.2⟩, fun _ _ => by simp [Fin.ext_iff]⟩

variable [Matrices G] (h𝒢 : QGate.reversible ⊆ gateSet G)

/-- The gate number `q`. -/
abbrev gate : gateSet G := ⟨_, P.γ[q], rfl⟩

/-- The fixed positions for the gate number `q` in the round `r`. -/
@[expose] def pos : Fin (P.gate q).1.k ↪ P.Rest :=
  ⟨fun j => ⟨.pos r q j, r.2, q.2, j.2.trans_le (P.arity_le _)⟩, fun _ _ => by simp [Fin.ext_iff]⟩

/-- The swap of the cell `i` with the position `j` of the gate number `q`. -/
@[expose] def gateSwap (z : Fin (P.gate q).1.k × Fin n) : Fin 3 ↪ P.Wire :=
  ⟨![.inr ⟨fresh r (P.δ q z.1 z.2), r.2, P.δ_lt _ q.2 _ (z.1.2.trans_le (P.arity_le _)) _ z.2.2⟩, .inl z.2,
    .inr (P.pos r q z.1)], List.nodup_ofFn.1 (by simp [pos])⟩

/-- The swaps for the gate number `q`. -/
@[expose] def gateSwaps : List (Fin 3 ↪ P.Wire) := (List.finRange _ ×ˢ List.finRange n).map (P.gateSwap r q)

attribute [local simp] label pos gateSwap measureSwap copy

section
variable {P} {ok : Qubit → Prop} {l : List Flip} (h : Toff.WF l ∧ Reversible (fun a => ok a ∧ P.Uses a) l)

/-- A reversible computation, on the qubits other than the cells. -/
abbrev within : Toff P.Rest := Toff.within l fun f hf a ha => ((h.2 f hf).2.2 a ha).2

/-- Its operations. -/
@[expose] noncomputable def computing : List (Elem (gateSet G) P.Wire) :=
  (Elem.flips h𝒢 (within h) h.1.within).map (.map .inr)

omit [Matrices G] in
private theorem mem_within {f} (hf : f ∈ within h) : (f.1.map (·.1), f.2.1) ∈ l :=
  Toff.on_within (l := l) ▸ List.mem_map_of_mem hf

private theorem measured_computing : ∀ o ∈ computing h𝒢 h, o.measured = none :=
  List.forall_mem_map.2 fun o ho => by rw [Elem.measured_map, Elem.measured_flips o ho, Option.map_none]

/-- The input and the outcomes are only read. -/
private theorem controls_computing {w : P.Rest} (read : ∃ k, w.1 = input k ∨ w.1 = .outcome k) :
    ∀ o ∈ computing h𝒢 h, o.Controls (.inr w) :=
  List.forall_mem_map.2 fun o ho => Elem.controls_map (f := .inr) (Elem.controls_flips (fun _ hf same =>
    have ⟨k, named⟩ := read
    not_or.2 ((h.2 _ (mem_within h hf)).2.1 k) (same ▸ named)) o ho)

/-- The qubits that are `ok` get the values that are computed, and the others keep theirs. -/
private theorem prod_computing {χ : (P.Rest → Bool) → ℂ} {v : Qubit → Bool} (unit : nsq χ = 1)
    (known : ∀ w, ok w.1 → Has χ w (v w.1)) :
    ∃ χ', (∀ ψ, Elem.prod (computing h𝒢 h) *ᵥ join ψ χ = join ψ χ') ∧ nsq χ' = 1 ∧
      (∀ w, ok w.1 → Has χ' w (flips l v w.1)) ∧
        ∀ w b, (¬ok w.1 ∨ ∃ k, w.1 = input k ∨ w.1 = .outcome k) → Has χ w b → Has χ' w b := by
  have wf : (within h).WF := h.1.within
  refine ⟨funMatrix (within h).run *ᵥ χ, fun _ => by rw [computing, Elem.prod_map, lift_inr_join, Elem.prod_flips],
    (nsq_mulVec_of_isometry _ (funMatrix_isometry (Function.LeftInverse.injective fun _ => wf.run_reverse_run)) _).trans
      unit, fun w hw => ?_, fun w b kept has => has.mulVec (controls_funMatrix fun _ => Toff.run_of_ne ?_)⟩
  · have computed := congrFun (Toff.run_on (l := within h) Subtype.val_injective v) w
    rw [Toff.on_within] at computed
    exact (show flips l v w.1 = _ from computed) ▸ Has.run (fun f hf c hc =>
      ((h.2 _ (mem_within h hf)).2.2 _ (.tail _ (List.mem_map_of_mem hc))).1) known hw
  · rintro f hf rfl
    obtain ⟨-, target, allowed⟩ := h.2 _ (mem_within h hf)
    exact kept.elim (· (allowed _ (.head _)).1) fun ⟨k, named⟩ => not_or.2 (target k) named

end

/-- Instruction 2 for one gate. -/
@[expose] def apply : List (Elem (gateSet G) P.Wire) :=
  swaps h𝒢 (P.gateSwaps r q) ++ .gate (P.gate q) ((P.pos r q).trans .inr) :: swaps h𝒢 (P.gateSwaps r q).reverse

/-- Instruction 3. -/
@[expose] def measure : List (Elem (gateSet G) P.Wire) :=
  swaps h𝒢 (P.measureSwaps r) ++ cnot h𝒢 (P.copy r) :: .measure (P.copy r 1) :: swaps h𝒢 (P.measureSwaps r).reverse

/-- The three instructions. -/
@[expose] noncomputable def round : List (Elem (gateSet G) P.Wire) :=
  computing h𝒢 (P.compute_wf r r.2) ++ ((List.finRange _).flatMap (P.apply r · h𝒢) ++ P.measure r h𝒢)

private theorem measured_apply : ∀ o ∈ P.apply r q h𝒢, o.measured = none := by
  simp only [apply, List.forall_mem_append, List.forall_mem_cons]
  exact ⟨measured_swaps _, rfl, measured_swaps _⟩

variable {w : P.Rest}

private theorem controls_measureSwaps (off : w ≠ P.spot r) {L} (h : L ⊆ P.measureSwaps r) :
    ∀ o ∈ swaps h𝒢 L, o.Controls (.inr w) := controls_swaps _ fun φ hφ => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 (h hφ)
  simpa using off.symm

/-- Instructions 2 and 3 change only cells, the fixed positions and the qubit for the outcome. -/
private theorem controls_swapping (off : ∀ q j, P.pos r q j ≠ w) (off' : w ≠ P.spot r) (other : w ≠ P.outcome r) :
    ∀ o ∈ (List.finRange _).flatMap (P.apply r · h𝒢) ++ P.measure r h𝒢, o.Controls (.inr w) := by
  have swapped q {L} (h : L ⊆ P.gateSwaps r q) : ∀ o ∈ swaps h𝒢 L, o.Controls (.inr w) :=
    controls_swaps _ fun φ hφ => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 (h hφ)
      exact ⟨nofun, mt Sum.inr.inj (off q z.1)⟩
  simp only [apply, measure, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap]
  refine ⟨fun q _ => ⟨swapped q (by simp), controls_lift_of_ne _ fun j => mt Sum.inr.inj (off q j),
    swapped q (by simp)⟩, P.controls_measureSwaps r _ off' (by simp),
    controls_lift_of_ne (e := P.copy r) _ fun j => ?_, trivial, P.controls_measureSwaps r _ off' (by simp)⟩
  fin_cases j
  exacts [mt Sum.inr.inj off'.symm, mt Sum.inr.inj other.symm]

/-- Proof of 13.1, Step 2: instructions 2 and 3 use the qubits of the description only as controls. -/
theorem controls_descr {k} (descr : w.1 = fresh r k) :
    ∀ o ∈ (List.finRange _).flatMap (P.apply r · h𝒢) ++ P.measure r h𝒢, o.Controls (.inr w) :=
  P.controls_swapping r _ (by simp [descr]) (by simp [descr]) (by simp [descr])

/-- The input and the outcomes of the other rounds are used only as controls. -/
private theorem controls_round (read : ∃ k, w.1 = input k ∨ w.1 = .outcome k) (other : w ≠ P.outcome r) :
    ∀ o ∈ P.round r h𝒢, o.Controls (.inr w) := by
  refine List.forall_mem_append.2 ⟨controls_computing _ _ read, P.controls_swapping r _ ?_ ?_ other⟩ <;>
    obtain ⟨k, named | named⟩ := read <;> simp [named]

private theorem measured_round : ∀ o ∈ P.round r h𝒢, ∀ i ∈ o.measured, i = .inr (P.outcome r) := by
  have no {l : List (Elem (gateSet G) P.Wire)} (h : ∀ o ∈ l, o.measured = none) :
      ∀ o ∈ l, ∀ i ∈ o.measured, i = .inr (P.outcome r) := fun o ho i hi => by simp [h o ho] at hi
  simp only [round, measure, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap]
  exact ⟨no (measured_computing _ _), fun q _ => no (P.measured_apply r q _), no (measured_swaps _), nofun,
    fun _ h => (Option.some.inj h).symm, no (measured_swaps _)⟩

private theorem pairwise_append {𝒢 ι} [Fintype ι] [DecidableEq ι] {l l' : List (Elem 𝒢 ι)}
    (h : ∀ o ∈ l, o.measured = none) (h' : l'.Pairwise fun o o' => ∀ i ∈ o.measured, o'.Controls i) :
    (l ++ l').Pairwise fun o o' => ∀ i ∈ o.measured, o'.Controls i :=
  List.pairwise_append.2 ⟨pairwise_of_measured h, h', fun o ho _ _ i hi => by simp [h o ho] at hi⟩

/-- Proof of 13.1, Step 3: within its round a measured copy is afterward used only as a control. -/
private theorem pairwise_round : (P.round r h𝒢).Pairwise fun o o' => ∀ i ∈ o.measured, o'.Controls i := by
  have applying := List.forall_mem_flatMap.2 fun q (_ : q ∈ List.finRange _) => P.measured_apply r q h𝒢
  have swapping_back : ∀ o ∈ swaps h𝒢 (P.measureSwaps r).reverse, o.Controls (P.copy r 1) :=
    P.controls_measureSwaps r _ (by simp) (by simp)
  refine pairwise_append (measured_computing _ _) (pairwise_append applying (pairwise_append (measured_swaps _) ?_))
  refine .cons (fun _ _ => nofun) (.cons ?_ (pairwise_of_measured (measured_swaps h𝒢)))
  rintro o ho _ ⟨⟩
  exact swapping_back o ho

/-- Proof of 13.1, Step 2: the circuit. Its operations depend on the plan alone, not on the input. The input register is
used only as a control, and so is a measured copy afterward. -/
@[expose] noncomputable def circuit : Part1.Circuit (gateSet G) P.Wire where
  ops := (List.finRange P.N).flatMap (P.round · h𝒢) ++ computing h𝒢 P.finish_wf
  input := Finset.univ.map P.inp
  input_control o ho i hi := by
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hi
    revert o
    simp only [List.forall_mem_append, List.forall_mem_flatMap]
    exact ⟨fun r _ => P.controls_round r _ ⟨k, .inl rfl⟩ nofun, controls_computing _ _ ⟨k, .inl rfl⟩⟩
  measured_control := by
    refine List.pairwise_append.2 ⟨List.pairwise_flatMap.2 ⟨fun r _ => P.pairwise_round r _, ?_⟩,
      pairwise_of_measured (measured_computing _ _), fun o ho o' ho' i hi => ?_⟩
    · refine (List.nodup_finRange _).imp fun {r r'} ne o ho o' ho' i hi => ?_
      obtain rfl := P.measured_round r _ o ho i hi
      exact P.controls_round r' _ ⟨r, .inr rfl⟩ (by simpa [Fin.val_inj] using ne) o' ho'
    · obtain ⟨r, -, ho⟩ := List.mem_flatMap.1 ho
      obtain rfl := P.measured_round r _ o ho i hi
      exact controls_computing _ _ ⟨r, .inr rfl⟩ o' ho'

/-! ## Step 3 -/

/-- The gates as operators. -/
abbrev operators : List Operator := P.γ.map fun g => ⟨_, Matrices.mat g⟩

/-- The bits `u` describe the operation `o` in the round `r`. -/
abbrev Describes (r : ℕ) (u : Qubit → Bool) (o : Option (Elem (gateSet G) (Fin n))) : Prop :=
  Tells n P.operators (fun q j i => u (fresh r (P.δ q j i))) (fun i => u (fresh r (P.δ' i))) (o.map operation)

/-- On the input `t` the reversible circuits of the plan compute the description of the next operation of `A`, its note
and the output of `A`, and return their ancillas to zero, as in Fact A.10 (a). -/
structure Computes (A : Adaptive G β n m) (t : Fin β → Bool) : Prop where
  step : ∀ r < P.N, ∀ l : List Bool, l.length = r → ∀ v, Shows v t l →
    P.Describes r (flips (P.compute r) v) (A.next t l) ∧
      ∀ k, k < (A.note t l).length ∨ Silent n P.operators P.δ P.δ' k →
        flips (P.compute r) v (fresh r k) = (A.note t l).getD k false
  last : ∀ l : List Bool, l.length = P.N → ∀ v, Shows v t l →
    (∀ k : Fin m, flips P.finish v (output k) = A.out t l k) ∧ ∀ k, flips P.finish v (spare k) = false

/-- The input `t`, the record `l`, and zeros; for a branch this is `known` (`known_eq_held`). -/
@[expose] def held (t : Fin β → Bool) (l : List Bool) : Qubit → Bool
  | input k => (List.ofFn t).getD k false
  | .outcome j => l.getD j false
  | _ => false

omit [Gates G] [Matrices G] in
theorem shows_held (t : Fin β → Bool) (l : List Bool) : Shows (held t l) t l :=
  ⟨by simp [held], fun _ _ => rfl, by rintro (_ | _ | _ | _ | _ | _ | _ | _) other <;> simp_all [held]⟩

/-- The qubits with definite values after `r` rounds: all but the fresh qubits of the preceding rounds, which are not
used again. -/
@[expose] def Live (r : ℕ) : Qubit → Prop
  | fresh r' _ | .pos r' _ _ | .spot r' => r ≤ r'
  | _ => True

private theorem live_of_inRound {r a} (h : InRound r a) : Live r a := by cases a <;> simp_all [InRound, Live]

private theorem live_of_atEnd {r a} (h : AtEnd a) : Live r a := by cases a <;> simp_all [AtEnd, Live]

/-- Instruction 1 of the round `r` does not write on the qubits that are needed later. -/
private theorem unwritten {r a} (h : Live (r + 1) a ∨ a = .spot r) :
    Live r a ∧ (¬InRound r a ∨ ∃ k, a = input k ∨ a = .outcome k) := by
  cases a <;> simp_all [InRound, Live] <;> omega

/-- The state of the qubits other than the cells after `r` rounds with the record `l`. -/
@[expose] def Good (t : Fin β → Bool) (r : ℕ) (l : List Bool) (χ : (P.Rest → Bool) → ℂ) : Prop :=
  nsq χ = 1 ∧ ∀ w : P.Rest, Live r w → Has χ w (held t l w)

private theorem apart_gateSwaps : Apart (fun w => ∃ k, P.label w = fresh r k) (P.gateSwaps r q) :=
  List.forall_mem_map.2 fun _ _ => by simp

omit [Matrices G] in
private theorem apart_measureSwaps : Apart (fun w => ∃ k, P.label w = fresh r k) (P.measureSwaps r) :=
  List.forall_mem_map.2 fun _ _ => by simp

variable {P r} {o : Option (Elem (gateSet G) (Fin n))} {u : Qubit → Bool} {ν : ℕ} {ψ : (Fin n → Bool) → ℂ}
  {χ : (P.Rest → Bool) → ℂ}

variable (P r o u ν) in
/-- What the description says of the swaps; `ν` is the number of the gate. -/
structure Told : Prop where
  number : ∀ g e, o = some (.gate g e) → ∃ q : Fin P.γ.length, q = ν ∧ P.gate q = g
  gate : ∀ (q : Fin P.γ.length) (j : Fin (P.gate q).1.k) (i : Fin n),
    u (fresh r (P.δ q j i)) ↔ q = ν ∧ ∃ e, o = some (.gate (P.gate q) e) ∧ e j = i
  measure : ∀ i : Fin n, u (fresh r (P.δ' i)) ↔ o = some (.measure i)

private theorem Describes.told (h : P.Describes r u o) : ∃ ν, Told P r o u ν := by
  obtain ⟨ν, number, bits⟩ := h
  have named {g e} (gate : o = some (.gate g e)) : ∃ q : Fin P.γ.length, q = ν ∧ P.gate q = g := by
    obtain ⟨lt, same⟩ := List.getElem?_eq_some_iff.1 (number _ _ (congrArg (Option.map operation) gate))
    exact ⟨⟨ν, by simpa using lt⟩, rfl,
      Subtype.ext (operator_injective ((operator_gateOf _).trans (by simpa using same)))⟩
  refine ⟨ν, fun _ _ => named, fun q j i => ((bits i i.2).2 q ⟨_, Matrices.mat P.γ[q]⟩ (by simp) j j.2).trans
    (and_congr_right fun hν => ?_), fun i => (bits i i.2).1.trans ?_⟩
  · obtain _ | ⟨g, e⟩ | _ := o
    · simp
    · obtain ⟨q', same, rfl⟩ := named rfl
      obtain rfl : q' = q := Fin.ext (same.trans hν.symm)
      simp [operation, operator_gateOf, Fin.ext_iff]
    · simp [operation]
  · obtain _ | _ | _ := o <;> simp [operation, Fin.ext_iff]

variable (told : Told P r o u ν) (hχ : ∀ w : P.Rest, (∃ k, w.1 = fresh r k) → Has χ w (u w))

omit [Matrices G] in
include hχ in
private theorem has_controls (w : P.Wire) (control : ∃ k, P.label w = fresh r k) :
    Has (join ψ χ) w (u (P.label w)) := by
  obtain _ | w := w
  exacts [by simp at control, (hχ w control).join ψ]

include hχ in
/-- Proof of 13.1, Step 3: the controls have their definite values after instruction 2 as well. -/
theorem has_controls_applied (w : P.Wire) (control : ∃ k, P.label w = fresh r k) :
    Has (Elem.prod ((List.finRange _).flatMap (P.apply r · h𝒢)) *ᵥ join ψ χ) w (u (P.label w)) := by
  refine (has_controls hχ w control).prod fun o ho => ?_
  obtain ⟨k, descr⟩ := control
  obtain _ | w := w
  exacts [by simp at descr, P.controls_descr r h𝒢 descr o (List.mem_append_left _ ho)]

include told hχ

/-- Proof of 13.1, Step 2: in instruction 2 the gate acts on the swapped cells if it is the next operation. -/
theorem apply_of_next {q} {e} (ho : o = some (.gate (P.gate q) e)) (hν : q = ν) :
    Elem.prod (P.apply r q h𝒢) *ᵥ join ψ χ = join ((P.gate q).1.on e *ᵥ ψ) χ := by
  rw [apply, (P.apart_gateSwaps r q).prod_gate h𝒢 (has_controls hχ) _ _ (by rintro j ⟨k, ⟨⟩⟩), ← lift_inl_join,
    QGate.on, QGate.on, ← lift_qubits_trans]
  congr 3
  ext j
  refine perm_apply (φ := P.gateSwap r q) ((List.nodup_finRange _).product (List.nodup_finRange _)) (j := (j, e j))
    (by simp) ((told.gate q j _).2 ⟨hν, e, ho, rfl⟩) fun ⟨j', i⟩ ne h => ?_
  obtain ⟨-, e', gate, rfl⟩ := (told.gate q j' i).1 h
  obtain ⟨-, ⟨⟩⟩ := Elem.gate.inj (Option.some.inj (ho.symm.trans gate))
  have other : j' ≠ j := fun h => ne (by rw [h])
  simpa [Fin.val_inj] using other

/-- Proof of 13.1, Step 2: in instruction 2 the gate acts on fresh qubits if it is not the next operation. -/
theorem apply_of_not_next {q : Fin P.γ.length} (ho : q = ν → ∀ g e, o ≠ some (.gate g e)) :
    Elem.prod (P.apply r q h𝒢) *ᵥ join ψ χ = join ψ ((P.gate q).1.on (P.pos r q) *ᵥ χ) := by
  rw [apply, (P.apart_gateSwaps r q).prod_gate h𝒢 (has_controls hχ) _ _ (by rintro j ⟨k, ⟨⟩⟩), ← lift_inr_join,
    QGate.on, QGate.on, ← lift_qubits_trans]
  congr 3
  ext j : 1
  refine perm_of_ne (List.forall_mem_map.2 fun z _ h => ?_)
  obtain ⟨hν, e, gate, -⟩ := (told.gate q z.1 z.2).1 h
  exact (ho hν _ e gate).elim

omit told hχ in
/-- The state after the operation, if it is a gate. -/
private noncomputable def after : Option (Elem (gateSet G) (Fin n)) → ((Fin n → Bool) → ℂ) → (Fin n → Bool) → ℂ
  | some (.gate g e), ψ => g.1.on e *ᵥ ψ
  | _, ψ => ψ

open Classical in
/-- Instruction 2, for the gates `Q` in turn. -/
private theorem prod_applies [Lawful G] {Q : List (Fin P.γ.length)} (nd : Q.Nodup) (h₁ : nsq χ = 1) :
    ∃ χ', nsq χ' = 1 ∧ (∀ w b, (∀ q j, P.pos r q j ≠ w) → Has χ w b → Has χ' w b) ∧
      ∀ ψ, Elem.prod (Q.flatMap (P.apply r · h𝒢)) *ᵥ join ψ χ =
        join (if ∃ q ∈ Q, q = ν ∧ ∃ g e, o = some (.gate g e) then after o ψ else ψ) χ' := by
  induction Q generalizing χ with
  | nil => exact ⟨χ, h₁, fun _ _ _ => id, by simp [Elem.prod]⟩
  | cons q Q ih =>
    rw [List.nodup_cons] at nd
    simp only [List.flatMap_cons, Elem.prod_append, ← mulVec_mulVec]
    by_cases ho : q = ν ∧ ∃ g e, o = some (.gate g e)
    · obtain ⟨hν, g, e, ho⟩ := ho
      obtain ⟨q', same, rfl⟩ := told.number g e ho
      obtain rfl : q' = q := Fin.ext (same.trans hν.symm)
      obtain ⟨χ', unit, kept, applied⟩ := ih hχ nd.2 h₁
      refine ⟨χ', unit, kept, fun ψ => ?_⟩
      rw [apply_of_next h𝒢 told hχ ho hν, applied, ite_eq_right, ite_eq_left ⟨q', by simp, hν, _, e, ho⟩, ho, after]
      rintro ⟨q'', hq, again, -⟩
      exact nd.1 (Fin.ext (again.trans hν.symm) ▸ hq)
    · have keep w b (hw : ∀ j, P.pos r q j ≠ w) (h : Has χ w b) : Has ((P.gate q).1.on (P.pos r q) *ᵥ χ) w b :=
        h.mulVec (controls_lift_of_ne _ hw)
      obtain ⟨χ', unit, kept, applied⟩ := ih
        (fun w control => keep _ _ (by rintro j rfl; simp at control) (hχ w control)) nd.2
        ((nsq_mulVec_of_isometry _ (QGate.isUnitary_on (isUnitary_gateSet _ (P.gate q).2) _) _).trans h₁)
      refine ⟨χ', unit, fun w c hw h => kept w c hw (keep w c (hw q) h), fun ψ => ?_⟩
      rw [apply_of_not_next h𝒢 told hχ fun hν g e gate => ho ⟨hν, g, e, gate⟩, applied]
      simp only [List.mem_cons, exists_eq_or_imp, ho, false_or]

omit hχ

variable (definite : ∀ w : P.Wire, (∃ k, P.label w = fresh r k) → Has (join ψ χ) w (u (P.label w)))
  (blank : Has χ (P.outcome r) false) {F : List Bool → ((P.Wire → Bool) → ℂ) → ℝ}
include definite blank

/-- Proof of 13.1, Steps 2 and 3: if the next operation is the measurement of the cell `i`, instruction 3 measures this
cell and leaves the outcome on the qubit of the register for the outcomes. -/
theorem measure_of_next {i} (ho : o = some (.measure i)) : Elem.total (P.measure r h𝒢) F (join ψ χ) =
    ∑ b, F [b] (join (sift (· i) b ψ) (flip (P.outcome r) b *ᵥ χ)) := by
  have swapped : perm (u ∘ P.label) (P.measureSwaps r) (P.copy r 0) = .inl i :=
    perm_apply (φ := P.measureSwap r) (List.nodup_finRange _) (j := i) (by simp) ((told.measure i).2 ho)
      fun i' ne h => (ne (Elem.measure.inj (Option.some.inj (((told.measure i').1 h).symm.trans ho)))).elim
  rw [measure, (P.apart_measureSwaps r).total_measure h𝒢 (v := u ∘ P.label) definite _ (by simp)
    (List.forall_mem_map.2 (by simp)) (blank.join ψ), swapped]
  simp only [sift_join, ← flip_join]
  rfl

/-- Proof of 13.1, Step 2: in instruction 3 the copy is `0` if the next operation is not a measurement. -/
theorem measure_of_not_next (unused : Has χ (P.spot r) false) (ho : ∀ i, o ≠ some (.measure i))
    (zero : ∀ o, F o 0 = 0) :
    Elem.total (P.measure r h𝒢) F (join ψ χ) = F [false] (join ψ (flip (P.outcome r) false *ᵥ χ)) := by
  have unswapped : perm (u ∘ P.label) (P.measureSwaps r) (P.copy r 0) = .inr (P.spot r) :=
    perm_of_ne (List.forall_mem_map.2 fun i _ h => (ho i ((told.measure i).1 h)).elim)
  rw [measure, (P.apart_measureSwaps r).total_measure h𝒢 (v := u ∘ P.label) definite _ (by simp)
    (List.forall_mem_map.2 (by simp)) (blank.join ψ), unswapped, Fintype.sum_bool, (unused.join ψ).sift,
    ← Bool.not_false, (unused.join ψ).sift_not, mulVec_zero, zero, zero_add, ← flip_join]
  rfl

omit told definite blank

variable [Lawful G] {A : Adaptive G β n m} {t : Fin β → Bool}

/-- Proof of 13.1, Step 3, one round: given the preceding outcomes the controls have definite values, and the circuit
applies to the cells the operation that the algorithm applies to its qubits. -/
theorem total_round {l : List Bool} (hl : l.length = r) (h : P.Good t r l χ)
    (describes : P.Describes r (flips (P.compute r) (held t l)) o) :
    ∃ χ' : Bool → _, (∀ b, P.Good t (r + 1) (l ++ [b]) (χ' b)) ∧ ∀ F, (∀ o, F o 0 = 0) →
      Elem.total (P.round r h𝒢) F (join ψ χ) = perform o (fun b φ => F [b] (join φ (χ' b))) ψ := by
  obtain ⟨ν, told⟩ := describes.told
  obtain ⟨χ₁, computing_eq, unit₁, computed, kept₁⟩ := prod_computing h𝒢 (P.compute_wf r r.2) h.1
    fun w inside => h.2 w (live_of_inRound inside)
  have described (w : P.Rest) : (∃ k, w.1 = fresh r k) → _ := fun ⟨k, e⟩ => computed w (e ▸ rfl)
  obtain ⟨χ₂, unit₂, kept₂, applying_eq⟩ := prod_applies h𝒢 told described (List.nodup_finRange _) unit₁
  have later (w : P.Rest) (hw : Live (r + 1) w ∨ w.1 = .spot r) : Has χ₂ w (held t l w) :=
    kept₂ w _ (by rintro q j rfl; simp [Live] at hw) (kept₁ w _ (unwritten hw).2 (h.2 w (unwritten hw).1))
  have blank : Has χ₂ (P.outcome r) false := by simpa [held, hl] using later (P.outcome r) (.inl trivial)
  have definite := applying_eq ψ ▸ has_controls_applied h𝒢 (ψ := ψ) described
  refine ⟨fun b => flip (P.outcome r) b *ᵥ χ₂,
    fun b => ⟨(nsq_mulVec_of_isometry _ (isUnitary_flip ..) _).trans unit₂, fun w hw => ?_⟩, fun F zero => ?_⟩
  · obtain rfl | ne := eq_or_ne w (P.outcome r)
    · simpa [held, ← hl] using blank.flip b
    · convert (later w (.inl hw)).mulVec (controls_flip ne b) using 1
      obtain ⟨_ | _ | j | _ | _ | _ | _ | _, _⟩ := w <;> try rfl
      have other : j ≠ r := by simpa using ne
      grind [held]
  rw [round, Elem.total_gates (measured_computing _ _),
    Elem.total_gates (List.forall_mem_flatMap.2 fun q _ => P.measured_apply r q _), computing_eq, applying_eq]
  obtain _ | ⟨g, e⟩ | i := o
  · rw [measure_of_not_next h𝒢 told definite blank (later _ (.inr rfl)) nofun zero, ite_eq_right (by simp), perform]
  · obtain ⟨q, hν, -⟩ := told.number g e rfl
    rw [measure_of_not_next h𝒢 told definite blank (later _ (.inr rfl)) nofun zero,
      ite_eq_left ⟨q, by simp, hν, g, e, rfl⟩, perform, after]
  · rw [measure_of_next h𝒢 told definite blank rfl, ite_eq_right (by simp), perform]

variable (h : P.Computes A t) (E : List Bool → (Fin m → Bool) → Prop)
include h

/-- Proof of 13.1, Step 3: after the rounds with the record `l`, the further outcomes and the output have the joint
distribution that they have in the algorithm. -/
theorem total_rounds (k : ℕ) {l : List Bool} (left : l.length + k = P.N) (good : P.Good t l.length l χ) :
    Elem.total (((List.finRange P.N).drop l.length).flatMap (P.round · h𝒢) ++ computing h𝒢 P.finish_wf)
      (fun o Ψ => weight Ψ {x | E (l ++ o) (x ∘ P.outp)}) (join ψ χ) = A.weight t E k l ψ := by
  induction k generalizing l ψ χ with
  | zero =>
    obtain ⟨χ', last, unit, computed, -⟩ := prod_computing h𝒢 P.finish_wf good.1
      fun w late => good.2 w (live_of_atEnd late)
    have out (k : Fin m) : Has (join ψ χ') (P.outp k) (A.out t l k) :=
      (h.last _ left _ (shows_held ..)).1 k ▸ (computed ⟨output k, k.2⟩ trivial).join _
    rw [List.drop_of_length_le (by simp [← left]), List.flatMap_nil, List.nil_append,
      ← (computing h𝒢 P.finish_wf).append_nil, Elem.total_gates (measured_computing _ _), last, Elem.total,
      weight_of_has out, nsq_join, unit, mul_one, List.append_nil]
    rfl
  | succ k ih =>
    have lt : l.length < P.N := by omega
    rw [List.drop_eq_getElem_cons (by simpa), List.flatMap_cons, List.append_assoc, Elem.total_append,
      List.getElem_finRange]
    obtain ⟨χ', good', round⟩ := total_round h𝒢 (r := ⟨_, lt⟩) (ψ := ψ) rfl good (h.step _ lt _ rfl _ (shows_held ..)).1
    refine (round _ fun _ => Elem.total_zero (by simp [weight])).trans
      (congrArg (perform _ · ψ) (funext₂ fun b φ => ?_))
    simpa using! ih (l := l ++ [b]) (by simp; omega) (by simpa using good' b)

/-- Proof of 13.1, Step 3: the outcomes, and hence the output, of the circuit have the same joint distribution as in an
execution of the algorithm. The qubits hold `v` at the beginning. -/
theorem total_circuit {v : P.Wire → Bool} (given : ∀ k, v (P.inp k) = t k)
    (blank : ∀ w, (∀ k, P.inp k ≠ w) → v w = false) :
    Elem.total (P.circuit h𝒢).ops (fun o Ψ => weight Ψ {x | E o (x ∘ P.outp)}) (ket v) =
      A.weight t E P.N [] (ket fun _ => false) := by
  obtain rfl : v = Sum.elim (fun _ => false) (held t [] ·.1) := funext fun w => by
    obtain _ | ⟨_ | k | _ | _ | _ | _ | _ | _, used⟩ := w
    case inr.input => exact (given ⟨k, used⟩).trans ((shows_held t []).input ⟨k, used⟩).symm
    all_goals exact blank _ nofun
  rw [← total_rounds h𝒢 h E P.N (zero_add _) (χ := ket fun w => held t [] w.1) ⟨nsq_ket _, fun w _ => has_ket _ w⟩]
  refine congrArg _ (funext fun w => ?_)
  simp only [join, Pi.single_apply, Sum.forall, funext_iff, Function.comp, Sum.elim_inl, Sum.elim_inr]
  grind

end Plan

end QL.Deferred
