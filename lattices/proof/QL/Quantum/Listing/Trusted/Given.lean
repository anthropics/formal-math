/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import PaperDetails.Common.CircuitOracles
public import QLStatement.Base.Tie.Given.Templates
public import QL.Quantum.Listing.Trusted.Expand
public import QL.Quantum.Listing.Trusted.Blank
public import QL.Quantum.GateSets.Templates.Placed
import QL.Poly.Tactic.Reuse.Keep
import QL.Quantum.Ops.Slice
import Batteries.Data.BitVec.Lemmas
import QL.Quantum.Ops.Calls.FillPoly
import Crypto.Probability.Uniform
public import QL.Quantum.Ops.Calls.Oracle
public import QL.Quantum.Ops.Calls.Fill
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Crypto.Spec.Respelling
public import Crypto.Asm.Guest
public import Crypto.Machine.Transition
public import Crypto.Machine.Heeds
public import Crypto.Words.Memory

/-! # Trusted circuits and templates as units, boxes and jobs -/

public section

namespace QL

open Crypto Alg Common

namespace Common.QuantumCircuit

open Quantum Matrix Ket

variable {G : Type} [Gates G] {C : QuantumCircuit G}

theorem mem_gates {g} : g ∈ C.gates ↔ .inl g ∈ C.steps := by
  simp [gates, List.mem_filterMap]

/-- Gates that use the input register only as a control form a circuit. -/
theorem WellFormed.of_gates {a o w : ℕ} {l : List (Placed (a + o + w) G)} (h : ∀ g ∈ l, ∀ q ∈ target g, a ≤ q) :
    WellFormed ⟨a, o, w, l.map .inl⟩ :=
  ⟨fun g hg => h g (by simpa using hg), List.pairwise_map.2 (List.pairwise_of_forall fun _ _ _ _ => nofun)⟩

section
variable [Spelling G]

/-- `𝒟°` as a unit without calls. -/
@[expose] def unit (C : QuantumCircuit G) : HUnit C.inputQubits C.outputQubits :=
  ⟨C.otherQubits, 0,
    (HCirc.of (C.gates.flatMap Placed.hgates)).on (Hole.wires C.inputQubits C.outputQubits C.otherQubits).symm id⟩

private theorem all_hgates {n : ℕ} {ρ : Type} {l : List (Placed n G)} {P : HGate (Fin n) ρ → Prop}
    (h : ∀ p ∈ l, ∀ g ∈ p.hgates, P g) : (HCirc.of (l.flatMap Placed.hgates)).All P :=
  HCirc.all_of.2 fun g hg => have ⟨p, hp, hg⟩ := List.mem_flatMap.1 hg; h p hp g hg

private theorem all_unit
    {P} (h : ∀ p ∈ C.gates, ∀ g ∈ p.hgates, P (g.map (Hole.wires C.inputQubits C.outputQubits C.otherQubits).symm id)) :
    C.unit.gates.All P :=
  HCirc.all_of.2 (List.forall_mem_map.2 (HCirc.all_of.1 (all_hgates h)))

theorem WellFormed.unit [HMode] [Phase] [Hosts G] (h : C.WellFormed) (a o : ℕ) : C.unit.WF a o := by
  refine ⟨.on (all_hgates fun p _ g hg => (p.of_mem_hgates hg).1) (Equiv.injective _) Function.injective_id,
    all_unit fun p hp g hg i hi => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (g.targets_map .. ▸ hi)
  have := h.input p (mem_gates.1 hp) j ((p.mem_hgates hg).2.2 j hj)
  simp only [Hole.wires, Equiv.coe_fn_symm_mk, dite_eq_right this.not_gt]
  split <;> exact Bool.false_ne_true

theorem r_unit : C.unit.r = 0 := rfl

theorem cost_unit_le : C.unit.cost ≤ 2 * C.size := by
  have (l : List (Placed (C.inputQubits + C.outputQubits + C.otherQubits) G)) :
      ((l.flatMap (Placed.hgates (ρ := Fin 0))).map HGate.cost).sum ≤
      2 * l.length := by
    induction l with
    | nil => simp
    | cons p l ih =>
      have := p.cost_hgates (ρ := Fin 0)
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons]
      omega
  have := this C.gates
  have : C.gates.length ≤ C.steps.length := List.length_filterMap_le ..
  simp only [HUnit.cost, unit, HCirc.cost_on, size]
  simp only [HCirc.cost, HCirc.unroll_of]; omega

theorem elem_unit : C.unit.gates.All HGate.Elem :=
  all_unit fun p _ _ hg => (p.mem_hgates hg).1.map ..

end

theorem join_wires (x : Fin C.inputQubits → Bool) (y : Fin C.outputQubits → Bool) (h : BitVec C.otherQubits) (s) :
    (C.join (.ofFn x) (.ofFn y) h)[Hole.wires C.inputQubits C.outputQubits C.otherQubits s] =
      Sum.elim x (Sum.elim y (h[·])) s := by
  rcases s with i | i | i <;> simp [join, Hole.wires, BitVec.getElem_ofFnLE]
  omega

/-- The hidden register of the unit. -/
private def hidden (w : ℕ) : BitVec w ≃ (Fin w → Bool) × (Fin 0 → Unit) :=
  (bitsEquiv w).trans (Equiv.prodUnique ..).symm

private theorem mat_unit [Gates.Matrices G] [Spelling G] {E : HEnv} [Spelling.Sound G E] (x : Fin C.inputQubits → Bool)
    (p q : (Fin C.outputQubits → Bool) × BitVec C.otherQubits) : C.unit.mat (.empty E) x (p.1, hidden _ p.2)
      (q.1, hidden _ q.2) =
      circuitOperator C.gates (C.join (.ofFn x) (.ofFn p.1) p.2) (C.join (.ofFn x) (.ofFn q.1) q.2) := by
  have ext (u : Fin (C.inputQubits + C.outputQubits + C.otherQubits) → Bool) :
      Function.extend (Hole.wires C.inputQubits C.outputQubits C.otherQubits).symm u (fun _ => false) =
      fun s => u (Hole.wires _ _ _ s) := funext fun s => by
    rw [← (Equiv.injective _).extend_apply u (fun _ => false) (Hole.wires _ _ _ s), Equiv.symm_apply_apply]
  have := HCirc.act_on_extend (β := .empty E) (C := .of (C.gates.flatMap Placed.hgates))
    (Hole.wires C.inputQubits C.outputQubits C.otherQubits).symm.injective
    (Function.injective_id (α := Fin 0)) (ket (Sum.elim x (Sum.elim q.1 (q.2[·])), nofun))
    ((C.join (.ofFn x) (.ofFn p.1) p.2)[·]) nofun (fun _ => false) nofun
  simp only [ext, Function.extend_id, join_wires, Placed.act_flatMap C.gates (.empty E)] at this
  refine this.trans ?_
  refine .trans (congrFun (congrArg _ (funext fun z => ?_)) _) (congrFun (mulVec_single_one _ _) _)
  simp only [ket, Pi.single_apply, Prod.mk.injEq, and_true]
  refine if_congr ⟨fun e => BitVec.eq_of_getElem_eq fun i hi => ?_, fun e => e ▸ funext (join_wires x q.1 q.2)⟩ rfl rfl
  obtain ⟨s, hs⟩ := (Hole.wires C.inputQubits C.outputQubits C.otherQubits).surjective ⟨i, hi⟩
  have := (congrFun e s).trans (join_wires x q.1 q.2 s).symm
  simpa only [hs, Fin.getElem_fin] using this

/-- The contents of the three registers. -/
@[expose] noncomputable def registers (C : QuantumCircuit G) :
    (Fin C.inputQubits → Bool) × (Fin C.outputQubits → Bool) × BitVec C.otherQubits ≃
      BitVec (C.inputQubits + C.outputQubits + C.otherQubits) := .ofBijective
  (fun p => C.join (.ofFn p.1) (.ofFn p.2.1) p.2.2) <| (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun p q e => by
      have same (s) :=
        (join_wires p.1 p.2.1 p.2.2 s).symm.trans
          ((congrArg (·[Hole.wires C.inputQubits C.outputQubits C.otherQubits s]) e).trans
        (join_wires q.1 q.2.1 q.2.2 s))
      exact Prod.ext (funext fun i => same (.inl i)) (Prod.ext (funext fun i => same (.inr (.inl i)))
        (BitVec.eq_of_getElem_eq fun i hi => same (.inr (.inr ⟨i, hi⟩)))),
      by simp [pow_add, mul_assoc]⟩

theorem join_injective (x : Fin C.inputQubits → Bool) :
    Function.Injective fun p : (Fin C.outputQubits → Bool) × BitVec C.otherQubits => C.join (.ofFn x) (.ofFn p.1) p.2 :=
  fun p q e => Prod.mk_right_injective x (C.registers.injective (a₁ := (x, p)) (a₂ := (x, q)) e)

variable [Gates.Matrices G] [Gates.Lawful G]

/-- Gates of the circuit keep the content of the input register. -/
theorem WellFormed.input_kept (h : C.WellFormed) {l} (sub : l ⊆ C.gates) {x y} (ne : circuitOperator l x y ≠ 0)
    {i : Fin (C.inputQubits + C.outputQubits + C.otherQubits)} (hi : i < C.inputQubits) : x[i] = y[i] :=
  getElem_eq_of_circuitOp_ne_zero (fun g hg hq => (h.input g (mem_gates.1 (sub hg)) _ hq).not_gt hi) ne

private theorem WellFormed.circuitOp_join (h : C.WellFormed) {x x' : Fin C.inputQubits → Bool} (hx : x' ≠ x)
    (y y' : Fin C.outputQubits → Bool) (u u') :
    circuitOperator C.gates (C.join (.ofFn x') (.ofFn y') u') (C.join (.ofFn x) (.ofFn y) u) = 0 :=
  by_contra fun ne => hx (funext fun i =>
    (join_wires x' y' u' (.inl i)).symm.trans ((h.input_kept (.refl _) ne i.2).trans (join_wires x y u (.inl i))))

theorem WellFormed.isUnitary (h : C.WellFormed) (x : Fin C.inputQubits → Bool) :
    IsUnitary (.of fun p q : (Fin C.outputQubits → Bool) × BitVec C.otherQubits =>
    circuitOperator C.gates (C.join (.ofFn x) (.ofFn p.1) p.2) (C.join (.ofFn x) (.ofFn q.1) q.2)) :=
  (circuitOp_isUnitary C.gates).block C.registers fun _ hx _ _ => h.circuitOp_join hx ..

/-- `𝒟°` with its advice as a box, among the foreign gates `E`. -/
@[expose] noncomputable def box (C : QuantumCircuit G) (h : C.WellFormed) (φ : C.Advice) (E : HEnv := .trivial) :
    HBox C.inputQubits C.outputQubits where
  W := BitVec C.otherQubits
  zero := 0
  V x := .of fun p q => circuitOperator C.gates (C.join (.ofFn x) (.ofFn p.1) p.2) (C.join (.ofFn x) (.ofFn q.1) q.2)
  unitary := h.isUnitary
  adv := φ.1
  nsq_adv := φ.2
  env := E

/-- PAPER. P01 Convention A.9, Superposition: `𝒞°` and its inverse apply to superpositions of inputs;
`𝒞° = ∑ x, |x⟩⟨x| ⊗ U x` and `(𝒞°)⁻¹ = ∑ x, |x⟩⟨x| ⊗ (U x)⁻¹` with unitary operators `U x`. -/
theorem WellFormed.superposition {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] {C : QuantumCircuit G}
    (h : C.WellFormed) :
    let state (p : (Fin C.inputQubits → Bool) × (Fin C.outputQubits → Bool) × BitVec C.otherQubits) :=
      C.join (.ofFn p.1) (.ofFn p.2.1) p.2.2
    ∃ U : (Fin C.inputQubits → Bool) → Matrix _ _ ℂ, (∀ x, IsUnitary (U x)) ∧
      (circuitOperator C.gates).submatrix state state = ctl U ∧
      (circuitOperator C.gates)ᴴ.submatrix state state = ctl fun x => (U x)ᴴ := by
  intro state
  have blocks : (circuitOperator C.gates).submatrix state state = ctl fun x => .of fun p q =>
      circuitOperator C.gates (state (x, p)) (state (x, q)) := by
    ext ⟨x', p⟩ ⟨x, q⟩
    obtain rfl | ne := eq_or_ne x' x
    exacts [(ite_eq_left rfl).symm, (h.circuitOp_join ne ..).trans (ite_eq_right ne).symm]
  exact ⟨_, h.isUnitary, blocks, (congrArg conjTranspose blocks).trans (ctl_conjTranspose _)⟩

/-- The inverse gates in reverse order; they change no further qubits. -/
theorem exists_inverse_gates {𝒢 : GateSet} (closed : ∀ g, 𝒢.Has (𝒢.mat g)ᴴ) {n : ℕ} (l : List (Placed n 𝒢.Gate)) :
    ∃ inverse : Placed n 𝒢.Gate → Placed n 𝒢.Gate,
      (∀ p, (inverse p).operator = p.operatorᴴ ∧ target (inverse p) ⊆ target p) ∧
      circuitOperator (l.reverse.map inverse) = (circuitOperator l)ᴴ := by
  have gate (p : Placed n 𝒢.Gate) : ∃ p' : Placed _ 𝒢.Gate, p'.operator = p.operatorᴴ ∧ target p' ⊆ target p := by
    obtain ⟨g, e, same⟩ := closed p.gate
    refine ⟨⟨g, p.qubit ∘ Fin.cast e, p.distinct.comp (Fin.cast_injective e)⟩, ?_, ?_⟩
    · have recast {k} {W : Matrix _ _ ℂ} (e : 𝒢.arity g = k) (same : ∀ x y, 𝒢.mat g x y = W (x.cast e) (y.cast e))
          (q : Fin k → Fin n) : onQubits (𝒢.mat g) (q ∘ Fin.cast e) = onQubits W q := by
        subst e
        exact congrArg (onQubits · q) (Matrix.ext same)
      exact (recast e same _).trans (onQubits_conjTranspose ..).symm
    · classical
      rintro _ ⟨j, changes, rfl⟩
      refine ⟨j.cast e, Bool.eq_false_iff.2 fun control => of_decide_eq_false changes fun x y ne => ?_, rfl⟩
      simpa using (of_decide_eq_true control _ _ (star_ne_zero.1 ((same x y).symm.trans_ne ne))).symm
  choose inverse op inside using gate
  refine ⟨inverse, fun p => ⟨op p, inside p⟩, ?_⟩
  induction l <;> simp [circuitOp_append, circuitOperator, -List.map_reverse, *]

/-- PAPER. P01 Convention A.9, Superposition: over a set of gates that is closed under inverses, the inverse of `𝒞°` is
a unitary circuit with the same registers: the inverse gates in reverse order. -/
theorem WellFormed.exists_inverse {𝒢 : GateSet} (closed : ∀ g, 𝒢.Has (𝒢.mat g)ᴴ) {C : QuantumCircuit 𝒢.Gate}
    (h : C.WellFormed) :
    ∃ l : List (Placed (C.inputQubits + C.outputQubits + C.otherQubits) 𝒢.Gate),
      WellFormed ⟨C.inputQubits, C.outputQubits, C.otherQubits, l.map .inl⟩ ∧
      List.Forall₂ (fun p' p => p'.operator = p.operatorᴴ) l C.gates.reverse ∧
        circuitOperator l = (circuitOperator C.gates)ᴴ :=
  have ⟨inverse, each, whole⟩ := exists_inverse_gates closed C.gates
  ⟨C.gates.reverse.map inverse, .of_gates (List.forall_mem_map.2 fun p hp q hq =>
    h.input p (mem_gates.1 (List.mem_reverse.1 hp)) q ((each p).2 hq)),
    List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun p _ => (each p).1), whole⟩

theorem plain_box (h : C.WellFormed) (E : HEnv := .trivial) : (C.box h C.blank E).Plain := rfl

section
variable {P Λ : Type} {n : ℕ} [Fintype Λ] {op : P → Matrix Λ Λ ℂ} {bits : Λ → BitVec n}

variable (op bits) in
/-- The states after operations and measurements as in `branches`, each with the outcomes that lead to it; `bits z` is
what the qubits hold in the basis state `z`. -/
@[expose] noncomputable def recorded : List (P ⊕ Fin n) → (Λ → ℂ) → List (List Bool × (Λ → ℂ))
  | [], ψ => [([], ψ)]
  | .inl g :: l, ψ => recorded l (op g *ᵥ ψ)
  | .inr q :: l, ψ => [false, true].flatMap fun b =>
      (recorded l fun z => if (bits z)[q] = b then ψ z else 0).map (Prod.map (b :: ·) id)

/-- Operations that keep the content of a qubit commute with its measurement. -/
private theorem foldl_cut {l : List P} {q : Fin n}
    (h : ∀ g ∈ l, ∀ z y, op g z y ≠ 0 → (bits z)[q] = (bits y)[q]) (b ψ) :
    l.foldl (fun ψ g => op g *ᵥ ψ) (fun z => if (bits z)[q] = b then ψ z else 0) =
      fun z => if (bits z)[q] = b then l.foldl (fun ψ g => op g *ᵥ ψ) ψ z else 0 := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih =>
    rw [List.foldl_cons, List.foldl_cons, ← ih fun g hg => h g (.tail _ hg)]
    refine congrArg (List.foldl _ · l) (funext fun z => ?_)
    simp only [mulVec, dotProduct, Finset.ite_sum_zero]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases zero : op g z y = 0
    · simp [zero]
    · simp [h g (.head _) z y zero]

/-- The principle of deferred measurement: the outcomes are the final contents of the measured qubits. -/
theorem sum_recorded {l : List (P ⊕ Fin n)} (h : l.Pairwise fun s s' =>
      ∀ q g, s = .inr q → s' = .inl g → ∀ z y, op g z y ≠ 0 → (bits z)[q] = (bits y)[q])
    (f : List Bool → ℝ) (ψ z) : ((recorded op bits l ψ).map fun p => f p.1 * ‖p.2 z‖ ^ 2).sum =
      f ((l.filterMap Sum.getRight?).map ((bits z)[·])) *
        ‖(l.filterMap Sum.getLeft?).foldl (fun ψ g => op g *ᵥ ψ) ψ z‖ ^ 2 := by
  induction l generalizing f ψ with
  | nil => simp [recorded]
  | cons s l ih =>
    obtain ⟨hs, later⟩ := List.pairwise_cons.1 h
    rcases s with g | q
    · simp [recorded, ih later, List.filterMap_cons]
    have kept g (hg : g ∈ l.filterMap Sum.getLeft?) := hs (.inl g) (by simpa [List.mem_filterMap] using hg) q g rfl rfl
    have gates : (Sum.inr q :: l).filterMap Sum.getLeft? = l.filterMap Sum.getLeft? := rfl
    have measured : (Sum.inr q :: l).filterMap Sum.getRight? = q :: l.filterMap Sum.getRight? := rfl
    have after (b) := ih later fun bs => f (b :: bs)
    simp only [recorded, List.flatMap_cons, List.flatMap_nil, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, after, gates, measured, List.append_nil, List.map_cons,
      foldl_cut kept]
    cases (bits z)[q] <;> simp

end

private theorem getElem_eq_of_not_mem_target {n : ℕ} {g : Placed n G} {q : Fin n} (h : q ∉ target g) (z y)
    (ne : g.operator z y ≠ 0) : z[q] = y[q] :=
  getElem_eq_of_circuitOp_ne_zero (l := [g]) (by simpa using h) (by simpa [circuitOperator])

/-- Gates that use a qubit as a control commute with its measurement. -/
private theorem circuitOp_cut {n : ℕ} {l : List (Placed n G)} {q : Fin n} (h : ∀ g ∈ l, q ∉ target g) (b ψ z) :
    (circuitOperator l *ᵥ fun y => if y[q] = b then ψ y else 0) z = if z[q] = b then (circuitOperator l *ᵥ ψ) z
      else 0 := by
  rw [← foldl_op_mulVec, ← foldl_op_mulVec]
  exact congrFun
    (foldl_cut (op := Placed.operator) (bits := id) (fun g hg => getElem_eq_of_not_mem_target (h g hg)) b ψ) z

/-- The weights of the branches add up to those of the final state of the gates. -/
theorem sum_branches {n : ℕ} {l : List (Placed n G ⊕ Fin n)}
    (h : l.Pairwise fun s s' => ∀ q g, s = .inr q → s' = .inl g → q ∉ target g) (ψ z) :
    ((branches l ψ).map fun ψ' => ‖ψ' z‖ ^ 2).sum = ‖(circuitOperator (l.filterMap Sum.getLeft?) *ᵥ ψ) z‖ ^ 2 := by
  have states (l : List (Placed n G ⊕ Fin n)) (ψ) : (recorded Placed.operator id l ψ).map (·.2) = branches l ψ := by
    induction l generalizing ψ with
    | nil => rfl
    | cons s l ih => cases s <;> simp [recorded, branches, ← ih, Function.comp_def]
  have deferred := sum_recorded (op := Placed.operator) (bits := id)
    (h.imp fun control q g e e' => getElem_eq_of_not_mem_target (control q g e e')) 1 ψ z
  simpa [← states, Function.comp_def, foldl_op_mulVec] using deferred

omit [Gates.Lawful G] in
/-- The states that given outcomes leave are the branches. -/
private theorem mem_branches_iff {n : ℕ} (l : List (Placed n G ⊕ Fin n)) (k : ℕ) (ψ χ) : χ ∈ branches l ψ ↔
    ∃ b : ℕ → Bool, χ = (l.zipIdx k).foldl
      (fun ψ s => s.1.elim (·.operator *ᵥ ψ) fun q z => if z[q] = b s.2 then ψ z else 0) ψ := by
  induction l generalizing k ψ with
  | nil => simp [branches]
  | cons s l ih =>
    rcases s with g | q
    · exact ih ..
    simp only [branches, List.mem_flatMap, ih (k + 1), List.zipIdx_cons, List.foldl_cons, Sum.elim_inr]
    refine ⟨fun ⟨c, _, b, e⟩ => ⟨Function.update b k c, e.trans ?_⟩, fun ⟨b, e⟩ => ⟨b k, by simp, b, e⟩⟩
    rw [Function.update_self]
    refine List.foldl_ext _ _ _ fun _ s hs => ?_
    rw [Function.update_of_ne (List.le_snd_of_mem_zipIdx hs |> Nat.ne_of_gt)]

open Classical in
/-- The state that given outcomes leave is the part of the final state of the gates that shows these outcomes. -/
private theorem foldl_outcomes {n : ℕ} {l : List ((Placed n G ⊕ Fin n) × ℕ)}
    (h : (l.map (·.1)).Pairwise fun s s' => ∀ q g, s = .inr q → s' = .inl g → q ∉ target g) (b : ℕ → Bool) (ψ z) :
    l.foldl (fun ψ s => s.1.elim (·.operator *ᵥ ψ) fun q z => if z[q] = b s.2 then ψ z else 0) ψ z =
      if ∀ q j, (.inr q, j) ∈ l → z[q] = b j then (circuitOperator ((l.map (·.1)).filterMap Sum.getLeft?) *ᵥ ψ) z
        else 0 := by
  induction l generalizing ψ with
  | nil => simp [circuitOperator]
  | cons s l ih =>
    obtain ⟨hs, later⟩ := List.pairwise_cons.1 h
    rw [List.foldl_cons, ih later]
    obtain ⟨g | q, j⟩ := s
    · simp [circuitOperator, ← mulVec_mulVec]
    have control (g : Placed n G) (hg : g ∈ (l.map (·.1)).filterMap Sum.getLeft?) : q ∉ target g :=
      hs (.inl g) (by simpa [List.mem_filterMap] using hg) q g rfl rfl
    rw [Sum.elim_inr, circuitOp_cut control, ← ite_and]
    exact if_congr (by simp [or_imp, forall_and, and_comm]) rfl rfl

theorem _root_.List.sum_map_finsetSum {J α : Type} (s : Finset J) (l : List α) (f : J → α → ℝ) :
    (l.map fun a => ∑ j ∈ s, f j a).sum = ∑ j ∈ s, (l.map (f j)).sum := by
  induction l <;> simp [Finset.sum_add_distrib, *]

omit [Gates G] [Gates.Matrices G] [Gates.Lawful G] in
open Classical in
/-- PAPER. The principle of deferred measurement, after P01 Definition A.8; P02; P03 Sections 19.1, 2.1: the outcomes of
the measurements of `𝒟` (`b j` in the step `j`; `final b` is the state that they leave, and these states are the
branches) and the output `y` have the joint distribution of the outcomes of a measurement of the same qubits and of the
output register at the end of `𝒟°`. The second clause is the law of the output alone. -/
theorem WellFormed.deferred [Gates G] [Gates.Matrices G] [Gates.Lawful G] {C : QuantumCircuit G} (h : C.WellFormed)
    (φ : C.Advice) (x : Fin C.inputQubits → Bool) :
    let start := ∑ u, Pi.single (C.join (.ofFn x) [] u) (φ.1 u)
    let output (z : BitVec (C.inputQubits + C.outputQubits + C.otherQubits)) (i : Fin C.outputQubits) :=
      z.getLsbD (C.inputQubits + i)
    let final (b : ℕ → Bool) := C.steps.zipIdx.foldl
      (fun ψ s => s.1.elim (·.operator *ᵥ ψ) fun q z => if z[q] = b s.2 then ψ z else 0) start
    (∀ χ, χ ∈ branches C.steps start ↔ ∃ b, χ = final b) ∧ (∀ y, C.probFrom φ x y = ∑ u,
      ∑ x' : Fin C.inputQubits → Bool, ‖(circuitOperator C.gates *ᵥ start) (C.join (.ofFn x') (.ofFn y) u)‖ ^ 2) ∧
    ∀ b y, ∑ z with output z = y, ‖final b z‖ ^ 2 =
      ∑ z with (∀ q j, C.steps[j]? = some (.inr q) → z[q] = b j) ∧ output z = y,
        ‖(circuitOperator C.gates *ᵥ start) z‖ ^ 2 := by
  intro start output final
  refine ⟨mem_branches_iff _ 0 _, fun y => ?_, fun b y => ?_⟩
  · simp only [probFrom, List.sum_map_finsetSum, sum_branches h.measured, gates, start]
  have state := foldl_outcomes (l := C.steps.zipIdx) (by simpa using h.measured) b start
  simp only [List.zipIdx_map_fst, List.mk_mem_zipIdx_iff_getElem?] at state
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [show final b z = _ from state z, gates]
  by_cases shown : ∀ q j, C.steps[j]? = some (.inr q) → z[q] = b j
  · rw [ite_eq_left shown]
    exact if_congr (and_iff_right shown).symm rfl rfl
  · simp only [shown, ite_false, false_and, norm_zero, zero_pow two_ne_zero, ite_self]

/-- The weight of an output of the box is that in the final state of the gates. -/
private theorem WellFormed.nsq_box_gates (h : C.WellFormed) (φ : C.Advice) (v : BitVec C.otherQubits → ℂ) (x y) :
    nsq (fun u => ((C.box h φ).V x *ᵥ tensorOfTwo (ket fun _ => false) v) (y, u)) =
      ∑ u, ∑ x' : Fin C.inputQubits → Bool,
        ‖(circuitOperator C.gates *ᵥ ∑ u, Pi.single (C.join (.ofFn x) [] u) (v u))
        (C.join (.ofFn x') (.ofFn y) u)‖ ^ 2 := by
  have nil (u) : C.join (.ofFn x) [] u = C.join (.ofFn x) (.ofFn fun _ : Fin C.outputQubits => false) u := by
    have (k : ℕ) : (List.replicate C.outputQubits false).getD k false = false := by grind
    simp only [join, List.ofFn_const, this, List.getD_nil]
  simp only [nil]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single x (fun x' _ e => ?_) (by simp)]
  · congr 2
    refine (Fintype.sum_prod_type _).trans ?_
    rw [mulVec_sum, Finset.sum_apply, Finset.sum_comm]
    refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => congrArg _ (tensorOfTwo_apply ..)).trans ?_
    simp [box, ket, Pi.single_apply, gates]
    rfl
  · simp [mulVec_sum, fun u₀ => h.circuitOp_join e (fun _ => false) y u₀ u, -List.ofFn_const]

/-- The measurements are deferred, for any vector `v` in the place of the advice. -/
theorem WellFormed.nsq_box (h : C.WellFormed) (φ : C.Advice) (v : BitVec C.otherQubits → ℂ) (x y) :
    nsq (fun u => ((C.box h φ).V x *ᵥ tensorOfTwo (ket fun _ => false) v) (y, u)) =
      ((branches C.steps (∑ u, Pi.single (C.join (.ofFn x) [] u) (v u))).map fun ψ =>
        ∑ u, ∑ x' : Fin C.inputQubits → Bool, ‖ψ (C.join (.ofFn x') (.ofFn y) u)‖ ^ 2).sum := by
  simp only [h.nsq_box_gates, List.sum_map_finsetSum, sum_branches h.measured, gates]

private theorem real_box (h : C.WellFormed) (φ : C.Advice) (x y) : ((C.box h φ).law x).real y = C.probFrom φ x y :=
  (real_map_born_fst ((C.box h φ).nsq_run x) Function.injective_id y).trans
    ((h.nsq_box_gates φ φ.1 x y).trans ((h.deferred φ x).2.1 y).symm)

/-- The form in which the trusted definitions make a law from probabilities. -/
theorem _root_.PMF.eq_dite_ofFintype {Y : Type} [Fintype Y] {μ : PMF Y} {p : Y → ℝ} (real : ∀ y, μ.real y = p y) (ν) :
    μ = if h : ∑ y, ENNReal.ofReal (p y) = 1 then .ofFintype _ h else ν := by
  have e (y) : ENNReal.ofReal (p y) = μ y := by rw [← real, PMF.ofReal_real]
  rw [dite_eq_left (by simp only [e]; exact (tsum_fintype _).symm.trans (PMF.tsum_coe _))]
  exact PMF.ext fun y => (e y).symm

/-- The output of `𝒟` has the distribution of a measurement at the end of `𝒟°`. -/
theorem lawFrom_box (h : C.WellFormed) (φ : C.Advice) (x) (E : HEnv := .trivial) :
    (C.box h φ E).law x = C.lawFrom φ x :=
  PMF.eq_dite_ofFintype (real_box h φ x) _

theorem law_box (h : C.WellFormed) (x) (E : HEnv := .trivial) : (C.box h C.blank E).law x = C.law x :=
  (lawFrom_box h C.blank x E).trans (congrFun lawFrom_blank x)

theorem lawFrom_real (h : C.WellFormed) (φ : C.Advice) (x y) : (C.lawFrom φ x).real y = C.probFrom φ x y :=
  lawFrom_box h φ x ▸ real_box h φ x y

theorem law_real (h : C.WellFormed) (x y) : (C.law x).real y = C.prob x y := by
  simpa only [lawFrom_blank, probFrom_blank] using lawFrom_real h C.blank x y

omit [Gates G] [Gates.Matrices G] [Gates.Lawful G] in
/-- PAPER. P02 Section 19.1; P03, the consequence: `𝒟°` is a unitary implementation of `𝒟`. -/
theorem WellFormed.implements_unmeasured [Gates G] [Gates.Matrices G] [Gates.Lawful G] {C : QuantumCircuit G}
    (h : C.WellFormed) :
    Implements ⟨C.inputQubits, C.outputQubits, C.otherQubits, C.gates.map .inl⟩ ⊤ C.law := by
  have gates : QuantumCircuit.gates ⟨C.inputQubits, C.outputQubits, C.otherQubits, C.gates.map .inl⟩ = C.gates := by
    simp [QuantumCircuit.gates, List.filterMap_map, Function.comp_def]
  have wf : WellFormed ⟨C.inputQubits, C.outputQubits, C.otherQubits, C.gates.map .inl⟩ :=
    .of_gates fun g hg => h.input g (mem_gates.1 hg)
  refine ⟨wf, List.forall_mem_map.2 fun _ _ => rfl, fun x _ => ?_⟩
  rw [← law_box wf, ← law_box h]
  simp only [box, gates]
  rfl

theorem orc_box (h : C.WellFormed) {E : HEnv} (I : Type) (O : I → Type) [Enc I] [∀ x, Enc (O x)] :
    (C.box h C.blank E).orc I O = C.solver :=
  funext fun x => by rw [HBox.orc, law_box (E := E)]; rfl

theorem test_box (h : C.WellFormed) {E : HEnv} (I : Type) [Enc I] :
    (C.box h C.blank E).test I = C.decider := funext fun x => by rw [HBox.test, law_box (E := E)]; rfl

private theorem emb_equiv {a o : ℕ} {β β' : HBox a o} (e : β.W ≃ β'.W) (zero : e β.zero = β'.zero) (h : β.Plain)
    (h' : β'.Plain) (V : ∀ x p q, β'.V x (p.1, e p.2) (q.1, e q.2) = β.V x p q) (env : β'.env = β.env := by rfl)
    (one : β.Single ∧ β'.Single := by exact ⟨fun _ => rfl, fun _ => rfl⟩) : β.Emb β' e :=
  have acts x : Embeds (Prod.map id e) (β'.V x) (β.V x) := .of_range (Function.injective_id.prodMap e.injective) (V x)
    fun p _ _ => ((Equiv.refl _).prodCongr e).surjective p
  ⟨e.injective, zero, acts, by rw [h, h', ← zero]; exact (funMatrix_mulVec_single ..).symm, env,
    fun x => one.1 x ▸ one.2 x ▸ acts x⟩

private theorem hidden_zero (w : ℕ) : hidden w 0 = (fun _ => false, fun _ => ()) :=
  Prod.ext (funext fun _ => by simp [hidden, bitsEquiv]) (Subsingleton.elim ..)

section
variable [Spelling G] {E : HEnv} [Spelling.Sound G E] [HMode] [Phase] [Hosts G] (h : C.WellFormed)

theorem emb_unit : (C.box h C.blank E).Emb (C.unit.box (h.unit 0 0) (.empty E))
    fun u : BitVec C.otherQubits => ((u[·]), nofun) :=
  emb_equiv (β := C.box h C.blank _) (β' := C.unit.box (h.unit 0 0) (.empty _)) (hidden C.otherQubits)
    (hidden_zero _) rfl
    (HUnit.plain_box (β := .empty _) _ rfl) mat_unit

theorem emb_box : (C.unit.box (h.unit 0 0) (.empty E)).Emb (C.box h C.blank E)
    fun p => BitVec.ofFnLE p.1 :=
  emb_equiv (β := C.unit.box (h.unit 0 0) (.empty _)) (β' := C.box h C.blank _) (hidden C.otherQubits).symm
    ((Equiv.symm_apply_eq _).2 (hidden_zero _).symm) (HUnit.plain_box _ rfl) rfl fun x p q =>
    (mat_unit x (p.1, _) (q.1, _)).symm.trans (congrArg₂ (C.unit.mat (.empty _) x)
      (Prod.ext rfl ((hidden C.otherQubits).apply_symm_apply _))
        (Prod.ext rfl ((hidden C.otherQubits).apply_symm_apply _)))

theorem law_unit (x) : (C.unit.box (h.unit 0 0) (.empty E)).law x = C.law x :=
  ((emb_unit h).law x).trans (law_box h x _)

end

omit [Gates.Matrices G] [Gates.Lawful G] in
theorem size_le_leafCount [Enc G] (C : QuantumCircuit G) : C.size ≤ leafCount C := by
  have e : leafCount C = leafCount (unary C.inputQubits) +
      (leafCount (unary C.outputQubits) +
    (leafCount (unary C.otherQubits) + leafCount C.steps)) := rfl
  have h (n) : n < leafCount (unary n) := by simp
  have := h C.inputQubits
  have := h C.outputQubits
  have := h C.otherQubits
  have := length_lt_leafCount C.steps
  rw [size]; omega

end Common.QuantumCircuit

theorem Common.QuantumCircuit.wf_empty {G : Type} [Gates G] : (empty G).WellFormed := ⟨nofun, .nil⟩

section
variable {ρ : Type} {a o n : ℕ}

open Matrix in
/-- The template applies the operator `U` to the visible wires. -/
@[expose]
def HCirc.Applies [DecidableEq ρ] (β : HBox a o) (C : HCirc (Fin n) ρ) (U : Matrix (BitVec n) (BitVec n) ℂ) : Prop :=
  ∀ ψ (y : BitVec n) h, C.act β ψ ((y[·]), h) = (U *ᵥ fun z : BitVec n => ψ ((z[·]), h)) y

/-- A circuit over the gates of the machine does not see the foreign gates. -/
theorem applies_native [DecidableEq ρ] (β : HBox a o) (l : List (Placed n)) :
    (HCirc.of (l.flatMap Placed.hgates) : HCirc _ ρ).Applies β (circuitOperator l) := fun ψ y h => by
  let _ := HMode.plain
  have wf : (HCirc.of (l.flatMap Placed.hgates) : HCirc _ ρ).WF a o :=
    HCirc.all_of.2 (List.forall_mem_flatMap.2 fun _ _ _ => Hosts.wf)
  rw [← wf.act_over (E := .trivial) nofun]
  exact Placed.act_flatMap l (β.over .trivial) ψ y h

/-- An elementary template that names no register is written over `G`, gate by gate. -/
theorem HCirc.WF.act_placed {G : Type} [Gates G] [Gates.Matrices G] [Spelling G] {E : HEnv} [Spelling.Sound G E] [HMode]
    [Phase] [Hosts G] [DecidableEq ρ] {D : HCirc (Fin n) ρ} (wf : D.WF a o) (elem : D.All HGate.Elem) {a' o' : ℕ}
    {β : HBox a' o'} (env : β.env = E)
    (idle : ∀ g ∈ D.unroll, g.regs = [] := by exact fun _ _ => List.eq_nil_iff_forall_not_mem.2 fun k => k.elim0) :
    (of ((D.unroll.flatMap (·.placed G)).flatMap Placed.hgates)).act β = D.act β :=
  act_eq_of_unroll (unroll_of.trans List.flatMap_assoc) fun g hg =>
    HGate.act_placed (wf.unroll g hg) (elem.unroll g hg) (idle g hg) env

end

namespace Poly

variable {Γ : Ctx}

section
variable {G : Γ.ι → Type} [∀ i, Gates (G i)] [∀ i, Enc (G i)] {C : ∀ i, QuantumCircuit (G i)}

theorem circuit_a (h : Poly Γ C) : PolyU Γ fun i => (C i).inputQubits :=
  PolyT.hd h

theorem circuit_o (h : Poly Γ C) : PolyU Γ fun i => (C i).outputQubits :=
  PolyT.hd (PolyT.tl h)

theorem circuit_w (h : Poly Γ C) : PolyU Γ fun i => (C i).otherQubits :=
  PolyT.hd (PolyT.tl (PolyT.tl h))

theorem circuit_steps (h : Poly Γ C) : Poly Γ fun i => (C i).steps := by poly

theorem circuit_placed (h : Poly Γ C) : Poly Γ fun i => (C i).gates := by poly [circuit_steps, QuantumCircuit.gates]

end

variable {G : Type} [Gates G] [Enc G] [Spelling G] {C : Γ.ι → QuantumCircuit G}

theorem circuit_unit_mass [Spelling.Polys G] (h : Poly Γ C) : PBd Γ fun i => (C i).unit.gates.mass :=
  (hcirc_of (ρ := fun _ => Fin 0) (h.circuit_placed.list_flatMap var.placed_hgates)).hcirc_mass.of_le fun _ =>
    (HCirc.mass_on ..).le

theorem circuit_unit [Spelling.Polys G] (h : Poly Γ C) : Poly Γ fun i => (C i).unit :=
  h.once fun h => hunit_mk h.circuit_a h.circuit_o h.circuit_w (const _)
    (hcirc_on (hcirc_of (h.circuit_placed.list_flatMap var.placed_hgates))
      (hole_wires_symm h.circuit_a.toPoly.weaken h.circuit_o.toPoly.weaken var) var) h.circuit_unit_mass

theorem cost_circuit_unit (h : Poly Γ C) : PBd Γ fun i => (C i).unit.cost :=
  ((PBd.const 2).mul h.leafCount).of_le fun i =>
    QuantumCircuit.cost_unit_le.trans (Nat.mul_le_mul_left _ (C i).size_le_leafCount)

end Poly

/-- A gate on the visible wires as a gate of a circuit. -/
@[expose] def HGate.gates {ι ρ : Type} : HGate ι ρ → Circ ι
  | .gate g => [g]
  | _ => []

/-- A template without calls as a circuit. -/
@[expose] def HCirc.circ {ι ρ : Type} (C : HCirc ι ρ) : Circ ι := C.unroll.flatMap HGate.gates

/-- A job without calls as a circuit for the machine, which has no foreign gates. -/
@[expose] def HJob.toJob (J : HJob) : Job := ⟨J.w, J.gates.circ.filter (·.foreign?.isNone)⟩

section
variable [mode : HMode] [Phase] {ι : Type} {a o : ℕ}

theorem HCirc.WF.circ {ρ : Type} {C : HCirc ι ρ} (h : C.WF a o) : C.circ.WF (al := .both mode.ext) :=
  let _ := Allowed.both mode.ext
  .flatMap fun g hg => by
    have := HCirc.All.unroll h g hg
    cases g with
    | gate => exact Circ.wf_cons.2 ⟨this, nofun⟩
    | _ => exact nofun

theorem HJob.WF.toJob {J : HJob} (h : J.WF a o) : Circ.WF J.toJob.gates := fun g hg => by
  obtain ⟨mem, own⟩ := List.mem_filter.1 hg
  have := HCirc.WF.circ h g mem
  cases g <;> first | exact this | cases own

theorem HCirc.WF.act_circ [DecidableEq ι] {C : HCirc ι (Fin 0)} (wf : C.WF a o) {a' o'} (β : HBox a' o') (ψ y h) :
    C.act β ψ (y, h) = C.circ.act (ex := β.env) (fun z => ψ (z, h)) y := by
  have wf := wf.unroll
  rw [← act_congr β (C := of _) unroll_of, HCirc.circ]
  generalize C.unroll = l at wf
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih =>
    rw [List.forall_mem_cons] at wf
    rw [act_of_cons, ih _ wf.2, List.flatMap_cons, Circ.act_append (ex := _)]
    refine congrArg (Circ.act (ex := β.env) _ · y) (funext fun z => ?_)
    cases g with
    | gate g => rfl
    | call _ _ _ r | zero r | swap _ r => exact r.elim0

end

/-- Trivial foreign gates can be left out. -/
private theorem Circ.WF.act_filter {ι : Type} [DecidableEq ι] {al ph} {C : Circ ι} (wf : C.WF (al := al) (ph := ph))
    (ψ) : Circ.act (C.filter (·.foreign?.isNone)) ψ = C.act ψ := by
  induction C generalizing ψ with
  | nil => rfl
  | cons g C ih =>
    obtain ⟨gate, rest⟩ := wf_cons.1 wf
    cases g
    case ext =>
      refine (ih rest _).trans (congrArg (Circ.act C) (funext fun y => ?_))
      rw [Gate.act_ext, show Extra.env = .trivial from rfl, HEnv.dir_trivial, Matrix.one_mulVec, Gate.put_read
        gate.2.2.1]
    all_goals exact ih rest _

theorem HJob.act_toJob [HMode] [Phase] {a o : ℕ} {J : HJob} (h : J.WF a o) (hr : J.r = 0) (β : HBox a o) (ψ y v)
    (hβ : β.Native := by rfl) :
    J.gates.act β ψ (y, v) = (gatesOp J.toJob.gates).mulVec (fun z => ψ (z, v)) y := by
  have wf := h.toJob
  obtain ⟨w, r, C⟩ := J
  obtain rfl : r = 0 := hr
  rw [wf.gatesOp_mulVec]
  rw [HCirc.WF.act_circ h, hβ]
  exact congrFun ((HCirc.WF.circ h).act_filter _).symm y

theorem HJob.law_toJob [HMode] [Phase] {a o : ℕ} {J : HJob} (h : J.WF a o) (hr : J.r = 0) (β : HBox a o)
    (hβ : β.Native := by rfl) : J.toJob.law = J.law β := by
  have wf := h.toJob
  obtain ⟨w, r, C⟩ := J
  obtain rfl : r = 0 := hr
  have act ψ y v := (act_toJob h rfl β ψ y v hβ).trans (congrFun (wf.gatesOp_mulVec _) y)
  exact ((law_eq ..).trans (congrArg _ (HCirc.WF.law_of_circ h wf act _))).symm

theorem Poly.hcirc_circ {Γ : Ctx} {ι ρ : Γ.ι → Type} [∀ i, Enc (ι i)] [∀ i, Enc (ρ i)] {C : ∀ i, HCirc (ι i) (ρ i)}
    (h : Poly Γ C) (hc : PBd Γ fun i => (C i).cost) : Poly Γ fun i => (C i).circ :=
  (h.hcirc_unroll (hc.of_le fun _ => HCirc.length_unroll_le)).list_flatMap (by poly [HGate.gates])

private theorem Poly.circ_own {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Enc (ι i)] {C : ∀ i, Circ (ι i)} (h : Poly Γ C) :
    Poly Γ fun i => (C i).filter (·.foreign?.isNone) :=
  h.list_filter (Poly.var.gate_cases (F := fun _ γ => γ.foreign?.isNone) (G := fun _ _ => true) (.const true)
    (.const false))

theorem Poly.hjob_toJob_gates {Γ : Ctx} {J : Γ.ι → HJob} (h : Poly Γ J) (hc : PBd Γ fun i => (J i).cost) :
    Poly Γ fun i => (J i).toJob.gates := (h.hjob_gates.hcirc_circ (hc.of_le fun _ => Nat.le_add_left ..)).circ_own

theorem Poly.hjob_toJob {Γ : Ctx} {J : Γ.ι → HJob} (h : Poly Γ J) (hc : PBd Γ fun i => (J i).cost) :
    Poly Γ fun i => (J i).toJob := by
  refine h.once ?_
  keep h
  have named : Poly Γ fun i => (J i).gates.on (fun k => UnaryNumber.mk k) fun k => UnaryNumber.mk k :=
    PolyT.tl (PolyT.tl h)
  have gates := (named.hcirc_circ (hc.of_le fun _ => (HCirc.cost_on ..).le.trans (Nat.le_add_left ..))).circ_own
  refine ((HJob.polyU_w h).mk (gates.congr fun i => ?_)).of_enc fun i => (Job.raw_eq (J i).toJob).symm
  have on : ((J i).gates.on (fun k => UnaryNumber.mk k) fun k => UnaryNumber.mk k).circ =
      (J i).gates.circ.on fun k => UnaryNumber.mk k := by
    rw [HCirc.circ, HCirc.unroll_on, List.flatMap_map, HCirc.circ, Circ.on, List.map_flatMap]
    exact List.flatMap_congr fun g _ => by cases g <;> rfl
  rw [on, HJob.toJob, Circ.on, Circ.on, List.filter_map]
  exact congrArg _ (List.filter_congr fun g _ => by cases g <;> rfl)

/-- A job is run with reversible gates for its classical computations and copies of the given circuit. -/
@[expose] def Hole.given (C : QuantumCircuit) (J : HJob) : Alg circSig (List Bool) :=
  (J.expand.fill C.unit).toJob.run fun l => .ofFn (padTo J.w l)

theorem HJob.map_padTo {a o : ℕ} {J : HJob} {β : HBox a o} {μ : PMF (List Bool)} (h : μ.map (·.take J.w) = J.law β) :
    μ.map (fun l => .ofFn (padTo J.w l)) = J.law β := by
  have : μ.map (fun l => List.ofFn (padTo J.w l)) = (J.law β).map fun l => List.ofFn (padTo J.w l) := by
    rw [← h, PMF.map_comp]
    exact congrArg μ.map (funext fun l => congrArg _ (funext fun k => by simp [padTo]))
  rw [this, HJob.law, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun p => congrArg _ (funext fun k => by simp [padTo]))

theorem StandsFor.hole_given [HMode] {C : QuantumCircuit} (h : C.WellFormed) :
    StandsFor circAns circLaws (Hole.given C) holeAns (holeLaws (C.box h C.blank))
    (HJob.WF C.inputQubits C.outputQubits) :=
  .run (S := holeSig) holeAns_of_laws (fun _ _ _ => List.length_ofFn) fun J wf => by
    have wide : HJob.WF C.inputQubits C.outputQubits J.expand := HJob.WF.expand wf
    rw [HJob.law_toJob (wide.fill (h.unit 0 0)) HJob.r_fill .empty]
    refine (HJob.map_padTo ?_).trans ((QuantumCircuit.emb_unit h).job_law wf)
    rw [← HJob.law_expand wf, ← HJob.law_fill wide, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun l => by simp [List.take_take, HJob.le_w_expand])

end QL
