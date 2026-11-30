/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.AppliedCalls
public import QL.Quantum.GateSets.Wording
public import QL.Quantum.Texts.Gates.Kit
public import QL.Quantum.Listing.Written.Fresh
public import QL.Quantum.Uniform.Template.Stg
public import QL.Quantum.Listing.Read.Kinds
import Batteries.Data.BitVec.Lemmas
public import QLStatement.Base.Tie.Given.Inserted
import QL.Comb.List.Blocks

/-! # The gates of a template are replaced by words -/

public section

/-! ## The gates of the machine and the controlled Hadamard gate, in templates -/

namespace QL

open Crypto Matrix

/-- A gate of the machine, or (`none`) the controlled Hadamard gate. -/
@[expose] def WithHad : Type := Option Crypto.Gate

namespace WithHad

instance : Enc WithHad := inferInstanceAs (Enc (Option Crypto.Gate))

instance : Gates WithHad where
  arity
    | some γ => γ.numQubits
    | none => 2
  control
    | some γ => Gates.control γ
    | none => fun j => j.1 < 1

noncomputable instance : Gates.Matrices WithHad where
  mat
    | some γ => γ.mat
    | none => GateSet.controlledHadamard

instance : Gates.Lawful WithHad where
  unitary
    | some γ => Gates.Lawful.unitary γ
    | none => GateSet.nine.unitary (5 : Fin 9)
  keeps
    | some γ => Gates.Lawful.keeps γ
    | none => by
      change ∀ (j : Fin 2) (x y : BitVec 2), decide (j.1 < 1) → GateSet.controlledHadamard x y ≠ 0 → x[j] = y[j]
      intro j x y control nonzero
      obtain rfl : j = 0 := Fin.ext (by simpa using control)
      by_contra differ
      refine nonzero ((ite_eq_right fun both => differ (both.1.trans both.2.symm)).trans (ite_eq_right ?_))
      rintro rfl
      exact differ rfl

/-- All gates. -/
@[expose] def all : List WithHad := [none, some .x, some .h, some .s, some .t, some .cnot, some .ccx]

instance : Letters WithHad where
  own := id
  letter := some ∘ some
  inv := id
  read v := all.find? (enc · = v)
  is_own := by rintro _ _ rfl; exact ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
  is_letter := by rintro _ _ ⟨⟩; exact ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
  basic _ _ := rfl
  is_inv := by
    rintro _ rfl
    exact ⟨rfl, fun _ => rfl, fun _ _ => (congrFun₂ GateSet.adjoint_controlledHadamard ..).symm⟩
  read_eq {v g} := ⟨fun found => by simpa [eq_comm] using List.find?_some found, by
    rintro rfl
    rcases g with _ | _ | _ | _ | _ | _ | _ <;> rfl⟩

instance : Letters.Fast WithHad where
  own h := h
  letter h := h.some.some
  inv h := h
  read h := by
    have known {Γ : Ctx} : Poly Γ fun _ => all := .const _
    exact known.list_find? (Poly.var.enc.eq h.weaken).decide
  mask {_ g} h := by
    have masks {Γ : Ctx} : Poly Γ fun _ => all.map fun g => (enc g, Gates.mask g) := .const _
    refine ((h.enc.list_lookup masks).option_getD .nil).congr fun i => ?_
    rcases g i with _ | _ | _ | _ | _ | _ | _ <;> rfl

/-- Templates that touch the hidden registers through calls only and have the controlled Hadamard gate. -/
abbrev mode : HMode := HMode.plain.gates WithHad

instance : @Hosts WithHad _ _ mode _ :=
  Letters.hosts (mode := mode) (fun g _ => ⟨g, rfl⟩) (fun _ _ _ _ => trivial) fun _ => rfl

/-- What the gates mean. -/
noncomputable abbrev env : HEnv := Letters.env WithHad

/-- The foreign gates of these templates in circuits. -/
noncomputable abbrev extra : Extra := mode.extra env

/-- The controlled Hadamard gate is applied as it is. -/
theorem had : @Extra.Had extra := by
  let _ := mode
  let _ := extra
  let gate : Placed 2 WithHad := ⟨none, id, Function.injective_id⟩
  have wf : Circ.WF ([gate].flatMap Placed.gates) := List.forall_mem_flatMap.2 fun p _ => Hosts.gates p
  have listed {Γ : Ctx} : Poly Γ fun _ => [gate].flatMap Placed.gates :=
    (Poly.const [.ext (Gates.foreign (G := WithHad) none) false [0] [1]]).congr fun _ => rfl
  refine .of_op fun hQ => (QOp.gates hQ (.const (UnaryNumber.mk 2)) listed fun _ => wf).congr fun _ => ?_
  rw [Placed.gatesOp_gates wf, circuitOperator, circuitOperator, Matrix.one_mul]
  exact (congrArg (submatrix · _ _) (onQubits_id _)).trans (Matrix.ext fun y x => by
    simp only [of_apply]; rfl)

end WithHad

end QL

/-! ## Templates on more qubits -/

namespace QL.Common.Template

open Crypto Quantum Matrix

variable {G G' : Type} [Gates G] [Gates G'] {t w r : ℕ} {Θ : Type}

variable (w) in
/-- The qubit `i ≥ t` holds `ρ i`. -/
@[expose] def widen (ρ : ℕ → Bool) (y : BitVec t × Θ) : BitVec w × Θ :=
  (.ofFnLE fun i => if i.1 < t then y.1.getLsbD i else ρ i, y.2)

theorem getLsbD_widen (ρ : ℕ → Bool) (y : BitVec t × Θ) {i : ℕ} (hi : i < w) :
    (widen w ρ y).1.getLsbD i = if i < t then y.1.getLsbD i else ρ i := by
  simp [widen, hi]

theorem eq_of_widen (le : t ≤ w) {ρ ρ' : ℕ → Bool} {y y' : BitVec t × Θ} (h : widen w ρ y = widen w ρ' y') :
    y = y' := by
  refine Prod.ext (BitVec.eq_of_getLsbD_eq fun i hi => ?_) (congrArg (·.2) h)
  simpa [getLsbD_widen _ _ (hi.trans_le le), hi] using congrArg (·.1.getLsbD i) h

theorem widen_false (y : BitVec t × Θ) : widen w (fun _ => false) y = (y.1.setWidth w, y.2) :=
  Prod.ext (BitVec.eq_of_getLsbD_eq fun i hi => by
    obtain low | high := lt_or_ge i t <;> simp [widen, *]) rfl

theorem embeds_wide [Gates.Matrices G] [Gates.Matrices G'] {C : QuantumCircuit G} (le : t ≤ w) (ρ : ℕ → Bool)
    {s : Step t r G'} (simple : s.Simple) :
    Ket.Embeds (widen w ρ) ((s.wide le).matrix C) (s.matrix C) := by
  have low (y : BitVec t × (Fin r → BitVec C.otherQubits)) (i : Fin t) : (widen w ρ y).1[i.castLE le] = y.1[i] := by
    simp [widen]
  have high (y y' : BitVec t × (Fin r → BitVec C.otherQubits)) (i : Fin w) (hi : t ≤ i) :
      (widen w ρ y).1[i] = (widen w ρ y').1[i] := by simp [widen, not_lt.2 hi]
  have agree (z q : BitVec t × (Fin r → BitVec C.otherQubits)) (P : Fin w → Prop) :
      (∀ i, P i → (widen w ρ z).1[i] = (widen w ρ q).1[i]) ↔ ∀ i : Fin t, P (i.castLE le) → z.1[i] = q.1[i] := by
    refine ⟨fun h i hi => (low ..).symm.trans ((h _ hi).trans (low ..)), fun h i hi => ?_⟩
    obtain lt | ge := lt_or_ge i.1 t
    exacts [(low z ⟨i, lt⟩).trans ((h ⟨i, lt⟩ hi).trans (low ..).symm), high _ _ _ ge]
  refine .of_range (fun _ _ => eq_of_widen le) (fun z q => ?_) fun p q ne => ?_
  · cases s with
    | gate g =>
      have picked y : pick (Fin.castLE le ∘ g.qubit) (widen w ρ y).1 = pick g.qubit y.1 :=
        congrArg BitVec.ofFnLE (funext fun j => low ..)
      simp only [Step.wide, Placed.move, Step.matrix, of_apply, Placed.operator, onQubits, picked, AgreeOff, agree,
        Function.comp_apply, ne_eq, Fin.castLE_inj]
      rfl
    | call b ins outs k =>
      simp only [Step.wide, Step.matrix, of_apply, agree, low, List.map_map, Function.comp_def,
        List.mem_map_of_injective (Fin.castLE_injective le)]
      rfl
    | _ => exact simple.elim
  · have inside (same : ∀ i : Fin w, t ≤ i → p.1[i] = (widen w ρ q).1[i]) : p ∈ Set.range (widen (t := t) w ρ) := by
      refine ⟨(p.1.setWidth t, p.2), .symm <| Prod.ext (BitVec.eq_of_getLsbD_eq fun i hi => ?_) rfl⟩
      obtain lt | ge := lt_or_ge i t
      · simp [getLsbD_widen _ _ hi, lt]
      · simpa [hi] using (same ⟨i, hi⟩ ge).trans (high _ _ _ ge)
    cases s with
    | gate g =>
      refine inside fun i hi => (ite_ne_right_iff.1 (ite_ne_right_iff.1 ne).2).1 i fun j e => ?_
      exact (congrArg Fin.val e).not_lt ((g.qubit j).2.trans_le hi)
    | call b ins outs k =>
      refine inside fun i hi => (ite_ne_right_iff.1 ne).1.1 i fun mem => ?_
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 mem
      exact hi.not_gt j.2
    | _ => exact simple.elim

end QL.Common.Template

/-! ## The gates of a template are replaced by words -/

namespace QL.GateSet

open Crypto Matrix Common QL.BinaryTree

/-- For each gate of `G₀` a word of at most ten gates of `𝒢`, which borrows one more qubit. -/
structure Dictionary (𝒢 : GateSet) (G₀ : Type) [Gates G₀] [Gates.Matrices G₀] : Type where
  gate {w} : Placed w G₀ → List (Placed (w + 1) 𝒢.Gate)
  short {w} (p : Placed w G₀) : (gate p).length ≤ 10
  acts {w} (p : Placed w G₀) : circuitOperator (gate p) = onQubits p.operator Fin.castSucc
  target {w} {p : Placed w G₀} {g} : g ∈ gate p → ∀ q ∈ Common.target g,
    q.1 = w ∨ ∃ i ∈ Common.target p, i.castSucc = q

/-- The words are computed in polynomial time. -/
@[expose] def Dictionary.Fast {𝒢 : GateSet} {G₀ : Type} [Gates G₀] [Gates.Matrices G₀] [Enc G₀] (W : 𝒢.Dictionary G₀) :
    Prop :=
  ∀ {Γ : Ctx} {w : Γ.ι → ℕ} {p : ∀ i, Placed (w i) G₀}, Poly Γ w → Poly Γ p → Poly Γ fun i => W.gate (p i)

namespace Wording

variable {𝒢 : GateSet} (W : 𝒢.Wording)

/-- The words for the gates of the machine. -/
noncomputable def machine : 𝒢.Dictionary Crypto.Gate where
  gate := W.gate (Nat.lt_succ_self _)
  short p := by simpa [list] using W.length_list (Nat.lt_succ_self _) [p]
  acts p := by simpa [list, circuitOperator] using! W.circuitOp_list (Nat.lt_succ_self _) [p]
  target h _ := target_gate h

private theorem is_had : Gates.Is W.had (fun j : Fin 2 => Gates.control W.had (j.cast W.had_arity.symm))
    controlledHadamard := by
  refine ⟨W.had_arity, fun _ => rfl, fun x y => ?_⟩
  have read {k l} (e : k = l) (x : BitVec k) :
      Common.word k (.ofFn fun i : Fin k => x[i]) = x ∧ Common.word l (.ofFn fun i : Fin k => x[i]) = x.cast e := by
    subst e
    refine and_self_iff.2 ?_
    ext i hi
    simp [Common.word]
  exact (congrArg₂ _ (read W.had_arity x).1 (read W.had_arity y).1).symm.trans
    ((W.had_mat ..).trans (congrArg₂ _ (read W.had_arity x).2 (read W.had_arity y).2))

/-- The same, and the controlled Hadamard gate of the set for the controlled Hadamard gate. -/
noncomputable def withHad : 𝒢.Dictionary WithHad where
  gate
    | ⟨some γ, q, hq⟩ => W.machine.gate ⟨γ, q, hq⟩
    | ⟨none, q, _⟩ => Placed.on W.had (.ofFn (Fin.castSucc ∘ q))
  short
    | ⟨some γ, q, hq⟩ => W.machine.short _
    | ⟨none, q, _⟩ => by
      simp only [Placed.on]
      split <;> simp
  acts
    | ⟨some γ, q, hq⟩ => W.machine.acts _
    | ⟨none, q, hq⟩ => (W.is_had.op ((Fin.castSucc_injective _).comp hq)).trans
      (onQubits_onQubits (Fin.castSucc_injective _) ..).symm
  target {_ p} := match p with
    | ⟨some γ, q, hq⟩ => W.machine.target
    | ⟨none, q, _⟩ => fun mem i hi => by
      obtain ⟨j, changes, place⟩ := W.is_had.target mem hi
      have placed : (q j).castSucc = i := by fin_cases j <;> exact Option.some.inj place
      refine .inr ⟨q j, ⟨j, Bool.eq_false_iff.2 fun control => ?_, rfl⟩, placed⟩
      refine @of_decide_eq_false _ (_) changes fun x y nonzero => ?_
      exact Gates.Lawful.keeps (G := WithHad) none j (x.cast W.had_arity) (y.cast W.had_arity) control
        fun zero => nonzero ((W.is_had.2.2 x y).trans zero)

variable {W} {table : BinaryTree} (known : W.table = table)
include known

theorem fast_machine : W.machine.Fast := fun hw hp => poly_gate known hw hp

theorem fast_withHad : W.withHad.Fast := fun {Γ w p} hw hp => by
  have gate : Poly Γ fun i => ((p i).gate : Option Crypto.Gate) := hp.placed_gate
  have had : Poly Γ fun i => Placed.on W.had ((List.ofFn (p i).qubit).map Fin.castSucc) :=
    .placed_on (poly_had known) ((Poly.const 2).congr fun _ => W.had_arity.symm)
      (hp.placed_qubits.list_map (Poly.var.of_enc fun _ => rfl))
  have own : Poly (Γ.ext (fun _ => Crypto.Gate) fun i γ => (p i).gate = some γ) fun x =>
      (Placed.on x.2.1 (List.ofFn (p x.1).qubit)).flatMap W.machine.gate :=
    (Poly.placed_on .var (Gates.Readable.arity .var) hp.placed_qubits.weaken).list_flatMap
      (fast_machine known hw.weaken⁺ .var)
  refine (gate.option_elim (b := fun i => Placed.on W.had ((List.ofFn (p i).qubit).map Fin.castSucc))
    (f := fun i γ => (Placed.on γ (List.ofFn (p i).qubit)).flatMap W.machine.gate) had.weakenSub own).congr fun i => ?_
  obtain ⟨_ | γ, q, hq⟩ := p i
  · exact congrArg (Placed.on W.had) List.map_ofFn
  · exact (congrArg (List.flatMap W.machine.gate) (Placed.on_self ⟨γ, q, hq⟩)).trans (List.flatMap_singleton ..)

end Wording

namespace Dictionary

variable {𝒢 : GateSet} {G₀ : Type} [Gates G₀] [Gates.Matrices G₀] (W : 𝒢.Dictionary G₀) {w r : ℕ}

/-- A gate is replaced by its word, which borrows the last qubit; the other steps are kept. -/
@[expose] noncomputable def step : Template.Step w r G₀ → List (Template.Step (w + 1) r 𝒢.Gate)
  | .gate g => (W.gate g).map .gate
  | .call b ins outs k => [.call b (ins.map .castSucc) (outs.map .castSucc) k]
  | .zero k t => [.zero k t.castSucc]
  | .swap c k k' => [.swap c.castSucc k k']

/-- The template, with one more qubit. -/
@[expose, reducible] noncomputable def template (T : Template G₀) : Template 𝒢.Gate :=
  ⟨T.qubits + 1, T.registerCount, T.blocks.map fun b => (b.1, b.2.flatMap W.step)⟩

variable {T : Template G₀}

private theorem steps_template : (W.template T).steps = T.steps.flatMap W.step := by
  simp only [Template.steps, List.flatMap_map, List.flatMap_assoc]
  refine List.flatMap_congr fun b _ => ?_
  induction b.1 <;> simp_all [List.replicate_succ]

private theorem forall_steps {P : Template.Step (T.qubits + 1) T.registerCount 𝒢.Gate → Prop}
    (h : ∀ s ∈ T.steps, ∀ s' ∈ W.step s, P s') : ∀ s ∈ (W.template T).steps, P s :=
  W.steps_template ▸ List.forall_mem_flatMap.2 h

theorem calls_template : (W.template T).calls = T.calls := by
  rw [Template.calls, steps_template, Template.calls]
  induction T.steps with
  | nil => rfl
  | cons s l ih => cases s <;> simp_all [step]

theorem once_template (h : T.Once) : (W.template T).Once := by
  refine (congrArg List.Nodup ?_).mp h
  rw [steps_template]
  induction T.steps with
  | nil => rfl
  | cons s l ih => cases s <;> simp_all [step]

theorem size_template : (W.template T).size ≤ 10 * T.size + 2 := by
  have steps : (T.steps.flatMap W.step).length ≤ 10 * T.steps.length := by
    refine (List.length_flatMap_le_mul fun s _ => ?_).trans_eq (mul_comm ..)
    cases s with
    | gate g => simpa [step] using W.short g
    | _ => simp [step]
  simp only [Template.size, steps_template]
  omega

variable {G : Type} [Gates G] [Gates.Matrices G] {C : Common.QuantumCircuit G}

theorem foldl_gates {G' : Type} [Gates G'] [Gates.Matrices G'] (l : List (Placed w G'))
    (ψ : BitVec w × (Fin r → BitVec C.otherQubits) → ℂ) (p) :
    (l.map Template.Step.gate).foldl (fun ψ s => s.matrix C *ᵥ ψ) ψ p = (circuitOperator l *ᵥ (ψ ⟨·, p.2⟩)) p.1 := by
  induction l generalizing ψ with
  | nil => simp [circuitOperator]
  | cons g l ih =>
    rw [List.map_cons, List.foldl_cons, ih, circuitOperator, ← mulVec_mulVec]
    congr 2
    funext y
    simp [Template.Step.matrix, mulVec, dotProduct, Fintype.sum_prod_type]

private theorem foldl_step {s : Template.Step w r G₀} (simple : s.Simple) (ψ) :
    (W.step s).foldl (fun ψ s => s.matrix C *ᵥ ψ) ψ = (s.wide w.le_succ).matrix C *ᵥ ψ := by
  cases s with
  | gate g =>
    funext p
    refine (foldl_gates ..).trans (.trans ?_ (foldl_gates [_] ψ p).symm)
    rw [W.acts, circuitOperator, circuitOperator, Matrix.one_mul]
    exact congrArg (fun U => (U *ᵥ _) _) (onQubits_onQubits (Fin.castSucc_injective _) ..)
  | call => rfl
  | _ => exact simple.elim

private theorem foldl_steps {l : List (Template.Step w r G₀)} (simple : ∀ s ∈ l, s.Simple) (ρ)
    (ψ : BitVec w × (Fin r → BitVec C.otherQubits) → ℂ) :
    (l.flatMap W.step).foldl (fun ψ s => s.matrix C *ᵥ ψ) (funMatrix (Template.widen _ ρ) *ᵥ ψ) =
      funMatrix (Template.widen _ ρ) *ᵥ l.foldl (fun ψ s => s.matrix C *ᵥ ψ) ψ :=
  List.foldl_flatMap.trans (List.foldl_rel (r := (· = funMatrix (Template.widen _ ρ) *ᵥ ·)) rfl fun s hs _ _ e => by
    rw [e, W.foldl_step (simple s hs), (Template.embeds_wide _ ρ (simple s hs)).mulVec])

theorem wf_template {a o : ℕ} (wf : T.WellFormed a o) : (W.template T).WellFormed a o := W.forall_steps fun s hs => by
  have := wf s hs
  cases s <;> simp_all [step, Template.Step.Formed, ← List.map_append, List.nodup_map_iff (Fin.castSucc_injective _)]

theorem plain_template (plain : T.Plain) : (W.template T).Plain := W.forall_steps fun s hs => by
  have := plain s hs
  cases s <;> simp_all [step]

theorem reads_template {a : ℕ} (reads : T.Reads a) (room : a ≤ T.qubits) : (W.template T).Reads a :=
  W.forall_steps fun s hs => by
    have own := reads s hs
    cases s with
    | gate g =>
      refine List.forall_mem_map.2 fun p hp q hq => ?_
      obtain lent | ⟨i, hi, rfl⟩ := W.target hp q hq
      exacts [room.trans lent.ge, own i hi]
    | _ => simp_all [step]

/-- The template over `𝒢` carries out what the template over `G₀` carries out. -/
theorem compiles_template {X : Type} {A B : X → Type} {D : ∀ x, Staged (A x) (B x)} {lay lay'} (plain : T.Plain)
    (h : Compiles (Template.hardware G₀ C T.qubits T.registerCount) T.steps D lay lay') :
    Compiles (Template.hardware 𝒢.Gate C (T.qubits + 1) T.registerCount) (W.template T).steps D
      (fun a => (lay a).map fun p => (p.1.setWidth _, p.2)) fun b => (lay' b).map fun p => (p.1.setWidth _, p.2) := by
  have wider (y : BitVec T.qubits) k : (y.setWidth (T.qubits + 1)).getLsbD k = y.getLsbD k := by
    obtain low | high := lt_or_ge k T.qubits
    · simp [low.trans T.qubits.lt_succ_self]
    · simp [BitVec.getLsbD_of_ge _ _ high]
  rw [steps_template]
  refine h.replace (H' := Template.hardware 𝒢.Gate C (T.qubits + 1) T.registerCount) (f := (·.flatMap W.step))
    (see := .map _)
    (ok := fun p => ∀ s ∈ p, s.Simple) plain.simple (fun _ _ => List.forall_mem_append.1)
    (fun _ _ => List.flatMap_append) ?_ ?_ ?_
  · rintro p _ _ _ U lay lay' plain ⟨apart, run⟩
    refine ⟨Apart.map apart ((setWidth_injective T.qubits.le_succ).prodMap Function.injective_id), fun x a _ hy => ?_⟩
    obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨F, z, supp, places, acts⟩ := run x a y hy'
    refine ⟨F, _, supp, fun b hb => congrArg (Option.map _) (places b hb), ?_⟩
    have lifted := W.foldl_steps plain (C := C) (fun _ => false) (Pi.single y 1)
    rw [acts] at lifted
    simpa only [mulVec_sum, mulVec_smul, funMatrix_mulVec_single, Template.widen_false] using lifted
  · rintro _ _ v lay ⟨rfl, a, d, len, path, pos, row, read⟩
    refine ⟨rfl, a, d, len, path, pos, row, fun x _ hs => ?_⟩
    obtain ⟨_, hs', rfl⟩ := Option.map_eq_some_iff.1 hs
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hs'
    simpa only [wider] using read x y.1 (congrArg (Option.map (·.1)) hy)
  · rintro _ _ v alike lay ⟨rfl, h⟩
    exact ⟨rfl, (h.sole.map (view := fun p => (p.1.setWidth _, p.2)) (rest' := ⊤)
      (fun k => .inl ⟨k, fun y => wider y.1 k⟩) fun _ _ => id).only⟩

/-- The template over `𝒢` applies what the template over `G₀` applies. -/
theorem applies_template {X : Type} {S : X → Type} {input : X → List Bool} {U : ∀ x, Staged (S x) (S x)}
    {a bits held} (h : T.Applies a C input U bits held) : (W.template T).Applies a C input U bits held := by
  obtain ⟨wf, plain, reads, one, room, fits, compiles⟩ := h
  refine ⟨W.wf_template wf, W.plain_template plain, W.reads_template reads room, one, room.trans T.qubits.le_succ,
    fun x s => (fits x s).imp_right (·.trans T.qubits.le_succ), ?_⟩
  have wider (p : Σ x, S x) := setWidth_word (l := (input p.1).takeD a false ++ bits p.2) (m := T.qubits + 1)
    (.inl (by simpa using (fits p.1 p.2).2))
  simpa only [Option.map_some, wider] using W.compiles_template plain compiles

variable {W} in
/-- The template is computed once, and its width is read from it once. -/
theorem poly_template [Enc G₀] (fast : W.Fast) {Γ : Ctx} {T : Γ.ι → Template G₀} (h : Poly Γ T) :
    Poly Γ fun i => W.template (T i) := by
  have step {Δ : Ctx} {w r : Δ.ι → ℕ} {s : ∀ i, Template.Step (w i) (r i) G₀} (hw : Poly Δ w) (hs : Poly Δ s) :
      Poly Δ fun i => W.step (s i) := by
    have kept {n} (l : List (Fin n)) : enc (l.map Fin.castSucc) = enc l := enc_map_same (fun _ => by rfl) l
    refine (Poly.sum_elim (f := fun i g => (enc (W.step (.gate (r := r i) g)))) (g := fun i _ => enc [s i])
      (poly_template_view hs) (Poly.enc ((fast hw.weaken .var).list_map
        (((Poly.const 0).mk .var).of_enc fun _ => rfl))) (hs.cons .nil).enc.weaken).of_enc fun i => ?_
    cases s i with
    | call b ins outs k => exact congrArg₂ (fun u v => (_ ⫶ _ ⫶ u ⫶ v ⫶ _) ⫶ _) (kept ins).symm (kept outs).symm
    | _ => rfl
  refine h.share fun held => (polyU_template_w held).share fun width => (PolyU.toPoly width).share fun binary => ?_
  exact (Poly.unary (Poly.un_succ width.weaken)).mk
    ((Poly.unary (polyU_template_r held).weaken.weaken).mk
      ((poly_blocks held).weaken.weaken.list_map
        (Poly.var.fst.mk (Poly.var.snd.list_flatMap (f := fun _ => W.step) (step binary.weaken.weaken .var)))))

end Dictionary

end QL.GateSet
