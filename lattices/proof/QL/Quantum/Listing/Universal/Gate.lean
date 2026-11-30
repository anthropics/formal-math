/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Jobs
public import QL.Quantum.Uniform.Op
import QL.Quantum.Uniform.Rules
public import Crypto.Asm.Arith

/-! # A uniform circuit that executes the circuit in its input

The tree machine interprets itself: one program carries out a step of the machine on a configuration, and with it the
answer of a gate is computed. A gate is a classical step followed by an operator on one qubit, which is moved to an
ancilla and back. -/

public section

namespace QL

open Crypto QL.BinaryTree Matrix
open scoped Kronecker

section
variable {Γ : Ctx} {n : Γ.ι → ℕ} {c v k : Γ.ι → BinaryTree}

/-- The first `n` bits that a tree spells. -/
private theorem Computes.unbits_take (hn : PolyU Γ n) (hv : Computes Γ v) :
    Poly Γ fun i => (v i).unbits.take (n i) := by
  have V := (inp (Γ := .flat)).hd.hd
  have N := (inp (Γ := .flat)).hd.tl
  have A := (inp (Γ := .flat)).tl
  have T : Computes .flat _ := const (nil ⫶ nil)
  refine (Poly.list_reverse (l := fun i => ((v i).unbits.take (n i)).reverse)
    ⟨loop (N.ifNil (T.cons A) (V.ifNil (T.cons A)
    ((const nil).cons ((V.tl.cons N.tl).cons ((V.hd.ifNil (const nil) T).cons A))))) hn.bd
    ((hv.cons hn.1).cons (const nil)) fun i => ?_, ((hn.bd.mul (.const 2)).add (.const 1)).of_le fun i => ?_⟩).congr
      (by simp)
  · change Loops _ _ ((_ ⫶ ofUnary (n i)) ⫶ enc ([] : List Bool)) (enc ((v i).unbits.take (n i)).reverse)
    rw [← ((v i).unbits.take (n i)).reverse.append_nil]
    generalize n i = n, v i = v, ([] : List Bool) = a
    induction n generalizing v a with
    | zero => exact .stop (by simp [ofUnary_zero])
    | succ n ih =>
      cases v with
      | nil => exact .stop (by simp [ofUnary_succ, unbits])
      | cons x v =>
        rw [unbits, List.take_succ_cons, List.reverse_cons, List.append_assoc]
        exact .go (by cases x <;> simp [ofUnary_succ]) (ih v (decide (x ≠ nil) :: a))
  · refine (leafCount_list _).trans_le (Nat.succ_le_succ ((List.sum_le_length_nsmul _ 2 ?_).trans ?_))
    · simp only [List.mem_map]
      rintro _ ⟨b, -, rfl⟩
      cases b <;> decide
    · simp

/-- The first `m` bits of the answer of a gate. -/
private theorem Poly.answer_take {m : Γ.ι → ℕ} {x : Γ.ι → List Bool} (hc : Poly Γ c) (hn : PolyU Γ n) (hx : Poly Γ x)
    (hm : PolyU Γ m) : Poly Γ fun i => (answer (c i) (n i) (x i)).take (m i) :=
  (Computes.iterate hn (hx.of_enc (b := fun i => BinaryTree.bits (x i)) fun _ => enc_bits _).1
    (hc.1.cons (.const .nil))).unbits_take hm

end

section
variable {ι : Type} [DecidableEq ι] {g : Gate ι}

/-- The bits `a` are added to the wires `o`. -/
private def addTo (o : List ι) (a : List Bool) (x : ι → Bool) : ι → Bool := fun k => x k ^^ a.getD (o.idxOf k) false

/-- The classical step of a gate. -/
private def Gate.step (g : Gate ι) (x : ι → Bool) : ι → Bool :=
  g.view.elim (fun _ => x) (Sum.elim (fun _ => x) (Sum.elim (fun p =>
    addTo p.2.2.2 ((answer p.1 p.2.1.n (p.2.2.1.map x)).take p.2.2.2.length) x)
    (Sum.elim (fun _ => x) fun p => addTo [p.2] [p.1.all x] x)))

/-- The wire of a gate on one qubit. -/
private def Gate.wire (g : Gate ι) : List ι := g.view.elim ([·]) (Sum.elim ([·]) fun _ => [])

/-- The wire is moved to the ancilla. -/
private def Gate.split (g : Gate ι) (x : ι → Bool) : Bool × (ι → Bool) :=
  ((g.wire.map x).headD false, addTo g.wire (g.wire.map x) x)

/-- The ancilla is moved to the wire. -/
private def Gate.join (g : Gate ι) (z : Bool × (ι → Bool)) : ι → Bool := addTo g.wire (g.wire.map fun _ => z.1) z.2

private def Gate.isH (g : Gate ι) : Bool := g.view.elim (fun _ => true) fun _ => false

private def Gate.phase (g : Gate ι) (b : Bool) : ℕ :=
  g.view.elim (fun _ => 0) (Sum.elim (fun _ => if b then 1 else 0) fun _ => 0)

/-- The operator on the ancilla. -/
private noncomputable def Gate.qubit (g : Gate ι) : Matrix Bool Bool ℂ :=
  (if g.isH then .of fun u v => (√2 : ℂ)⁻¹ * if u && v then -1 else 1 else 1 : Matrix Bool Bool ℂ) *
    diagonal fun b => Lang.ω₈ ^ g.phase b

private theorem Gate.step_xor {c fuel} {ins outs : List ι} : (xor c fuel ins outs).step = flip c fuel ins outs := by
  funext x k
  by_cases h : k ∈ outs <;> simp [step, view, addTo, flip, h, List.idxOf_lt_length_iff]

private theorem addTo_one (i : ι) (b : Bool) (x : ι → Bool) : addTo [i] [b] x = Function.update x i (x i ^^ b) := by
  funext k
  by_cases h : k = i <;> simp [addTo, h]

private theorem addTo_nil (o : List ι) (x : ι → Bool) : addTo o [] x = x := by funext k; simp [addTo]

private theorem Gate.step_step (hg : g.WF) (x : ι → Bool) : g.step (g.step x) = x := by
  cases g with
  | xor => rw [step_xor, flip_flip hg]
  | ccx => simp [step, view, addTo_one, all_update hg.2.2]
  | _ => rfl

private theorem Gate.join_split (x : ι → Bool) : g.join (g.split x) = x := by
  cases g <;> simp [join, split, wire, view, addTo_one, addTo_nil]

variable [Fintype ι]

private theorem Gate.supp {z x}
    (h : (g.qubit ⊗ₖ (1 : Matrix (ι → Bool) (ι → Bool) ℂ) * funMatrix g.split : Matrix _ _ ℂ) z x ≠ 0) :
    g.split (g.join z) = z := by
  obtain ⟨b, y⟩ := z
  rw [mul_funMatrix_apply, kroneckerMap_apply, mul_ne_zero_iff, one_apply, ite_ne_right_iff] at h
  obtain ⟨h, rfl, -⟩ := h
  cases g <;> cases b <;> simp_all [join, split, wire, view, addTo_one, addTo_nil, qubit, isH, phase]

private theorem Gate.op_eq (wf : g.WF) :
    funMatrix g.join * (g.qubit ⊗ₖ (1 : Matrix (ι → Bool) (ι → Bool) ℂ) * funMatrix g.split) * funMatrix g.step =
      g.op := by
  ext y x
  simp only [mul_funMatrix_apply, mul_apply (M := funMatrix _), funMatrix_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, one_apply]
  cases g with
  | xor => simp [join, split, wire, view, addTo_nil, qubit, isH, phase, step_xor, op, funMatrix_apply]
  | ccx => simp [join, split, wire, view, addTo_nil, addTo_one, qubit, isH, phase, step, op, funMatrix_apply]
  | ext => exact (not_wf_ext wf).elim
  | h i =>
    simp [join, split, wire, view, addTo_one, qubit, isH, phase, step, op]
    cases h : y i <;> simp [Function.eq_update_iff, h]
    grind
  | t i =>
    cases h : x i <;> simp [join, split, wire, view, addTo_one, qubit, isH, phase, step, op, diagonal_apply, h] <;>
      rw [← h, Function.update_eq_self] <;> grind

end

section
variable {Γ : Ctx} {w : Γ.ι → ℕ} {g : ∀ i, Gate (Fin (w i))} {x : ∀ i, Fin (w i) → Bool}

private theorem Poly.gate_of_raw (hg : Poly Γ fun i => (g i).raw) : Poly Γ g := by
  have h : Poly Γ fun i => (g i).map fun k => UnaryNumber.mk k.1 := hg.of_enc fun i =>
    congrArg (·.tl.hd) (Job.raw_eq ⟨_, [g i]⟩)
  refine PolyT.congr (PolyT.hd ((h.cons .nil).circ_on (e := fun _ u => u.n) (PolyU.toPoly .var))) fun i => ?_
  change enc (((g i).map _).map _) = _
  cases g i with
  | xor _ _ a b | ext _ _ a b =>
    change _ ⫶ _ ⫶ _ ⫶ enc (List.map _ _) ⫶ enc (List.map _ _) = _ ⫶ _ ⫶ _ ⫶ enc a ⫶ enc b
    simp only [enc_eq_list, List.map_map]; rfl
  | ccx a b =>
    change _ ⫶ _ ⫶ _ ⫶ enc (List.map _ _) ⫶ _ = _ ⫶ _ ⫶ _ ⫶ enc a ⫶ _
    simp only [enc_eq_list, List.map_map]; rfl
  | _ => rfl

@[local poly] private theorem Poly.addTo {o : ∀ i, List (Fin (w i))} {a : Γ.ι → List Bool} (ho : Poly Γ o)
    (ha : Poly Γ a) (hx : Poly Γ x) : Poly Γ fun i => addTo (o i) (a i) (x i) := by
  refine .lam hx.enum_of_fun ?_
  poly [QL.addTo]

attribute [local poly high] Poly.answer_take in
private derive_poly Gate.step given (ι := Fin w)

theorem Poly.gate_flip {c : Γ.ι → BinaryTree} {fuel : Γ.ι → ℕ} {ins outs : ∀ i, List (Fin (w i))} (hc : Poly Γ c)
    (hf : PolyU Γ fuel) (hi : Poly Γ ins) (ho : Poly Γ outs) (hx : Poly Γ x) :
    Poly Γ fun i => Gate.flip (c i) (fuel i) (ins i) (outs i) (x i) :=
  (Gate.step.poly (gate_xor hc hf hi ho) hx).congr fun _ => congrFun Gate.step_xor _

private derive_poly Gate.wire

private theorem Gate.leafCount_wire_le {w : ℕ} (g : Gate (Fin w)) : leafCount g.wire ≤ 2 * w.size + 2 := by
  have one (k : Fin w) : leafCount [k] ≤ 2 * w.size + 2 :=
    Nat.succ_le_succ (leafCount_nat_le_of_lt (k.2.trans w.lt_size_self))
  cases g
  exacts [one _, one _, Nat.le_add_left 1 _, Nat.le_add_left 1 _, Nat.le_add_left 1 _]

private theorem Poly.gate_split (hg : Poly Γ fun i => (g i).wire) (hx : Poly Γ x) :
    Poly Γ fun i => (g i).split (x i) := by
  poly [Gate.split]

private theorem Poly.gate_join {z : ∀ i, Bool × (Fin (w i) → Bool)} (hg : Poly Γ fun i => (g i).wire)
    (hz : Poly Γ z) : Poly Γ fun i => (g i).join (z i) := by
  poly [Gate.join]

end

variable {Q : QCtx}

private theorem QOp.gate_held (hQ : Q.Ok) {w : Q.all.ι → ℕ} (hw : PolyU Q.all w) {g : ∀ j, Gate (Fin (w j))}
    (hg : Poly Q.all g) (wf : ∀ j, (g j).WF) : QOp Q fun j => (g j).op := by
  have reg : Q.Reg fun j => Fin (w j) → Bool := .pi (.fin hw) .bool
  have wire := (Gate.wire.poly hg).resize ((((PBd.const 2).mul hw.bd.lg).add (.const 2)).of_le
    fun _ => Gate.leafCount_wire_le _)
  have H := (had_ite hQ (R := fun j => (g j).isH = true) (by poly [Gate.isH])).conj (C := fun _ => Bool) .bool
    (e := fun _ => finTwoEquiv.symm) Poly.var.bitEquiv_symm Poly.var.bitEquiv
  have U : QOp Q fun j => (g j).qubit :=
    (H.mul (diagonal_pow hQ .bool (f := fun j => (g j).phase) (by poly [Gate.phase]))).congr fun j => by
      rw [Gate.qubit]
      congr 1
      ext u v
      split
      exacts [Ket.had_bit u v, congrFun₂ (submatrix_one_equiv finTwoEquiv.symm) u v]
  have S := funMatrix hQ reg (.prod .bool reg) (f := fun j => (g j).split) (fun j => (g j).join)
    (wire.weaken.gate_split .var) (wire.weaken.gate_join .var) fun _ => Gate.join_split
  have X := funMatrix hQ reg reg (f := fun j => (g j).step) (fun j => (g j).step)
    (Gate.step.poly hg.weaken .var) (Gate.step.poly hg.weaken .var) fun j => Gate.step_step (wf j)
  exact ((((U.kronecker_one reg).mul S).funMatrix_mul reg (fun j z => (g j).split ((g j).join z) = z)
    (fun _ _ _ => Gate.supp) (f := fun j => (g j).join) (fun j => (g j).split) (wire.weaken.gate_join .var)
    (wire.weaken.gate_split .var) fun _ _ h => h).mul X).congr fun j => Gate.op_eq (wf j)

/-- A gate that is part of the input, on a register of `w` qubits; it is read off once. -/
theorem QOp.gate (hQ : Q.Ok) {w : Q.all.ι → ℕ} (hw : PolyU Q.all w) {g : ∀ j, Gate (Fin (w j))}
    (hg : Poly Q.all fun j => (g j).raw) (wf : ∀ j, (g j).WF) : QOp Q fun j => (g j).op :=
  share hQ hg.gate_of_raw fun hQ hg => gate_held hQ hw.weaken hg fun p => wf p.1

/-- A circuit that is part of the input is applied by a uniform circuit. -/
theorem QOp.job (hQ : Q.Ok) {J : Q.all.ι → Job} (hJ : Poly Q.all J) (wf : ∀ j, ∀ g ∈ (J j).gates, g.WF) :
    QOp Q fun j => gatesOp (J j).gates := by
  have hw : PolyU Q.all fun j => (J j).w := PolyT.hd hJ
  have hl : Poly Q.all fun j => (J j).gates.map Gate.raw :=
    PolyT.congr (PolyT.tl hJ) fun j => ((enc_eq_list _).trans (congrArg list (List.map_id _))).symm
  obtain ⟨n, hn, le⟩ := hQ.exists_le hl.un_length.bd
  let g j l : Gate (Fin (J j).w) := (J j).gates.getD l (.xor nil 0 [] [])
  have hg : QOp (Q.round n) fun p => (g p.1 p.2.1.n).op :=
    .gate (hQ.round n) hw.weaken (((hl.weaken.list_getElem?_un .var).option_getD
      (.const (Gate.raw (w := 0) (.xor nil 0 [] [])))).congr fun p => by
        simp only [g, List.getD_eq_getElem?_getD, List.getElem?_map]; cases (J p.1).gates[p.2.1.n]? <;> rfl) fun p => by
      simp only [g, List.getD_eq_getElem?_getD]
      cases h : (J p.1).gates[p.2.1.n]?
      exacts [⟨.nil, List.disjoint_nil_left _⟩, wf _ _ (List.mem_of_getElem? h)]
  refine (iter (S := fun j _ => Fin (J j).w → Bool) (V := fun j l => (g j l).op)
    (P := fun j l => gatesOp ((J j).gates.take l)) hn (one hQ (.pi (.fin hw) .bool)) hg
    fun j l _ => ?_).congr fun j => ?_
  · simp only [g, List.getD_eq_getElem?_getD, List.take_add_one]
    cases (J j).gates[l]? with
    | none =>
      have e : (Gate.xor nil 0 [] [] : Gate (Fin (J j).w)).op = 1 := by
        ext; simp [Gate.op, funMatrix_apply, one_apply, funext_iff, Gate.flip]
      simp [e]
    | some => simp [gatesOp, wordProd]
  · rw [List.take_of_length_le (by simpa using le j)]

end QL
