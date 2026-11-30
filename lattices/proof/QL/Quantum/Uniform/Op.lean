/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Uniform.Staged.QStg
public import QL.Quantum.Uniform.Flat

/-! # Uniform circuits that apply an operator (P01 Definition A.8, Convention A.9, Fact A.10 (a))

`QOp Q U` is the case of one stage of `QStg`; its rules are those for stages, followed by `QStg.fused`. -/

public section

namespace QL

open Crypto Matrix QL.BinaryTree Staged

variable {Q Q' : QCtx} {A B C : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc (B j)] [∀ j, Enc (C j)] [Extra]

namespace QOp

variable {U U' : ∀ j, Matrix (B j) (A j) ℂ}

/-- The T gate. -/
theorem t (hQ : Q.Ok) : QOp Q fun _ => diagonal fun u : Bool => bif u then Lang.ω₈ else 1 :=
  intro hQ (.of_small QCtx.Reg.bool) (.of_small QCtx.Reg.bool) (G := fun _ => [.t ⟨1, 0⟩])
    ⟨.const _, .rows 2 (.const 1) (.const 1) (by simp [Circ.wires, Gate.wires])⟩
    (fun _ => Circ.wf_cons.2 ⟨trivial, Circ.wf_nil⟩) fun j u => by
      simp only [Circ.act_cons, Circ.act_nil, Gate.act_t_ket, lay_bool']
      cases u <;> simp

variable [Phase]

theorem congr (h : QOp Q U) (e : ∀ j, U j = U' j) : QOp Q U' := funext e ▸ h

theorem src (h : QOp Q U) : Q.Reg A := (QStg.src h).small

theorem tgt (h : QOp Q U) : Q.Reg B := (QStg.tgt h).small

/-- What `QOp` means on basis states; converse: `QOp.intro`. -/
theorem built [∀ j, Fintype (B j)] (h : QOp Q U) :
    ∃ G, Wired Q.par G ∧ (∀ i, (G i).WF) ∧ ∀ j, Impl (G (Q.π j)) (Q.all.inp j) (U j) := h.impl

theorem mul [∀ j, Fintype (B j)] {V : ∀ j, Matrix (C j) (B j) ℂ} (hV : QOp Q V) (hU : QOp Q U) :
    QOp Q fun j => V j * U j := (hU.seq hV).fused fun _ => mat_seq ..

/-- The Hadamard gate. -/
theorem h (hQ : Q.Ok) : QOp Q fun _ => (.of fun u v => (√2 : ℂ)⁻¹ * if u && v then -1 else 1 : Matrix Bool Bool ℂ) :=
  intro hQ (.of_small QCtx.Reg.bool) (.of_small QCtx.Reg.bool) (G := fun _ => [.h ⟨1, 0⟩])
    ⟨.const _, .rows 2 (.const 1) (.const 1) (by simp [Circ.wires, Gate.wires])⟩
    (fun _ => Circ.wf_cons.2 ⟨trivial, Circ.wf_nil⟩) fun j u => by
      simp only [Circ.act_cons, Circ.act_nil, Gate.act_h_ket, lay_bool, lay_bool']
      cases u <;> simp [add_comm]

/-- Any list of gates on a register of qubits. -/
theorem gates (hQ : Q.Ok) {n : Q.par.ι → ℕ} (hn : PolyU Q.par n) {D : ∀ i, Circ (Fin (n i))} (hD : Poly Q.par D)
    (wf : ∀ i, (D i).WF) : QOp Q fun j => gatesOp (D (Q.π j)) := by
  have two (b : Bool) : leafCount b ≤ 2 := by cases b <;> simp [leafCount]
  have hA : Q.Reg fun j => Fin (n (Q.π j)) → Bool :=
    .of_le (hQ.pbd ((PolyEnum.fin hn).leafCount.add (hn.bd.mul (.const 2)))) fun _ u _ =>
      (leafCount_fun_le u fun _ => two _).trans_eq (by rw [Enumeration.card_fin])
  obtain ⟨C, hC, wf, h⟩ :=
    exists_impl_gates hn (PolyEnum.fin hn).leafCount (by poly) wf .nil
    (.rows 0 (.const 0) (.const 0) (by simp)) (hD.leafCount.of_le fun _ => Circ.length_wires_le _) (by simp)
    (e := .refl Bool) 2 two .self .self
  exact intro hQ (.of_small hA) (.of_small hA) hC wf fun _ => h _ _ (.refl _) (by simp)

/-- P01 Convention A.9, Input: the input is computed by a larger circuit. -/
theorem via {A B : Q'.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc (B j)] {U : ∀ j, Matrix (B j) (A j) ℂ}
    (h : QOp Q' U) (hQ : Q.Ok) {φ₀ φ} (H : Q.Hom Q' φ₀ φ) : QOp Q fun j => U (φ j) := QStg.via h hQ H

/-- P01 Convention A.9, Classical computations: `x` is computed once, read, and uncomputed afterward. -/
theorem share {X : Q.all.ι → Type} [∀ j, Enc (X j)] (hQ : Q.Ok) {x : ∀ j, X j} (hx : Poly Q.all x)
    (h : (Q.ext X fun j v => v = x j).Ok → Poly (Q.all.ext X fun j v => v = x j) (fun p => x p.1) →
      QOp (Q.ext X fun j v => v = x j) fun p => U p.1) : QOp Q U :=
  (h (hQ.ext (.of_le hx.leafCount fun _ _ e => e ▸ le_rfl))
    ((Poly.var.congr fun p => p.2.2).resize hx.leafCount.weaken)).via hQ (.cut (P := fun j v => v = x j) hx fun _ =>
      rfl)

/-- The circuits for `V j 0, V j 1, …, V j (n - 1)` one after the other. -/
theorem iter {n : Q.par.ι → ℕ} {S : Q.all.ι → ℕ → Type} [∀ j l, Enc (S j l)] [∀ j l, Fintype (S j l)]
    {P : ∀ j l, Matrix (S j l) (A j) ℂ} {V : ∀ j l, Matrix (S j (l + 1)) (S j l) ℂ} (hn : PolyU Q.par n)
    (h₀ : QOp Q fun j => P j 0) (hV : QOp (Q.round n) fun p => V p.1 p.2.1.n)
    (hP : ∀ j, ∀ l < n (Q.π j), P j (l + 1) = V j l * P j l) : QOp Q fun j => P j (n (Q.π j)) := by
  let W j : ∀ l, Staged (A j) (S j l) := Nat.rec (.step (P j 0)) fun l W => W ⨾ .step (V j l)
  have mat j : ∀ l ≤ n (Q.π j), (W j l).mat = P j l := Nat.rec (fun _ => rfl) fun l ih hl =>
    (mat_seq ..).trans (by rw [hP j l hl, ← ih (Nat.le_of_succ_le hl)]; rfl)
  exact (QStg.chain (R := fun _ _ => ⊤) (W := W) hn (fun _ _ => rfl) h₀ hV).fused fun j => mat j _ le_rfl

end QOp

/-- The gates `D` depend on the parameters only, and `m` is the content of the wires at the beginning. -/
theorem QState.flat [Phase] {Q : QCtx} {W : Q.all.ι → Type} [∀ j, Enc (W j)] [∀ j, Fintype (W j)] {ψ : ∀ j, W j → ℂ}
    (h : QState Q ψ) : ∃ (n : Q.par.ι → ℕ) (D : ∀ i, Circ (Fin (n i))) (m : ∀ j, Fin (n (Q.π j)) → Bool),
      PolyU Q.par n ∧ (Poly Q.par fun i => (D i).on fun k => UnaryNumber.mk k) ∧ (∀ i, (D i).WF) ∧
      (∃ S, InputWires Q.par D S ∧ ∀ j, List.ofFn (m j) = (S (Q.π j)).map (lay (tapes [Q.all.inp j]))) ∧
      (∀ j w, 2 * leafCount (w : W j) ≤ n (Q.π j) + 1) ∧
      ∀ j, gatesOp (D (Q.π j)) *ᵥ Ket.ket (m j) = funMatrix (fun w i => m j i ^^ (enc w).prefixCode.getD i false) *ᵥ
        ψ j := by
  obtain ⟨C, wired, wf, impl⟩ := h.built
  obtain ⟨b, hb, small⟩ := h.tgt
  obtain ⟨n, D, e, hn, hD, wf, ⟨S, hS, input⟩, on, -, fit⟩ := h.ok.flat wired wf (hb.add (.const 1))
  refine ⟨n, D, fun j => lay (tapes [Q.all.inp j]) ∘ e _, hn, hD, wf, ⟨S, hS, fun _ => input ..⟩,
    fun j w => by have := small j w trivial; have := (fit j).1; omega, fun j => ?_⟩
  have := impl j ()
  simp only [← (on _).2, (fit j).2.2 _ _ (le_add_right (small j _ trivial)),
    (fit j).2.2 _ (enc ()) (Nat.le_add_left ..)] at this
  have blank (k) : (enc ()).prefixCode.getD k false = false := by cases k <;> rfl
  rw [(wf _).gatesOp_mulVec, ← Amp.ket_eq]
  simp only [blank, Bool.xor_false] at this
  refine (Circ.act_of_on (on _).1 this).trans (funext fun z => ?_)
  simp [mulVec, dotProduct, funMatrix_apply, Amp.ket_eq, Pi.single_apply]

end QL
