/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Circuits.GivenPair
public import QL.P01.Stab.Conversion.Staged
public import QL.Quantum.Stages.Rules.Along
public import QL.Quantum.Staged.LongRules.Socket
import QL.Quantum.Texts.Close.Near
import QL.Quantum.Stages.Count
import QL.Quantum.Stages.Rules.Forms
import QL.Quantum.Uniform.Staged.QAll

/-! # `Prep` and the circuit for the controlled action, given as data, are parts of uniform circuits -/

public section

namespace QL

open Crypto Crypto.Quantum Matrix Ket Staged Common Stab

theorem Common.QuantumCircuit.count_staged {G : Type} [Gates G] [Gates.Matrices G] (C : QuantumCircuit G)
    (x : Fin C.inputQubits → Bool) (a : ℕ) :
    (C.staged x).count a = 0 := by
  simp only [QuantumCircuit.staged, count_seq, count_adj, count_map, zero_add, add_zero]
  induction C.gates.length <;> simp_all [iter, holdsBits]

/-- If a unitary operator acts as a unitary operator on some basis states, it keeps the others apart. -/
theorem Restricts.of_unitary {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {f : A → B}
    (inj : f.Injective) {U₀ : Matrix A A ℂ} {U : Matrix B B ℂ} (h₀ : IsUnitary U₀) (h : IsUnitary U)
    (eq : ∀ b a, U (f b) (f a) = U₀ b a) (out : ∀ b a, b ∉ Set.range f → U b (f a) = 0) : Restricts f f U₀ U := by
  refine ⟨inj, inj, eq, out, fun b a off => ?_⟩
  have row {C : Type} [Fintype C] [DecidableEq C] {V : Matrix C C ℂ} (hV : IsUnitary V) (c) :
      ∑ c', ‖V c c'‖ ^ 2 = 1 := by
    have diagonal := congrFun₂ (mul_eq_one_comm.1 hV : V * Vᴴ = 1) c c
    simp only [mul_apply, conjTranspose_apply, one_apply_eq, Complex.star_def, Complex.mul_conj'] at diagonal
    exact_mod_cast diagonal
  have inside : ∑ c ∈ Finset.univ.image f, ‖U (f b) c‖ ^ 2 = 1 := by
    rw [Finset.sum_image inj.injOn]
    simpa only [eq] using row h₀ b
  have rest := Finset.sum_compl_add_sum (Finset.univ.image f) fun c => ‖U (f b) c‖ ^ 2
  rw [inside, row h, add_eq_right, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at rest
  simpa using rest a (by simpa using off)

namespace Sieve.Circuits

open F2

variable {G : Type} [Gates G]

/-- Small circuits have short descriptions. -/
theorem short [Enc G] {m : ℕ} (names : ∀ g : G, leafCount g ≤ m) {Γ : Ctx} {n Q : Γ.ι → ℕ} {D : ∀ i, Circuits (n i) G}
    (hQ : PBd Γ Q) (size : ∀ i, (D i).prepCircuit.size ≤ Q i ∧ (D i).actCircuit.size ≤ Q i) :
    PBd Γ fun i => leafCount (D i) := by
  have circuit {C : Common.QuantumCircuit G} {Q : ℕ} (h : C.size ≤ Q) :
      leafCount C ≤ (2 * Q + (m + 3)) * (Q + 1) * (Q + 2) :=
    (C.leafCount_le_of_gates (c := 2 * Q + (m + 3)) (by omega) fun g _ => by have := names g; omega).trans
      (by gcongr; exact (Nat.log2_le_self _).trans h)
  have each : PBd Γ fun i => (2 * Q i + (m + 3)) * (Q i + 1) * (Q i + 2) :=
    ((((PBd.const 2).mul hQ).add (.const _)).mul (hQ.add (.const 1))).mul (hQ.add (.const 2))
  exact (each.add each).of_le fun i => Nat.add_le_add (circuit (size i).1) (circuit (size i).2)

variable [Gates.Matrices G]

section
variable {n : ℕ} {Γ : Type} {D : Circuits n G} {x : Fin D.a → Bool} {code : Γ → Fin n → Bool}

theorem count_prepare (a : ℕ) : (D.prepare x).count a = 0 := by simp [prepare, QuantumCircuit.count_staged]

theorem count_action (g : Γ) (a : ℕ) : (D.action x code g).count a = 0 := QuantumCircuit.count_staged ..

theorem mat_prep (y z) : (D.prep x).mat (y, z) () = if z = fun _ => false then (D.prepare x).mat y () else 0 := by
  simp only [prep, mat_seq, mat_map, mul_apply, funMatrix_apply, Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable [Gates.Lawful G] (wf : D.WF)
include wf

theorem nsq_prepare : nsq ((D.prepare x).mat · ()) = 1 := by
  have forget := funMatrix_isometry (f := (Prod.fst : D.prepCircuit.Work → _))
    fun _ _ same => Prod.ext same (Subsingleton.elim ..)
  have state : ((D.prepare x).mat · ()) =
      funMatrix Prod.fst *ᵥ (D.prepCircuit.block x *ᵥ ket D.prepCircuit.clear) := by
    rw [prepare, mat_map_seq, mat_seq, mat_map, QuantumCircuit.mat_staged, mulVec_mulVec, mulVec_single_one]
    rfl
  rw [state, nsq_mulVec_of_isometry _ forget, nsq_mulVec_of_isometry _ (wf.1.isUnitary_block x), nsq_ket]

/-- The action on the basis states whose ancillas are zero. -/
theorem Source.restricts [Group Γ] {U H ε₁} (h : D.Source x code U H ε₁) (g : Γ) :
    Restricts (·, fun _ => false) (·, fun _ => false) (U.act g) (D.action x code g).mat :=
  .of_unitary (Prod.mk_left_injective _) (U.unitary g) (QuantumCircuit.mat_staged (G := G) _ ▸ wf.2.isUnitary_block _)
    (fun y y' => (h.acts g y _ y').trans (ite_eq_left rfl))
    fun p y' off => (h.acts g p.1 p.2 y').trans (ite_eq_right fun same => off ⟨p.1, Prod.ext rfl same.symm⟩)

end

variable [Extra]
  [Gates.Lawful G] [Enc G] {Q : QCtx} {n : Q.par.ι → ℕ} {D : ∀ i, Circuits (n i) G}
  {x : ∀ j, Fin (D (Q.π j)).a → Bool} (hQ : Q.Ok) (hD : Poly Q.par D) (wf : ∀ i, (D i).WF) (hx : Poly Q.all x)
include hQ hD

omit [Gates.Matrices G] [Gates.Lawful G] in
/-- The qubits of `Prep` are fresh, and all of them belong to the register. -/
private theorem ends : QStg Q False ⊤ ⊤ (fun j => map fun _ : Unit => (D (Q.π j)).prepCircuit.clear) ∧
    QStg Q False ⊤ ⊤ fun j => map (Prod.fst : (D (Q.π j)).prepCircuit.Work → _) := by
  have first : Poly Q.all fun j => (D (Q.π j)).prepCircuit := hQ.poly (PolyT.hd hD)
  have clear := first.circuit_clear
  have outputs := first.circuit_o
  have work := first.reg_work
  exact ⟨.injection (fun _ _ => ()) (fun _ _ => rfl) clear.weaken (hB := work),
    .injection (fun j y => (y, (D (Q.π j)).prepCircuit.clear.2)) (fun _ _ => Prod.ext rfl (Subsingleton.elim ..))
      Poly.var.fst (Poly.var.mk clear.snd.weaken)⟩

include wf hx

omit hQ in
/-- The gates of `Prep` may be sockets. -/
theorem lstg_prepare [Sockets] (hQ : Q.Fine) {good : G → Prop} (native : Gates.Native (al := Sockets.allowed) good)
    (uses : ∀ i, ∀ p ∈ (D i).prepGates, good p.gate) : LStg Q False (fun _ => 0) (fun _ => 0) (fun _ => 1)
      (fun _ => .cell) ⊤ (fun _ => .cell) ⊤ fun j => (D (Q.π j)).prepare (x j) :=
  have ⟨fresh, register⟩ := ends hQ.ok hD
  (LStgX.small hQ fresh).seq ((LStg.circuit hQ (PolyT.hd hD) (fun i => (wf i).1) hx native
    (by simpa [QuantumCircuit.gates] using uses)).seq (.small hQ register))

omit hQ in
/-- The same, beside the ancillas of the action. -/
theorem lstg_prep [Sockets] (hQ : Q.Fine) {good : G → Prop} (native : Gates.Native (al := Sockets.allowed) good)
    (uses : ∀ i, ∀ p ∈ (D i).prepGates, good p.gate) : LStg Q False (fun _ => 0) (fun _ => 0) (fun _ => 1)
      (fun _ => .cell) ⊤ (fun _ => .cell) ⊤ fun j => (D (Q.π j)).prep (x j) :=
  have second : Poly Q.all fun j => (D (Q.π j)).actCircuit := hQ.ok.poly (PolyT.tl hD)
  (lstg_prepare hD wf hx hQ native uses).seq (.small hQ (.injection (fun _ => Prod.fst) (fun _ _ => rfl)
    (Poly.var.mk second.circuit_clear.snd.weaken) (hA := .pi (.fin second.circuit_o) .bool)
    (hB := second.reg_work)))

theorem actingOn {rev : Prop} {Γ : Q.all.ι → Type} [∀ j, Enc (Γ j)] {code : ∀ j, Γ j → Fin (n (Q.π j)) → Bool}
    (hΓ : Q.Reg Γ) (hc : Poly (Q.on Γ) fun p => code p.1 p.2.1) {good : G → Prop} (native : Gates.Native good)
    (uses : ∀ i, ∀ p ∈ (D i).actGates, good p.gate) : Acting Q rev ⊤ fun j => (D (Q.π j)).action (x j) (code j) :=
  have second : Poly Q.par fun i => (D i).actCircuit := PolyT.tl hD
  ⟨hQ, hΓ, .of_small (hQ.poly second).reg_work, QStg.circuitOn (Q := Q.reg Γ) (hQ.ext hΓ) second (fun i => (wf i).2)
    (hx.weaken.fin_append hc) native (by simpa [QuantumCircuit.gates] using uses)⟩

end Sieve.Circuits

end QL
