/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Ket.Operator.Control
import QL.Comb.Fun

/-! # Operators on some of the qubits; gates -/

public section

namespace QL.Part1

open Crypto Matrix Ket

variable {ι κ κ' : Type}

/-! ## Some of the qubits -/

theorem extend_eq {e : κ ↪ κ'} {u : κ → Bool} {y v : κ' → Bool} (h : ∀ k, v (e k) = u k)
    (h' : ∀ k', (∀ k, e k ≠ k') → v k' = y k') : Function.extend e u y = v :=
  e.injective.extend_eq h h'

/-- New bits on the qubits `e j` that differ from the old ones at most for `j = k`. -/
theorem extend_eq_update [DecidableEq ι] {e : κ ↪ ι} {u : κ → Bool} {x : ι → Bool} (k : κ)
    (h : ∀ j ≠ k, u j = x (e j)) : Function.extend e u x = Function.update x (e k) (u k) := by
  refine extend_eq (fun j => ?_) fun i hi => Function.update_of_ne (hi k).symm ..
  obtain rfl | ne := eq_or_ne j k
  · exact Function.update_self ..
  · rw [Function.update_of_ne (e.injective.ne ne), h j ne]

/-- The qubits `e 0, e 1, …` among all qubits. -/
@[expose] noncomputable def qubits (e : κ ↪ ι) : Lens (ι → Bool) (κ → Bool) where
  get x := x ∘ e
  put x u := Function.extend e u x
  get_put _ _ := Function.extend_comp e.injective ..
  put_get _ := extend_eq (fun _ => rfl) fun _ _ => rfl
  put_put _ _ _ :=
    extend_eq (fun _ => e.injective.extend_apply ..) fun _ h => by simp [Function.extend_apply', h]

/-- One qubit. -/
@[expose] def qubit (i : ι) : Fin 1 ↪ ι := ⟨![i], fun _ _ _ => Subsingleton.elim ..⟩

/-- Two distinct qubits. -/
@[expose] def qubitPair {a b : ι} (ne : a ≠ b) : Fin 2 ↪ ι := ⟨![a, b], List.nodup_ofFn.1 (by simpa)⟩

@[simp] theorem qubit_zero (i : ι) : qubit i 0 = i := rfl
@[simp] theorem qubitPair_zero {a b : ι} (ne : a ≠ b) : qubitPair ne 0 = a := rfl
@[simp] theorem qubitPair_one {a b : ι} (ne : a ≠ b) : qubitPair ne 1 = b := rfl

theorem qubits_trans (e : ι ↪ κ) (f : κ ↪ κ') : qubits (e.trans f) = (qubits f).comp (qubits e) := by
  unfold qubits Lens.comp
  congr
  funext x u
  exact e.injective.extend_comp f.injective u x

theorem lift_qubits_apply [DecidableEq (ι → Bool)] (e : κ ↪ ι) (U : Matrix (κ → Bool) (κ → Bool) ℂ) (y x : ι → Bool)
    [Decidable (∀ j ∉ Set.range e, y j = x j)] :
    (qubits e).lift U y x = if ∀ j ∉ Set.range e, y j = x j then U (y ∘ e) (x ∘ e) else 0 := by
  refine if_congr ⟨fun h j hj => (congrFun h j).trans (Function.extend_apply' _ _ _ hj), fun h => ?_⟩ rfl rfl
  exact (extend_eq (fun _ => rfl) fun j hj => h j fun ⟨k, e⟩ => hj k e).symm

theorem lift_qubits_trans [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    (e : ι ↪ κ) (f : κ ↪ κ')
    (U : Matrix (ι → Bool) (ι → Bool) ℂ) : (qubits (e.trans f)).lift U = (qubits f).lift ((qubits e).lift U) := by
  rw [qubits_trans, Lens.lift_comp]

/-! ## Qubits that are used only as controls -/

/-- The operator `V` uses the qubit `i` only as a control: it is `|0⟩⟨0| ⊗ V₀ + |1⟩⟨1| ⊗ V₁`. -/
@[expose] def Controls (V : Matrix (ι → Bool) (ι → Bool) ℂ) (i : ι) : Prop := ∀ y x, y i ≠ x i → V y x = 0

section
variable {i : ι} [DecidableEq (ι → Bool)]

theorem controls_funMatrix {f : (ι → Bool) → ι → Bool} (h : ∀ x, f x i = x i) : Controls (funMatrix f) i :=
  fun y x ne => ite_eq_right fun e => ne (by rw [e, h])

theorem controls_lift_of_ne {e : κ ↪ ι} (U) (h : ∀ k, e k ≠ i) : Controls ((qubits e).lift U) i := fun _ _ ne =>
  ite_eq_right fun same => ne ((congrFun same i).trans (Function.extend_apply' _ _ _ fun ⟨k, e⟩ => h k e))

theorem controls_lift {e : κ ↪ ι} {U k} (h : Controls U k) : Controls ((qubits e).lift U) (e k) := fun y x ne => by
  rw [Lens.lift_apply, h _ _ ne, ite_self]

end

/-! ## Gates -/

/-- An operator on `k` qubits. -/
structure QGate : Type where
  /-- the number of qubits -/
  k : ℕ
  /-- the matrix -/
  U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ

namespace QGate

/-- The gate applied to the distinct qubits `e 0, e 1, …` -/
@[expose] noncomputable def on [Fintype ι] [DecidableEq ι] (g : QGate) (e : Fin g.k ↪ ι) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  (qubits e).lift g.U

/-- The NOT gate. -/
@[expose] def not : QGate := ⟨1, funMatrix fun x => ![!x 0]⟩

/-- The Hadamard gate. -/
@[expose] noncomputable def hadamard : QGate := ⟨1, .of fun y x => (√2 : ℂ)⁻¹ * if y 0 && x 0 then -1 else 1⟩

/-- The controlled-NOT gate; the first qubit is the control. -/
@[expose] def cnot : QGate := ⟨2, funMatrix fun x => ![x 0, x 1 ^^ x 0]⟩

/-- The Toffoli gate; the first two qubits are the controls. -/
@[expose] def toffoli : QGate := ⟨3, funMatrix fun x => ![x 0, x 1, x 2 ^^ (x 0 && x 1)]⟩

/-- The NOT, controlled-NOT and Toffoli gates. -/
@[expose] def reversible : Set QGate := {not, cnot, toffoli}

variable [Fintype ι] [DecidableEq ι]

theorem isUnitary_on {g : QGate} (hg : IsUnitary g.U) (e : Fin g.k ↪ ι) : IsUnitary (g.on e) :=
  Lens.lift_unitary _ hg

/-- A gate that changes only its qubit number `k`, as a function of its qubits. -/
private theorem on_update {n : ℕ} {f : (Fin n → Bool) → Fin n → Bool} (k : Fin n) (h : ∀ u, ∀ j ≠ k, f u j = u j)
    (e : Fin n ↪ ι) : on ⟨n, funMatrix f⟩ e = funMatrix fun x => Function.update x (e k) (f (x ∘ e) k) :=
  (Lens.lift_funMatrix ..).trans (congrArg _ (funext fun x => extend_eq_update k (h (x ∘ e))))

theorem on_not (e : Fin 1 ↪ ι) : not.on e = funMatrix fun x => Function.update x (e 0) (!x (e 0)) :=
  on_update 0 (by decide) e

theorem on_cnot (e : Fin 2 ↪ ι) : cnot.on e = funMatrix fun x => Function.update x (e 1) (x (e 1) ^^ x (e 0)) :=
  on_update 1 (by decide) e

theorem on_toffoli (e : Fin 3 ↪ ι) :
    toffoli.on e = funMatrix fun x => Function.update x (e 2) (x (e 2) ^^ (x (e 0) && x (e 1))) :=
  on_update 2 (by decide) e

theorem on_hadamard (e : Fin 1 ↪ ι) : hadamard.on e = .of fun y x =>
    if ∀ j ≠ e 0, y j = x j then (√2 : ℂ)⁻¹ * if y (e 0) && x (e 0) then -1 else 1 else 0 := by
  ext y x
  refine (lift_qubits_apply ..).trans (if_congr (forall_congr' fun j => imp_congr_left ?_) rfl rfl)
  exact not_congr (Fin.exists_fin_one.trans eq_comm)

end QGate

end QL.Part1
