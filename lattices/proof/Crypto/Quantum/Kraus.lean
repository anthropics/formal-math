/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Quantum.Bank.Operations
public import Crypto.Quantum.OnWires
import Batteries.Data.BitVec.Lemmas

/-! # The operations on qubits as Kraus operators

Measurement outcomes (`measP`), fresh qubits (`extendK`) and the components of a partial trace (`traceK`); the
operations of the bank are conjugations by these and by operators on positions. -/

namespace Crypto.Quantum

open Finset Matrix

variable {W n : ℕ}

/-- The projector of outcome `m` on qubit `q` (a position past the last qubit reads 0). -/
@[expose] public def measP (q : ℕ) (m : Bool) : Matrix (BitVec W) (BitVec W) ℂ :=
  diagonal fun x => if x.getLsbD q = m then 1 else 0

public theorem measP_mulVec (q : ℕ) (b : Bool) (ψ : Ket W) :
    measP q b *ᵥ ψ = fun z => if z.getLsbD q = b then ψ z else 0 := by
  funext z; simp [measP, mulVec_diagonal]

/-- Fresh qubits: `|u⟩ ↦ |0…0 ++ u⟩` (low `W` bits `u`, high `k` bits zero). -/
@[expose] public def extendK (W k : ℕ) : Matrix (BitVec (W + k)) (BitVec W) ℂ := funMatrix fun u => glue u 0#k

/-- Partial-trace component `z`: `⟨z|` on the dropped high register (`0` if widths do not fit). -/
@[expose] public noncomputable def traceK (W V : ℕ) (z : BitVec (V - W)) : Matrix (BitVec W) (BitVec V) ℂ :=
  if h : W ≤ V then (funMatrix fun u => (glue u z).cast (Nat.add_sub_cancel' h))ᴴ else 0

/-- The component `z` reads the ket at the words whose high part is `z`. -/
public theorem traceK_eq {V : ℕ} (h : W ≤ V) (z : BitVec (V - W)) :
    traceK W V z = (funMatrix fun u => (glue u z).cast (Nat.add_sub_cancel' h))ᴴ :=
  dite_eq_left h

/-! ## The operations of the bank are these conjugations -/

/-- `measured` is conjugation by the outcome's projector. -/
public theorem measured_eq_conj (q : Fin W) (m : Bool) (σ : QState W) :
    σ.measured q m = measP q m * σ * (measP q m)ᴴ := by
  ext x y
  simp only [QState.measured, measP, of_apply, diagonal_conjTranspose, diagonal_mul, mul_diagonal, Pi.star_apply]
  split_ifs <;> simp_all [BitVec.getLsbD_eq_getElem]

/-- `extend` is conjugation by the isometry `extendK`. -/
public theorem extend_eq_conj (σ : QState W) (k : ℕ) : σ.extend k = extendK W k * σ * (extendK W k)ᴴ := by
  ext x y
  have glued (x : BitVec (W + k)) (u) : x = glue u 0#k ↔ x.extractLsb' W k = 0#k ∧ x.extractLsb' 0 W = u :=
    ⟨fun h => h ▸ ⟨extractLsb'_glue_high .., extractLsb'_glue_low ..⟩, fun h => by rw [← glue_extractLsb' x, h.1, h.2]⟩
  simp only [QState.extend, extendK, funMatrix_apply, glued, Matrix.mul_apply, of_apply, conjTranspose_apply,
    apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, ite_and]
  by_cases hx : x.extractLsb' W k = 0#k <;> by_cases hy : y.extractLsb' W k = 0#k <;> simp [hx, hy]

/-- `traceTo` is the sum of conjugations by the trace components. -/
public theorem traceTo_eq_sum_conj (W : ℕ) {V : ℕ} (σ : QState V) :
    σ.traceTo W = ∑ z : BitVec (V - W), traceK W V z * σ * (traceK W V z)ᴴ := by
  unfold QState.traceTo traceK
  split
  · ext x y
    simp [Matrix.sum_apply, Matrix.mul_apply, funMatrix_apply, apply_ite (starRingEnd ℂ), glue]
  · simp

public theorem _root_.Crypto.QBank.applyGate_eq_conj {g : Gate} {q : Fin g.numQubits → ℕ} {K : QBank}
    (h : ∀ j, q j < K.W) : K.applyGate g q = ⟨K.W, onWires g.mat q K.W * K.qs * (onWires g.mat q K.W)ᴴ⟩ := by
  rw [QBank.applyGate, show onWires g.mat q K.W = _ from onWires_eq_qubits _ id h]
  cases qubits id K.W K.W g.numQubits q <;> simp [QState.conj]

/-- A coherent call on a bank is conjugation by `oracleU` on the block's positions. -/
public theorem _root_.Crypto.QBank.oracle_eq_conj {a b : ℕ} (f : BitVec a → BitVec b) (blk : ℕ → ℕ) (K : QBank) :
    K.oracle f blk =
      ⟨K.W, onWires (oracleU f) (fun j => blk j) K.W * K.qs * (onWires (oracleU f) (fun j => blk j) K.W)ᴴ⟩ := by
  rw [QBank.oracle, onWires_eq_qubits _ blk fun j : Fin (a + b) => j.isLt]
  cases qubits blk (a + b) K.W (a + b) fun j => j with
  | none => simp
  | some q => dsimp only; rw [← queryU_eq_onQubits q.2]; rfl

/-! ## What each does to a ket -/

public theorem dot_conj {m : ℕ} (K : Matrix (BitVec m) (BitVec n) ℂ) (A : QState m) (v : Ket n) :
    star v ⬝ᵥ (Kᴴ * A * K) *ᵥ v = star (K *ᵥ v) ⬝ᵥ A *ᵥ K *ᵥ v := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]

public theorem onWires_measP {m : ℕ} {ρ : ℕ → ℕ} (hρ : Comp.IsPlacement m n ρ) {q : ℕ} (hq : q < m) (b : Bool) :
    onWires (measP q b) (fun j : Fin m => ρ j) n = measP (ρ q) b := by
  rw [onWires_placement hρ, measP, Lens.lift_diagonal]
  simp [measP, wireLens, qubitLens, pick, BitVec.getElem_ofFnLE, hq, hρ.lt q hq]

/-- The two measurement outcomes split the squared norm. -/
public theorem nsq_measP_sum (q : ℕ) (v : Ket n) : ∑ m : Bool, nsq (measP q m *ᵥ v) = nsq v := by
  simp only [nsq, measP_mulVec, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases x.getLsbD q <;> simp

public theorem extendK_isometry (W k : ℕ) : (extendK W k)ᴴ * extendK W k = 1 :=
  funMatrix_isometry fun _ _ e => (glue_inj.1 e).1

@[simp] public theorem extendK_zero (W : ℕ) : extendK W 0 = 1 := by
  ext (x : BitVec W) u
  simp [extendK, funMatrix_apply, glue, Matrix.one_apply]

@[simp] public theorem traceK_self (W : ℕ) (z : BitVec (W - W)) : traceK W W z = 1 := by
  ext x u
  have : (z ++ x).cast (by omega) = x := by ext i hi; simp [BitVec.getElem_append, hi]
  simp [traceK, funMatrix_apply, glue, this, Matrix.one_apply, eq_comm]

public theorem extendK_mulVec_zero (W k : ℕ) : extendK W k *ᵥ Ket.zero W = Ket.zero (W + k) := by
  rw [extendK, funMatrix_mulVec_single]
  exact congrArg (Pi.single · 1) ((glue_zero _).trans (BitVec.setWidth_zero ..))

/-- Fresh qubits keep the squared norm. -/
public theorem nsq_extendK_mulVec (W k : ℕ) (v : Ket W) : nsq (extendK W k *ᵥ v) = nsq v :=
  nsq_mulVec_of_isometry _ (extendK_isometry W k) v

/-- The trace components split the squared norm. -/
public theorem nsq_traceK_sum {V : ℕ} (hW : W ≤ V) (v : Ket V) :
    ∑ z : BitVec (V - W), nsq (traceK W V z *ᵥ v) = nsq v := by
  simp only [nsq, traceK_eq hW, conjTranspose_funMatrix_mulVec]
  rw [← (castEquiv (Nat.add_sub_cancel' hW)).sum_comp, sum_split, Finset.sum_comm]
  rfl

end Crypto.Quantum
