/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Quantum.Bank.Kron
import Crypto.Quantum.Bank.OnQubits

/-! # The partial trace against the other operations of the bank

What acts on the qubits that are kept commutes with `traceTo`; a unitary on the qubits traced out is not seen; two
traces are one; qubits that are `|0⟩` can be traced out and taken afresh. -/

namespace Crypto

open scoped Matrix

variable {a b k W V : ℕ}

/-- `A` on the kept qubits is `A` on the trace; an isometry `B` on the others is not seen. -/
theorem traceTo_conj_kron (A : QState a) {B : QState b} (hB : Bᴴ * B = 1) (σ : QState (a + b)) :
    QState.traceTo a (A.kron B * σ * (A.kron B)ᴴ) = A * σ.traceTo a * Aᴴ := by
  ext x y
  have col (v v' : BitVec b) : ∑ z, B z v * star (B z v') = if v' = v then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using congrFun (congrFun hB v') v
  simp only [traceTo_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, sum_split, kron_apply, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  calc _ = ∑ u', ∑ v', ∑ u, ∑ v, A x u * σ (glue u v) (glue u' v') * star (A y u') * ∑ z, B z v * star (B z v') := by
        simp only [Finset.mul_sum]
        iterate 4 rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [col, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- A gate on kept qubits commutes with the partial trace. -/
public theorem traceTo_conj_kept (h : W ≤ V) (U : Matrix (BitVec k) (BitVec k) ℂ) (q : Fin k → Fin W) (σ : QState V) :
    QState.traceTo W (onQubits U (fun j => (q j).castLE h) * σ * (onQubits U fun j => (q j).castLE h)ᴴ) =
      onQubits U q * σ.traceTo W * (onQubits U q)ᴴ := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  exact onQubits_castAdd U q ▸ traceTo_conj_kron _ (by simp) σ

/-- A unitary on qubits that are traced out is not seen. -/
public theorem traceTo_conj_dropped (h : W ≤ V) {U : Matrix (BitVec k) (BitVec k) ℂ} (hU : Uᴴ * U = 1)
    {q : Fin k → Fin V} (hq : Function.Injective q) (high : ∀ j, W ≤ q j) (σ : QState V) :
    QState.traceTo W (onQubits U q * σ * (onQubits U q)ᴴ) = σ.traceTo W := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  let q' (j : Fin k) : Fin b := ⟨q j - W, by have := high j; omega⟩
  have e : q = shift W q' := funext fun j => Fin.ext (Nat.add_sub_cancel' (high j)).symm
  rw [e, onQubits_shift, traceTo_conj_kron _ (onQubits_unitary (Function.Injective.of_comp (e ▸ hq :)) hU)]; simp

/-- A measurement of a kept qubit commutes with the partial trace. -/
public theorem traceTo_measured (h : W ≤ V) (q : Fin W) (m : Bool) (σ : QState V) :
    (σ.measured (q.castLE h) m).traceTo W = (σ.traceTo W).measured q m := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  ext x y
  simp only [traceTo_apply, QState.measured, Matrix.of_apply, Fin.getElem_fin, Fin.val_castLE, getElem_glue_lo]
  split <;> simp

/-- Two partial traces are one. -/
public theorem traceTo_traceTo {T : ℕ} (h : T ≤ W) (h' : W ≤ V) (σ : QState V) :
    (σ.traceTo W).traceTo T = σ.traceTo T := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h'
  ext x y
  simp only [traceTo_apply_cast (Nat.add_assoc T b c).symm, sum_split, traceTo_apply, glue_assoc]

/-- A state whose top `k` qubits are `|0⟩` is its trace with `k` fresh qubits. -/
public theorem extend_traceTo (σ : QState (W + k))
    (h : ∀ x y, x.extractLsb' W k ≠ 0 ∨ y.extractLsb' W k ≠ 0 → σ x y = 0) : (σ.traceTo W).extend k = σ := by
  ext x y
  rw [QState.extend, Matrix.of_apply, traceTo_apply]
  split
  · next h0 =>
    rw [Finset.sum_eq_single 0 (fun z _ hz => h _ _ (.inl (by rwa [extractLsb'_glue_high]))) (by simp)]
    conv_rhs => rw [← glue_extractLsb' x, ← glue_extractLsb' y, h0.1, h0.2]
  · next h0 => exact (h x y (not_and_or.1 h0)).symm

end Crypto
