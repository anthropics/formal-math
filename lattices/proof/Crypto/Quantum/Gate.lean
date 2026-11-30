/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Quantum.Bank.OnQubits
import Crypto.Util.Sqrt
import Crypto.Words.BitVec

/-! # The gates: finitely many unitaries on at most three qubits; X, CNOT and CCX permute the basis states -/

namespace Crypto

open Matrix

public instance : Fintype Gate := ⟨{.x, .h, .s, .t, .cnot, .ccx}, fun g => by cases g <;> simp⟩

public theorem Gate.numQubits_le (g : Gate) : g.numQubits ≤ 3 := by cases g <;> decide

/-- A sum over `BitVec 1` is its two terms. -/
public theorem sum_bv1 {M : Type} [AddCommMonoid M] (f : BitVec 1 → M) : ∑ x, f x = f 0#1 + f 1#1 := by
  rw [show (Finset.univ : Finset (BitVec 1)) = {0#1, 1#1} by decide, Finset.sum_pair (by decide)]

public theorem gate_mat_unitary (g : Gate) : g.matᴴ * g.mat = 1 := by
  cases g with
  | x | cnot | ccx => exact funMatrix_isometry (by decide)
  | h =>
    ext u v
    have h2 := inv_sqrt_two_mul_self
    rcases u.eq_zero_or_eq_one with rfl | rfl <;> rcases v.eq_zero_or_eq_one with rfl | rfl <;>
      rw [Matrix.mul_apply, sum_bv1] <;> simp +decide [Gate.mat, h2] <;> norm_num
  | s =>
    ext u v
    rcases u.eq_zero_or_eq_one with rfl | rfl <;> rcases v.eq_zero_or_eq_one with rfl | rfl <;>
      simp +decide [Gate.mat, Matrix.mul_apply]
  | t =>
    ext u v
    rcases u.eq_zero_or_eq_one with rfl | rfl <;> rcases v.eq_zero_or_eq_one with rfl | rfl <;>
      simp +decide [Gate.mat, Matrix.mul_apply, Complex.ext_iff]
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

namespace Quantum

variable {n : ℕ}

/-- The action of a classical gate at the positions `q`; the identity for the other gates. -/
@[expose] public def gateMap : (g : Gate) → (Fin g.numQubits → Fin n) → BitVec n → BitVec n
  | .x, q => flipIf true (q 0)
  | .cnot, q => fun u => flipIf u[(q 0 : ℕ)] (q 1) u
  | .ccx, q => fun u => flipIf (u[(q 0 : ℕ)] && u[(q 1 : ℕ)]) (q 2) u
  | .h, _ | .s, _ | .t, _ => id

variable {g : Gate} (hg : g = .x ∨ g = .cnot ∨ g = .ccx)
include hg

public theorem onQubits_gateMap {q : Fin g.numQubits → Fin n} (hq : q.Injective) :
    onQubits g.mat q = classicalU (gateMap g q) := by
  have : g.mat = funMatrix (gateMap g id) := by
    rcases hg with rfl | rfl | rfl <;> exact congrArg funMatrix (funext (by decide))
  rw [this, onQubits_funMatrix hq]
  refine congrArg funMatrix (funext fun u => ((eq_setBits_iff hq ..).2 ⟨fun i hi => ?_, ?_⟩).symm)
  · rcases hg with rfl | rfl | rfl <;> exact (getElem_flipIf_ne _ _ (hi _).symm).symm
  · have (a b : Fin g.numQubits) : (q a : ℕ) = q b ↔ (a : ℕ) = b :=
      Fin.val_inj.trans (hq.eq_iff.trans Fin.ext_iff)
    ext; rcases hg with rfl | rfl | rfl <;> simp [gateMap, getElem_pick', getElem_flipIf, this]

public theorem gateMap_gateMap (q : Fin g.numQubits → Fin n) (hq : q.Injective) (u : BitVec n) :
    gateMap g q (gateMap g q u) = u := by
  rcases hg with rfl | rfl | rfl <;> simp [gateMap, getElem_flipIf, Fin.val_inj, hq.eq_iff, flipIf_flipIf]

end Quantum

end Crypto
