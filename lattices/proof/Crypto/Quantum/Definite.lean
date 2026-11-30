/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Quantum.Kraus
import Batteries.Data.BitVec.Lemmas

/-! # Qubits with a definite value -/

namespace Crypto.Quantum

open Matrix

variable {k n n' i : ℕ} {ψ : Ket n} {b : Bool}

/-- Qubit `i` is in the state `|b⟩`. -/
@[expose] public def Definite (ψ : Ket n) (i : ℕ) (b : Bool) : Prop := ∀ x : BitVec n, x.getLsbD i ≠ b → ψ x = 0

public theorem Definite.mulVec (h : Definite ψ i b) {K : Matrix (BitVec n') (BitVec n) ℂ}
    (hK : ∀ x y, K x y ≠ 0 → x.getLsbD i = y.getLsbD i) : Definite (K *ᵥ ψ) i b := fun x hx =>
  show ∑ y, K x y * ψ y = 0 from Finset.sum_eq_zero fun y _ =>
    mul_eq_zero.2 (or_iff_not_imp_left.2 fun ne => h y (hK x y ne ▸ hx))

/-- An operator on other qubits keeps the value. -/
public theorem Definite.onWires (h : Definite ψ i b) (U : Matrix (BitVec k) (BitVec k) ℂ) {q : Fin k → ℕ}
    (off : ∀ j, q j ≠ i) : Definite (onWires U q n *ᵥ ψ) i b := by
  unfold Quantum.onWires; split
  · refine h.mulVec fun x y hK => ?_
    by_cases hn : i < n
    · simpa [hn] using (ite_ne_right_iff.1 hK).1 ⟨i, hn⟩ fun j e => off j (Fin.mk.inj e)
    · simp [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hn)]
  · rwa [one_mulVec]

end Crypto.Quantum
