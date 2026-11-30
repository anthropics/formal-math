/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Typed.Qubits
public import QL.Quantum.Ops.Words

/-! # The gates of the machine as operators on qubits

The NOT, Hadamard, controlled-NOT and Toffoli gates of the machine are those that P01 Definition A.8 names. -/

public section

namespace QL.Part1

open Crypto Matrix Ket

namespace QGate

private theorem classicalU_bits {k : ℕ} {π : BitVec k → BitVec k} {f : (Fin k → Bool) → Fin k → Bool}
    (h : ∀ u v, u = π v ↔ bitsEquiv _ u = f (bitsEquiv _ v)) :
    classicalU π = (funMatrix f).submatrix (bitsEquiv _) (bitsEquiv _) :=
  ext fun u v => if_congr (h u v) rfl rfl

theorem mat_x : Crypto.Gate.x.mat = not.U.submatrix (bitsEquiv _) (bitsEquiv _) := classicalU_bits (by decide)

theorem mat_cnot : Crypto.Gate.cnot.mat = cnot.U.submatrix (bitsEquiv _) (bitsEquiv _) := classicalU_bits (by decide)

theorem mat_ccx : Crypto.Gate.ccx.mat = toffoli.U.submatrix (bitsEquiv _) (bitsEquiv _) := classicalU_bits (by decide)

theorem mat_h : Crypto.Gate.h.mat = hadamard.U.submatrix (bitsEquiv _) (bitsEquiv _) := by
  ext u v
  simp only [Crypto.Gate.mat, hadamard, of_apply, submatrix_apply, mul_ite, mul_neg, mul_one]
  exact if_congr (by decide +revert) rfl rfl

theorem root_mul_root :
    Complex.exp (2 * Real.pi * Complex.I / 16) * Complex.exp (2 * Real.pi * Complex.I / 16) = Lang.ω₈ := by
  rw [← Complex.exp_add, ← exp_eighth]
  exact congrArg _ (by ring)

end QGate

open Elem

/-- The operator `U` on words as a gate on qubits. -/
@[expose] def gateOf {k : ℕ} (U : Matrix (BitVec k) (BitVec k) ℂ) : QGate :=
  ⟨k, U.submatrix (bitsEquiv k).symm (bitsEquiv k).symm⟩

/-- The gates of `G` as operators on qubits. -/
@[expose] def gateSet (G : Type) [Gates G] [Gates.Matrices G] : Set QGate :=
  Set.range fun g : G => gateOf (Gates.Matrices.mat g)

theorem gateOf_submatrix (g : QGate) : gateOf (g.U.submatrix (bitsEquiv _) (bitsEquiv _)) = g :=
  congrArg (QGate.mk _) (ext fun _ _ => congrArg₂ g.U ((bitsEquiv _).right_inv _) ((bitsEquiv _).right_inv _))

theorem gateOf_injective {k : ℕ} : (gateOf (k := k)).Injective := fun U V h => by
  ext x y
  simpa using congrFun₂ (eq_of_heq (QGate.mk.inj h).2) (bitsEquiv k x) (bitsEquiv k y)

theorem gateOf_x : gateOf Crypto.Gate.x.mat = .not := QGate.mat_x ▸ gateOf_submatrix .not

theorem gateOf_h : gateOf Crypto.Gate.h.mat = .hadamard := QGate.mat_h ▸ gateOf_submatrix .hadamard

theorem gateOf_cnot : gateOf Crypto.Gate.cnot.mat = .cnot := QGate.mat_cnot ▸ gateOf_submatrix .cnot

theorem gateOf_ccx : gateOf Crypto.Gate.ccx.mat = .toffoli := QGate.mat_ccx ▸ gateOf_submatrix .toffoli

/-- A gate on some of the qubits is the operator on these positions of a word. -/
theorem on_gateOf {k n : ℕ} (U : Matrix (BitVec k) (BitVec k) ℂ) (e : Fin k ↪ Fin n) :
    (gateOf U).on e = (onQubits U e).submatrix (bitsEquiv n).symm (bitsEquiv n).symm := by
  ext y x
  have bits (u : Fin n → Bool) : pick e ((bitsEquiv n).symm u) = (bitsEquiv k).symm (u ∘ e) := by
    ext; simp [bitsEquiv, getElem_pick']
  simp only [submatrix_apply, onQubits, of_apply, bits]
  refine (lift_qubits_apply ..).trans (if_congr (forall_congr' fun j => imp_congr not_exists ?_) rfl rfl)
  simp [bitsEquiv]

end QL.Part1
