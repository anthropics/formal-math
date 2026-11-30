/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Quantum.Bank.OnQubits
public import Crypto.Quantum.Ket

/-! # The coherent query `|x, y⟩ ↦ |x, y ⊕ f x⟩` -/

namespace Crypto.Quantum

open Matrix

variable {n a b : ℕ} {qx : Fin a → Fin n} {qy : Fin b → Fin n}

/-- The query on basis states, `x` on the wires `qx` and `y` on the wires `qy`. -/
@[expose] public def operm (qx : Fin a → Fin n) (qy : Fin b → Fin n) (f : BitVec a → BitVec b)
    (u : BitVec n) : BitVec n :=
  u ^^^ spread qy (f (pick qx u))

/-- Its matrix, by which `QState.oracleAt` conjugates. -/
@[expose] public def queryU (qx : Fin a → Fin n) (qy : Fin b → Fin n) (f : BitVec a → BitVec b) :
    Matrix (BitVec n) (BitVec n) ℂ :=
  funMatrix (operm qx qy f)

section
variable (hq : ∀ i j, qx i ≠ qy j) (f : BitVec a → BitVec b)
include hq

public theorem pick_operm (u : BitVec n) : pick qx (operm qx qy f u) = pick qx u := pick_xor_spread hq u _

public theorem operm_operm (u : BitVec n) : operm qx qy f (operm qx qy f u) = u := by
  rw [operm, pick_operm hq, operm, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

end

/-- `|x⟩|y⟩ ↦ |x⟩|y ⊕ f x⟩` on `a + b` qubits, `x` first. -/
@[expose] public def oracleU (f : BitVec a → BitVec b) : Matrix (BitVec (a + b)) (BitVec (a + b)) ℂ :=
  queryU (Fin.castAdd b) (Fin.natAdd a) f

/-- The input positions of a block of distinct positions are apart from its output positions. -/
public theorem castAdd_ne_natAdd {α : Type} {q : Fin (a + b) → α} (hq : Function.Injective q) (i : Fin a)
    (j : Fin b) : q (i.castAdd b) ≠ q (j.natAdd a) := fun e => by
  have := congrArg Fin.val (hq e); simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega

public theorem oracleU_unitary (f : BitVec a → BitVec b) : (oracleU f)ᴴ * oracleU f = 1 :=
  funMatrix_isometry (Function.LeftInverse.injective (operm_operm (castAdd_ne_natAdd Function.injective_id) f))

/-- A query on other qubits. -/
public theorem queryU_comp {k : ℕ} {q : Fin k → Fin n} (hq : Function.Injective q) (qx : Fin a → Fin k)
    (qy : Fin b → Fin k) (f : BitVec a → BitVec b) : queryU (q ∘ qx) (q ∘ qy) f = onQubits (queryU qx qy f) q := by
  rw [queryU, queryU, onQubits_funMatrix hq]
  refine congrArg funMatrix (funext fun x => ?_)
  rw [eq_setBits_iff hq, operm, operm, pick_comp, spread_comp, pick_xor_spread_self hq]
  refine ⟨fun i hi => ?_, rfl⟩
  simp only [Fin.getElem_fin, BitVec.getElem_xor, getElem_spread_off q _ i hi, Bool.xor_false]

/-- A coherent call on a block of distinct qubits is `oracleU` placed on them. -/
public theorem queryU_eq_onQubits {q : Fin (a + b) → Fin n} (hq : Function.Injective q) (f : BitVec a → BitVec b) :
    queryU (q ∘ Fin.castAdd b) (q ∘ Fin.natAdd a) f = onQubits (oracleU f) q :=
  queryU_comp hq _ _ f

end Crypto.Quantum
