/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Words.Wires
public import Crypto.Quantum.Lens

/-! # An operator placed on qubits

Distinct qubits are a lens on the basis states, and `onQubits` lifts along it. -/

namespace Crypto

open Matrix

variable {n k : ℕ} {q : Fin k → Fin n}

/-- The 0/1 matrix of an involution permutes amplitudes. -/
public theorem classicalU_mulVec {π : BitVec n → BitVec n} (h : ∀ y, π (π y) = y) (ψ : BitVec n → ℂ) :
    classicalU π *ᵥ ψ = fun y => ψ (π y) :=
  funMatrix_mulVec h h ψ

/-- Distinct qubits as a part of the bit strings. -/
@[expose, simps] public def qubitLens (hq : q.Injective) : Lens (BitVec n) (BitVec k) where
  get := pick q
  put x y := setBits q y x
  get_put x y := pick_setBits hq y x
  put_get _ := setBits_pick fun _ _ => rfl
  put_put x y y' := setBits_setBits _ y' y x

public theorem onQubits_eq_lift (hq : q.Injective) (U : Matrix (BitVec k) (BitVec k) ℂ) :
    onQubits U q = (qubitLens hq).lift U := by
  ext x y
  simp [onQubits, Lens.lift_apply, AgreeOff, eq_comm, eq_setBits_iff hq]

public theorem onQubits_mulVec_apply (hq : q.Injective) (V : Matrix (BitVec k) (BitVec k) ℂ) (ψ : BitVec n → ℂ)
    (u : BitVec n) : (onQubits V q *ᵥ ψ) u = ∑ w, V (pick q u) w * ψ (setBits q w u) :=
  onQubits_eq_lift hq V ▸ congrFun ((qubitLens hq).lift_mulVec V ψ) u

public theorem onQubits_mul_apply (hq : q.Injective) (V : Matrix (BitVec k) (BitVec k) ℂ) {L : Type}
    (A : Matrix (BitVec n) L ℂ) (u : BitVec n) (l : L) :
    (onQubits V q * A) u l = ∑ w, V (pick q u) w * A (setBits q w u) l :=
  onQubits_mulVec_apply hq V (fun a => A a l) u

/-- The other qubits hold the bits of `z` and are idle. -/
public theorem onQubits_mul_setBits (hq : q.Injective) (V : Matrix (BitVec k) (BitVec k) ℂ) (z : BitVec n) :
    onQubits V q * funMatrix (setBits q · z) = funMatrix (setBits q · z) * V :=
  onQubits_eq_lift hq V ▸ (qubitLens hq).lift_mul_put V z

public theorem onQubits_mul (hq : q.Injective) (U V : Matrix (BitVec k) (BitVec k) ℂ) :
    onQubits (U * V) q = onQubits U q * onQubits V q := by
  simp only [onQubits_eq_lift hq, Lens.lift_mul]

/-- A unitary on distinct qubits is unitary on the whole bank. -/
public theorem onQubits_unitary (hq : q.Injective) {U : Matrix (BitVec k) (BitVec k) ℂ} (hU : Uᴴ * U = 1) :
    (onQubits U q)ᴴ * onQubits U q = 1 :=
  onQubits_eq_lift hq U ▸ Lens.lift_unitary _ hU

public theorem onQubits_funMatrix (hq : q.Injective) (π : BitVec k → BitVec k) :
    onQubits (funMatrix π) q = funMatrix fun x => setBits q (π (pick q x)) x :=
  (onQubits_eq_lift hq _).trans (Lens.lift_funMatrix ..)

/-! The qubits need not be distinct for what follows. -/

public theorem onQubits_conjTranspose (U : Matrix (BitVec k) (BitVec k) ℂ) (q : Fin k → Fin n) :
    (onQubits U q)ᴴ = onQubits Uᴴ q := by
  ext x y
  simp only [onQubits, conjTranspose_apply, of_apply, apply_ite star, star_zero]
  exact if_congr (forall₂_congr fun _ _ => eq_comm) rfl rfl

public theorem Quantum.onQubits_diagonal (d : BitVec k → ℂ) (q : Fin k → Fin n) :
    onQubits (diagonal d) q = diagonal fun x => d (pick q x) := by
  ext x y
  obtain rfl | hxy := eq_or_ne x y
  · simp [onQubits, AgreeOff]
  · rw [diagonal_apply_ne _ hxy, onQubits, of_apply, ite_eq_right_iff]
    exact fun agree => diagonal_apply_ne _ fun same =>
      hxy ((setBits_pick fun _ _ => rfl).symm.trans (by rw [same, setBits_pick agree]))

public theorem onQubits_one (q : Fin k → Fin n) : onQubits (1 : Matrix (BitVec k) (BitVec k) ℂ) q = 1 :=
  Quantum.onQubits_diagonal (fun _ => 1) q

/-- Placed on all qubits in order, a matrix is itself. -/
public theorem onQubits_id (U : Matrix (BitVec n) (BitVec n) ℂ) : onQubits U id = U := by
  ext u v
  have hp : ∀ x : BitVec n, pick id x = x := fun x => by ext j hj; rw [getElem_pick']; rfl
  rw [onQubits, Matrix.of_apply, ite_eq_left fun i hi => absurd rfl (hi i), hp, hp]

/-- Placing a placed operator is placing it along the composite. -/
public theorem onQubits_onQubits {m : ℕ} {q : Fin k → Fin m} {f : Fin m → Fin n} (hf : Function.Injective f)
    (U : Matrix (BitVec k) (BitVec k) ℂ) : onQubits (onQubits U q) f = onQubits U (f ∘ q) := by
  ext x y
  simp only [onQubits, Matrix.of_apply, agreeOff_comp hf, pick_comp]
  split_ifs <;> simp_all

end Crypto
