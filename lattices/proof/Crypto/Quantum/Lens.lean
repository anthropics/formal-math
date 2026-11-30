/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Basic.Complex.Basic

/-! # Operators on a part of a system

A lens singles out a tensor factor of a finite set of basis states; `Lens.lift` is `U ⊗ 1` for that factor. -/

namespace Crypto

open Matrix

variable {A B C A' B' : Type}

/-- The linear map `|a⟩ ↦ |f a⟩`. -/
@[expose] public def funMatrix [DecidableEq B] (f : A → B) : Matrix B A ℂ := .of fun b a => if b = f a then 1 else 0

section
variable [DecidableEq B] (f : A → B)

public theorem funMatrix_apply (b : B) (a : A) : funMatrix f b a = if b = f a then 1 else 0 := rfl

@[simp] public theorem funMatrix_id : funMatrix (fun b : B => b) = 1 := rfl

public theorem mul_funMatrix_apply [Fintype B] (U : Matrix C B ℂ) (c : C) (a : A) :
    (U * funMatrix f) c a = U c (f a) := by
  simp [mul_apply, funMatrix_apply]

@[simp] public theorem funMatrix_mul [Fintype B] [DecidableEq C] (g : B → C) :
    funMatrix g * funMatrix f = funMatrix fun a => g (f a) := by
  ext; rw [mul_funMatrix_apply]; rfl

public theorem conjTranspose_funMatrix_mulVec [Fintype B] (ψ : B → ℂ) : (funMatrix f)ᴴ *ᵥ ψ = fun a => ψ (f a) := by
  ext a; simp [mulVec, dotProduct, funMatrix_apply, apply_ite star]

public theorem conjTranspose_funMatrix_mul [Fintype B] (U : Matrix B C ℂ) (a : A) (c : C) :
    ((funMatrix f)ᴴ * U) a c = U (f a) c :=
  congrFun (conjTranspose_funMatrix_mulVec f fun b => U b c) a

@[simp] public theorem funMatrix_mulVec_single [Fintype A] [DecidableEq A] (a : A) (c : ℂ) :
    funMatrix f *ᵥ Pi.single a c = Pi.single (f a) c := by
  ext b; simp [funMatrix_apply, Pi.single_apply]

variable {f}

public theorem funMatrix_isometry [Fintype B] [DecidableEq A] (h : f.Injective) : (funMatrix f)ᴴ * funMatrix f = 1 := by
  ext; simp [conjTranspose_funMatrix_mul, funMatrix_apply, h.eq_iff, one_apply]

public theorem funMatrix_conjTranspose [DecidableEq A] {g : B → A} (h : g.LeftInverse f) (h' : g.RightInverse f) :
    (funMatrix f)ᴴ = funMatrix g := by
  ext a b
  simp only [conjTranspose_apply, funMatrix_apply, apply_ite star, star_one, star_zero]
  exact if_congr ⟨fun e => by rw [e, h], fun e => by rw [e, h']⟩ rfl rfl

public theorem funMatrix_mulVec [Fintype A] {g : B → A} (h : g.LeftInverse f) (h' : g.RightInverse f) (ψ : A → ℂ) :
    funMatrix f *ᵥ ψ = fun b => ψ (g b) := by
  classical rw [← conjTranspose_funMatrix_mulVec, funMatrix_conjTranspose h' h]

public theorem funMatrix_mulVec_apply [Fintype A] (h : f.Injective) (ψ : A → ℂ) (a : A) :
    (funMatrix f *ᵥ ψ) (f a) = ψ a := by
  classical simp [mulVec, dotProduct, funMatrix_apply, h.eq_iff]

public theorem funMatrix_mulVec_of_ne [Fintype A] {b : B} (h : ∀ a, b ≠ f a) (ψ : A → ℂ) :
    (funMatrix f *ᵥ ψ) b = 0 := by
  simp [mulVec, dotProduct, funMatrix_apply, h]

public theorem funMatrix_injective : Function.Injective (funMatrix : (A → B) → _) := fun f g e => funext fun a => by
  simpa [funMatrix_apply] using congrFun₂ e (f a) a

end

/-- An isometry after an isometry is an isometry. -/
public theorem Quantum.mul_isometry [Fintype A] [Fintype B] [DecidableEq B] [DecidableEq C] {U : Matrix A B ℂ}
    {V : Matrix B C ℂ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) : (U * V)ᴴ * (U * V) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ U, hU, Matrix.one_mul, hV]

/-- A part `B` of the states `A` that can be read and replaced. -/
public structure Lens (A B : Type) : Type where
  get : A → B
  put : A → B → A
  get_put : ∀ a b, get (put a b) = b
  put_get : ∀ a, put a (get a) = a
  put_put : ∀ a b b', put (put a b) b' = put a b'

namespace Lens

attribute [simp] get_put put_get put_put

variable (L : Lens A B)

/-- Apply `f` to the part. -/
@[expose] public def modify (f : B → B) (a : A) : A := L.put a (f (L.get a))

public theorem put_injective (a : A) : (L.put a).Injective := Function.LeftInverse.injective (L.get_put a)

public theorem put_get_comm {a a' : A} : a = L.put a' (L.get a) ↔ a' = L.put a (L.get a') := by
  constructor <;> intro h <;> rw [h] <;> simp

/-- A part of a part. -/
@[expose, simps] public def comp (L' : Lens B C) : Lens A C where
  get a := L'.get (L.get a)
  put a c := L.put a (L'.put (L.get a) c)
  get_put := by simp
  put_get := by simp
  put_put := by simp

/-- One coordinate. -/
@[expose, simps] public def coord {ι : Type} [DecidableEq ι] (i : ι) : Lens (ι → B) B where
  get x := x i
  put x := Function.update x i
  get_put := by simp
  put_get := by simp
  put_put := by simp

variable [DecidableEq A]

/-- `U` on the part, the identity on the rest. -/
@[expose] public def lift (U : Matrix B B ℂ) : Matrix A A ℂ :=
  .of fun a a' => if a = L.put a' (L.get a) then U (L.get a) (L.get a') else 0

public theorem lift_apply (U : Matrix B B ℂ) (a a' : A) :
    L.lift U a a' = if a = L.put a' (L.get a) then U (L.get a) (L.get a') else 0 := rfl

@[simp] public theorem lift_conjTranspose (U : Matrix B B ℂ) : (L.lift U)ᴴ = L.lift Uᴴ := by
  ext a a'
  simp only [conjTranspose_apply, lift_apply, apply_ite star, star_zero, L.put_get_comm (a := a)]

public theorem lift_sub (U V : Matrix B B ℂ) : L.lift (U - V) = L.lift U - L.lift V := by
  ext; simp only [lift_apply, sub_apply]; split <;> simp

@[simp] public theorem lift_funMatrix [DecidableEq B] (f : B → B) : L.lift (funMatrix f) = funMatrix (L.modify f) := by
  ext a a'
  simp only [lift_apply, funMatrix_apply, modify, ← ite_and]
  exact if_congr ⟨fun h => h.2 ▸ h.1, fun h => by rw [h]; simp⟩ rfl rfl

@[simp] public theorem lift_one [DecidableEq B] : L.lift 1 = 1 := by
  rw [← funMatrix_id, lift_funMatrix, ← funMatrix_id]; exact congrArg _ (funext L.put_get)

@[simp] public theorem lift_diagonal [DecidableEq B] (d : B → ℂ) :
    L.lift (diagonal d) = diagonal fun a => d (L.get a) := by
  ext a a'
  obtain rfl | h := eq_or_ne a a'
  · simp [lift_apply]
  · rw [lift_apply, diagonal_apply_ne _ h, ite_eq_right_iff]
    exact fun e => diagonal_apply_ne _ fun e' => h (by rw [e, e', put_get])

variable [Fintype A] [Fintype B]

public theorem lift_mulVec (U : Matrix B B ℂ) (ψ : A → ℂ) :
    L.lift U *ᵥ ψ = fun a => (U *ᵥ fun b => ψ (L.put a b)) (L.get a) := by
  funext a
  refine (Finset.sum_of_injOn (L.put a) (L.put_injective a).injOn (by simp) (fun a' _ h => ?_) fun b _ => ?_).symm
  · simp only [lift_apply]
    rw [ite_eq_right fun e => h ⟨_, by simp, (L.put_get_comm.1 e).symm⟩, zero_mul]
  · simp [lift_apply]

@[simp] public theorem lift_mul (U V : Matrix B B ℂ) : L.lift (U * V) = L.lift U * L.lift V := by
  refine ext_of_mulVec_single fun a => ?_
  simp only [← mulVec_mulVec, lift_mulVec, put_put, get_put]

public theorem lift_unitary [DecidableEq B] {U : Matrix B B ℂ} (hU : Uᴴ * U = 1) : (L.lift U)ᴴ * L.lift U = 1 := by
  rw [lift_conjTranspose, ← lift_mul, hU, lift_one]

public theorem lift_comp [Fintype C] [DecidableEq B] (L' : Lens B C) (U : Matrix C C ℂ) :
    (L.comp L').lift U = L.lift (L'.lift U) :=
  ext_of_mulVec_single fun a => by simp only [lift_mulVec, comp_get, comp_put]

/-- On the states whose rest is that of `y`, the operator acts on the part. -/
public theorem lift_mul_put (U : Matrix B B ℂ) (y : A) : L.lift U * funMatrix (L.put y) = funMatrix (L.put y) * U := by
  ext a u
  rw [mul_funMatrix_apply, lift_apply, put_put, get_put, mul_apply,
    Finset.sum_eq_single (L.get a) (fun b _ hb => ?_) (by simp)]
  · simp [funMatrix_apply]
  · rw [funMatrix_apply, ite_eq_right fun e => hb (by simp [e]), zero_mul]

/-- Maps that commute with two lenses carry a relation of operators from the parts to the wholes. -/
public theorem lift_mul_funMatrix [DecidableEq B] [Fintype A'] [Fintype B'] [DecidableEq A'] {L' : Lens A' B'}
    {E E' : A' → A} {e e' : B' → B} (get : ∀ a, L.get (E a) = e (L'.get a))
    (put : ∀ a b, L.put (E a) (e' b) = E' (L'.put a b)) {U : Matrix B B ℂ} {V : Matrix B' B' ℂ}
    (h : U * funMatrix e = funMatrix e' * V) : L.lift U * funMatrix E = funMatrix E' * L'.lift V := by
  have col {A B : Type} [DecidableEq A] [Fintype A] [Fintype B] (L : Lens A B) (U : Matrix B B ℂ) (a a' : A) :
      L.lift U a a' = (funMatrix (L.put a') * U) a (L.get a') := by
    rw [← lift_mul_put, mul_funMatrix_apply, put_get]
  ext a a'
  rw [mul_funMatrix_apply, col, get, ← mul_funMatrix_apply e (_ * U), Matrix.mul_assoc, h, ← Matrix.mul_assoc,
    funMatrix_mul]
  simp only [put, ← funMatrix_mul (L'.put a') E', Matrix.mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => congrArg _ (col ..).symm

end Lens

end Crypto
