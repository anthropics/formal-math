/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Quantum.Lens
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin

/-! # Products of operators: in sequence, Kronecker products, the Hadamard transform -/

namespace Crypto

open Matrix

variable {n : ℕ}

/-- The product `A (n - 1) * ⋯ * A 0`: first `A 0`, then `A 1`, … -/
@[expose] public def prodRev {M : Type} [Monoid M] (A : Fin n → M) : M := (List.ofFn A).reverse.prod

section
variable {M ι : Type} [Monoid M] [Fintype ι] [DecidableEq ι]

@[simp] public theorem prodRev_zero (A : Fin 0 → M) : prodRev A = 1 := rfl

public theorem prodRev_succ (A : Fin (n + 1) → M) : prodRev A = prodRev (fun i => A i.succ) * A 0 := by
  simp [prodRev]

public theorem prodRev_succ_last (A : Fin (n + 1) → M) : prodRev A = A (.last n) * prodRev fun i => A i.castSucc := by
  rw [prodRev, List.ofFn_succ_last]; simp [prodRev]

public theorem prodRev_conjTranspose (A : Fin n → Matrix ι ι ℂ) : (prodRev A)ᴴ = prodRev fun i => (A i.rev)ᴴ := by
  induction n with
  | zero => simp
  | succ n ih => rw [prodRev_succ_last, prodRev_succ, conjTranspose_mul, ih]; simp [Fin.rev_succ]

public theorem prodRev_unitary {A : Fin n → Matrix ι ι ℂ} (h : ∀ i, (A i)ᴴ * A i = 1) :
    (prodRev A)ᴴ * prodRev A = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [prodRev_succ]; exact Quantum.mul_isometry (ih fun i => h _) (h 0)

public theorem prodRev_funMatrix (f : Fin n → ι → ι) :
    (prodRev fun i => funMatrix (f i)) = funMatrix (Fin.foldl n fun x i => f i x) := by
  induction n with
  | zero => exact funMatrix_id.symm.trans (congrArg _ (funext fun _ => (Fin.foldl_zero ..).symm))
  | succ n ih => simp only [prodRev_succ_last, ih, funMatrix_mul, funext (Fin.foldl_succ_last _)]

end

section Kronecker
variable {ι B : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B]

/-- The Kronecker product of a family. -/
@[expose] public def piKron {A B : ι → Type} (U : ∀ i, Matrix (B i) (A i) ℂ) : Matrix (∀ i, B i) (∀ i, A i) ℂ :=
  .of fun x y => ∏ i, U i (x i) (y i)

omit [DecidableEq B] in
public theorem piKron_mul (U V : ι → Matrix B B ℂ) : piKron (U * V) = piKron U * piKron V := by
  ext x y
  simp [piKron, mul_apply, Finset.prod_univ_sum, Finset.prod_mul_distrib]

omit [Fintype B] [DecidableEq ι] in
public theorem piKron_one : piKron (1 : ι → Matrix B B ℂ) = 1 := by
  ext x y
  simp [piKron, one_apply, Finset.prod_boole, funext_iff]

omit [Fintype B] in
public theorem lift_coord (i : ι) (U : Matrix B B ℂ) : (Lens.coord i).lift U = piKron (Pi.mulSingle i U) := by
  ext x y
  rw [piKron, of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Pi.mulSingle_eq_same,
    Finset.prod_congr rfl fun j hj => by rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hj), one_apply],
    Finset.prod_boole, Lens.lift_apply]
  simp [Lens.coord, Function.eq_update_iff]

/-- Operators on the coordinates, one after the other. -/
public theorem prodRev_lift_coord (U : Fin n → Matrix B B ℂ) :
    prodRev (fun i => (Lens.coord i).lift (U i)) = piKron U := by
  have (l : List (Fin n)) (h : l.Nodup) :
      (l.map fun i => (Lens.coord i).lift (U i)).prod = piKron fun j => if j ∈ l then U j else 1 := by
    induction l with
    | nil => exact piKron_one.symm
    | cons i l ih =>
      rw [List.nodup_cons] at h
      rw [List.map_cons, List.prod_cons, ih h.2, lift_coord, ← piKron_mul]
      congr 1; funext j
      obtain rfl | e := eq_or_ne j i <;> simp [*]
  simpa [prodRev, List.ofFn_eq_map] using this _ (List.nodup_reverse.2 (List.nodup_finRange n))

end Kronecker

public theorem Lens.lift_prodRev {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (L : Lens A B)
    (U : Fin n → Matrix B B ℂ) : L.lift (prodRev U) = prodRev fun i => L.lift (U i) := by
  induction n with
  | zero => simp
  | succ n ih => simp [prodRev_succ, ih]

/-! ## The Hadamard transform -/

/-- The sign `(-1) ^ (x · y)`. -/
@[expose] public def dotSign (x y : Fin n → Bool) : ℂ := ∏ i, if x i && y i then -1 else 1

/-- The Hadamard transform `|x⟩ ↦ 2 ^ (-n / 2) ∑ y, (-1) ^ (x · y) |y⟩`. -/
@[expose] public noncomputable def hadamard (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  .of fun x y => (√2 : ℂ)⁻¹ ^ n * dotSign x y

public theorem hadamard_eq_piKron :
    hadamard n = piKron fun _ => .of fun u v => (√2 : ℂ)⁻¹ * if u && v then -1 else 1 := by
  ext; simp only [hadamard, dotSign, piKron, of_apply, Finset.prod_mul_distrib, Fin.prod_const]

@[simp] public theorem dotSign_zero_right (x : Fin n → Bool) : dotSign x (fun _ => false) = 1 := by simp [dotSign]

end Crypto
