/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import QL.LinAlg.Field.Rank
import QL.LinAlg.Matrix.Cast
import QL.Comb.Average
import QL.Num.Field.PowProducts
import QL.Num.ZMod.Crt
import QL.Num.Series.EulerFunction
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.Algebra.Field.ZMod

/-! # Matrices of full rank over finite fields and rings: their share -/

public section

namespace Matrix

open Finset

variable (F : Type*) [Field F] [Finite F] {r n : ℕ}

/-- The share of the matrices with independent rows. -/
theorem card_rank_div (h : r ≤ n) :
    (Nat.card {A : Matrix (Fin r) (Fin n) F // A.rank = r} : ℝ) / Nat.card (Matrix (Fin r) (Fin n) F) =
      ∏ i ∈ range r, (1 - ((Nat.card F : ℝ) ^ (n - r + i + 1))⁻¹) := by
  have := Fintype.ofFinite F
  have pos : 0 < Nat.card F := Nat.card_pos
  have count := card_linearIndependent (K := F) (V := Fin n → F) (k := r) (by simpa)
  rw [Module.finrank_fin_fun, ← Nat.card_eq_fintype_card] at count
  replace count : Nat.card {A : Matrix (Fin r) (Fin n) F // A.rank = r} = _ :=
    (Nat.card_congr (Equiv.subtypeEquivRight fun A => rank_eq_height_iff)).trans count
  rw [count, Nat.cast_prod_pow_sub pos h, prod_pow_sub_pow (by positivity) h, card_matrix, Nat.card_fin, Nat.card_fin,
    Nat.cast_pow, mul_div_cancel_left₀ _ (by positivity)]

/-- The share of the invertible matrices. -/
theorem card_isUnit_div (n : ℕ) :
    (Nat.card {A : Matrix (Fin n) (Fin n) F // IsUnit A} : ℝ) / Nat.card (Matrix (Fin n) (Fin n) F) =
      ∏ i ∈ range n, (1 - ((Nat.card F : ℝ) ^ (i + 1))⁻¹) := by
  simp only [← linearIndependent_rows_iff_isUnit, ← rank_eq_height_iff, card_rank_div F le_rfl, Nat.sub_self, zero_add]

/-- The rows are dependent for less than the share `q^(r-n) / (q-1)` of the matrices. -/
theorem one_sub_le_card_rank_div (h : r ≤ n) : 1 - ((Nat.card F : ℝ) ^ (n - r))⁻¹ * (Nat.card F - 1 : ℝ)⁻¹ ≤
    (Nat.card {A : Matrix (Fin r) (Fin n) F // A.rank = r} : ℝ) / Nat.card (Matrix (Fin r) (Fin n) F) :=
  card_rank_div F h ▸ Real.one_sub_le_prod_one_sub_add (mod_cast Finite.one_lt_card) ..

/-! ## Finite rings -/

/-- The share of the invertible matrices over a finite ring is the product of the shares over its residue fields. -/
theorem card_isUnit_div_eq_prod {R P : Type*} [CommRing R] [Finite R] [Fintype P] {F : P → Type*} [∀ p, Field (F p)]
    (g : ∀ p, R →+* F p) (surj : ∀ y : ∀ p, F p, ∃ x, ∀ p, g p x = y p) (unit : ∀ x, (∀ p, g p x ≠ 0) → IsUnit x)
    (n : ℕ) : (Nat.card {A : Matrix (Fin n) (Fin n) R // IsUnit A} : ℝ) / Nat.card (Matrix (Fin n) (Fin n) R) =
      ∏ p, ∏ i ∈ range n, (1 - ((Nat.card (F p) : ℝ) ^ (i + 1))⁻¹) := by
  classical
  have fin (p) : Finite (F p) := .of_surjective (g p) fun y => (surj (Pi.single p y)).imp fun x hx => by simp [hx]
  let f : Matrix (Fin n) (Fin n) R →+* ∀ p, Matrix (Fin n) (Fin n) (F p) := RingHom.pi fun p => (g p).mapMatrix
  have hf : Function.Surjective f.toAddMonoidHom := fun B => by
    choose A hA using fun i j => surj fun p => B p i j
    exact ⟨of A, funext fun p => Matrix.ext fun i j => hA i j p⟩
  let good : Set (∀ p, Matrix (Fin n) (Fin n) (F p)) := {B | ∀ p, IsUnit (B p)}
  have units : Nat.card {A : Matrix (Fin n) (Fin n) R // IsUnit A} = Nat.card (f.toAddMonoidHom ⁻¹' good) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun A => isUnit_iff_forall_map g unit)
  have split : Nat.card good = ∏ p, Nat.card {B : Matrix (Fin n) (Fin n) (F p) // IsUnit B} :=
    (Nat.card_congr Equiv.subtypePiEquivPi).trans Nat.card_pi
  rw [units, AddMonoidHom.card_preimage_div hf, split, Nat.card_pi, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  exact prod_congr rfl fun p _ => card_isUnit_div _ n

end Matrix
