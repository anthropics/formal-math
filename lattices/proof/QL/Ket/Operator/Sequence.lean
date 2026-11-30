/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Ket.Operator.Unitary
public import QL.Comb.List.WordProd

/-! # Operators that are applied one after the other -/

public section

namespace QL

open Crypto Crypto.Quantum Matrix Ket

variable {X M : Type}

/-- The product of `Crypto`, for sequences that are indexed by `Fin r`. -/
theorem prodRev_eq_wordProd [Monoid M] {r : ℕ} (U : Fin r → M) : prodRev U = wordProd U (List.finRange r) := by
  rw [prodRev, List.ofFn_eq_map]

/-- An entry of a product that does not vanish has a term that does not vanish. -/
theorem _root_.Matrix.exists_of_mul_ne_zero {X Y Z : Type} [Fintype Y] {U : Matrix X Y ℂ} {V : Matrix Y Z ℂ} {x z}
    (ne : (U * V) x z ≠ 0) : ∃ y, U x y ≠ 0 ∧ V y z ≠ 0 :=
  (Finset.exists_ne_zero_of_sum_ne_zero ne).imp fun _ h => mul_ne_zero_iff.1 h.2

variable {A : Type} [Fintype A] [DecidableEq A] {U : X → Matrix A A ℂ} {l : List X}

theorem foldl_mulVec (U : X → Matrix A A ℂ) (l : List X) (ψ : A → ℂ) :
    l.foldl (fun ψ x => U x *ᵥ ψ) ψ = wordProd U l *ᵥ ψ := by
  induction l generalizing ψ <;> simp [wordProd, ← mulVec_mulVec, *]

theorem Ket.IsUnitary.wordProd (h : ∀ x ∈ l, IsUnitary (U x)) : IsUnitary (wordProd U l) :=
  .listProd (by simpa using h)

theorem conjTranspose_wordProd (U : X → Matrix A A ℂ) (l : List X) :
    (wordProd U l)ᴴ = wordProd (fun x => (U x)ᴴ) l.reverse :=
  map_wordProd_reverse U conjTranspose_one conjTranspose_mul l

theorem submatrix_wordProd {B : Type} [Fintype B] [DecidableEq B] (U : X → Matrix A A ℂ) (l : List X) (e : B ≃ A) :
    (wordProd U l).submatrix e e = wordProd (fun x => (U x).submatrix e e) l :=
  map_wordProd U (F := (·.submatrix e e)) (submatrix_one_equiv e) (fun _ _ => (submatrix_mul_equiv _ _ _ e _).symm) l

theorem Ket.nsq_foldl (h : ∀ s ∈ l, IsUnitary (U s)) (ψ : A → ℂ) :
    nsq (l.foldl (fun ψ s => U s *ᵥ ψ) ψ) = nsq ψ :=
  foldl_mulVec U l ψ ▸ nsq_mulVec_of_isometry _ (IsUnitary.wordProd h) ψ

theorem Ket.prodRev_diagonal {r : ℕ} (u : Fin r → A → ℂ) :
    prodRev (fun l => diagonal (u l)) = diagonal fun a => ∏ l, u l a := by
  induction r with
  | zero => simp
  | succ r ih => simp only [prodRev_succ, ih, diagonal_mul_diagonal, Fin.prod_univ_succ, mul_comm]

theorem Ket.prodRev_submatrix {B : Type} [Fintype B] [DecidableEq B] (E : A ≃ B) {r : ℕ}
    (U : Fin r → Matrix B B ℂ) : (prodRev U).submatrix E E = prodRev fun l => (U l).submatrix E E := by
  simp only [prodRev_eq_wordProd, submatrix_wordProd]

end QL
