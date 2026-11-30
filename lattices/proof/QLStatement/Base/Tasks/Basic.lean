/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Tasks
public import PaperDetails.Common.Forms
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! TRUSTED; no machine here. Tasks that the papers cite without giving a procedure: a text takes ANY method that meets
the specification as an instance argument, and the statement on a program says that there is such a method. If a task
has many solutions, the method may return any of them, as in the papers, even one on which later steps have nothing to
do; these steps are executed all the same, and the time of the method counts. Objects that the data determine are given
by their mathematical definition. Readings in textbook form: `QL/Algo/Readings`. -/

public section

namespace QL

open Matrix

/-! ## Methods -/

/-- The solution that the method returns. -/
@[expose] def Common.Search.run {I : Type} {O : I → Type} (A : Common.Search I O) [h : A.Method] (x : I) :
    O x := h.out x

/-! ## Linear algebra over a formally real field; over other fields a projector need not exist -/

section
variable {K ι κ : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The pseudo-inverse of a matrix. -/
@[expose]
noncomputable def pinv (A : Matrix κ ι K) : Matrix ι κ K := (Aᵀ * A + projOf (LinearMap.ker A.mulVecLin))⁻¹ * Aᵀ

/-- A solution of `A x = b`, if there is one (`Consistency.projOf_solve_spec`). -/
@[expose] noncomputable def solve (A : Matrix κ ι K) (b : κ → K) : ι → K := pinv A *ᵥ b

end

/-! ## Smith normal forms -/

/-- `S` is in Smith normal form: diagonal, nonnegative, and each diagonal entry divides the later ones. -/
structure IsSmith {r ν : ℕ} (S : Matrix (Fin r) (Fin ν) ℤ) : Prop where
  zero : ∀ i j, i.1 ≠ j.1 → S i j = 0
  nonneg : ∀ i j, 0 ≤ S i j
  dvd : ∀ i j i' j', i.1 = j.1 → i'.1 = j'.1 → i ≤ i' → S i j ∣ S i' j'

/-- Three matrices `U`, `S`, `V`. -/
abbrev Smith.Triple (r ν : ℕ) : Type := Matrix (Fin r) (Fin r) ℤ × Matrix (Fin r) (Fin ν) ℤ × Matrix (Fin ν) (Fin ν) ℤ

/-- Find `A = U S V` with invertible `U`, `V` and `S` in Smith normal form. -/
@[expose] def smithTask (r ν : ℕ) : Common.Search (Matrix (Fin r) (Fin ν) ℤ) fun _ => Smith.Triple r ν where
  IsInstance _ := True
  IsSolution A s := IsUnit s.1.det ∧ IsSmith s.2.1 ∧ IsUnit s.2.2.det ∧ s.1 * s.2.1 * s.2.2 = A

end QL
