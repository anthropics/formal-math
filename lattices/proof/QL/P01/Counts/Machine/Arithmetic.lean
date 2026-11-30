/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Side.Arithmetic
public import QL.Close.Short.FP
import QL.P01.Counts.Elementary.Maps
public import QL.LinAlg.Field.Pinv

/-! # Arithmetic, linear algebra and Hermite normal forms on the trusted machine (Appendix C) -/

namespace QL.AppC

open Matrix Machine Module

/-- One program computes `f` from `x`, in time `b^C` for every large `C`. -/
@[expose]
public def Served {I : Type} {α β : I → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] (x : ∀ i, α i) (f : ∀ i, β i) : Prop :=
  ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C, C₀ ≤ C → FPBy s.plain C x f

theorem numbers : Served (fun p : Σ k, EN k × EN k => p.2) fun p =>
    (p.2.1 + p.2.2, p.2.1 - p.2.2, p.2.1 * p.2.2, p.2.1⁻¹) := by
  exact Poly.exists_fp (by poly)

structure Factors : Type where
  (k r s t : ℕ)
  (A A' : Matrix (Fin r) (Fin s) (EN k))
  B : Matrix (Fin s) (Fin t) (EN k)

theorem products :
    Served (fun p : Factors => (UnaryNumber.mk (2 ^ p.k), UnaryNumber.mk p.s, UnaryNumber.mk p.t, p.A, p.A', p.B))
    fun p =>
    (p.A + p.A', p.A * p.B) := by
  have h := Poly.given (x := fun p : Factors => (UnaryNumber.mk (2 ^ p.k), UnaryNumber.mk p.s, UnaryNumber.mk p.t, p.A,
    p.A', p.B))
  exact Poly.exists_fp (by poly)

theorem inverses : Served (fun p : Σ k r, Matrix (Fin r) (Fin r) (EN k) => (UnaryNumber.mk (2 ^ p.1), p.2.2)) fun p =>
    (p.2.2.det, p.2.2⁻¹) := by
  have h := Poly.given (x := fun p : Σ k r, Matrix (Fin r) (Fin r) (EN k) => (UnaryNumber.mk (2 ^ p.1), p.2.2))
  exact Poly.exists_fp (by poly)

structure System : Type where
  (k r s : ℕ)
  A : Matrix (Fin r) (Fin s) (EN k)
  b : Fin r → EN k

theorem equations : Served (fun p : System => (UnaryNumber.mk (2 ^ p.k), UnaryNumber.mk p.s, p.A, p.b)) fun p =>
    (p.A.rank, LinearMap.ker p.A.mulVecLin, LinearMap.range p.A.mulVecLin, solve p.A p.b) := by
  have h := Poly.given (x := fun p : System => (UnaryNumber.mk (2 ^ p.k), UnaryNumber.mk p.s, p.A, p.b))
  exact Poly.exists_fp (by poly)

theorem hermite : Served (fun p : Σ r s, Matrix (Fin r) (Fin s) ℤ => (UnaryNumber.mk p.2.1, p.2.2)) fun p =>
    hnfBasis (finrank ℤ (rowSpan p.2.2)) (rowSpan p.2.2) :=
  have h := Poly.given (x := fun p : Σ r s, Matrix (Fin r) (Fin s) ℤ => (UnaryNumber.mk p.2.1, p.2.2))
  (Poly.rowSpan (.fin h.fst) h.snd).hnfBasis_finrank.exists_fp

/-- Appendix C, text before (Canonical encoding), for five programs of the trusted machine. -/
public theorem exists_arithmetic : ∃ᵈ (s : Fin 5 → Source) (C : ℕ), Arithmetic (fun i => (s i).plain) C := by
  obtain ⟨s₀, c₀, numbers⟩ := numbers
  obtain ⟨s₁, c₁, products⟩ := products
  obtain ⟨s₂, c₂, inverses⟩ := inverses
  obtain ⟨s₃, c₃, equations⟩ := equations
  obtain ⟨s₄, c₄, hermite⟩ := hermite
  let C := max (max (max c₀ c₁) (max c₂ c₃)) c₄
  replace numbers := numbers C (by omega)
  replace products := products C (by omega)
  replace inverses := inverses C (by omega)
  replace equations := equations C (by omega)
  replace hermite := hermite C (by omega)
  exact ⟨![s₀, s₁, s₂, s₃, s₄], C,
    { time i := by
        fin_cases i
        exacts [numbers.1, products.1, inverses.1, equations.1, hermite.1]
      numbers k x y := numbers.2 ⟨k, x, y⟩
      products k r s t A A' B := products.2 ⟨k, r, s, t, A, A', B⟩
      inverses k r A := inverses.2 ⟨k, r, A⟩
      equations k r s A b := ⟨_, mulVec_solve, equations.2 ⟨k, r, s, A, b⟩⟩
      hermite r s A := ⟨_, _, (hnfBasis_spec rfl).1, (hnfBasis_spec rfl).2, hermite.2 ⟨r, s, A⟩⟩ }⟩

end QL.AppC
