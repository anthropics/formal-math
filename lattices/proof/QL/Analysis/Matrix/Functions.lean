/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Positive.Spectral
public import QL.Analysis.Matrix.Frobenius
import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-! # Functions of a real symmetric matrix; the positive part -/

public section

open Matrix QL
open scoped Norms.L2Operator MatrixOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {A B : Matrix ι ι ℝ}
  {O : Matrix ι κ ℝ} {d : κ → ℝ} {c : ℝ}

namespace QL.Spectral

variable (h : Spectral A O d)
include h

theorem mem_spectrum (i : κ) : d i ∈ spectrum ℝ A :=
  spectrum_toLin' A ▸ Module.End.hasEigenvalue_iff_mem_spectrum.1 (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 (h.mulVec_col i),
      fun zero => by simpa [zero] using col_dotProduct_self h.left i⟩)

open Polynomial in
protected theorem aeval (p : ℝ[X]) : Spectral (aeval A p) O fun i => p.eval (d i) := by
  simpa only [aeval_eq_sum_range, eval_eq_sum_range] using h.sum fun k _ => (h.pow k).smul (p.coeff k)

/-- The functional calculus acts on the eigenvalues, for every orthonormal basis of eigenvectors: on the spectrum `f` is
a polynomial. -/
protected theorem cfc (f : ℝ → ℝ) : Spectral (cfc f A) O fun i => f (d i) := by
  classical
  let p := Lagrange.interpolate A.finite_real_spectrum.toFinset id f
  have agree : (spectrum ℝ A).EqOn f p.eval := fun x hx =>
    (Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (by simpa)).symm
  rw [cfc_congr agree, cfc_polynomial p A (show IsSelfAdjoint A from h.isSymm)]
  simpa only [agree (h.mem_spectrum _)] using h.aeval p

theorem posPart : Spectral A⁺ O fun i => max (d i) 0 := by
  rw [CFC.posPart_def, cfcₙ_eq_cfc]; exact h.cfc _

end QL.Spectral

namespace Matrix

theorem posSemidef_posPart (A : Matrix ι ι ℝ) : A⁺.PosSemidef := nonneg_iff_posSemidef.1 (CFC.posPart_nonneg A)

theorem posSemidef_negPart (A : Matrix ι ι ℝ) : A⁻.PosSemidef := nonneg_iff_posSemidef.1 (CFC.negPart_nonneg A)

theorem IsSymm.posPart_le (h : A.IsSymm) (hc : 0 ≤ c) (h' : A ≤ c • 1) : A⁺ ≤ c • 1 :=
  have s := IsHermitian.spectral h
  (s.posPart.le_smul_iff c).2 fun i => max_le ((s.le_smul_iff c).1 h' i) hc

theorem IsSymm.mul_posPart (h : A.IsSymm) : A * A⁺ = A⁺ * A⁺ :=
  have s := IsHermitian.spectral h
  (s.mul s.posPart).unique (s.posPart.mul s.posPart) fun i => by grind

/-- PAPER. P04 Section A.1: the positive part is 1-Lipschitz in the Frobenius norm. -/
theorem frob_posPart_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hB : B.IsSymm) : frob (A⁺ - B⁺) ≤ frob (A - B) := by
  have cross := trace_mul_nonneg (posSemidef_posPart A) (posSemidef_negPart B)
  have cross' := trace_mul_nonneg (posSemidef_posPart B) (posSemidef_negPart A)
  have cauchy_schwarz := (le_abs_self _).trans (abs_trace_mul_le (A⁺ - B⁺) (A - B))
  have expand : frob (A⁺ - B⁺) ^ 2 = ((A⁺ - B⁺) * (A - B + A⁻ - B⁻)).trace := by
    rw [((posSemidef_posPart A).isSymm.sub (posSemidef_posPart B).isSymm).frob_sq]
    congr 2
    nth_rw 2 [← CFC.posPart_sub_negPart A hA, ← CFC.posPart_sub_negPart B hB]
    abel
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul _ _ A⁻, Matrix.sub_mul _ _ B⁻, CFC.posPart_mul_negPart,
    CFC.posPart_mul_negPart] at expand
  simp only [trace_sub, trace_add, trace_zero] at expand
  by_contra h
  nlinarith [norm_nonneg (matVec (A - B))]

end Matrix
