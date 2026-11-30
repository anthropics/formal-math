/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Matrix.Basis
public import QL.Tactic.Small

/-! # The companion matrix -/

public section

namespace Polynomial

open Matrix

variable {R : Type} [CommRing R]

/-- The companion matrix: multiplication by `X` modulo a monic `f`, in the basis of the powers of `X`. -/
@[expose] def companion (f : R[X]) : Matrix (Fin f.natDegree) (Fin f.natDegree) R :=
  of fun i j => if j.1 + 1 = f.natDegree then -f.coeff i else if i.1 = j.1 + 1 then 1 else 0

/-- The matrices of multiplication in `R[X] / (f)`. -/
noncomputable abbrev mulMat {f : R[X]} (hf : f.Monic) :
    AdjoinRoot f →ₐ[R] Matrix (Fin f.natDegree) (Fin f.natDegree) R :=
  Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hf)

variable {f : R[X]}

theorem mulMat_root (hf : f.Monic) : mulMat hf (AdjoinRoot.root f) = companion f := by
  have minimal : f = (AdjoinRoot.powerBasis' hf).minpolyGen := by
    rw [PowerBasis.minpolyGen_eq]
    refine minpoly.unique' R _ hf ((AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self) fun q hq => ?_
    exact (em _).imp_right fun ne zero =>
      hf.not_dvd_of_degree_lt ne hq (AdjoinRoot.mk_eq_zero.1 ((AdjoinRoot.aeval_eq q).symm.trans zero))
  exact (AdjoinRoot.powerBasis' hf).leftMulMatrix.trans (by rw [← minimal]; rfl)

theorem mulMat_mk (hf : f.Monic) (p : R[X]) : mulMat hf (AdjoinRoot.mk f p) = aeval (companion f) p := by
  rw [← mulMat_root hf, aeval_algHom_apply, AdjoinRoot.aeval_eq]

theorem aeval_companion_eq_zero (hf : f.Monic) {p : R[X]} : aeval (companion f) p = 0 ↔ f ∣ p := by
  rw [← mulMat_mk hf, map_eq_zero_iff _ (Algebra.leftMulMatrix_injective _), AdjoinRoot.mk_eq_zero]

end Polynomial
