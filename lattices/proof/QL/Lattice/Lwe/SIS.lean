/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Bases
public import QL.Lattice.Lwe.Basic
import QL.LinAlg.Canonical.Relations
import QL.Prob.Test.Solvers
import QL.LinAlg.Integer.Pigeonhole
public import PaperDefs.Common.Lattices

/-! # SIS: monotonicity, existence of solutions -/

public section

namespace QL.Common

open Matrix

variable {n m l q : ℕ} {S S' : Set (Fin m → ℤ)} {β β' : ℝ} {A : Matrix (Fin n) (Fin m) (ZMod q)} {z : Fin m → ℤ}

theorem SIS.sol_iff :
    (SIS n m q β).IsSolution A z ↔ √(∑ j, (z j : ℝ) ^ 2) ≤ β ∧ z ≠ 0 ∧ A *ᵥ (fun j => (z j : ZMod q)) = 0 := by
  simp [SIS, SISIn]

theorem SISIn.sol_mono (h : S ⊆ S') (hz : (SISIn n m q S).IsSolution A z) : (SISIn n m q S').IsSolution A z :=
  ⟨h hz.1, hz.2⟩

theorem SIS.sol_mono (h : β ≤ β') (hz : (SIS n m q β).IsSolution A z) : (SIS n m q β').IsSolution A z :=
  SISIn.sol_mono (fun _ hz => le_trans hz h) hz

theorem uniformLaw_eq_beside {R : Type} [Fintype R] [Nonempty R] :
    uniformLaw (Matrix (Fin n) (Fin (m + l)) R) =
    (uniformLaw (Matrix (Fin n) (Fin m) R)).bind fun A₁ => (uniformLaw (Matrix (Fin n) (Fin l) R)).map (beside A₁) := by
  rw [← PMF.map_uniform_of_bijective (f := fun x : Matrix (Fin n) (Fin m) R × Matrix (Fin n) (Fin l) R =>
    beside x.1 x.2), PMF.uniform_prod, PMF.map_bind]
  · simp only [PMF.map_comp, Function.comp_def]
  · refine Function.bijective_iff_has_inverse.2
      ⟨fun A => (A.submatrix id (Fin.castAdd l), A.submatrix id (Fin.natAdd m)), fun x => ?_, fun A => ?_⟩
    · ext <;> simp [beside]
    · ext i j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [beside]

theorem SIS.success_mono (𝒪 : RandomFunction _ fun _ => Fin m → ℤ) (h : β ≤ β')
    (ν : PMF (Matrix (Fin n) (Fin m) (ZMod q))) :
    𝒪.success (SIS n m q β) ν ≤ 𝒪.success (SIS n m q β') ν :=
  𝒪.success_mono _ _ fun _ _ => SIS.sol_mono h

variable [NeZero q]

/-- A solution with entries of absolute value at most `b` exists if `(b + 1)^m > q^n`. -/
theorem SISIn.exists_sol {b : ℕ} (h : q ^ n < (b + 1) ^ m) (A : Matrix (Fin n) (Fin m) (ZMod q)) :
    ∃ z, (SISIn n m q {z | ∀ j, |z j| ≤ b}).IsSolution A z :=
  have ⟨z, ne, small, kernel⟩ := AddMonoidHom.exists_small_kernel
    (A.mulVecLin.toAddMonoidHom.comp ((Int.castAddHom (ZMod q)).compLeft _)) (b := b) (by simpa using h)
  ⟨z, small, ne, kernel⟩

end QL.Common
