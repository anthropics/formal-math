/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperDetails.Common.Tasks
public import PaperDefs.P03
public import PaperDetails.Common.Residues
public import Mathlib.Data.List.MinMax
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Paper 3, Section 19: the inversion algorithm of Theorem C, and the solver for LWE of Corollary 19.4. In an instance
`x` of LWE the rows of `x.1` are the vectors `aᵢ`. -/

@[expose] public section

namespace QL.P03.Invert

open QL.Common Matrix

variable {n N k q p : ℕ}

/-- Candidates for a solution of SIVP in rank `n`. -/
abbrev Family (n : ℕ) : Type := Fin n → RatVector n

/-- `B` is a basis of `Λ^⊥(A)` with integer entries between `0` and `q`. -/
def _root_.QL.P03.IsPerpBasis (A : Matrix (Fin k) (Fin N) (ZMod q)) (B : RatMatrix N N) : Prop :=
  HasIndependentColumns B ∧ latticeOf B = kernelLattice A ∧ ∀ i j, ∃ z ≤ q, B i j = (z : ℕ)

/-- Linear algebra over `ℤ_q`: solve `A s = y`. -/
def solveTask (N k q : ℕ) :
    Search (Matrix (Fin N) (Fin k) (ZMod q) × (Fin N → ZMod q)) fun _ => Fin k → ZMod q :=
  ⟨fun x => ∃ s, x.1 *ᵥ s = x.2, fun x s => x.1 *ᵥ s = x.2⟩

/-- Find a basis of `Λ^⊥(A)` with integer entries between `0` and `q`. -/
def perpTask (k N q : ℕ) : Search (Matrix (Fin k) (Fin N) (ZMod q)) fun _ => RatMatrix N N :=
  ⟨fun _ => q ≠ 0, IsPerpBasis⟩

/-- The square of the largest norm of a vector. -/
def maxSq (v : Family n) : ℚ := Finset.univ.fold max 0 fun i => v i ⬝ᵥ v i

open Classical in
/-- Among the answers that consist of `n` independent lattice vectors, one that minimizes the largest norm. -/
noncomputable def pick (B : RatMatrix n n) (l : List (Option (Family n))) : Option (Family n) :=
  ((l.filterMap id).filter fun v => decide (AreIndependentLatticeVectors B v)).argmin maxSq

/-- Methods for the two tasks, for which the paper prescribes none. -/
class LinearAlgebra : Type where
  solve : ∀ N k q, (solveTask N k q).Method
  perp : ∀ k N q, (perpTask k N q).Method

attribute [instance_reducible, instance] LinearAlgebra.solve LinearAlgebra.perp

/-- The representatives in `[-1/2, 1/2)` of the numbers `⟨zⱼ, b⟩` modulo `1`. -/
def residues (b : RatVector N) (z : Family N) : RatVector N := fun j => z j ⬝ᵥ b - round (z j ⬝ᵥ b)

/-- `q (b - e') mod q` -/
def rightSide (q : ℕ) (b e' : RatVector N) : Fin N → ZMod q := fun i => ((q * (b i - e' i)).num : ℤ)

variable (M : LinearAlgebra)

/-- The inversion algorithm in the proof of Theorem C. The residues form `Z e'`; this gives `e'`, then
`𝐀ᵀ s = q (b - e') mod q`, and `s` by linear algebra over `ℤ_q`. -/
noncomputable def LinearAlgebra.inversion (x : Samples (ZMod q) (ZMod (2 ^ p)) N k) (z : Family N) : Fin k → ZMod q :=
  let b := fracVec x.2
  (M.solve N k q).out (x.1, rightSide q b ((of z)⁻¹ *ᵥ residues b z))

/-- The solver for LWE of Lemma 19.3 and Corollary 19.4: three runs of `𝒪` on a basis of `Λ^⊥(𝐀)`, the choice of
Lemma 19.2 (a) among the answers, and the inversion algorithm. -/
noncomputable def LinearAlgebra.threeRuns (𝒪 : RandomFunction (RatMatrix N N) fun _ => Family N) :
    RandomFunction (Samples (ZMod q) (ZMod (2 ^ p)) N k) fun _ => Fin k → ZMod q := fun x =>
  let B := (M.perp k N q).out x.1ᵀ
  (iid (𝒪 B) 3).map fun answers => (pick B (.ofFn answers)).map (M.inversion x)

end QL.P03.Invert
