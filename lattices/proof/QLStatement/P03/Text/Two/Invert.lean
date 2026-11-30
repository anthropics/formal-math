/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Loops
public import QLStatement.Base.Tasks.Basic
public import QLStatement.Base.Lattice.Problems
public import PaperDetails.P03.Inversion

/-! TRUSTED. Paper 3, Theorem C and Section 19: the algorithms. A run of the given solver for SIVP on the basis `B` is a
text `c B`. In an instance `x` of LWE the rows of `x.1` are the vectors `aᵢ`. -/

public section

namespace QL.P03.Invert

open QL.Common Matrix

variable {S : Interface} {n n' N k q p : ℕ}

/-! ## Tasks for which the paper prescribes no method -/

/-- «a rational `c` with `0 < c ≤ minᵢ ‖b̃ᵢ‖`» -/
@[expose] def belowTask (n : ℕ) : Search (RatMatrix n n) fun _ => ℚ :=
  ⟨HasIndependentColumns,
    fun B c => 0 < c ∧ ∀ i, c ≤ ‖InnerProductSpace.gramSchmidt ℝ (fun j => toSpace (B.col j)) i‖⟩

/-- Among vectors that span `ℚ^n'`, find `n'` linearly independent ones. -/
@[expose] def selectTask (n n' : ℕ) : Search (Fin n → RatVector n') fun _ => Family n' :=
  ⟨fun u => Submodule.span ℚ (Set.range u) = ⊤, fun u v => LinearIndependent ℚ v ∧ ∀ i, v i ∈ Set.range u⟩

/-- Methods for these tasks, for `solveTask` and for `perpTask`. -/
class Methods : Type extends LinearAlgebra where
  below : ∀ n, (belowTask n).Method
  select : ∀ n n', (selectTask n n').Method

attribute [instance_reducible, instance] Methods.below Methods.select

variable [Methods]

/-! ## Theorem C -/

/-- P03 Theorem C, the algorithm in the proof (Section 19): the representatives in `(-1/2, 1/2)` of the numbers
`⟨zⱼ, b⟩` form `Z e'`; this gives `e'`, then `𝐀ᵀ s = q (b - e') mod q`, and `s` by linear algebra over `ℤ_q`. The
vectors `aᵢ` are the columns of `𝐀` and the rows of `A`. -/
@[expose]
noncomputable def invert (A : Matrix (Fin N) (Fin k) (ZMod q)) (b : RatVector N) (z : Family N) :
    Alg S (Fin k → ZMod q) := do
  let t ← .step [19, 0, 1] (residues b z)
  let e' ← .step [19, 0, 2] ((of z)⁻¹ *ᵥ t)
  let y ← .step [19, 0, 3] (rightSide q b e')
  .step [19, 0, 4] ((solveTask N k q).run (A, y))

/-! ## Lemma 19.2 -/

/-- P03 Lemma 19.2 (a): the solver is run `j` times, and the best answer is chosen. -/
@[expose] noncomputable def best (j : ℕ) (B : RatMatrix n n) (t : Alg S (Option (Family n))) :
    Alg S (Option (Family n)) := do
  let l ← .collect j fun _ => t
  .step [19, 2, 1] (pick B l)

/-- The inclusion of `ℚ^n'` in `ℚ^n`. -/
@[expose] def incl (n n' : ℕ) : RatMatrix n n' := of fun i j => if i.1 = j.1 then 1 else 0

/-- The basis of `B ℤ^n' ⊕ c ℤ^(n - n')`. -/
@[expose]
def pad (n : ℕ) (c : ℚ) (B : RatMatrix n' n') : RatMatrix n n :=
  incl n n' * B * (incl n n')ᵀ + c • (1 - incl n n' * (incl n n')ᵀ)

/-- The number `c` and the basis of `L = L' ⊕ c ℤ^(n - n')` are formed and handed to `t`. -/
@[expose] def onPadded {α : Type} (B : RatMatrix n' n') (t : RatMatrix n n → Alg S α) : Alg S α := do
  let κ ← .step [19, 2, 2] ((belowTask n').run B)
  let L ← .step [19, 2, 3] (pad n κ B)
  t L

/-- One run on `L`; vectors are chosen among the projections of the answer. -/
@[expose] def projected (c : RatMatrix n n → Alg S (Option (Family n))) (L : RatMatrix n n) :
    Alg S (Option (Family n')) := do
  let o ← c L
  .step [19, 2, 4] (o.map fun w => (selectTask n n').run fun i => (incl n n')ᵀ *ᵥ w i)

/-- P03 proof of Lemma 19.2 (b): the solver for rank `n` is run once, on `L`. -/
@[expose] def lower (c : RatMatrix n n → Alg S (Option (Family n))) (B : RatMatrix n' n') :
    Alg S (Option (Family n')) :=
  onPadded B (projected c)

/-- The remark after P03 Definition 20.2: `n` runs of a solver for rank `n`, on `L`. -/
@[expose]
noncomputable def allRanks (c : RatMatrix n n → Alg S (Option (Family n))) (B : RatMatrix n' n') :
    Alg S (Option (Family n')) :=
  onPadded B fun L => best n B (projected c L)

/-! ## Lemma 19.3 -/

/-- Three runs on `Λ^⊥(A)`, the choice of Lemma 19.2 (a), and the algorithm of Theorem C. -/
@[expose]
noncomputable def solver (c : RatMatrix N N → Alg S (Option (Family N))) (A : Matrix (Fin N) (Fin k) (ZMod q))
    (b : RatVector N) :
    Alg S (Option (Fin k → ZMod q)) := do
  let B ← .step [19, 3, 1] ((perpTask k N q).run Aᵀ)
  (best 3 B (c B)).andThen fun z => some <$> invert A b z

/-- P03 Lemma 19.3: the solver for LWE. -/
@[expose] noncomputable def solve (c : RatMatrix N N → Alg S (Option (Family N)))
    (x : Samples (ZMod q) (ZMod (2 ^ p)) N k) :
    Alg S (Option (Fin k → ZMod q)) := solver c x.1 (fracVec x.2)

end QL.P03.Invert
