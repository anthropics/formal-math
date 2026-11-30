/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import QLStatement.Base.Routines.Repeating
public import QLStatement.Cited.Text.Lattice.ALNS20
public import QLStatement.Base.RealModel
public import PaperDetails.Common.Letters
public import PaperDefs.Common.Circuits
public import Mathlib.Algebra.Order.Floor.Div
public import QLStatement.Base.Model.Quantum
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import QLStatement.Base.Data.Enum
public import QLStatement.Base.Machine.Guest.Plugged

/-! TRUSTED. Paper 2, Section 12.3: the reduction from SIVP to Hermite-SVP. The paper prints no steps; the marks
`[123, k]` number the values that the text forms. -/

public section

namespace QL.HSVP

open Real Common Alg Matrix

variable {S : Interface} {d n k : ℕ}

/-- Calls of an oracle that is given a basis and returns a vector. -/
abbrev hSig (d : ℕ) : Interface := askSig (Bases d) fun _ => RatVector d

/-- The nearest plane algorithm finds a short vector in `t + ∑ ℤ c_j`, for the columns `c_j` of `C`; `G` is their
Gram matrix, and `x` are the coordinates of the projection of `t`. -/
@[expose] noncomputable def reduceBy (C : RatMatrix d k) (t : RatVector d) : Alg S (RatVector d) := do
  let G ← Alg.step [123, 0] (colGram C)
  let x ← Alg.step [123, 1] (G⁻¹ *ᵥ (Cᵀ *ᵥ t))
  Alg.step [123, 2] (t - C *ᵥ ratV (← planeText G x))

/-! ## The vectors, one after the other -/

/-- The column `i` is chosen: a lift of the answer of the oracle, size-reduced with respect to the columns before it.
The columns of `P` are the images of those of `B` under `π_i`; they generate `Λ_i = π_i(Λ)`. -/
@[expose] noncomputable def choose (B : RatMatrix d n) (i : Fin n) (Y : RatMatrix d n) :
    Alg (hSig d) (RatMatrix d n) := do
  let P ← Alg.step [123, 3] (projAlong (qsub (headOf Y i i.2.le)) * B)
  let Λ ← Alg.step [123, 4] (basisMat (n - i) (qlat P))
  let v ← ask (S := hSig d) ⟨n - i, Λ⟩
  let y ← Alg.step [123, 5] (B *ᵥ ratV (intSolve P.col (v.getD 0)))
  let y ← reduceBy (headOf Y i i.2.le) y
  Alg.step [123, 6] (Y.updateCol i y)

/-- The vectors `y_1, …, y_n`. -/
@[expose] noncomputable def extract (B : RatMatrix d n) : Alg (hSig d) (RatMatrix d n) :=
  forEach (List.finRange n) 0 (choose B)

/-- The test, for `h² = H` and `vol(Γ)² = v`: `x ≠ 0`, `x ∈ Γ` and `‖x‖^(2m) ≤ h^(2m) vol(Γ)²`. -/
@[expose] def Accept (H : ℕ) (q : Bases d) (x : RatVector d) (v : ℚ := (colGram q.2).det) : Prop :=
  x ≠ 0 ∧ x ∈ qlat q.2 ∧ (x ⬝ᵥ x) ^ q.1 ≤ H ^ q.1 * v

/-! ## The reduction -/

open Classical in
/-- The vectors that are found, projected away, lifted and size-reduced one after the other. Each call is repeated, and
a shortest answer among those that solve `HSVP_(2^g)` is kept. -/
@[expose] noncomputable def findAndProject {d n : ℕ} (g : ℕ) (B : RatMatrix d n) :
    Alg (hSig d) (Option (Fin n → RatVector d)) :=
  again (Nat.clog 2 n + 1) (fun q x => decide (Accept (4 ^ g) q x)) (svpCost ·.2)
    (answered ((extract B).bind fun Y => .pure (some Y.col)))

/-- No assumption. P02 Section 12.3, «Reductions to Hermite-SVP», second sentence. Given `g` with `γ ≤ 2^g`, the program
`P` solves `SIVP` within `√(n+3) γ / 2` in rank `n` with every solver for `HSVP_γ` in ranks at most `n`, with the
probability `p ≥ 2/3` of the solver, if there is a solver: rank one needs `γ ≥ 1`, and `γ ≥ √n` suffices. -/
@[expose] def SivpFromHermite (P : PolyOracleProgram) : Prop := P.Untold ∧ ∀ (d n g : ℕ) γ, 1 ≤ γ → γ ≤ 2 ^ g →
  (√n ≤ γ → (Hsvp d n γ).Total) ∧ ∀ B : RatMatrix d n, HasIndependentColumns B → P.NoCoin g (g, B) ∧
    P.Executes g (g, B) (solBd g) (findAndProject g B).inr ∧ ((Hsvp d n γ).Total → ∀ p ∈ Set.Icc (2 / 3 : ℝ) 1,
      P.Runs g (g, B) ((Hsvp d n γ).spec p) (Hsvp d n γ).IsInstance (n * (Nat.clog 2 n + 1) : ℕ) fun μ =>
        p ≤ (SIVP n (√(n + 3) / 2 * γ) d).wins B μ)

end QL.HSVP
