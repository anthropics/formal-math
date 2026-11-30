/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Reaches
public import QLStatement.Cited.Text.LWE.Reg09Circuit

/-! TRUSTED. [Reg09] Lemmas 3.14 and 3.17 on their own, as our papers quote them. -/

public section

namespace QL.Reg09

open Common Cryptography Process Real
open Euclid (successiveMinimum smoothingParameter)

/-- Nothing is assumed; proved for the gates `G` of every standard set (`GateSet.Standard`), on which the program
depends. [Reg09] Lemma 3.14, with Lemma 3.12 as its first step: for `d = √n/(√2 r)` below
`λ₁(L*)/2`, `r² = w`, a circuit `b` that solves `CVP_(L*,d)` gives samples from `D_(L,r)`. Lattice points are written by
their coefficients; `b` is needed only at the points `x mod 𝒫(L*)`, `x ∈ L*/R`, of the proof (a circuit reads inputs of
bounded length) and may err with probability `δ` (printed: `δ = 0`); `κ` is the precision. For `δ = 0` the bound
is below `1` if `n ≥ 5` and `κ ≥ 2`. The time is polynomial in `κ`, which the program reads from its input, and in
the length of the input. -/
@[expose] def SamplesFromDecoder (G : Type) [Gates G] [Gates.Matrices G] [Enc G] (P : QProg) : Prop :=
  P.Untold ∧ ∃ (_ : Density.Cnot G) (_ : StepMeans), ∀ (n κ : ℕ) (B : RatMatrix n n) (w : ℚ),
    1 ≤ n → HasIndependentColumns B → 0 < w → let x : Query n Unit := ⟨B, w, κ, ()⟩
    P.FollowsOver G (2⁻¹ ^ (κ + 1)) κ (B, w, κ) (stepping x) ∧
    ∀ (b : QBox G) (δ : ℝ), 0 ≤ δ → √n / (√2 * √w) < successiveMinimum (latticeOf (dualB B)) 1 / 2 →
      (∀ t c, ‖toSpace (x.target t) - toSpace (point (dualB B) c)‖ ≤ √n / (√2 * √w) →
        1 - δ ≤ (b.orc (x.target t)).prob {some c}) →
      b.access P κ (B, w, κ) fun μ => NearGaussian B 0 √w (√(2 * δ) + 11 / 2 ^ n + 2 / 2 ^ κ) (μ.map (.map (point B)))

/-- A query for a vector; a missing answer is read as `0`. -/
@[expose] def putWidth {n : ℕ} (w : ℚ) : Text (functionInterface ℚ (Option (RatVector n))) (RatVector n) :=
  (put (S := functionInterface ℚ (Option (RatVector n))) w).bind fun v : Option (RatVector n) => ret (v.getD 0)

/-- Nothing is assumed. [Reg09] Lemma 3.17: for `φ(L) ≥ √2 η_ε(L)`, `ε ≤ 1/10`, `GIVP` within `2 √n φ(L)` reduces in
polynomial time to `DGS_φ`. All calls are on the lattice `L` (a query is the square of a width); the answers for widths
up to `φ(L)` are arbitrary, those outside `L` are discarded. The program is given the basis only; it reads answers up to
a polynomial size, which costs `4^(-n)` for each sample. -/
@[expose] def IndependentFromSamples (P : PolyOracleProgram) : Prop :=
  ∀ (n : ℕ) (B : RatMatrix n n), HasIndependentColumns B → P.Enacts 0 B (fun w => solBd n (B, w)) 0
    (some <$> (givpVecText B).answered (S := functionInterface ℚ (RatVector n)) putWidth) ∧
  ∀ (φ : ∀ {d}, Submodule ℤ (EuclideanSpace ℝ (Fin d)) → ℝ) (ε δ : ℝ), 0 < ε → ε ≤ 1 / 10 →
    √2 * smoothingParameter ε (latticeOf B) ≤
    φ (latticeOf B) →
    ∀ 𝒪 : RandomFunction ℚ fun _ => RatVector n, (∀ w : ℚ, φ (latticeOf B) < √w → NearGaussian B 0 √w δ (𝒪 w)) →
      oracleAccess 𝒪 P 0 B fun μ => 1 - givpErr n (δ + 1 / 4 ^ n) ≤ (GIVP n (2 * √n) φ).wins B μ

end QL.Reg09
