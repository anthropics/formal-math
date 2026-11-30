/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Lemmas.Notions
public import QLStatement.P03.Text.One.Decode

/-! TRUSTED; no machine here. Paper 3, Definition 11.5: good advice strings. -/

public section

namespace QL.P03.Str

open P02 Euclid

variable {n p : ℕ} (s : Str n p)

/-- `V_ψ` -/
abbrev V : Type := s.ψ.V s.B s.τ2

/-- The vectors `ζ_i`. -/
@[expose] noncomputable def ζ (i : Fin s.rows.length) : s.V := s.ψ.zeta s.B s.τ2 (s.w i)

/-- The rows of `Ĝ`. -/
@[expose] noncomputable def row (i : Fin s.rows.length) : s.V := s.ψ.row s.B s.τ2 (s.g i)

/-- `a_ψ` -/
noncomputable abbrev f (D : Grid p n → PMF Bool) : s.V → ℝ := s.ψ.acc s.B s.τ2 (accOf s.B D)

variable [Reals]

/-- P03 Definition 11.5, second sentence: the string is good for the distinguisher `D`. The fields `data` and `range`
say that `(B, τ², δ)` is as in Theorem A. -/
structure Good (D : Grid p n → PMF Bool) : Prop where
  data : Data s.B s.τ2
  range : Range n s.δ
  adv : s.δ / 2 ≤ |s.ψ.A s.B s.τ2 (accOf s.B D) - mean (spannedLattice fun j => toSpace (s.B.col j)) (accOf s.B D)|
  profile : s.ψ.Profile s.B s.τ2 (hSq n s.δ)
  bounded : Bounded s.B s.τ2 s.ψ s.hψ
  red : IsSiegelReduced (Sp.c (s.ψ.G s.B s.τ2))
  system : IsSystem (s.f D) s.θ s.ζ s.row
  lt : s.rows.length < mbar n s.δ

/-- `D_((L', Γ), κ)`: the probabilities are proportional to `exp (-π ‖d‖_Γ² / κ²)`. -/
@[expose] noncomputable def gauss : PMF (Fin n → ℚ) :=
  (gaussianLaw fun x : Coefficients s.ψ.k => (quad s.Γ (fun j => x j) : ℚ) / s.κ ^ 2).map s.pointOf

end QL.P03.Str
