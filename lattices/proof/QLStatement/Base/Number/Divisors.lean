/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Ring

/-! TRUSTED; no machine here. The ideals that divide an ideal; the number `θ_q` (paper 1, Definition 12.5). -/

public section

namespace QL

open scoped Classical in
/-- The ideals that divide `𝔮` (none if there are infinitely many). -/
@[expose] noncomputable def divisorsOf {R : Type*} [CommRing R] (𝔮 : Ideal R) : Finset (Ideal R) :=
  if h : {𝔞 | 𝔞 ∣ 𝔮}.Finite then h.toFinset else ∅

/-- The ideals of `R` that divide `q`; there are infinitely many for `q = 0` only. -/
@[expose] noncomputable def idealDivisors (n q : ℕ) : Finset (Ideal (Negacyclic ℤ n)) :=
  divisorsOf (Ideal.span {(q : Negacyclic ℤ n)})

/-- Definition 12.5: `θ_q`, whose `n`-th power is the number of ideals of `R` that divide `q`. -/
@[expose] noncomputable def thetaQ (n q : ℕ) : ℝ := ((idealDivisors n q).card : ℝ) ^ (n : ℝ)⁻¹

end QL
