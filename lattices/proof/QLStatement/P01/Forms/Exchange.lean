/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Forms.Hull
public import QLStatement.P01.Text.Apply.Exchange

/-! TRUSTED. Paper 1: the hypotheses of Lemma 40.2 and of Theorem 40.3. -/

public section

namespace QL.Exchange

open QL.Pair

section
variable {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

/-- The hypotheses of Lemma 40.2, apart from the isomorphisms `θ_i`. -/
structure Setting (S : Matrix ι ι ℚ) (Λ : Submodule ℤ (ι → ℚ)) (π : Matrix ι ι ℚ) (S' : Matrix ι' ι' ℚ)
    (Λ' : Submodule ℤ (ι' → ℚ)) (π' : Matrix ι' ι' ℚ) (e s : ℕ) (V : ℕ → Submodule ℤ (ι → ℚ))
    (V' : ℕ → Submodule ℤ (ι' → ℚ)) : Prop where
  left : IsPi S Λ π e
  right : IsPi S' Λ' π' e
  seq : IsSeq Λ π s V
  seq' : IsSeq Λ' π' s V'
  one_le : 1 ≤ s

end

namespace PiQuery

variable (q : PiQuery)

/-- The hypotheses of Theorem 40.3. -/
structure Valid : Prop where
  pos : 1 ≤ q.m
  left : IsPi q.S q.Λ q.π q.e
  right : IsPi q.S' q.Λ' q.π' q.e
  corank : q.u = corank q.Λ' q.π'
  le : q.e ≤ q.m
  flag : IsFlag q.Λ q.π q.flag
  eps : SmallEps q.ε

end PiQuery

end QL.Exchange
