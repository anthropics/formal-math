/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Apply.Eight
public import QLStatement.P01.Data.Groups

/-! TRUSTED; no machine here. Paper 1: the notions of Lemmas 39.2 and 39.4 and of Propositions 39.3 and 39.5. -/

public section

namespace QL.Eight

open Matrix QL.Pair Module

/-! ## Hulls (Definition 39.1, Proposition 39.3) -/

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `Q Qᵀ ≡ -1 (mod n)` -/
@[expose] def IsRoot (n : ℤ) (Q : Matrix (Fin 4) (Fin 4) ℤ) : Prop := ∀ i j, n ∣ (Q * Qᵀ + 1) i j

/-- Definition 39.1: the hypotheses, for the pair `N ⊆ L` (in this order, as in `IsPair`; `hull` and `HullOk` have the
order of `J(L, N)`). -/
structure IsHull (S : Matrix ι ι ℚ) (N L : Submodule ℤ (ι → ℚ)) (Q : Matrix (Fin 4) (Fin 4) ℤ) : Prop where
  pair : IsPair S N L
  integral : L ≤ sharp S N
  root : IsRoot (discr S N) Q

/-- Proposition 39.3, the output: `Q`, a basis of `J`, and a full-rank set in `J^♯` of norm at most `96 r`. -/
structure HullOk [Enumeration ι] (S : Matrix ι ι ℚ) (L N : Submodule ℤ (ι → ℚ)) (h : HullOut ι) : Prop where
  isHull : IsHull S N L h.1
  basis : IsBasis h.2.1 (hull S L N h.1) ℚ
  mem : ∀ i, h.2.2 i ∈ Pair.sharp (eight S) (hull S L N h.1)
  indep : LinearIndependent ℚ h.2.2
  short : ∀ i, quad (eight S) (h.2.2 i) ≤ (96 * Fintype.card ι) ^ 2

end

/-- Proposition 39.5: `g ↦ g^(8)`. -/
@[expose] def eightGL (ι : Type) [Fintype ι] [DecidableEq ι] : GL ι ℚ →* GL (Oct × ι) ℚ :=
  Units.map ⟨⟨eight, one_kronecker_one⟩, fun _ _ => by simp only [eight, ← mul_kronecker_mul, one_mul]⟩

end QL.Eight
