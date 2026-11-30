/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.PartFour

/-! # Paper 1, details: fields that are Galois over a totally real subfield (Definition 26.2), without a given basis -/

@[expose] public section

namespace QL.NumberFields

open NumberField Module

variable (K : Type) [Field K] [NumberField K]

/-- `K` is Galois over a totally real subfield. -/
class GaloisOverReal : Prop where
  exists_subfield : ∃ F : IntermediateField ℚ K, IsTotallyReal F ∧ IsGalois F K

/-- The number `k` of complex conjugations. -/
noncomputable def conjugationCount : ℕ := Nat.card (Conjugation K)

/-- `Z = k + ln 2n`, where `n` is the degree of `K`. -/
noncomputable def conjugationTerm : ℝ := conjugationCount K + Real.log (2 * finrank ℚ K)

variable {K}

/-- There are finitely many complex conjugations. -/
noncomputable instance : Fintype (Conjugation K) := have : Finite (Conjugation K) := Subtype.finite; .ofFinite _

/-- The form `b(x, y) = ∑_c Tr(θ_c x c(y))` on `K`. -/
noncomputable def traceForm (θ : Conjugation K → K) (x y : K) : ℚ := ∑ c, Algebra.trace ℚ K (θ c * x * c.1 y)

/-- The basis `o` of the ring of integers has the multiplication table `tab` (`tab i` is the matrix of multiplication by
`o i`), `c` lists the complex conjugations, and `conj a` is the matrix of `c a`. -/
structure IsGiven {n k : ℕ} (o : Basis (Fin n) ℤ (𝓞 K)) (c : Fin k ≃ Conjugation K)
    (tab : Fin n → Matrix (Fin n) (Fin n) ℤ)
    (conj : Fin k → Matrix (Fin n) (Fin n) ℤ) : Prop where
  mul : ∀ i j, o i * o j = ∑ l, tab i l j • o l
  conj : ∀ a j, (c a).1 (o j) = ∑ l, conj a l j • (o l : K)

end QL.NumberFields
