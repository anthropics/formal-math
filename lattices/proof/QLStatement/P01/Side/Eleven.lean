/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Data.Embedding
public import QLStatement.P01.Forms.WithOracle
public import QLStatement.P01.Text.Decoding.Gap
public import QLStatement.P01.PartTwo

/-! TRUSTED. Claims in the running text of Section 11 of paper 1, and the lattices of Examples 10.2 and 11.16.
Nothing is assumed. -/

public section

namespace QL.ModuleLattices

open Euclid Crypto

/-- Text after Theorem B: one query solves GapSVP within the factor `√(kn)`; the input is `(Λ, d²)`. -/
@[expose] def GapWithOracle (P : Prog (Adjoin (Adjoin Empty)) Empty) (C : ℕ) : Prop :=
  ∀ (Λ : ModuleLattice) (D : ℚ), 0 < D → WithOracle P C 1 1 (Λ.data, D) (Text.gapSVP Λ.n Λ.query.q D) (· = Λ.query) 1 1
    fun yes => (successiveMinimum (spannedLattice Λ.b) 1 ≤ √D → yes) ∧
      (√(Λ.k * Λ.n) * √D < successiveMinimum (spannedLattice Λ.b) 1 → ¬yes)

/-- Text after Theorem B: for `k = 1` this problem is solved in classical polynomial time, as `nd₁ = nd`. -/
@[expose] def GapRankOne (P : Prog Empty Empty) (C : ℕ) : Prop :=
  PolyTime P C ∧ ∀ (Λ : ModuleLattice) (D : ℚ), Λ.k = 1 → 0 < D → ∃ yes : Bool, Maps P C (Λ.data, D) yes ∧
    (yes ↔ normalizedDet (spannedLattice Λ.b) ≤ √D) ∧ (successiveMinimum (spannedLattice Λ.b) 1 ≤ √D → yes) ∧
      (√Λ.n * √D < successiveMinimum (spannedLattice Λ.b) 1 → ¬yes)

end QL.ModuleLattices

namespace QL.Text

open Euclid

/-- The chain `0 ⊊ ℤ e₁ ⊊ ℤ e₁ + ℤ e₂ + ℤ e₃ ⊊ X` of Example 10.2. -/
@[expose] def orthChain {F : Type} [AddCommGroup F] (e : Fin 4 → F) : ℕ → Submodule ℤ F
  | 0 => ⊥
  | 1 => ℤ ∙ e 0
  | 2 => (ℤ ∙ e 0) ⊔ (ℤ ∙ e 1) ⊔ (ℤ ∙ e 2)
  | _ => Submodule.span ℤ (Set.range e)

/-- The number `a` as a vector of `ℝ¹`. -/
@[expose] def vec1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![a]

/-- The first lattice of Example 11.16. -/
@[expose] def lat97 : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := .span ℤ {!₂[9, 4], !₂[4, -9]}

/-- Its embedding lattice, for `t = (0, 20)` and `w = 3`. -/
@[expose]
noncomputable def emb97 : Submodule ℤ (EmbSpace (EuclideanSpace ℝ (Fin 2)) 1) := kannan 1 lat97 (.neg ℝ) !₂[0, 20] 3

/-- The vector `(a, b, c)` of `ℝ³`. -/
@[expose] def vec3 (a b c : ℝ) : EmbSpace (EuclideanSpace ℝ (Fin 2)) 1 := WithLp.toLp 2 (!₂[a, b], vec1 c)

/-- The embedding lattice of `ℤ` for `t = 1/2` and `w = 1/2`. -/
@[expose] noncomputable def embHalf : Submodule ℤ (EmbSpace (EuclideanSpace ℝ (Fin 1)) 1) :=
  kannan 1 (integerLattice (Fin 1)) (.neg ℝ) (vec1 (1 / 2)) (1 / 2)

/-- The vector `(a, c)` of `ℝ²`. -/
@[expose] def vec2 (a c : ℝ) : EmbSpace (EuclideanSpace ℝ (Fin 1)) 1 := WithLp.toLp 2 (vec1 a, vec1 c)

/-! ## The Leech lattice (Conway and Sloane, Sphere packings, lattices and groups, Chapter 4, Section 11) -/

/-- The shift `xⁱ g` of `g = 1 + x² + x⁴ + x⁵ + x⁶ + x¹⁰ + x¹¹`, with the check bit `1` in the last place. -/
@[expose] def golayRow (i : ℕ) (j : Fin 24) : ZMod 2 :=
  if j.1 ∈ 23 :: [0, 2, 4, 5, 6, 10, 11].map (i + ·) then 1 else 0

/-- The extended binary Golay code. -/
@[expose] def golay : Submodule (ZMod 2) (Fin 24 → ZMod 2) := .span _ (Set.range fun i : Fin 12 => golayRow i)

/-- `x = (m, …, m) + 2 y` with `y mod 2` in the Golay code and `∑ x_i ≡ 4 m` modulo `8`. -/
@[expose] def IsLeechWord (x : Fin 24 → ℤ) : Prop :=
  ∃ (m : ℤ) (y : Fin 24 → ℤ), (∀ i, x i = m + 2 * y i) ∧ (fun i => (y i : ZMod 2)) ∈ golay ∧ ∑ i, x i ≡ 4 * m [ZMOD 8]

/-- The Leech lattice: these `x`, which form a group, divided by `√8`. -/
@[expose] noncomputable def leech : Submodule ℤ (EuclideanSpace ℝ (Fin 24)) :=
  .span ℤ {v | ∃ x, IsLeechWord x ∧ v = WithLp.toLp 2 fun i => x i / √8}

end QL.Text
