/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Descent.Data
import QLStatement.P01.Lemmas.Three.Row

/-! TRUSTED. No machine here. The objects of Section 18 of paper 1, the case of rank two over `ℤ`.

`N = 1`, `δ = 2`, `g = 1`: the field is `EN 0`, of degree one, and `tr` identifies it with `ℚ`; it has one place.
Vectors of a Weyl module are given by their coordinates `x_Q`, as in Sections 17 to 22. -/

public section

namespace QL.Rank2

open Matrix NumberField Shape Square Descent Finset

/-! ## Shapes and lattices -/

/-- `0 < g < δ` for `g = 1`, `δ = 2`. -/
theorem inRange : 1 ∈ Set.Ioo 0 2 := ⟨one_pos, one_lt_two⟩

/-- The shape `l ω_1`. -/
abbrev row (l : ℕ) : Shape 2 := l • ω 2 1

/-- The shape of `Σ_a`: `ν(α)` for `α = (a)`; it is `2 (m - a) ω_1 + a ω_2`. -/
abbrev nu (m a : ℕ) : Shape 2 := nuOf 1 m (row a)

theorem cols_row (l : ℕ) : (row l).cols = l := cols_smul_ω_one two_pos l

theorem size_row (l : ℕ) : (row l).size = l := by simp [size]

/-- The partition `α = (a)` in `𝒜_m`. -/
@[expose] def part {m a : ℕ} (h : a ≤ m) : Alpha inRange m :=
  ⟨row a, mem_Aset.2 ⟨(cols_row a).trans_le h, by simp [row_ω one_le_two]⟩⟩

/-- The partition `(a)`, for even `a`. -/
@[expose] def evenPart {m a : ℕ} (h : a ≤ m) (he : Even a) : AlphaEven inRange m :=
  ⟨part h, show Even (row a).size from (size_row a).symm ▸ he⟩

/-- The map `R_a : Σ ⊗ Σ → Σ_a` over a field `F`, for `Σ = L_m`. -/
noncomputable abbrev R (F : Type) [Field F] [CharZero F] {m a : ℕ} (h : a ≤ m) :
    Matrix (SST (nu m a)) (SST (row m) × SST (row m)) F := ssR F (part h).R

/-- `X = ∑_a u_a ∘ R_a`: the `u_a` are the components of the form `X` on `Σ = L_m`. -/
@[expose] def HasComponents {F : Type} [Field F] [CharZero F] {m : ℕ} (X : Matrix (SST (row m)) (SST (row m)) F)
    (u : ∀ a : Fin (m + 1), SST (nu m a) → F) : Prop := X = ∑ a : Fin (m + 1), formOf (R F a.is_le) (u a)

/-- The number `ε_a` of the algorithms. -/
noncomputable abbrev eps [DegreeFacts] [Part3.Apps] [Pow2Rule] (m a : ℕ) : ℚ := epsNear 2 1 m (row a)

/-- `w` is a primitive vector of `M`: it generates the saturated line through it. -/
@[expose]
def IsPrimitive {E ι : Type} [Field E] [NumberField E] [Fintype ι] [DecidableEq ι] (M : HermitianLattice E ι)
    (w : ι → E) : Prop :=
  w ≠ 0 ∧ M.intersection (.span E {w}) = Submodule.span (𝓞 E) {w}

/-- One form on each Weyl module; an algorithm reads some of them. -/
abbrev Forms : Type := ∀ ν : Shape 2, MForm (EN 0) (SST ν)

/-- The forms on the `Σ_a`, indexed by the partitions `α = (a)`. -/
abbrev onAlpha {m : ℕ} (cs : Forms) (α : AlphaEven inRange m) : MForm (EN 0) (SST α.1.nu) := cs α.1.nu

variable [WeylFacts] [FlagFacts] (U : LatData (EN 0) (Fin 2))

/-- `L_l = L_(l ω_1)`, with the unit flag vectors as norming set. -/
noncomputable abbrev L (l : ℕ) : NLat (EN 0) (SST (row l)) := U.weylN (row l)

/-- `Σ_a`, the Weyl module of shape `2 (m - a) ω_1 + a ω_2`. -/
noncomputable abbrev Sigma (m a : ℕ) : NLat (EN 0) (SST (nu m a)) := U.weylN (nu m a)

/-- The objects of Convention 21.12 for `Σ = L_(2j)`. -/
noncomputable abbrev objects [DegreeFacts] [Part3.Apps] [Pow2Rule] (j : ℕ) := calculus U inRange j

/-- `c` is a majorized form on `L_ν` with logarithm of the bound at most `Ω`. -/
structure HasBound {ν : Shape 2} (c : MForm (EN 0) (SST ν)) (Ω : ℝ) : Prop where
  maj : (U.weylN ν).IsMajorized c
  le : c.logBound ≤ Ω

/-! ## The numbers and forms of the improvement step (Example 18.4)

With the number `Θ` of `P : Par`: `r = Θ¹¹`, `e^{2ϰ} = Θ⁴`, `𝗄 = r Θ`. -/

/-- The numbers of the text after Example 18.1: `0 < η ≤ 1`, `M`, `D = 16 M`, `Θ`, and `m = 2 j` with `M < m ≤ D`. -/
structure Setup (P : Par) (η : ℚ) (M j : ℕ) : Prop where
  η_pos : 0 < η
  η_le : η ≤ 1
  M_near : Near M (Real.exp (Const.CM * Boot.bigL 1 2 η))
  par : P.For 0 2 (16 * M)
  lt : M < 2 * j
  le : 2 * j ≤ 16 * M

/-- The left-hand side of (18.2), with `x a` for `s_a^{1/2}`. -/
@[expose] noncomputable def hypSum [DegreeFacts] [Part3.Apps] [Pow2Rule] (j : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Ico 2 12 with Even a, eps (2 * j) a * x a + 3 * j * ∑ a ∈ Icc 12 (2 * j) with Even a, eps (2 * j) a * x a

/-- The data of Example 18.4, with (18.2); `e^Ω = Θ⁻²² s`. -/
structure StepInput [DegreeFacts] [WeylFacts] [FlagFacts] [Part3.Apps] [Pow2Rule] (U : LatData (EN 0) (Fin 2)) (P : Par)
    {j : ℕ} (c : MForm (EN 0) (SST (row (2 * j)))) (cs : Forms) (η : ℚ) (M : ℕ) : Prop extends Setup P η M j where
  deg : U.lat.deg = 0
  maj : (L U (2 * j)).IsMajorized c
  pow : IsPow2 c.s
  pieces : ∀ a, Even a → 2 ≤ a → a ≤ 2 * j → (Sigma U (2 * j) a).IsMajorized (cs (nu (2 * j) a))
  hyp : hypSum j (fun a => √(cs (nu (2 * j) a)).s) ≤ c.s / P.Θ ^ 22

variable (P : Par) {ι : Type} (q : Matrix ι ι (EN 0)) (χ : ι → EN 0)

/-- `K = q + χ²/𝗄²`. -/
@[expose] noncomputable def formK : Matrix ι ι (EN 0) := q + ((1 / (P.Θ ^ 11 * P.Θ) ^ 2 : ℚ) : EN 0) • sqf χ

/-- `H' = q + 2 χ²/𝗄'²`, with `𝗄'² = 2/9 r Θ⁴`. -/
@[expose] noncomputable def formH : Matrix ι ι (EN 0) := q + ((2 / (2 / 9 * P.Θ ^ 11 * P.Θ ^ 4) : ℚ) : EN 0) • sqf χ

/-! ## The numbers of the bootstrap argument (Example 18.6) -/

/-- The function `c(l)` of Section 16.2. -/
noncomputable abbrev errorTerm (l : ℕ) : ℝ := Boot.cErr Const.Cc 1 2 l

/-- `B(i) = A i / 2 + A M / 2 + c(M)`. -/
@[expose] noncomputable def B (M : ℕ) (A : ℝ) (i : ℕ) : ℝ := A * i / 2 + A * M / 2 + errorTerm M

end QL.Rank2
