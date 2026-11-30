/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Conjugations
public import PaperDefs.Common.Probability

/-! TRUSTED; no machine here. Complex conjugations and sums of Hermitian scaled trace forms (Section 29 of paper 1),
written by the components `x_σ = x.ev σ` of the points of `K_ℝ`. -/

public section

namespace QL.NumberFields

open NumberField NumberField.ComplexEmbedding Module Matrix Real

variable {K : Type} [Field K] [NumberField K]

/-- Definition 29.3: `π_c(σ)`, the complex conjugate of `σ c`. -/
@[expose] noncomputable def Conjugation.perm (c : Conjugation K) (σ : K →+* ℂ) : K →+* ℂ := conjugate (σ.comp c.1)

/-- Definition 29.3: the indicator vector `𝟏_c` of `S_c`. -/
@[expose] noncomputable def Conjugation.ind (c : Conjugation K) : RealAlgebra K :=
  .ofFun fun v => c.set.indicator 1 v.embedding

/-- Definition 29.3, `x ∈ K^c_ℝ`: the components `(c x)_σ = x_(σ c)` are those of `x`. -/
@[expose] def Conjugation.Fixes (c : Conjugation K) (x : RealAlgebra K) : Prop := ∀ σ, x.ev (σ.comp c.1) = x.ev σ

/-- Definition 29.6: a lattice in `K^c`; further `Conjugation.traceDual`, `vsq`, `traceSum`. That `θ ∈ V` reads
`∀ c, c.Fixes (θ c)`. -/
structure Conjugation.IsLattice (c : Conjugation K) (Λ : Submodule ℤ K) : Prop where
  fg : Λ.FG
  span : Submodule.span ℚ (Λ : Set K) = c.fix.toSubmodule

/-- Definition 29.6: `b_θ(x, y) = ∑_c Tr(θ_c x c(y))` on `K_ℝ`. -/
@[expose] noncomputable def traceSum (θ : Conjugation K → RealAlgebra K) (x y : RealAlgebra K) : ℂ :=
  ∑ c, ∑ σ, (θ c).ev σ * x.ev σ * y.ev (σ.comp c.1)

/-- Definition 29.6: `‖θ‖_V²`. -/
@[expose] noncomputable def vsq (θ : Conjugation K → RealAlgebra K) : ℝ := ∑ c, ‖θ c‖ ^ 2 / c.deg

/-- The condition of Lemma 29.8: `ω ∈ V` and `|ω_(c,σ) - 𝟏_(c,σ)| ≤ η`; the family of Definition 29.9 has `η =
1/(8k)`. -/
@[expose] def NearInd (η : ℝ) (ω : Conjugation K → RealAlgebra K) : Prop :=
  ∀ c : Conjugation K, c.Fixes (ω c) ∧ ∀ σ, ‖(ω c).ev σ - c.set.indicator 1 σ‖ ≤ η

/-- [BF02, Definition 1]: the fractional ideal `I` with the form `b` is an ideal lattice for the involution `c`; the
form is nondegenerate on `K_ℝ = I ⊗ ℝ`. -/
structure Conjugation.IsIdealLattice (c : Conjugation K) (I : FractionalIdealOf K)
    (b : RealAlgebra K →ₗ[ℝ] RealAlgebra K →ₗ[ℝ] ℝ) :
    Prop where
  ne : I ≠ 0
  symm : ∀ x y, b x y = b y x
  nondegenerate : ∀ x, (∀ y, b x y = 0) → x = 0
  adjoint : ∀ l : 𝓞 K, ∀ x ∈ I, ∀ y ∈ I, b (ι₀ (l * x : K)) (ι₀ y) = b (ι₀ x) (ι₀ (c.1 l * y))

/-- The constant `C₂ = 16 · 6180 · 225` of Lemma 29.11: `16` from Markov's inequality, `6180` from the majorizing
measure theorem (Step 2); `225` exceeds `17/8` (Step 2) times the constant `104` of Step 3. -/
@[expose] def devC : ℕ := 22248000

variable (K)

/-- Lemma 29.4. The automorphism `c_σ` is the `c` with `σ ∈ S_c`, so `conjugate_mem` says `c_σ̄ = c_σ`. -/
structure Conjugations : Prop where
  sq_eq_one : ∀ c : Conjugation K, c.1 ^ 2 = 1
  partition : ∀ σ, ∃! c : Conjugation K, σ ∈ c.set
  nonempty : ∀ c : Conjugation K, c.set.Nonempty
  comp_eq : ∀ c : Conjugation K, ∀ σ ∈ c.set, σ.comp c.1 = conjugate σ
  conjugate_mem : ∀ c : Conjugation K, ∀ σ ∈ c.set, conjugate σ ∈ c.set
  count_le : conjugationCount K ≤ finrank ℚ K
  deg : ∀ c : Conjugation K, c.deg = 1 ∨ c.deg = 2
  ind : ∀ c : Conjugation K, c.Fixes c.ind ∧ c.ind.ev = c.set.indicator 1
  involutive : ∀ c : Conjugation K, Function.Involutive c.perm
  fixed : ∀ (c : Conjugation K) σ, c.perm σ = σ ↔ σ ∈ c.set
  injective : ∀ σ, Function.Injective fun c : Conjugation K => c.perm σ

/-- Lemma 29.7 (a) and (b); `‖(θ c).ev‖` is the largest `|θ_(c,σ)|`. -/
structure TraceForms : Prop where
  bilinear : ∀ θ : Conjugation K → RealAlgebra K, ∃ b : RealAlgebra K →ₗ[ℝ] RealAlgebra K →ₗ[ℝ] ℝ,
    ∀ x y, traceSum θ x y = b x y
  symm : ∀ θ : Conjugation K → RealAlgebra K, (∀ c : Conjugation K, c.Fixes (θ c)) →
    ∀ x y, traceSum θ x y = traceSum θ y x
  rational : ∀ (θ : Conjugation K → K) (x y : K), traceSum (fun c => ι₀ (θ c)) (ι₀ x) (ι₀ y) = traceForm θ x y
  matrix : ∀ θ : Conjugation K → RealAlgebra K, (∀ c : Conjugation K, c.Fixes (θ c)) →
    ∃ H : Matrix (K →+* ℂ) (K →+* ℂ) ℂ,
    H.IsHermitian ∧ (∀ (c : Conjugation K) σ, H (c.perm σ) σ = (θ c).ev σ) ∧
    (∀ ρ σ, (∀ c : Conjugation K, c.perm σ ≠ ρ) → H ρ σ = 0) ∧ ∀ x, traceSum θ x x = star x.ev ⬝ᵥ H *ᵥ x.ev
  one : ∀ x y : RealAlgebra K, traceSum Conjugation.ind x y = inner ℝ x y
  le : ∀ θ : Conjugation K → RealAlgebra K, (∀ c : Conjugation K, c.Fixes (θ c)) →
    ∀ x, ‖traceSum θ x x‖ ≤ (∑ c, ‖(θ c).ev‖) * ‖x‖ ^ 2

/-- Lemma 29.11 by components, with the number `C₂`, for every family `ω` within `1/(8k)` of `𝟏`; `inn c` is `⟨·,·⟩_c`,
`dual c` is `Λ_c^*`, and `ι c` is `ι_c`. -/
@[expose] def RandomForms (C₂ : ℝ) : Prop :=
  ∀ (ω u : Conjugation K → RealAlgebra K) (Λ : Conjugation K → Submodule ℤ K) (s : ℝ),
    NearInd (1 / (8 * conjugationCount K)) ω → 0 < s → (∀ c : Conjugation K, c.IsLattice (Λ c) ∧ c.Fixes (u c)) →
    let inn (c : Conjugation K) (x y : RealAlgebra K) : ℝ := (traceSum ω x y).re / c.deg
    ∑ c, gaussianSum (fun x : {x : Λ c // x ≠ 0} => s ^ 2 * inn c (ι₀ (x.1 : K)) (ι₀ (x.1 : K))) ≤ 1 / 100 →
    ∃ (dual : Conjugation K → Submodule ℤ (RealAlgebra K)) (ι : Conjugation K → RealAlgebra K → RealAlgebra K),
      (∀ c y, y ∈ dual c ↔ c.Fixes y ∧ ∀ x ∈ Λ c, ∃ z : ℤ, inn c y (ι₀ x) = z) ∧
      (∀ (c : Conjugation K) y, c.Fixes y → c.Fixes (ι c y) ∧ ∀ x, c.Fixes x → c.tr (ι c y * x) = inn c y x) ∧
      15 / 16 ≤ (PMF.pi fun c => (gaussianLaw fun y : dual c => inn c (y - u c) (y - u c) / s ^ 2).map (↑)).prob
        {y | ∀ x, ‖traceSum (fun c => ι c (y c)) x x - traceSum (fun c => ι c (u c)) x x‖ ≤
          C₂ * s * √(conjugationCount K + logb 2 (2 * finrank ℚ K)) * ‖x‖ ^ 2}

end QL.NumberFields
