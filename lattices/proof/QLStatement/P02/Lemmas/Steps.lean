/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Mixture
public import QLStatement.P02.Lemmas.Query
public import QLStatement.P02.Smoothing
public import PaperDefs.Common.Lattices

/-! TRUSTED; no machine here. Paper 2, Sections 13 to 15: the notions of the lemmas on Gaussian matrices, sums over
sublattices, the comparison with Haar-random lattices, the sampling steps, cosets of matrices and the passage to the
dual lattice; the range of `δ` in Sections 16 and 17. -/

public section

namespace QL.P02.Rand

open Real Matrix End Euclid MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator Pointwise

variable {n : ℕ}

/-- `ℝ^(n × n)` with the Frobenius norm. -/
abbrev MS (n : ℕ) : Type := Tens (Vec (Fin n)) (Fin n)

/-- `φ(U) = r^(-n²) ρ_r(U - Id)` -/
@[expose] noncomputable def phi (U : RMat n) : ℝ := (rW n)⁻¹ ^ (n ^ 2) * gaussianWeight (rW n) (ofMat (U - 1))

/-- The sublattices of `Γ` of finite index. -/
abbrev Subs (Γ : Submodule ℤ (Vec (Fin n))) : Type := {M' : Submodule ℤ (Vec (Fin n)) //
  M' ≤ Γ ∧ M'.toAddSubgroup.relIndex Γ.toAddSubgroup ≠ 0}

/-- The index `[Γ : Γ']`. -/
@[expose] noncomputable def Subs.index {Γ : Submodule ℤ (Vec (Fin n))} (M' : Subs Γ) : ℕ :=
  M'.1.toAddSubgroup.relIndex Γ.toAddSubgroup

/-- The nonsingular matrices in `Hom(Y, Γ)`. -/
abbrev Homs (Y Γ : Submodule ℤ (Vec (Fin n))) : Type := {U : RMat n // U.det ≠ 0 ∧ ofMat U ∈ homLat Y Γ}

/-- The measure `𝔪` (Section 13.3) in the coordinates `(det Y, nd(Y)⁻¹ Y)`, the product of `dτ/τ` and `μ_n`. -/
@[expose] noncomputable def latMeasure (μ : Measure (Haar.LatticeSpace n)) : Measure (Lats n) :=
  ((volume.restrict (Set.Ioi 0)).withDensity fun τ => ENNReal.ofReal τ⁻¹).prod μ

/-- The distribution `μ_ω`: `dμ_ω(Y) = ω(det Y) d𝔪(Y) / ln 2`. -/
@[expose] noncomputable def omegaMeasure (μ : Measure (Haar.LatticeSpace n)) : Measure (Lats n) :=
  (latMeasure μ).withDensity fun Y => ENNReal.ofReal (tent Y.1 / log 2)

/-- `r₀ = 2^(-6n)` -/
noncomputable abbrev noiseWidth (n : ℕ) : ℝ := 2⁻¹ ^ (6 * n)

/-- The density `r₀^(-n²) ρ_r₀(T - Id)`. -/
@[expose] noncomputable def noiseDens (T : RMat n) : ℝ :=
  (noiseWidth n)⁻¹ ^ (n ^ 2) * gaussianWeight (noiseWidth n) (ofMat (T - 1))

/-- The distribution of `T` in Proposition 13.5. -/
@[expose] noncomputable def noiseMeasure (n : ℕ) : Measure (RMat n) :=
  (volume : Measure (Fin n → Fin n → ℝ)).withDensity fun T : RMat n => .ofReal (noiseDens T)

/-- Steps 1 to 3 of Algorithm 14.1: the matrix `U₁` and, if step 4 is reached, `S⁻¹ B'` and `Ũ`. -/
@[expose] noncomputable def roundLaw (B : QMat n) (s : ℚ) (σ : ℝ) : PMF (QMat n × Option (QMat n × QMat n)) :=
  (noiseLaw n s σ).bind fun U₁ => (toRound (exact n) B s U₁).map (U₁, ·)

/-- The event `𝒢` of Lemma 14.2 (b), for `U₁` and, if step 4 is reached, `Ũ`. -/
@[expose] def Close (s : ℚ) (σ : ℝ) (U₁ : QMat n) (o : Option (QMat n)) : Prop :=
  ‖σ⁻¹ • (U₁.map Rat.cast : RMat n) - 1‖ ≤ 0.4 ∧
    ∀ U ∈ o, frob (U.map Rat.cast - U₁.map Rat.cast : RMat n) ≤ n * sZero n s

/-- The distribution `𝒟_ℒ`. -/
@[expose] noncomputable def rowsLaw (H : IMat n) : PMF (IMat n) :=
  (colsLaw (ratM H) (sOne n) ((dilation n ^ 2 : ℝ) • 1)).map fun A => Aᵀ.map Rat.num

/-- The number `ϑ` of Lemma 13.1. -/
@[expose] noncomputable def opTail (n : ℕ) (s t : ℝ) : ℝ := 289 ^ n * exp (-9 * π * t ^ 2 / (16 * s ^ 2))

/-- The constant `C` of Lemma 13.1 (c). -/
@[expose] def cMom : ℕ := 1

/-- The constant `C` of Lemma 14.2 (c). -/
@[expose] def cScore : ℕ := 20000

/-- The matrices `U ∈ Λ` with `‖U - Id‖ ≤ 0.9`. -/
abbrev NearIn (Λ : Submodule ℤ (MS n)) : Type := {U : RMat n // ofMat U ∈ Λ ∧ ‖U - 1‖ ≤ 0.9}

/-- The coset `𝒦` of `σ⁻¹ M'' ⊗ Y^*` that contains `U₀`. -/
@[expose] def cosetOf (σ : ℝ) (M'' Y : Submodule ℤ (Vec (Fin n))) (U₀ : RMat n) : Set (RMat n) :=
  {U | ofMat (U - U₀) ∈ σ⁻¹ • latTensor M'' (dual Y)}

/-- The set `𝒦°` for this coset. -/
@[expose] def cosetNear (σ : ℝ) (M'' Y : Submodule ℤ (Vec (Fin n))) (U₀ : RMat n) : Set (RMat n) :=
  {U ∈ cosetOf σ M'' Y U₀ | ‖U - 1‖ ≤ 0.9}

/-- `‖(Id - π_W)(U - Id)‖ ≤ 1/2` for `W = span M''`. -/
@[expose] def CosetOk (M'' : Submodule ℤ (Vec (Fin n))) (U : RMat n) : Prop :=
  ‖(1 - projOn (linearSpan M'')) * (U - 1)‖ ≤ 1 / 2

/-- The hypotheses of Lemma 14.6, except the one on `ϖ`; `𝒦` is given by a member `U₀` with
`‖(Id - π_W)(U₀ - Id)‖ ≤ 1/2`. -/
structure CosetInput (M M'' Y : Submodule ℤ (Vec (Fin n))) (σ e : ℝ) (U₀ : RMat n) : Prop where
  large : nZero ≤ n
  whole : IsFullRankLattice M
  full : IsFullRankLattice Y
  sub : M'' ≤ M
  ne_bot : M'' ≠ ⊥
  pos : 0 < σ
  error_pos : 0 < e
  error_le : e ≤ 10⁻¹ ^ 3
  smooth : smoothingParameter e (latTensor M'' (dual Y)) ≤ rW n * σ / √2
  hom : ∀ U ∈ cosetOf σ M'' Y U₀, ofMat U ∈ homLat Y (σ⁻¹ • M)
  ok : CosetOk M'' U₀

/-- `Y = S ℒ^*` -/
noncomputable abbrev yLat (H : IMat n) : Submodule ℤ (Vec (Fin n)) := (dilation n : ℝ) • dual (latI H)

/-- The rows of `A` lie in `ℒ`. -/
@[expose] def RowsIn (L : Submodule ℤ (Vec (Fin n))) (A : IMat n) : Prop :=
  ∀ i, WithLp.toLp 2 (fun j => (A i j : ℝ)) ∈ L

/-- `A ℒ^*` -/
noncomputable abbrev dualImage (A : IMat n) (L : Submodule ℤ (Vec (Fin n))) : Submodule ℤ (Vec (Fin n)) :=
  linearImage (lin (realM A)) (dual L)

/-- `Q(ℒ, A) = 𝒲_n(ℒ) 𝒟_ℒ(A)` -/
@[expose] noncomputable def pairLaw (n : ℕ) : PMF (IMat n × IMat n) :=
  (WnZ n).bind fun H => (rowsLaw H).map (H, ·)

/-- The number `h(A)` in (15.1). -/
@[expose] noncomputable def pairWt (A : IMat n) : ℝ :=
  gaussianWeight (sOne n) (ofMat (realM A - (dilation n ^ 2 : ℝ) • 1)) / (Zn n * cW n * sOne n ^ n ^ 2)

/-- The hypotheses of Proposition 16.1 and Theorem 17.2 on `n` and `δ`. -/
structure Range (n : ℕ) (δ : ℚ) : Prop where
  large : nZero ≤ n
  le : 2 * 2⁻¹ ^ n ≤ δ
  le_one : δ ≤ 1

/-- The density `|det A|^(-n)`, which is `0` for singular `A` if `n ≥ 1`. -/
@[expose] noncomputable def glDens (A : RMat n) : ℝ≥0∞ := .ofReal (|A.det|⁻¹ ^ n)

/-- The Haar measure `|det A|^(-n) dA`. -/
@[expose] noncomputable def glHaar (n : ℕ) : Measure (RMat n) := (Haar.lebesgue n).withDensity glDens

/-- The bases of the lattice `Y`. -/
abbrev Bases (Y : Lats n) : Type := {A : RMat n // A.det ≠ 0 ∧ latM A = Y.lat}

end QL.P02.Rand
