/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.PartThree
public import QLStatement.P01.Side.RankTwo.Text
public import QLStatement.P01.Lemmas.Three.Slack
public import QLStatement.P01.Lemmas.Three.Row

/-! TRUSTED; no machine here. Paper 1, Section 18, up to Example 18.3. Nothing is assumed. -/

public section

namespace QL.Rank2

open Matrix NumberField Module Shape Square Alg Tower RankTwo Part3 Real
open scoped Kronecker

variable [Facts] [Apps] [Pow2Rule] (U : LatData (EN 0) (Fin 2))

/-- Section 18, the text before Example 18.1. Gauss reduction is run on the Gram matrix of a basis of `U`, the columns
of `γ`. -/
structure Lines : Prop where
  numbers : finrank ℚ (EN 0) = 1 ∧ tg 2 1 = 1 ∧ tau 2 = 1 ∧ delta0 2 = 1
  line : ∀ W : U.lat.Saturated, W ≠ ⊥ → W ≠ ⊤ → ∃ w, IsPrimitive U.lat w ∧ W.1 = .span (ON 0) {w} ∧
    ∀ v : Place (EN 0), U.lat.metric.degree W.1 = -(1 / 2) * log (v (w ⬝ᵥ U.T *ᵥ w))
  basis : ∃ γ : Matrix _ _ (EN 0), IsPseudoBasis U.lat.carrierModule (fun _ : Fin 2 => 1) γ.col
  filtration : ∀ γ : Matrix _ _ (EN 0), IsPseudoBasis U.lat.carrierModule (fun _ : Fin 2 => 1) γ.col →
    let G := (γᵀ * U.T * γ).map tr
    (∀ laws, Ends laws (gaussReduce G)) ∧ (gaussReduce G).Sure ⊤ fun b => ∀ S, Part3.IsStep U S ↔
      S = ⊥ ∨ S = ⊤ ∨ val G b.1 b.1 < 1 ∧ S = .span (EN 0) {γ *ᵥ fun i => (b.1 i : EN 0)}

/-! ## Example 18.1 -/

/-- The tensor in `U^(⊗ l)` with the coordinates `y` at the semistandard tableaux. -/
@[expose] noncomputable def tensor {l : ℕ} (y : SST (row l) → EN 0) : (Fin l → Fin 2) → EN 0 :=
  (yM (row l) (EN 0) *ᵥ y) ∘ letters two_pos l

/-- Example 18.1, on the lattice `L_l`. -/
structure Symmetric (l : ℕ) : Prop where
  mod : ∀ y, y ∈ (L U l).carrierModule ↔ tensor y ∈ tensorSpanOfFamily fun _ => U.lat.carrierModule
  range : ∀ z, IsSymmTensor z ↔ ∃ y, z = tensor (l := l) y
  rank : (L U l).rank = l + 1
  metric : ∀ y y', y ⬝ᵥ (L U l).T *ᵥ y' = tensor y ⬝ᵥ (of fun f g => ∏ i, U.T (f i) (g i)) *ᵥ tensor y'
  powers : ∀ x f, tensor (pw l x) f = ∏ i, x (f i)
  flags : ∀ v p, p ∈ (L U l).P v ↔ ∃ x, hermitianProduct (U.T.map v) x = 1 ∧ p = pw l x

/-- Example 18.1, on a majorized form `c = (φ, G, s)` on `L_l`. In `rounding`, `y` is the answer of the sampling oracle
and `μ` its law; the logarithmic factor is `17 log^(1/2)(2 #Z)`. -/
structure Majorized {l : ℕ} (c : MForm (EN 0) (SST (row l))) (v : Place (EN 0)) : Prop where
  values : ∀ y ∈ (L U l).carrierModule, ∀ y' ∈ (L U l).carrierModule, ∃ n : ℤ, y ⬝ᵥ c.φ *ᵥ y' = n
  trace : ((c.G.map v)⁻¹ * c.φ.map v).trace ≤ 1
  bound : ∀ p ∈ (L U l).P v, hermitianProduct (c.G.map v) p ≤ c.s
  duality : ∀ w, IsPrimitive U.lat w → (∃ n : ℤ, 0 < n ∧ pw l w ⬝ᵥ c.φ *ᵥ pw l w = n) ∧ TotLe c.φ c.G ∧
    1 ≤ c.s * v (w ⬝ᵥ U.T *ᵥ w) ^ l ∧ 2 * l * U.lat.metric.degree (.span (ON 0) {w}) ≤ log c.s
  rounding : ∀ c₀, ((L U l).roundInst c c₀).Valid ∧
    (∀ y, ∀ x ∈ (L U l).carrierModule, ∃ n : ℤ, (L U l).ofCoords y ⬝ᵥ x = n) ∧
    ∀ Z : Finset (SST (row l) → ℂ), ↑Z ⊆ (L U l).P v → Z.Nonempty → ∀ μ, ((L U l).roundInst c c₀).Close μ →
      1 / 2 ≤ μ.prob {y | ∀ p ∈ Z,
        ‖complexValue (atPlace v ((L U l).ofCoords y - c₀)) p‖ ≤ 17 * √(log (2 * Z.card)) * √c.s}

/-- Example 18.1. -/
@[expose]
def MajorizedForms : Prop := ∀ l, 1 ≤ l → Symmetric U l ∧ ∀ c v, (L U l).IsMajorized c → Majorized U c v

/-! ## Example 18.2 -/

/-- `A` maps `L_μ` isometrically onto the lattice `X` with the metric `T`. -/
structure IsIsometry {ι : Type} [Fintype ι] (μ : Shape 2) (A : Matrix ι (SST μ) (EN 0))
    (X : Submodule (ON 0) (ι → EN 0))
    (T : Matrix ι ι (EN 0)) : Prop where
  bijective : Function.Bijective A.mulVec
  mod : ∀ x, x ∈ (U.weylN μ).carrierModule ↔ A *ᵥ x ∈ X
  metric : Aᵀ * T * A = (U.weylN μ).T

/-- Example 18.2, on the lattice `Σ_a`. -/
structure Piece (m a : ℕ) : Prop where
  /-- `Σ_a = L_(2(m-a)) ⊗ L_(a ω_2)` -/
  tensor : ∃ e : nu m a = row (2 * (m - a)) + a • ω 2 2, IsIsometry U _
    (((ssAdd _ _).submatrix id (SST.cast e)).map Int.cast)
    (tensorSpan (L U (2 * (m - a))).carrierModule (U.weylN (a • ω 2 2)).carrierModule)
      ((L U (2 * (m - a))).T ⊗ₖ (U.weylN (a • ω 2 2)).T)
  /-- `L_(a ω_2) = (∧² U)^(⊗ a)` -/
  top : IsIsometry U _ (yM (a • ω 2 2) (EN 0)) (wordMod _ fun _ => U.lat.carrierModule) (wordMat _ U.T)
  even : ∀ (h : a ≤ m) (he : Even a) ϖ ε, (pieces U inRange m ϖ ε).L (evenPart h he) = Sigma U m a
  isometric : ∃ A, IsIsometry U (nu m a) A (L U (2 * (m - a))).carrierModule (L U (2 * (m - a))).T ∧
    (∀ y, IsFlagSS _ y ↔ IsFlagSS _ (A *ᵥ y)) ∧
    ∀ v p, p ∈ (Sigma U m a).P v ↔ (A.map v).map (↑) *ᵥ p ∈ (L U (2 * (m - a))).P v

/-- Example 18.2, on the forms on `Σ ⊗ F`, for `Σ = L_m`. -/
structure Components (F : Type) [Field F] [CharZero F] (m : ℕ) : Prop where
  equivariant : ∀ a (h : a ≤ m) γ, R F h * (ssMat (row m) γ ⊗ₖ ssMat (row m) γ) = ssMat (nu m a) γ * R F h
  unique : ∀ X : Matrix _ _ F, ∃! u, HasComponents (m := m) X u
  clebschGordan : Function.Bijective fun (x : SST (row m) × SST (row m) → F) (a : Fin (m + 1)) => R F a.is_le *ᵥ x
  symmetric : ∀ (X : Matrix _ _ F) u, HasComponents (m := m) X u → (X.IsSymm ↔ ∀ a, Odd a.1 → u a = 0)
  /-- for all forms, in particular for the symmetric ones -/
  vanishes : ∀ (X : Matrix _ _ F) u, HasComponents (m := m) X u → ((∀ y, IsFlagSS _ y → y ⬝ᵥ X *ᵥ y = 0) ↔ u 0 = 0)

/-- Example 18.2, for all `m`; the last sentence for `m ≥ 1`. -/
structure TensorSquare : Prop where
  piece : ∀ m a, Piece U m a
  /-- `L_0 = ℤ` and `∧² U ≅ ℤ` -/
  unit : (∃ e, (L U 0).carrierModule = .span (ON 0) {e} ∧ e ⬝ᵥ (L U 0).T *ᵥ e = 1) ∧
    ∃ e, exteriorPowerModule 2 U.lat.carrierModule = .span (ON 0) {e} ∧ e ⬝ᵥ compound 2 U.T *ᵥ e = 1
  components : ∀ (F : Type) [Field F] [CharZero F] m, Components F m
  /-- for all even `a`, in particular for `a ≥ 2` -/
  norm : ∀ m a (h : a ≤ m), 1 ≤ m → Even a → Near (eps m a) (2 * (a + 1) ^ 2 * ((a : ℝ) / m) ^ ((a : ℝ) / 2)) ∧
    ∀ (v : Place (EN 0)) (u : SST (nu m a) → ℝ), NormLe ((L U m).T.map v) (formOf (R ℝ h) u)
      (eps m a * supFun ((Sigma U m a).P v) u)

/-! ## Example 18.3 -/

/-- Example 18.3, with (18.1). For a Gaussian oracle the expected number of calls and rounds is at most `5 l + 6`. -/
structure SquareRoot : Prop where
  /-- the step reads one form on each of the lattices -/
  reads : ∀ l, (∀ α : Path (row l) (row l), ∃ a ≤ l, α.shape = nu l a) ∧
    ∀ a ≤ l, ∃! α : Path (row l) (row l), α.shape = nu l a
  root : ∀ l cs (Ω : ℕ → ℝ), 1 ≤ l → (∀ a ≤ l, HasBound U (cs (nu l a)) (Ω a)) →
    ((rootRow U l cs).Sure ⊤ fun r =>
      HasBound U r ((Finset.Iic l).sup' Finset.nonempty_Iic Ω / 2 + theta0 1 + Boot.zErr Const.Cz 2 l)) ∧
    (rootRow U l cs).Expects gauss 1 1 0 (5 * l + 6)
  error : ∃ C : ℝ, ∀ l : ℕ, 1 ≤ l → |theta0 1 + Boot.zErr Const.Cz 2 l| ≤ C * log (1 + l)
  square : ∀ l, nu l 0 = row (2 * l) ∧ ∃ e : nu l 0 = row l + row l, ∀ c, (L U l).IsMajorized c →
    (Sigma U l 0).IsMajorized (c.prod c ((sqIncl e).map Int.cast)) ∧
    1 / 2 * (c.prod c ((sqIncl e).map Int.cast)).logBound = c.logBound

end QL.Rank2
