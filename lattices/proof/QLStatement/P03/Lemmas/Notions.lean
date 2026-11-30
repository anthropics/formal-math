/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.LWE
public import QLStatement.Base.Math.Torus
public import QLStatement.P03.Text.One.Reduction
public import Mathlib.Basic.Real.Sign
public import QLStatement.P02.Text.Three.Rounding
public import PaperDetails.P03.Acceptance

/-! TRUSTED; no machine here. Paper 3, Sections 6 to 11: the functions and vectors that the algorithms of Section 11
estimate, and the hypotheses on their data. -/

public section

namespace QL.P03

open InnerProductSpace (gramSchmidt)
open P02 Euclid MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace

variable {k n m : ℕ}

/-! ## Functions on a Euclidean space -/

/-- P03 Definition 6.1: the law of the answer to a query to `f` at `z`. -/
@[expose] noncomputable def answerLaw {V : Type} (f : V → ℝ) (z : V) : Measure Bool :=
  ENNReal.ofReal (f z) • .dirac true + ENNReal.ofReal (1 - f z) • .dirac false

/-- The uniform distribution on `[0, 1)^m`. -/
@[expose]
noncomputable def cube (m : ℕ) : Measure (Fin m → ℝ) := volume.restrict (Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1)

/-- The acceptance function of a distinguisher that accepts the grid point `y` with probability `acc y`. -/
@[expose] noncomputable def accFn (B : Matrix (Fin n) (Fin n) ℝ) (p : ℕ) (acc : Grid p n → ℝ) (z : Vec (Fin n)) : ℝ :=
  acc (roundP p (B⁻¹ *ᵥ z.ofLp))

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The linear map with the rows `g_1, …, g_m`. -/
@[expose] noncomputable def rowMap {m : ℕ} (g : Fin m → V) : V →L[ℝ] Vec (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 fun i => ⟪g i, x⟫_ℝ
      map_add' x y := by ext; simp [inner_add_right]
      map_smul' c x := by ext; simp [inner_smul_right] }

/-- The Frobenius norm of the map with the rows `g_i`. -/
@[expose] noncomputable def frobRows {m : ℕ} (g : Fin m → V) : ℝ := √(∑ i, ‖g i‖ ^ 2)

/-- The Moore-Penrose pseudoinverse `G⁺ = (G* G)⁻¹ G*` of the map with the rows `g i`. -/
@[expose] noncomputable def pinv (g : Fin m → V) : Vec (Fin m) →L[ℝ] V :=
  haveI := FiniteDimensional.complete ℝ V
  ((rowMap g).adjoint ∘L rowMap g).inverse ∘L (rowMap g).adjoint

/-- The integers nearest to the numbers `⟪c_j, x⟫`. -/
@[expose] noncomputable def roundInner (c : Fin k → V) (x : V) : Fin k → ℤ := fun j => round ⟪c j, x⟫_ℝ

/-- The character `e^(-2πi ⟪d, z⟫)`. -/
@[expose] noncomputable def chr (d z : V) : ℂ := Complex.exp (-(2 * Real.pi * ⟪d, z⟫_ℝ : ℝ) * Complex.I)

/-- P03 Definition 8.1; `q d = ‖d‖_Γ²`. -/
structure QuotGauss (L : Submodule ℤ V) (τ : ℝ) : Type where
  sub : Submodule ℤ V
  sat : IsSaturated sub (dual L)
  q : QuadraticForm ℝ (linearSpan sub)
  le : ∀ d : linearSpan sub, τ ^ 2 * ‖d‖ ^ 2 ≤ q d

variable [MeasurableSpace V] [BorelSpace V]

/-- The Fourier coefficient of a measure on `V / L` at `d ∈ L*`. -/
@[expose] noncomputable def measCoef {L : Submodule ℤ V} (μ : Measure (Torus L)) (d : V) : ℂ := ∫ z, chr d z.out ∂μ

/-- P03 Definition 8.1: `μ` is the associated measure. -/
structure QuotGauss.Assoc {L : Submodule ℤ V} {τ : ℝ} (g : QuotGauss L τ) (μ : Measure (Torus L)) : Prop where
  prob : IsProbabilityMeasure μ
  on : ∀ d (h : d ∈ g.sub), measCoef μ d = Real.exp (-Real.pi * g.q ⟨d, Submodule.subset_span h⟩)
  off : ∀ d ∈ dual L, d ∉ g.sub → measCoef μ d = 0

/-- P03 Definition 6.1: an acceptance function on `V / Λ`. -/
structure IsAcceptOn (Λ : Submodule ℤ V) (f : V → ℝ) : Prop extends IsAcceptanceFunction f where
  per : Periodic Λ f

open Classical in
/-- A point of `V` that is uniform modulo `Λ`: the uniform distribution on a fundamental domain (`0` if there is
none). -/
@[expose] noncomputable def unif (Λ : Submodule ℤ V) : Measure V :=
  if h : ∃ F, IsAddFundamentalDomain Λ F volume then volume[|h.choose] else 0

/-- The mean `ā = ∫ a dz` over `V / Λ`. -/
@[expose] noncomputable def mean (Λ : Submodule ℤ V) (a : V → ℝ) : ℝ := ∫ z, a z ∂unif Λ

/-- The Fourier coefficient `f̂(y)`, `y ∈ Λ*`. -/
@[expose] noncomputable def coef (Λ : Submodule ℤ V) (f : V → ℝ) (y : V) : ℂ := ∫ z, f z * chr y z ∂unif Λ

/-- P03 Definition 6.1: the advantage under a probability measure on `V / Λ`. -/
@[expose] noncomputable def advUnder (Λ : Submodule ℤ V) (a : V → ℝ) (μ : Measure (Torus Λ)) : ℝ :=
  |∫ z, a z.out ∂μ - mean Λ a|

/-- P03 Definition 6.1: the advantage at width `τ`. -/
@[expose] noncomputable def adv (Λ : Submodule ℤ V) (a : V → ℝ) (τ : ℝ) : ℝ :=
  |∫ z, a z ∂gaussianMeasure V τ - mean Λ a|

/-- `F_t = F * ν_(√t)`; the measure is symmetric, so that `x + z` may stand for `x - z`. -/
@[expose] noncomputable def smooth (t : ℝ) (F : V → ℝ) (x : V) : ℝ := ∫ z, F (x + z) ∂gaussianMeasure V √t

/-- `∇F_1(0)` -/
@[expose] noncomputable def grad1 (F : V → ℝ) : V := gradient (smooth 1 F) 0

/-- The weight `w(s) = sgn(s) ν_1((|s|, ∞))` of Definition 7.2. -/
@[expose] noncomputable def wt (s : ℝ) : ℝ := s.sign * (gaussianMeasure ℝ 1).real (Set.Ioi |s|)

/-- P03 Definition 7.2: the function `f^ζ`. -/
@[expose] noncomputable def tilt (f : V → ℝ) (ζ x : V) : ℝ := ∫ s, f (x + s • ζ) * wt s

/-- The vector `g_f(ζ)` of Definition 7.2. -/
@[expose] noncomputable def grd (f : V → ℝ) (ζ : V) : V := grad1 (tilt f ζ)

/-- P03 Definition 8.5; the map `Ĝ` is given by its rows `g i`. -/
structure IsSystem (f : V → ℝ) (θ : ℝ) (ζ g : Fin m → V) : Prop where
  lower : ∀ i, 0.45 ≤ ‖ζ i‖ ^ 2
  upper : ∀ i, ‖ζ i‖ ^ 2 ≤ 0.5
  inj : ∀ x, 3 / 4 * θ * ‖x‖ ≤ ‖rowMap g x‖
  near : frobRows (fun i => g i - grd f (ζ i)) ≤ θ / 400

/-- The Gaussian noise operator `U_x F (v) = F_(1 - x²)(x v)`. -/
@[expose] noncomputable def noise (x : ℝ) (F : V → ℝ) (v : V) : ℝ := smooth (1 - x ^ 2) F (x • v)

/-- P03 Definition 9.3: `F^g(u)` is `extra true J F u`, `F^w(u)` is `extra false J F u`. -/
@[expose] noncomputable def extra (g : Bool) (J : ℕ) (F : V → ℝ) (u : V) : ℝ :=
  ∑ j : Fin J, alpha J j / (2 * ((j : ℕ) + 1)) *
    (smooth (vth g J j) F ((((j : ℕ) + 1 : ℕ) : ℝ) • u) - smooth (vth g J j) F (-((((j : ℕ) + 1 : ℕ) : ℝ) • u)))

/-- The vectors `Y^g(u)` (`g = true`) and `Y^w(u)` of Section 10. -/
@[expose] noncomputable def extraVec (g : Bool) (J : ℕ) (f : V → ℝ) (ζ : Fin m → V) (u : V) : Vec (Fin m) :=
  WithLp.toLp 2 fun i => extra g J (tilt f (ζ i)) u

/-- P03 Equation 10.1. -/
structure FineJ (J : ℕ) (θ : ℝ) (m : ℕ) : Prop where
  one_le : 1 ≤ J
  le : epsJ J * (70 * √m) ≤ θ

/-- P03 Equation 10.2, `r = 1 / 2J`. -/
structure GoodErr (J : ℕ) (θ : ℝ) (f : V → ℝ) (ζ g : Fin m → V) (u : V) : Prop where
  extra : ‖extraVec true J f ζ u - rowMap (fun i => grd f (ζ i)) u‖ ≤ 1 / 4 * θ * (1 / (2 * J))
  rows : ‖(rowMap (fun i => grd f (ζ i)) - rowMap g) u‖ ≤ 1 / 4 * θ * (1 / (2 * J))

end

/-! ## The space `ℝ^k` with the inner product `xᵀ Γ⁻¹ y` -/

open Classical in
/-- `Γ⁻¹` for a positive definite `Γ`, and `Id` otherwise. -/
@[expose] noncomputable def invForm (Γ : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  if Γ.PosDef then Γ⁻¹ else 1

theorem posDef_invForm (Γ : Matrix (Fin k) (Fin k) ℝ) : (invForm Γ).PosDef := by
  unfold invForm; split
  exacts [PosDef.inv ‹_›, .one]

/-- `ℝ^k` with the inner product `xᵀ Γ⁻¹ y`. -/
@[expose] def Sp (_Γ : Matrix (Fin k) (Fin k) ℝ) : Type := Fin k → ℝ

namespace Sp

variable {Γ : Matrix (Fin k) (Fin k) ℝ}

instance : AddCommGroup (Sp Γ) := inferInstanceAs (AddCommGroup (Fin k → ℝ))
instance : Module ℝ (Sp Γ) := inferInstanceAs (Module ℝ (Fin k → ℝ))
instance : FiniteDimensional ℝ (Sp Γ) := inferInstanceAs (FiniteDimensional ℝ (Fin k → ℝ))

/-- The vector with given coordinates. -/
@[expose] def of (Γ : Matrix (Fin k) (Fin k) ℝ) : (Fin k → ℝ) ≃ₗ[ℝ] Sp Γ := .refl ℝ _

/-- The coordinates of a vector. -/
@[expose] def co : Sp Γ ≃ₗ[ℝ] (Fin k → ℝ) := (of Γ).symm

/-- The inner product. -/
@[expose, reducible] noncomputable def core : InnerProductSpace.Core ℝ (Sp Γ) where
  inner x y := (invForm Γ).bilin (co x) (co y)
  conj_inner_symm x y := by
    have symm : (invForm Γ)ᵀ = invForm Γ := (posDef_invForm Γ).isHermitian
    change co y ⬝ᵥ invForm Γ *ᵥ co x = co x ⬝ᵥ invForm Γ *ᵥ co y
    rw [dotProduct_mulVec, ← mulVec_transpose, symm, dotProduct_comm]
  re_inner_nonneg x := (posDef_invForm Γ).posSemidef.dotProduct_mulVec_nonneg (co x)
  add_left _ _ _ := by simp
  smul_left _ _ _ := by simp
  definite x h := by_contra fun hx => ((posDef_invForm Γ).dotProduct_mulVec_pos (x := co x) hx).ne' h

noncomputable instance : NormedAddCommGroup (Sp Γ) := core.toNormedAddCommGroup
noncomputable instance : InnerProductSpace ℝ (Sp Γ) := .ofCore core.toCore
noncomputable instance : MeasurableSpace (Sp Γ) := borel _
instance : BorelSpace (Sp Γ) := ⟨rfl⟩

/-- The standard basis vector `𝐞_j`. -/
@[expose] def e (Γ : Matrix (Fin k) (Fin k) ℝ) (j : Fin k) : Sp Γ := of Γ (Pi.single j 1)

/-- The vector `c_j = Γ 𝐞_j`. -/
@[expose] def c (Γ : Matrix (Fin k) (Fin k) ℝ) (j : Fin k) : Sp Γ := of Γ (Γ.col j)

/-- The vector `g = Γ ǧ` with the coefficient vector `ǧ` in the basis `(c_j)`. -/
@[expose] def row (Γ : Matrix (Fin k) (Fin k) ℝ) (g : Fin k → ℝ) : Sp Γ := of Γ (Γ *ᵥ g)

end Sp

/-! ## Representations -/

section
variable {K : Type} [Field K] [LinearOrder K] [Emb K]

/-- The lattice `L = B ℤ^n`. -/
noncomputable abbrev latK (B : Matrix (Fin n) (Fin n) K) : Submodule ℤ (Vec (Fin n)) :=
  spannedLattice fun j => vecK (B.col j)

open Real in
/-- P03 Equation 8.2: the conditions on `n`, `δ` and `H²`. -/
structure Params (n : ℕ) (δ H2 : K) : Prop extends Range n δ where
  lower : 0 ≤ π * re H2 - log (8 * n / re δ)
  upper : π * re H2 - log (8 * n / re δ) ≤ 1

end

namespace Rep

variable {K : Type} [Field K] [LinearOrder K] (B : Matrix (Fin n) (Fin n) K) (τ2 H2 : K) [Emb K] (ψ : Rep K n)

/-- `Γ` as a real matrix. -/
@[expose] noncomputable def G : Matrix (Fin ψ.k) (Fin ψ.k) ℝ := (ψ.gram B τ2).map re

/-- The Euclidean space `V_ψ`. -/
abbrev V : Type := Sp (ψ.G B τ2)

/-- The lattice `ℤ^k` in `V_ψ`. -/
@[expose] noncomputable def Z : Submodule ℤ (ψ.V B τ2) := spannedLattice (Sp.e _)

/-- The lattice `M_ψ`. -/
@[expose] noncomputable def M : Submodule ℤ (ψ.V B τ2) := spannedLattice (Sp.c _)

/-- The vector `d_j`, `j ≤ k`. -/
@[expose] noncomputable def d (j : Fin ψ.k) : Vec (Fin n) := WithLp.toLp 2 fun i => re (ψ.D B i j)

/-- The sublattice `L' = ∑ ℤ d_j`. -/
@[expose] noncomputable def sub : Submodule ℤ (Vec (Fin n)) := spannedLattice (ψ.d B)

/-- P03 Definition 8.2: `ψ` represents the quotient Gaussian `g`. -/
structure Represents (g : QuotGauss (latK B) √(re τ2)) : Prop where
  valid : ψ.Valid
  sub : g.sub = ψ.sub B
  q : ∀ (x : Fin ψ.k → ℝ) (d : linearSpan g.sub), (d : Vec (Fin n)) = ∑ j, x j • ψ.d B j → g.q d = quad (ψ.G B τ2) x

/-- The point `B U^(-T) (x, z')`. -/
@[expose] noncomputable def point (x : Fin ψ.k → ℝ) (z : Fin (n - ψ.k) → ℝ) : Vec (Fin n) :=
  WithLp.toLp 2 (B.map re *ᵥ (ψ.U.map (↑) : Matrix _ _ ℝ)⁻¹ᵀ *ᵥ glue ψ.k x z)

/-- The function `a_ψ` on `V_ψ`. -/
@[expose]
noncomputable def acc (a : Vec (Fin n) → ℝ) (x : ψ.V B τ2) : ℝ := ∫ z, a (ψ.point B (Sp.co x) z) ∂cube (n - ψ.k)

/-- The mean `A(ψ)` of `a_ψ` under `ν_1`. -/
@[expose] noncomputable def A (a : Vec (Fin n) → ℝ) : ℝ := ∫ x, ψ.acc B τ2 a x ∂gaussianMeasure (ψ.V B τ2) 1

/-- The vector `ζ = τ 𝐰` of `V_ψ`. -/
@[expose] noncomputable def zeta (w : Fin ψ.k → K) : ψ.V B τ2 := Sp.of _ (√(re τ2) • fun i => re (w i))

/-- The vector `g` of `V_ψ` that is given by `ǧ`. -/
@[expose] noncomputable def row (g : Fin ψ.k → K) : ψ.V B τ2 := Sp.row _ fun i => re (g i)

/-- The point of `V_ψ` with given coordinates. -/
@[expose] noncomputable def pt (x : Fin ψ.k → K) : ψ.V B τ2 := Sp.of _ fun i => re (x i)

/-- P03 Equation 8.3, with indices from 0. -/
@[expose] def Profile : Prop := ∀ j : Fin ψ.k,
  2 ^ (-(j : ℝ) / 2) * √(re H2) ≤ ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j‖ ∧
    ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j‖ < 2 ^ (((ψ.k : ℝ) - 1 - j) / 2) * √(re H2)

end Rep

/-! ## Rational data (Section 11) -/

/-- The acceptance function of the distinguisher whose answer at `y` has the law `D y`. -/
noncomputable abbrev accOf {p : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (D : Grid p n → PMF Bool) : Vec (Fin n) → ℝ :=
  accFn (B.map re) p fun y => (D y).real true

/-- `0 < ε ≤ 1` and `0 < ε' < 1`. -/
structure Errs (ε ε' : ℚ) : Prop where
  pos : 0 < ε
  le_one : ε ≤ 1
  pos' : 0 < ε'
  lt_one : ε' < 1

variable (B : Matrix (Fin n) (Fin n) ℚ) (τ2 : ℚ) (J hψ : ℕ) (ψ : Rep ℚ n)

/-- The hypotheses of Proposition 11.4 on the data. -/
structure Site : Prop where
  data : Data B τ2
  bounded : Bounded B τ2 ψ hψ
  J : 1 ≤ J

/-- `0.45 ≤ ‖ζ‖² ≤ 0.5` for `ζ = τ 𝐰`. -/
@[expose] def Rep.Mid (w : Fin ψ.k → ℚ) : Prop := 0.45 ≤ ‖ψ.zeta B τ2 w‖ ^ 2 ∧ ‖ψ.zeta B τ2 w‖ ^ 2 ≤ 0.5

end QL.P03
