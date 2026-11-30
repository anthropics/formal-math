/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Hull
public import QLStatement.Base.Number.Quotients
public import QLStatement.P01.Data.Modules
public import QLStatement.Base.Number.RealSubfield
public import QLStatement.P01.Three.Weyl
public import PaperDefs.Common.Lattices

/-! TRUSTED; no machine here. Theorems of paper 1 on slopes, canonical filtrations and integral forms: 10.1, 10.5
(Additivity), 10.7, 10.8, 12.7, 13.6, 13.8, 15.14, 25.1 and 25.17. Nothing is assumed. -/

public section

namespace QL

open Matrix NumberField

/-! ## Weyl modules and certificates (paper 1, 15.10, 15.11 (b) and 15.13) -/

variable {δ : ℕ} {ι : Type} [Fintype ι] {E 𝕜 : Type} [Field E] [RCLike 𝕜]

/-- The module `⨂_i ∧^(d i) W_i`. -/
@[expose] def wordMod (d : ι → ℕ) (W : ι → Submodule (𝓞 E) (Fin δ → E)) : Submodule (𝓞 E) (Word δ d → E) :=
  tensorSpanOfFamily fun i => exteriorPowerModule (d i) (W i)

/-- Definition 15.10: `L` is the Weyl module `L_ν(U) = 𝒯_ν(U) ∩ V_ν(E)`, with the induced metric `T`. -/
structure IsWeyl (ν : Shape δ) (U : HermitianLattice E (Fin δ) 𝕜) (L : HermitianLattice E (Tab ν) 𝕜) : Prop where
  mod : L.carrierModule = (wordMod ν.len fun _ => U.carrierModule) ⊓ (V ν E).restrictScalars (𝓞 E)
  gram : ∀ v, L.metric.gram v = wordMat ν.len (U.metric.gram v)

/-- Lemma 15.11 (b): a chain of saturated submodules, one of rank `g` for every `g` with `a_g > 0`. -/
structure IsFlagFor {U : HermitianLattice E (Fin δ) 𝕜} (ν : Shape δ) (W : ℕ → U.Saturated) : Prop where
  rk_eq : ∀ g, ν.mult g ≠ 0 → moduleRank (W g).1 = g
  total : ∀ g g', ν.mult g ≠ 0 → ν.mult g' ≠ 0 → W g ≤ W g' ∨ W g' ≤ W g

/-- Definition 15.13: the forms `φ_g`, `0 < g < δ`, are a certificate that `p_U ≤ p_𝒲 + η`, with exponent `m`. -/
structure HermitianLattice.IsCertificate [DegreeFacts] [NumberField E] [IsTotallyReal E]
    (U : HermitianLattice E (Fin δ)) (𝒲 : Finset U.Saturated)
    (η : ℝ) (m : ℕ) (φ : ∀ g, Matrix (Tab (m • Shape.ω δ g)) (Tab (m • Shape.ω δ g)) E) : Prop where
  rank : 2 ≤ δ
  submodules : ⊥ ∈ 𝒲 ∧ ⊤ ∈ 𝒲
  error : 0 < η ∧ η ≤ 1
  exponent : 1 ≤ m
  forms : ∀ g, 0 < g → g < δ → ∃ L, IsWeyl (m • Shape.ω δ g) U L ∧ L.IsIntegralForm (φ g) ∧
    ∀ v, L.IsAtMostAt v ((φ g).map v) (Real.exp (2 * m * (U.polygonOf 𝒲 g + η)) • L.metric.gram v)

end QL

/-! ## Euclidean lattices and module lattices -/

namespace QL.ModuleLattices

open Euclid MLWE Real

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- What Theorem 10.1 says of the chain `0 = X_0 ⊊ … ⊊ X_s = X`. -/
structure IsTheChain (X : Submodule ℤ F) (Y : ℕ → Submodule ℤ F) (s : ℕ) : Prop where
  stable : IsStableChain X Y s
  unique : ∀ Y' s', IsStableChain X Y' s' → s' = s ∧ ∀ i ≤ s, Y' i = Y i
  isometry : ∀ f : F →ₗ[ℝ] F, linearImage f X = X → (∀ x ∈ linearSpan X, ‖f x‖ = ‖x‖) → ∀ i ≤ s,
    linearImage f (Y i) = Y i
  submodules : ∀ n k ζ, IsModLat n k X ζ → (∀ i ≤ s, IsSubmod ζ (Y i) X) ∧ s ≤ k
  canonical : ∀ Y' s', IsCanonical X Y' s' ↔ IsStableChain X Y' s'

/-- What Corollary 13.6 (b) says of the line `L` of the module lattice `(M, ζ)` of ring degree `n`. -/
structure IsTheLine (n : ℕ) (ζ : F ≃ₗᵢ[ℝ] F) (L M : Submodule ℤ F) : Prop where
  filtration : IsCanonicalList M [⊥, L, M]
  below : ∀ l, normalizedDet L ≤ l → l < normalizedDet M ^ 2 / normalizedDet L → IsBelow M l L
  only : ∀ L', IsDenseLine n ζ L' M ↔ L' = L
  lines : ∀ L', IsLine n ζ L' M → normalizedDet L' < normalizedDet M ^ 2 / normalizedDet L → L' ≤ L
  cyclic : ∀ z ∈ M, z ≠ 0 → normalizedDet (cyc ζ z) < normalizedDet M ^ 2 / normalizedDet L → z ∈ L
  short : ∀ z ∈ M, ‖z‖ ≤ normalizedDet M → z ∈ L

end

/-- THEOREM 10.1. -/
@[expose] def CanonicalFiltration : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (X : Submodule ℤ F),
    IsDiscreteLattice X → ∃ Y s, IsTheChain X Y s

/-- COROLLARY 13.6. By Theorem A (a) the chain `Y` in (c) is that in every output of Find. -/
@[expose] def RankTwoModules : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (M : Submodule ℤ F)
    (ζ : F ≃ₗᵢ[ℝ] F) (n : ℕ), IsModLat n 2 M ζ →
    (Semistable M ↔ ¬∃ L, IsDenseLine n ζ L M) ∧
      (∀ z ∈ M, z ≠ 0 → normalizedDet (cyc ζ z) < normalizedDet M ∨ ‖z‖ < normalizedDet M → ¬Semistable M) ∧
      (¬Semistable M → ∃ L, IsTheLine n ζ L M) ∧
      ∀ Y, IsCanonicalList M Y →
        (∃ L, Y = [⊥, L, M] ∧ IsTheLine n ζ L M) ∨
          Y = [⊥, M] ∧ ∀ L', IsLine n ζ L' M → normalizedDet M ≤ normalizedDet L'

/-- PROPOSITION 12.7, for `n = 2^a` and `k = d + m`. The probability is the fraction of the matrices `A` for which the
inequalities fail. -/
@[expose] def RandomMatrices : Prop :=
  ∀ (a d m q : ℕ) (ω t₀ η : ℝ), 1 ≤ d → 1 ≤ m → 2 ≤ q → IsScaling ω → IsT0 a q t₀ → LargeModulus (2 ^ a) q d m ω t₀ →
    0 < η →
    let Good (A : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q)) : Prop := IsDiscreteLattice (latA ω A) ∧
      exp (-η) * lamq d m q ω < successiveNormalizedDet (latA ω A) 1 ∧
        successiveNormalizedDet (latA ω A) 1 ≤ successiveNormalizedDet (latA ω A) ((d + m) * 2 ^ a) ∧
        successiveNormalizedDet (latA ω A) ((d + m) * 2 ^ a) < exp η * lamq d m q ω
    (Nat.card {A | ¬Good A} / Nat.card (Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q)) : ℝ) ≤
      12 * (3 / 2) ^ (d + m) * log (2 * q) * exp (-η * (2 ^ a : ℕ))

open NTRU in
/-- COROLLARY 13.8, for `n = 2^a`. Exactly one line `L` of `M_h` contains `(f, g)`. -/
@[expose] def NTRUFiltration : Prop :=
  ∀ (a q : ℕ) (h : NegacyclicMod (2 ^ a) q) (f g : Negacyclic ℤ (2 ^ a)), 2 ≤ q → pair f g ∈ ntru h → pair f g ≠ 0 →
    ∃ L, (∀ L', IsLine (2 ^ a) (zetaVec _ (2 ^ a)) L' (NTRU.lat h) ∧ vec f g ∈ L' ↔ L' = L) ∧
      (((Algebra.norm ℤ (f * Negacyclic.conjugate f + g * Negacyclic.conjugate g) : ℤ) : ℝ) ^ (1 / (2 ^ a : ℕ) : ℝ) <
        q → IsCanonicalList (NTRU.lat h) [⊥, L, NTRU.lat h])

end QL.ModuleLattices

/-! ## Lattices over the ring of integers of a number field

An `𝓞`-linear map is given by a matrix over `E`. The places have values in `𝕜 = ℂ`, or in `𝕜 = ℝ` if `E` is totally
real. -/

namespace QL.HermitianLattice

open NumberField Module Matrix Real Finset

variable [DegreeFacts]

section
variable {E 𝕜 ι : Type} [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] [Fintype ι] [DecidableEq ι]
  (M : HermitianLattice E ι 𝕜)

/-- `W` has the two properties of `M^{≥ t}`. -/
@[expose] def IsGe (t : ℝ) (W : M.Saturated) : Prop := (t : EReal) ≤ W.asLattice.muMin ∧ (M.quotient W).muMax < t

/-- `N` is `M^∨`, for `M` of full rank. -/
@[expose] def IsDual (N : HermitianLattice E ι 𝕜) : Prop :=
  M.Full ∧ N.carrierModule = dualModule M.carrierModule ∧ N.metric = M.metric.dualMetric

/-- `N` is `M^∨`, in coordinates in which `M` has full rank. -/
@[expose]
def IsDualInCoords {r : ℕ} (N : HermitianLattice E (Fin r) 𝕜) : Prop :=
  ∃ M' : HermitianLattice E (Fin r) 𝕜, M'.Isometric M ∧ M'.IsDual N

/-- `V = W^⊥` in `N = M^∨`. -/
@[expose] def IsPerp {M N : HermitianLattice E ι 𝕜} (W : M.Saturated) (V : N.Saturated) : Prop :=
  ∀ u ∈ N.carrierModule, u ∈ V.1 ↔ ∀ x ∈ W.1, u ⬝ᵥ x = 0

/-- What Theorem 10.7 (a) to (c) says of `F = M^{≥ t}`. For the zero map `log ‖f‖_v = -∞`. -/
structure IsSlopeStep (t : ℝ) (F : M.Saturated) : Prop where
  unique : ∀ W, M.IsGe t W ↔ W = F
  contains : ∀ Y (h : Y ≤ M.carrierModule), (t : EReal) ≤ (M.sublattice Y h).muMin → Y ≤ F.1
  contained : ∀ B : M.Saturated, (M.quotient B).muMax < t → F ≤ B
  largest : IsGreatest
    {W | W ≤ M.carrierModule ∧ ∀ W' ≤ M.carrierModule, M.metric.degree W' - t * QL.moduleRank W' ≤
      M.metric.degree W - t * QL.moduleRank W} F.1
  maps : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (M' : HermitianLattice E κ 𝕜) (f : Matrix κ ι E) (c : ℝ)
    (F' : M'.Saturated),
      M.MapsTo f M' → ((∃ x ∈ M.carrierModule, f *ᵥ x ≠ 0) → (mean fun v => log (M.operatorNorm f M'.metric v)) ≤ c) →
      M'.IsGe (t - c) F' → imageUnder f F.1 ≤ F'.1
  antitone : ∀ t' ≤ t, ∀ F', M.IsGe t' F' → F ≤ F'
  isometry : ∀ f, M.IsIsometryOnto f M → imageUnder f F.1 = F.1

/-- A chain of saturated submodules from `0` to `M` with semistable successive quotients of decreasing slopes. -/
structure IsSlopeChain (Y : ℕ → M.Saturated) (s : ℕ) : Prop extends IsFlag Y s where
  semistable : ∀ i < s, (M.subquotient (Y i) (Y (i + 1))).Semistable
  falls : ∀ i, i + 1 < s → (M.subquotient (Y (i + 1)) (Y (i + 2))).slopeOfLattice <
    (M.subquotient (Y i) (Y (i + 1))).slopeOfLattice

/-- What Corollary 10.8 says of the chain `(M_i)`; `μ i` is `μ_(i+1) = μ(M_(i+1) / M_i)`. -/
structure IsTheChain (Y : ℕ → M.Saturated) (s : ℕ) (μ : ℕ → ℝ) : Prop extends M.IsSlopeChain Y s where
  members : ∀ W, (∃ t, M.IsGe t W) ↔ ∃ i ≤ s, W = Y i
  slopes : ∀ i, μ i = (M.subquotient (Y i) (Y (i + 1))).slopeOfLattice
  /-- (a), (10.3) -/
  roles : ∀ i < s, (M.quotient (Y i)).muMax = μ i ∧ (Y (i + 1)).asLattice.muMin = μ i ∧
    ∃ (r : ℕ) (N : HermitianLattice E (Fin r) 𝕜), (Y (i + 1)).asLattice.IsDualInCoords N ∧ -N.muMax = μ i
  steps : ∀ t, ∀ i ≤ s, M.IsGe t (Y i) ↔ (i = 0 ∨ t ≤ μ (i - 1)) ∧ (i = s ∨ μ i < t)
  /-- `N = M^∨` is formed in coordinates `A` in which `M` has full rank; `V i` is `M_(s-i)^⊥` -/
  dual : ∃ (r : ℕ) (M' N : HermitianLattice E (Fin r) 𝕜) (A : Matrix ι (Fin r) E) (V : ℕ → N.Saturated),
    M'.IsIsometryOnto A M ∧
    M'.IsDual N ∧ (∀ i ≤ s, ∀ u ∈ N.carrierModule, u ∈ (V i).1 ↔ ∀ x, A *ᵥ x ∈ (Y (s - i)).1 → u ⬝ᵥ x = 0) ∧
    (∀ W, (∃ t, N.IsGe t W) ↔ ∃ i ≤ s, W = V i) ∧ ∀ i < s, ∃ (r : ℕ) (Q : HermitianLattice E (Fin r) 𝕜),
      (M.subquotient (Y (s - (i + 1))) (Y (s - i))).IsDualInCoords Q ∧ (N.subquotient (V i) (V (i + 1))).Isometric Q
  quotients : ∀ a b, a ≤ b → b ≤ s → ∀ V : (M.subquotient (Y a) (Y b)).Saturated, (∃ t, IsGe _ t V) ↔
    ∃ i ∈ Icc a b, V.1 = imageUnder (quotientMatrix (Y a).span) (Y i).1
  unique : ∀ Y' s', M.IsSlopeChain Y' s' → s' = s ∧ ∀ i ≤ s, Y' i = Y i
  vertices : upperVertices M.plot = {p | ∃ i ≤ s, M.plotPoint (Y i) = p}
  of_vertex : ∀ W, ∀ i ≤ s, M.plotPoint W = M.plotPoint (Y i) → W = Y i

end

section
variable (E 𝕜 : Type) [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜]

/-- LEMMA 10.5, (Additivity): the differences in `Degree.slope` are the rank and the degree of the quotient. -/
@[expose] def Additivity : Prop := ∀ (r : ℕ) (M : HermitianLattice E (Fin r) 𝕜) (W : M.Saturated),
  M.rank = W.asLattice.rank + (M.quotient W).rank ∧ M.deg = W.asLattice.deg + (M.quotient W).deg

/-- THEOREM 10.7. -/
@[expose] def SlopeFiltration : Prop := ∀ (r : ℕ) (M : HermitianLattice E (Fin r) 𝕜), (∀ t, ∃ F, M.IsSlopeStep t F) ∧
  ∀ (Y : ℕ → M.Saturated) (p : ℕ), IsFlag Y p → M.muMax ≤ ⨆ i < p, (M.subquotient (Y i) (Y (i + 1))).muMax ∧
    ⨅ i < p, (M.subquotient (Y i) (Y (i + 1))).muMin ≤ M.muMin

/-- COROLLARY 10.8, also for `M = 0`. -/
@[expose] def CanonicalFiltration : Prop := ∀ (r : ℕ) (M : HermitianLattice E (Fin r) 𝕜), ∃ Y s μ, M.IsTheChain Y s μ

/-- THEOREM 25.1 (a); `ν ≠ 0` implies `δ ≥ 1`. -/
@[expose] def MaximalSlopes : Prop := ∀ (δ : ℕ) (U : HermitianLattice E (Fin δ) 𝕜) (ν : Shape δ) (W : ℕ → U.Saturated),
  U.Full → ν ≠ 0 → IsFlagFor ν W → ∃ L, IsWeyl ν U L ∧ (∑ g ∈ Icc 1 δ, ν.mult g * U.metric.degree (W g).1 : ℝ) ≤
    L.muMax ∧ L.muMax ≤ (∑ g ∈ Icc 1 δ, ν.mult g * U.polygon g + log ν.ddProd / 2 : ℝ)

end

/-- COROLLARY 15.14, THEOREM 25.1 (b) and COROLLARY 25.17, for the fields `E_N`, `N = 2^k`. -/
structure IntegralForms : Prop where
  /-- Corollary 15.14, on `{0, …, δ}`, where `p_𝒲` is defined (Definition 10.12) -/
  sound : ∀ (k δ m : ℕ) (U : HermitianLattice (EN k) (Fin δ)) (𝒲 : Finset U.Saturated) (η : ℝ) φ,
    U.Full → U.IsCertificate 𝒲 η m φ → ∀ g ≤ δ, U.polygonOf 𝒲 g ≤ U.polygon g ∧ U.polygon g ≤ U.polygonOf 𝒲 g + η
  /-- 25.1 (b); `t` is the minimum -/
  duality : ∀ (k δ : ℕ) (U : HermitianLattice (EN k) (Fin δ)) (ν : Shape δ) (W : ℕ → U.Saturated),
    U.Full → ν ≠ 0 → IsFlagFor ν W →
    ∃ (L : HermitianLattice _ _) (t : ℝ),
      IsWeyl ν U L ∧ IsLeast {x | ∃ φ, L.IsIntegralForm φ ∧ x = log (L.formOperatorNorm φ)} t ∧
      (2 * ∑ g ∈ Icc 1 δ, ν.mult g * U.metric.degree (W g).1 : ℝ) ≤ 2 * L.muMax ∧ 2 * L.muMax ≤ t ∧
      t ≤ 2 * ∑ g ∈ Icc 1 δ, ν.mult g * U.polygon g + log (4 * (2 ^ k) ^ 3 * L.rank ^ 3 * ν.ddProd)
  /-- 25.17; the second condition implies `m ≥ 1` -/
  certificates : ∀ (k δ m : ℕ) (U : HermitianLattice (EN k) (Fin δ)) (𝒲 : Finset U.Saturated) (η : ℝ), U.Full → 2 ≤ δ →
    (∀ W, W ∈ 𝒲 ↔ ∃ t, U.IsGe t W) → 0 < η → η ≤ 1 →
    1 ≤ m ∧ 3 * log (2 * 2 ^ k) + 5 / 4 * δ ^ 2 * log (m + δ) ≤ 2 * η * m ∨
      3 * δ ^ 2 * log (2 * δ * 2 ^ k / η) / η ≤ m → ∃ φ, U.IsCertificate 𝒲 η m φ

end QL.HermitianLattice
