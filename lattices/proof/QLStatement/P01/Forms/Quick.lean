/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Quick
public import QLStatement.P01.Text.One.Circuits
public import QLStatement.P01.Text.Three.Descent
public import QLStatement.P01.Text.Two.Sis

/-! TRUSTED. Parts 1 to 3 of paper 1: what the paper leaves open is computed in polynomial time. The algorithms take
longer, so their bounds do not force this. Nothing is assumed. -/

public section

namespace QL.Part3

open Approx Descent Square

variable [DegreeFacts] [Apps]

/-- AFTER DEFINITION D.2: the elementary computations that use approximations, and that of Lemma 22.1, take time `b^C`
on inputs of `b` bits, `X` in unary included where it is needed. The other lemmas that D.2 lists state their own bounds
(17.4, Appendix C, D.1); for arithmetic and Hermite normal forms see `AppC.Arithmetic`; LLL is a loop of the texts. Of
an iteration of Lemma 22.18 this is the part with approximations; the whole is `Part3.SketchBy`. -/
structure Approximations (V : Fin 8 → Crypto.Prog Empty Empty) (C : ℕ) : Prop where
  time : ∀ i, PolyTime (V i) C
  /-- Convention 17.6: `a₀`, `m_c`, `M`, `D`, `Θ` -/
  parameters : ∀ (N δ : ℕ) (η : ℚ), 1 ≤ N → 2 ≤ δ → 0 < η → η ≤ 1 →
    Maps (V 0) C (N, UnaryNumber.mk δ, η) (RankTwo.a0 N, mcOf N δ η, MOf N δ η, DOf N δ η, thetaOf N δ (DOf N δ η))
  /-- square roots (`λ^(1/2)`, `ϱ_α` in Section 22), `n_s`, `i₀`, `X` of 21.14, `ϱ₀` -/
  roots : ∀ (q : ℚ) (n : ℕ), 0 < q → Maps (V 1) C (q, n) (nearSqrt q, numSk q, numRounds q n, nearX q, sketchBound n q)
  /-- `ϱ` of 19.7 and `ϱ_α` of 21.14 -/
  errors : ∀ (N m : ℕ) (e s : ℚ), 1 ≤ N → 1 ≤ m → 0 < e → 0 < s → Maps (V 2) C (N, m, e, s) (nearRho N m e s)
  /-- `ε_α` -/
  epsilon : ∀ X δ g m (α : Shape δ), α.cols ≤ X → Maps (V 3) C (UnaryNumber.mk X, g, m, α) (epsNear δ g m α)
  /-- `s₀` of 19.7; `A₀` and `s` of Construction 17.15, part 1 -/
  start : ∀ X k δ (U : LatData (EN k) (Fin δ)) (ν : Shape δ), 1 ≤ ν.cols → (1 + ν.cols) ^ δ ^ 2 ≤ X →
    let r := expDeg U.T U.lat.carrierModule
    let A₀ := slackOf (2 ^ k) δ (U.lat.denScale U.T) r
    Maps (V 4) C (UnaryNumber.mk X, U, ν) (LatData.seedOf (2 ^ k) r, A₀, scaleOf (2 ^ k) r A₀ ν)
  /-- `e^(Ω_sum)`, from the points `P` of the vertices of `p_𝒲` -/
  sum : ∀ (X k δ M : ℕ) (Θ : ℚ) (P : List (ℕ × ℚ)) (A : ℚ) (g m : ℕ), 2 ≤ δ → |heightAt (2 ^ k) P g| ≤ X →
    M ≤ X → m ≤ X → |A| ≤ X →
    Maps (V 5) C (UnaryNumber.mk X, (UnaryNumber.mk (2 ^ k), UnaryNumber.mk δ), (M, Θ), P, A, g, m)
      (sumOf (2 ^ k) δ M Θ P A g m)
  /-- a functional `f_i` in an iteration of Lemma 22.18, with the approximations from which it is computed -/
  sketch : ∀ k r n ℓ (d : Fin n → EN k × (Fin r → EN k)) (s : Fin n → Bool),
    Maps (V 6) C (UnaryNumber.mk (2 ^ k), UnaryNumber.mk r, UnaryNumber.mk ℓ, d, s) (sketchFun ℓ d s)
  /-- Lemma 22.1 -/
  answer : ∀ k (r : ℚ) (t : EN k), Maps (V 7) C (r, t) (roundParam r t)

end QL.Part3

namespace QL

/-- Convention A.9 (Classical computations): echelon forms over `𝔽₂`; the dimension counts in unary. -/
@[expose] def Elimination.Quick [Elimination] : Prop :=
  FPIn (fun p : Σ μ D, Fin μ → F2.V D => p.2.1) (·.2.2) fun p => Elimination.basis p.2.2

namespace ModuleLattices

/-- The methods that the algorithm of Corollary 9.9 uses. -/
structure QuickMethods [DegreeFacts] [Part3.Apps] [Means] [Elimination] : Prop where
  apps : ∃ V C, Part3.Approximations V C
  /-- for the numbers `c_g` of Verify -/
  log : letI := Part3.Apps.ratLog; QuickApp (fun r : ℚ => Real.log r) id
  exp : letI := Part3.Apps.ratExp; QuickApp (fun y : ℚ => Real.exp y) id (⌈·⌉₊)
  means : Means.Quick
  elimination : Elimination.Quick

/-! The numbers that Part 2 chooses in windows. Ranks and the degrees of roots count in unary. -/

/-- Proof of Theorem C (a). -/
@[expose] def QuickRadius [MLWE.radiusTask.Method] : Prop := MLWE.radiusTask.Quick fun (_, d, m, _) => d + m

/-- Proof of Theorem B (d). -/
@[expose] def QuickLam0 [lam0Task.Method] : Prop := lam0Task.Quick (·.1)

/-- Proof of Corollary 13.2. -/
@[expose] def QuickDense [denseTask.Method] : Prop := denseTask.Quick fun (r, a, _) => r + a

/-- Proof of Theorem B (c). -/
@[expose] def QuickHalfGap [halfGapTask.Method] : Prop := halfGapTask.Quick fun (r, _, g) => r + g

/-- Proof of Theorem D (a). -/
@[expose] def QuickWidths [SIS.widthsTask.Method] : Prop := SIS.widthsTask.Quick fun (r, g, _) => r + g

end ModuleLattices

end QL
