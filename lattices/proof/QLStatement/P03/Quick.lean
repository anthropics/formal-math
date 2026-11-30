/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Quick
public import QLStatement.P02.Quick
public import QLStatement.P03.Text.Two.Ranks

/-! TRUSTED. Paper 3: the methods that the proofs leave open take polynomial time. A bound for the time, or for the size
of the circuits that are written, does not force this if it may grow with the given circuits. -/

public section

namespace QL.P03

open QL.Common Real

/-- The real numbers of Part 1. -/
structure Reals.Quick [R : Reals] : Prop where
  cdf : letI := R.cdf; QuickCdf
  height : letI := R.height; QuickApp (fun x : ℚ => log x / π) id
  rootMul : letI := R.rootMul; QuickApp (fun x : ℚ × ℚ => (x.1 : ℝ) * √(x.2 : ℝ)) id
  pi : letI := R.pi; QuickPi
  root : letI := R.root; QuickSqrt
  overTwoPi : letI := R.overTwoPi; QuickApp (fun q : ℚ => (q : ℝ) * (2 * π)⁻¹) id
  reps : letI := R.reps; QuickApp (fun x : ℚ => 5.2 * log x) id
  sinSq : letI := R.sinSq; QuickApp (fun t : ℚ => sin (π * t) ^ 2) id

/-- What the methods for the parameters of Theorem 16.3 are given. -/
abbrev Lv.data (P : Lv) : ℕ × ℕ × ℚ := (P.m, P.nb, P.δ)

/-- The index `j ≤ 6 √m / δ + 1` counts in unary. -/
structure Lv.Apx.Quick [A : Lv.Apx] : Prop where
  root : letI := A.root; QuickApp (fun P : Lv => √(log ((P.nb * P.m / P.δ : ℚ) : ℝ))) Lv.data
  root' : letI := A.root'; QuickApp (fun P : Lv => √(P.nb * log ((P.nb * P.m / P.δ : ℚ) : ℝ))) Lv.data
  width : letI := A.width; QuickApp (fun P : Lv => 2 * √(log ((P.nb * P.m / P.δ : ℚ) : ℝ))) Lv.data
  ratio : letI := A.ratio; QuickApp (fun x : {P : Lv // P.δ ∈ Set.Ioc 0 1} × ℕ =>
    exp ((x.2 * x.1.1.δ / 16 : ℚ) * √((1 / x.1.1.m : ℚ) : ℝ)) * √((1 / 2 : ℚ) : ℝ)) (fun x => x.1.1.data) (·.2)
  bound : letI := A.bound; QuickApp (fun P : Lv =>
    (10 ^ 16 : ℕ) * √((2 * (P.nb + 1) : ℕ) : ℝ) * log ((8 * (P.nb + 1) * P.m / P.δ : ℚ) : ℝ)) Lv.data

/-- The comparison is given `q` and `α`; the numbers of samples and of their digits count in unary. -/
structure TestMeans.Quick [T : TestMeans] : Prop where
  lg : letI := T.lg; QuickApp (fun δ : Set.Ioc (0 : ℚ) 1 => log (2 / δ.1)) (·.1)
  test : FPIn (fun x : Σ (k N p : ℕ) (q : ℕ+), ℚ × P02.Query k N q p × (Fin k → ZMod q) => x.2.1 + x.2.2.1)
    (fun x => (x.2.1, x.2.2.1, x.2.2.2.1.1, x.2.2.2.2)) fun x => T.test x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2

/-- All methods of Theorem 16.3 that compute numbers or words. -/
structure LevelMeans.Quick [M : LevelMeans] : Prop where
  one : M.one.Quick
  means : M.means.Quick
  series : M.series.Quick
  draw : M.draw.Quick
  cdf : letI := M.cdf; QuickCdf
  parameters : M.parameters.Quick
  tests : M.tests.Quick

/-- «In ranks below a constant, SIVP and SVP can be solved exactly in polynomial time»: the time is polynomial in the
length of the basis and in `2^n`. -/
@[expose] def QuickExact {ι : Type} (n : ι → ℕ) {O : ∀ i, RatMatrix (n i) (n i) → Type} [∀ i x, Enc (O i x)]
    (A : ∀ i, Search (RatMatrix (n i) (n i)) (O i)) [∀ i, (A i).Method] : Prop :=
  Search.AllQuick A fun i _ => 2 ^ n i

/-- The methods of Theorem 18.6; the level `i`, a constant, counts in unary. -/
structure SivpMethods.Quick [M : SivpMethods] : Prop where
  omegaSq : letI := M.peel.omegaSq; QuickApp (fun nb : ℕ => log (2 * nb + 4 : ℕ) / π) id
  uZero : letI := M.peel.uZero; QuickApp (fun x : ℕ × ℚ × ℚ => uZero x.1 x.2.1 x.2.2) id
  lgNd : letI := @M.peel.lgNd; QuickApp (fun x : Σ n, List (P02.QVec n) => lgNd x.2) (·.2)
  height : letI := M.sivp.height; QuickApp (fun x : ℚ × ℚ => logb 2 x.1 + logb 2 x.2 / 2 + 1.01) id
  xi : letI := M.sivp.xi; QuickApp xi id id
  draw : M.draw.Quick
  logs : M.logs.Quick
  smith : QuickSmith
  exact : QuickExact id (SIVP · 1)

/-- The methods of Theorem B. -/
@[expose] def QuickB [SivpMethods] [LevelMeans] : Prop := SivpMethods.Quick ∧ LevelMeans.Quick

/-- The methods of Proposition 16.1. -/
@[expose] def QuickSvp [Means] [P02.Prep.Series] [Draw.Reals] : Prop :=
  Means.Quick ∧ P02.Prep.Series.Quick ∧ Draw.Reals.Quick

/-- The methods of Section 12; the rotations and phase shifts are written over `G`. -/
@[expose] def QuickCvp (G : Type) [Gates G] [Gates.Matrices G] [Enc G] [Reals] [Means] [P02.Prep.Angles] [Draw.Reals]
    [P02.Reals] : Prop :=
  Reals.Quick ∧ P02.Reals.Quick ∧ QuickSvp ∧ P02.Turns.Quick G

/-- The four tasks of Section 19; the modulus is given, and the dimensions count in unary. -/
structure Invert.Methods.Quick [Invert.Methods] : Prop where
  below : Search.AllQuick Invert.belowTask 0
  select : Search.AllQuick (fun i : ℕ × ℕ => Invert.selectTask i.1 i.2) fun i _ => i.2
  solve : FPIn (fun x : Σ N k q, Matrix (Fin N) (Fin k) (ZMod q) × (Fin N → ZMod q) => x.2.1)
    (fun x => (x.2.2.1, x.2.2.2)) fun x => (Invert.solveTask ..).run x.2.2.2
  perp : FPIn (fun x : Σ k N q, Matrix (Fin k) (Fin N) (ZMod q) => x.2.1) (fun x => (x.2.2.1, x.2.2.2))
    fun x => (Invert.perpTask ..).run x.2.2.2

/-- The integers of Lemma 20.3, for `N ≥ 1`. -/
@[expose] def QuickPick (pick : ℕ → ℚ → ℚ → ℕ × ℕ × ℕ × ℕ) : Prop :=
  FP (fun p : ℕ+ × ℚ × ℚ => (p.1.1, p.2)) fun p => pick p.1 p.2.1 p.2.2

/-- The integers of Theorem 20.1, for `k ≥ 1`, `q, q' ≥ 2` and, in part (c), `ℓ_α ≥ 1`. -/
structure RankRules.Quick (R : RankRules) : Prop where
  f₀ : FP id R.f₀
  g : FP Subtype.val fun p : {p : ℕ × ℕ × ℚ × ℕ // 1 ≤ p.1 ∧ 2 ≤ p.2.1} => R.g p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
  d : FP Subtype.val fun p : {p : LweArgs × ℕ × ℕ × ℚ // (1 ≤ p.1.k ∧ 2 ≤ p.1.q ∧ 1 ≤ lgInv p.1.α) ∧ 2 ≤ p.2.2.1} =>
    R.d p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2

/-- The rules of Proposition 20.4 and Theorem 20.1. -/
@[expose] def Setup.Quick (B : Setup) : Prop :=
  (FP id fun p : ℕ × ℚ × ℕ × ℚ => (B.L p.1, B.next p.1 p.2.1 p.2.2)) ∧ B.toRankRules.Quick

/-- What the algorithms of Section 20 have in common: the methods of Theorem B, the constants `C₁` of Theorem 16.3, `C`
of Theorem B and `c i` of Lemma 20.3 for the level `i`, and the rule for the integers of Lemma 20.3. -/
class Common : Type 1 where
  sivp : SivpMethods
  level : LevelMeans
  (C₁ C : ℕ)
  c : ℕ → ℕ
  pick : ℕ → ℚ → ℚ → ℕ × ℕ × ℕ × ℕ

/-- The algorithm of Theorem B for the level `i`. -/
@[expose] def Common.thmB [T : Common] [Circuits] : ℕ → LweArgs → ∀ r, SivpAlg r :=
  @thmBAlg T.sivp T.level _ nLv T.C₁

/-- `Φ` holds for methods that take polynomial time and for the constants `C` of Theorem B and `c` of Lemma 20.3. -/
@[expose] def ForMethods (C : ℕ) (c : ℕ → ℕ) (Φ : ∀ [Invert.Methods] [Common], Prop) : Prop :=
  ∃ (_ : Invert.Methods) (T : Common), (Invert.Methods.Quick ∧ @QuickB T.sivp T.level ∧ QuickPick T.pick) ∧
    T.C₁ ≤ C ∧ T.C = C ∧ T.c = c ∧ Φ

/-- `Φ` holds for rules that take polynomial time and for rational numbers `K' ≥ K` and `ε' ∈ (0, ε]`, for which the
algorithms are made. -/
@[expose] def Chosen [T : Common] (K ε : ℝ) (Φ : Setup → ℕ → ℝ → ℝ → Prop) : Prop :=
  ∃ (K' ε' : ℚ) (B : Setup), B.Quick ∧ ((∀ _ : Circuits, B.thmB = T.thmB) ∧ B.c = T.c B.i ∧ B.pick = T.pick) ∧
    K ≤ K' ∧ 0 < ε' ∧ ε' ≤ ε ∧ Φ B T.C K' ε'

end QL.P03
