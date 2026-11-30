/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Descent.Basic
public import QLStatement.P01.Lemmas.Descent.Messages

/-! TRUSTED. Paper 1: the algorithms of Sections 19 and 22 and of Propositions 17.9 and 21.14 on the machine. What
their outputs satisfy is said in `Descent.Results` and in the marked theorems with `Computes`. Nothing is assumed. -/

public section

namespace QL.Part3

open Crypto Matrix Shape

variable (F : Prog (Adjoin (Adjoin Empty)) Empty) (cs C : ℕ)

/-- Convention 17.8, "one computes", on the machine. Given `x`, whose string has at most `b ≥ 2` bits, the program `F`
executes `t` for every sampling oracle, on instances of dimension and bit length at most `(X b)^C`; it takes at most
`(X b)^C` steps on average if the oracle is Gaussian. -/
@[expose] def ComputesBy {α β : Type} [Enc α] [Enc β] (X : ℕ) (x : α) (t : Alg SamplingAndCoins β) : Prop :=
  ∀ b ≥ 2, bitSize x ≤ b → Samples F cs x t ⊤ ((X * b) ^ C) ((X * b) ^ C) ((X * b) ^ C)

/-- Proposition 19.3. -/
@[expose] def RoundingBy : Prop :=
  ∀ k r n (S : NLat (EN k) (Fin (r + 1))) a c (lift : (Fin (r + 1) → EN k) →ₗ[EN k] Matrix (Fin n) (Fin n) (EN k)) A
    (ε m : ℝ) (ρ : ℚ), S.IsMajorized a → S.RoundingData lift A ε m → Theta0 (2 ^ k) m * ε * √a.s ≤ ρ →
    ComputesBy F cs C 1 (S, a, c, lift, A, ρ) (S.rounding a lift A ρ c)

/-- A filtered space of forms in coordinates (a `Space` whose index sets are numbered), with forms `a α` on the `Σ_α`
and numbers `ϱ_α`, `m_Z`. The matrices of the maps `F ↦ [F]_α` are part of `𝒮`; they exist by `Filtered.exists_compMat`
and are computed in Lemma D.1. -/
structure Layers : Type where
  (k n l : ℕ)
  r : Fin l → ℕ
  M : HermitianLattice (EN k) (Fin (n + 1))
  full : M.Full
  T : Matrix (Fin (n + 1)) (Fin (n + 1)) (EN k)
  over : M.metric.Over T
  𝒮 : Filtered (EN k) (Fin (n + 1)) (Fin l) fun α => Fin (r α + 1)
  valid : 𝒮.Valid M
  a : ∀ α, MForm (EN k) (Fin (r α + 1))
  ρ : Fin l → ℚ
  m : ℝ

/-- Lemma 19.5. -/
@[expose] def OrdersBy : Prop :=
  ∀ (x : Layers) α₁ α₂ (B : Finset _) G, α₁ ≤ α₂ → ↑B = Set.Icc α₁ α₂ → x.𝒮.Given x.a x.ρ B x.m → G ∈ x.𝒮.ge α₁ →
    ComputesBy F cs C 1 (x.𝒮, x.T, x.a, x.ρ, B, G) (x.𝒮.orders x.T x.a x.ρ B G)

/-- Corollary 19.6. -/
@[expose] def SquareRootBy : Prop :=
  ∀ (x : Layers) (X : ℚ), x.𝒮.Given x.a x.ρ Finset.univ x.m → 16 * ∑ α, x.ρ α ≤ X →
    ComputesBy F cs C 1 (x.𝒮, x.T, x.a, x.ρ, X) (x.𝒮.sqrtStep x.T x.a x.ρ X)

variable [Facts] [Apps]

/-- Proposition 19.7; for the encoding `L` of `(∧^δ U)^(⊗ l)` this is (Rank one) of Proposition 17.9. -/
@[expose] def RankOneBy : Prop :=
  ∀ (k : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι] [Enc.Injective ι] [Unique ι]
    (L : LatData (EN k) ι), ComputesBy F cs C 1 L L.rankOne

/-- Proposition 21.14, with a form on `L_λ(α)` for each `α`; hence (Square root) of Proposition 17.9. -/
@[expose] def RootBy : Prop :=
  ∀ k δ (U : LatData (EN k) (Fin δ)) ν (c : ∀ α : Path ν ν, MForm (EN k) (SST α.shape)), 2 ≤ δ → ν ≠ 0 →
    (∀ α, (U.weylN _).IsMajorized (c α)) → ComputesBy F cs C ((1 + ν.cols) ^ δ ^ 2) (U, ν, c) (Square.root U ν c)

/-- What the programs for Section 22 are given of Convention 22.3: `U`, `Θ`, `a_0`, `g` and `j`. -/
noncomputable abbrev _root_.QL.Descent.Scene.data (x : Descent.Scene) := (x.U, x.P, x.g, x.j)

/-- `(1 + m)^(δ²) Θ` -/
noncomputable abbrev _root_.QL.Descent.Scene.factor (x : Descent.Scene) : ℕ := (1 + 2 * x.j) ^ x.δ ^ 2 * ⌈x.P.Θ⌉₊

/-- Lemma 22.18; here and in the next two statements the objects of Convention 21.12 are given. -/
@[expose] def SketchBy : Prop :=
  ∀ (x : Descent.Scene) (b : ℚ) B (n : ℕ), 0 < b → TotLe 0 B → TotLe B ((b : EN x.k) • x.C.L.T) →
    Near n (x.P.Θ ^ (1 / 4 : ℝ)) → ComputesBy F cs C x.factor (x.data, x.C, n, b, B) (x.C.sketch n b B)

/-- Proposition 22.19. -/
@[expose] def LowRankBy : Prop :=
  ∀ (x : Descent.Scene) lam G Ψ K₀ (as : x.Forms) ρ, x.C.LowIn x.P.Θ lam G Ψ K₀ as ρ →
    ComputesBy F cs C x.factor (x.data, x.C, as, ρ, lam, G, Ψ, K₀) (x.C.lowRank x.P.Θ lam G Ψ K₀ as ρ)

/-- Proposition 22.6. -/
@[expose] def QuadricBy : Prop :=
  ∀ (x : Descent.Scene) c (as : x.Forms), x.C.StepIn x.P.Θ c as →
    ComputesBy F cs C x.factor (x.data, x.C, as, c) (x.C.quadric x.P.Θ (Descent.lamRoot x.P.Θ c) c as)

/-- Theorem 22.4, the program and its outputs, hence (Improvement) of Proposition 17.9, for inputs whose string has at
most `β` bits. The number of improvement steps and the inputs of the rank-two oracle are in `Descent.Scene.Descends`. -/
@[expose] def DescentBy : Prop :=
  ∀ (x : Descent.Scene) c as y β, Descent.Input x.U x.D x.g x.j c as y → bitSize (x.data, c, as, y) ≤ β →
    let b := (x.factor * β) ^ C
    Consults F cs x.P.a₀ (x.data, c, as, y) (Descent.descentOn x.U x.P x.g x.j c as y) (x.C.DescentOut x.P y)
      (2 ^ x.k * (1 + 2 * x.D) ^ (x.δ * (x.δ - 1) / 2)) b b b

/-- The numbers `Θ` and `a_0` are those that Convention 17.6 computes from `N`, `δ` and `D`. -/
@[expose] def _root_.QL.Descent.Scene.Computed (x : Descent.Scene) : Prop :=
  x.P.Θ = Approx.thetaOf (2 ^ x.k) x.δ x.D ∧ x.P.a₀ = RankTwo.a0 (2 ^ x.k)

/-- What a program is given that computes `Θ` and `a_0`: `U`, `D`, `g` and `j`. -/
noncomputable abbrev _root_.QL.Descent.Scene.told (x : Descent.Scene) := (x.U, x.D, x.g, x.j)

/-- The same as `DescentBy`, for a program that is given `D` and computes `Θ` and `a_0`. -/
@[expose] def DescentToldBy : Prop :=
  ∀ (x : Descent.Scene) c as y β, x.Computed → Descent.Input x.U x.D x.g x.j c as y →
    bitSize (x.told, c, as, y) ≤ β →
    let b := (x.factor * β) ^ C
    Consults F cs x.P.a₀ (x.told, c, as, y) (Descent.descentOn x.U x.P x.g x.j c as y) (x.C.DescentOut x.P y)
      (2 ^ x.k * (1 + 2 * x.D) ^ (x.δ * (x.δ - 1) / 2)) b b b

/-- The programs with a sampling oracle (the improvement procedure, with two oracles: `DescentBy`); only the constants
depend on `c_s`. -/
structure RunBy (F : Fin 8 → Prog (Adjoin (Adjoin Empty)) Empty) (C : ℕ → ℕ) : Prop where
  rounding : ∀ cs, RoundingBy (F 0) cs (C cs)
  orders : ∀ cs, OrdersBy (F 1) cs (C cs)
  squareRoot : ∀ cs, SquareRootBy (F 2) cs (C cs)
  rankOne : ∀ cs, RankOneBy (F 3) cs (C cs)
  root : ∀ cs, RootBy (F 4) cs (C cs)
  sketch : ∀ cs, SketchBy (F 5) cs (C cs)
  lowRank : ∀ cs, LowRankBy (F 6) cs (C cs)
  quadric : ∀ cs, QuadricBy (F 7) cs (C cs)
  gaussian : ModuleLattices.GaussianExists

end QL.Part3
