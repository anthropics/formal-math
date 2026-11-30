/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Calls
public import QLStatement.P01.Abstract

/-! TRUSTED. Paper 1, Overview and tables: sentences that join statements of several sections. -/

public section

/-- P01 Overview, «Organization»: the algorithm `A` of Theorem 1.4 (a) computes the full-rank set `χ` that the decoders
`P` of Theorem 1.4 (b) and `P'` of Theorem 26.1 (a) are given (text after Theorem 1.4); `χ` is not counted in `β`. -/
@[expose] def QL.IntLat.DecodesFromGram [QL.Means] [QL.Elimination] (A P P' : Crypto.Prog Empty Empty)
    (C e : ℕ) : Prop :=
  ThmShortDual A (TT C) ∧ ShortData e ∧ ThmDecoder P (TT C) ∧ CloseVectors P' C ∧
    ∀ m ≥ 1, ∀ (G χ : Matrix (Fin m) (Fin m) ℤ) ε t, IsInput G χ ε → let near := Ball.within G 1 t
      (Program.ReturnsAfter P (G, ε, t) (G, χ, ε, t) (TT C m) (TT C m) fun μ =>
        Program.Succeeds (∀ v ∈ ·, IsNear G t v) 1 μ ∧ ∀ v, IsNear G t v → Program.Succeeds (· = some v) (1 - ε) μ) ∧
      Program.ReturnsAfter P' (G, ε, t) (G, χ, ε, t) (TT C m) (TT C m)
        (Program.OneSided (∀ v ∈ ·, v ∈ near) (fun l : List _ => ∀ v, v ∈ l ↔ v ∈ near) ε)

namespace QL.Text

/-! ## Certificates, and the tables -/

open Crypto Matrix ModuleLattices Real

variable (P V : Prog Empty Empty) (C : ℕ)

/-- P01 Overview, «Results»: for module lattices of rank at most `k₀` the canonical filtration has a certificate of
polynomial bit length, with which the deterministic polynomial-time algorithm `V` verifies it. -/
@[expose] def CertifiesBoundedRank : Prop := PolyTime V C ∧ ∀ k₀, ∀ Λ : ModuleLattice, Λ.k ≤ k₀ → ∀ Y,
  (Λ.HasFiltration Y → ∃ w : List Bool, w.length ≤ (bitsOf Λ.data).length ^ (C * (2 * k₀ ^ 2 + 1)) ∧
    Maps V C (Λ.data, Y, w) true) ∧
  (¬Λ.HasFiltration Y → ∀ w : List Bool, Maps V C (Λ.data, Y, w) false)

open Iso IntLat in
/-- Table 1, third row: all points within distance `1` of `t`, given a full-rank set of norm at most `12 m` in the dual,
in `(k m)^(2 lg m) β^C` steps, where `k - 1` is the rank of the Gram matrix over `𝔽₂`. The program is that of Theorem
38.3 (b), with `R₁ = 12 m` and `τ = 0` (the `0` in the input); `q.R` is `R₁²`. -/
@[expose] def DecodesGivenShort [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] : Prop := ListDecodes P C ∧
  ∀ (q : Sieve.UnitsQuery) t, 1 ≤ q.r → IsInput q.G q.W q.ε → q.R = (12 * q.r) ^ 2 →
    let near := Ball.within q.G 1 t
    Program.ReturnsGiven P (q.G, q.W, q.R, (0 : ℚ), q.ε, t)
      ((Sharp.kForm q.G * q.r : ℝ) ^ (2 * logb 2 q.r) * · ^ C) (· ^ C)
      (Program.OneSided (fun l : List _ => l.Nodup ∧ ∀ v ∈ l, v ∈ near) (∀ v, v ∈ · ↔ v ∈ near) q.ε)

open Iso IntLat in
/-- Table 1, last row: all isometries of a Barnes-Wall lattice of rank `m = 4^j ≥ 4`, scaled as in Theorem 31.7 (c),
onto a given lattice, in `m^(4 lg m) β^C` steps. -/
@[expose] def MatchesBarnesWall [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] [∀ n, (Pair.elementsTask n).Method]
    [∀ n, (Pair.elementsUpToTask n).Method] [∀ n, (Pair.classBasisTask n).Method] [∀ n, (Pair.spanningTask n).Method] :
    Prop := ∃ books : Books,
  ∀ j n' (G : Matrix (Fin (4 ^ j)) (Fin (4 ^ j)) ℤ) (G' : Matrix (Fin n') (Fin n') ℚ) (ε : ℚ), 1 ≤ j →
    IsBarnesWall (2 * j) G → Nonempty (((Fin (4 ^ j) → ℤ) ⧸ rows G) ≃+ (Fin (4 ^ j / 2) → ZMod 2)) →
    G'.PosDef → SmallEps ε →
    let q : Pair.TwoQuery := ⟨⟨4 ^ j, G, ε⟩, n', G'⟩
    ListsAll P books q.m (G, G', ε) (Five.calls.oshIsoms q) ((q.m : ℝ) ^ (4 * logb 2 q.m) * · ^ C)
      ((q.m : ℝ) ^ (2 * logb 2 q.m) * · ^ C) ε {g | q.Wanted g}

/-- Table 2, third row: SIVP and CVP with approximation factors `O(kn)`, for every rank. The sampling in this row is
Theorem B (d) itself. -/
@[expose] def LinearFactors (P' : Prog Empty Empty) (C' : ℕ) : Prop := ∀ (Λ : ModuleLattice) κ, 1 ≤ κ →
  SolvesWithin P κ Λ.data (steps C Λ.n (Λ.k + 1) κ) Λ.IsLinearSivp ∧
    ∀ τ, SolvesWithin P' κ (Λ.data, τ) (steps C' Λ.n (Λ.k + 1) κ) (Λ.IsLinearCvp τ)

open NumberFields in
/-- Table 31.1, caption, fifth row: the circuit of Proposition 38.2 (a) is executed only for forms with `k = 1`. -/
@[expose] def IdealsAskEven [∀ d, (Roots.task d).Method] (C₂ : ℕ) : Prop :=
  ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra E K] [GaloisOverReal K] [Based K]
    [Enumeration (Conjugation K)] (m : ℕ) (I : FractionalIdealOf E) (b : Fin m → K), IsIdealBasisIn I b →
    ((shortVectors C₂ b).subst (Part1.texts true)).Asks ⊤ fun q => Sharp.kForm q.G = 1

end QL.Text
