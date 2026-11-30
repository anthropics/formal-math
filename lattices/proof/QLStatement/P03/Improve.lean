/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Text.Two.Improve
public import QLStatement.P03.Solvers

/-! TRUSTED. Paper 3, Section 21: Corollary 21.3, composition, and the reductions on the boundary, of programs. -/

public section

namespace QL.P03

open QL.Common Alg Real

variable (G : Type) [Gates G] [Enc G] [Gates.Matrices G]

/-- The methods of Theorem 4.7 and Corollary 18.9 take polynomial time. -/
@[expose] def QuickPassage [Means] [A : P02.Prep.Angles] [Draw.Reals] [P02.Rand.Logs] [P02.Reals] : Prop :=
  Means.Quick ∧ A.toSeries.Quick ∧ Draw.Reals.Quick ∧ P02.Rand.Logs.Quick ∧ P02.Reals.Quick ∧ P02.Turns.Quick G

/-- Assumes nothing but the given reduction `M`. P03 Corollary 21.3 for the programs `x`, which depend on the rounded
numbers only and are hosts for `M`; `IteratedBy` applies to them. The ranks are as in `BetterFrom` and `BetterFromAll`;
`C` is the constant of Proposition 16.1. -/
@[expose] def ImprovedBy (C : ℕ) (x : ℚ → ℚ → ℕ → ℕ → ℕ → Improvers) : Prop :=
  ∃ (_ : Invert.Methods) (_ : Means) (_ : P02.Prep.Angles) (_ : Draw.Reals) (_ : P02.Rand.Logs) (_ : P02.Reals)
    (_ : ∀ r : ℕ+, (SVP r 1).Method), (Invert.Methods.Quick ∧ QuickPassage G ∧ QuickExact PNat.val fun r => SVP r 1) ∧
  ∀ K c θ K₁ θ₁ c₁ n₀ M d, RoundedUp K c θ K₁ θ₁ c₁ →
  let x := x K₁ θ₁ c₁ n₀ d
  let ranks (i : ℕ × ℕ) (r : ℕ) := 1 ≤ r ∧ r ≤ K * i.1 + c
  (∀ r : ℕ × ℕ → ℕ, (∀ i, InBetter K c n₀ i → ranks i (r i)) →
    FromSvp K₁ θ₁ c₁ 0 G (sivpRanks G) M d K c θ n₀ (fun i => SIVP (r i) (2 ^ i.2)) x.sivp C ∧
    FromSvp K₁ θ₁ c₁ 1 G (gapRanks G) M d K c θ n₀ (fun i => GapSVPAll (r i) (2 ^ i.2)) x.gap C ∧
    FromSivp K₁ θ₁ c₁ G (svpRanks G) M d K c θ n₀ (fun i => SVP (r i) (2 ^ i.2)) x.svp) ∧
  FromSvp K₁ θ₁ c₁ 0 G (sivpWritten G fun i => ranks (parSvp K₁ c₁ 0 i)) M d K c θ n₀
    (fun i => .all (ranks i) (SIVP · (2 ^ i.2))) x.sivpAll C ∧
  FromSvp K₁ θ₁ c₁ 1 G (gapWritten G fun i => ranks (parSvp K₁ c₁ 1 i)) M d K c θ n₀
    (fun i => .all (ranks i) (GapSVPAll · (2 ^ i.2))) x.gapAll C ∧
  FromSivp K₁ θ₁ c₁ G (svpWritten G fun i => ranks (parSivp K₁ c₁ i)) M d K c θ n₀
    (fun i => .all (ranks i) (SVP · (2 ^ i.2))) x.svpAll

/-! ## Composition -/

/-- Assumes nothing but the two reductions. P03, the second remark after Definition 21.1: `N l d d'` consists of a host
`S`, the switch `F` through which it calls `M` and `M'`, and a number for its exponent; of `M` and `M'` only the length
`l` enters. -/
@[expose] def ComposedBy (N : ℕ → ℕ → ℕ → (Crypto.Prog Empty Empty → Crypto.Prog Empty Empty) ×
    ((Bool → Crypto.Prog Empty Empty) → Crypto.Prog Empty Empty) × ℕ) : Prop :=
  ∀ {ι : Type} [Enc ι] {I I' I'' : ι → Type} {O : ∀ i, I i → Type} {O' : ∀ i, I' i → Type} {O'' : ∀ i, I'' i → Type}
    [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)] [∀ i, Enc (I'' i)]
    [∀ i x, Enc (O'' i x)] (dom : ι → Prop) (P : ∀ i, Search (I i) (O i)) (P' : ∀ i, Search (I' i) (O' i))
    (P'' : ∀ i, Search (I'' i) (O'' i)) M d M' d', NearLinearReduction G dom P P' M d →
    NearLinearReduction G dom P' P'' M' d' → let (S, F, c) := N (M.length + M'.length) d d'
    let A := F (bif · then M' else M)
    let e := c * (A.length.size + 1)
    Plugged S ∧ NearLinearReduction G dom P P'' (S A) e ∧
      Composed G e (fun i b => dom i ∧ bitSize i ≤ b) P'' (S A) F (bif · then M' else M) d

/-! ## The reductions on the boundary (last paragraph of Section 21) -/

/-- No assumption. P03 Section 21: Theorem 4.7 has `θ₁ = 2` and `K = 1`, Corollary 18.9 has `θ₂ = 1/2` and `K = 1`; the
programs are `S` and `S'`, and `C` is the constant of Proposition 16.1. -/
@[expose]
def BoundaryBy (c : ℝ) (n₀ C : ℕ) (S : Crypto.Prog Empty Empty) (d : ℕ) (S' : Crypto.Prog Empty Empty) (d' : ℕ) :
    Prop :=
  ∃ (_ : Means) (_ : P02.Prep.Angles) (_ : Draw.Reals) (_ : P02.Rand.Logs) (_ : P02.Reals), QuickPassage G ∧ 1 ≤ c ∧
  let dom (i : ℕ × ℕ) (b : ℕ) := (InBetter 1 c n₀ i ∧ bitSize i ≤ b) ∧ i.1 ≤ b
  (NearLinearReduction G (InBetter 1 c n₀) (fun i => SVP i.1 (i.1 ^ c * (2 ^ i.2) ^ (2 : ℝ)))
    (fun i => SIVP i.1 (2 ^ i.2)) S d ∧ WritesMade G d dom (fun i => SIVP i.1 (2 ^ i.2)) S (BySvpSivp G)) ∧
  NearLinearReduction G (InBetter 1 c n₀) (fun i => SIVP i.1 (i.1 ^ c * (2 ^ i.2) ^ (1 / 2 : ℝ)))
    (fun i => SVP (i.1 + 1) (2 ^ i.2)) S' d' ∧ WritesMade G d' dom (fun i => SVP (i.1 + 1) (2 ^ i.2)) S' (BySivpSvp G C)

/-- No assumption; for `K ≤ κ` and `ε ≥ 1/κ`. P03 Section 21: Proposition 20.4, with its constant `C`, has `1 + ε` in
place of `1 - ε`; the program is `S`; `C₁` and `c` are the constants of Theorem B and Lemma 20.3. -/
@[expose] def BoundaryMoveBy (K ε : ℝ) (κ C C₁ : ℕ) (c : ℕ → ℕ) (S : Crypto.Prog Empty Empty) (d : ℕ) : Prop :=
  NearLinearReduction G (InMove K (C + 2 * κ)) (fun i => SIVP i.2.2 (2 ^ ((1 + ε) * (i.2.2 / i.1) * i.2.1)))
    (fun i => SIVP i.1 (2 ^ i.2.1)) S d ∧
  ForMethods C₁ c (Chosen κ (1 / κ) fun B C' K' ε' => WithCircuits (.of G) <|
    WritesMade G d (fun i b => (InMove K (C + 2 * κ) i ∧ bitSize i ≤ b) ∧ i.2.2 ≤ b)
    (fun i => SIVP i.1 (2 ^ i.2.1)) S fun i b V U =>
      U.Made ((moveText B C' K' ε' i.1 i.2.2 i.2.1 i.2.2).box b) (shorten i.2.1 (i.1 ^ C) V))

end QL.P03
