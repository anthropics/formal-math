/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Untold
public import QLStatement.P04.Text.Moduli
public import QLStatement.Base.Tie.Text.Chance
public import PaperDetails.P04.Reductions
public import QLStatement.Base.Model.Unreadable
public import PaperDetails.Common.GapSPP
public import QLStatement.P04.Par

/-! TRUSTED. Paper 4: the main theorems and their implementation, Regev's scheme, other moduli. -/

public section

namespace QL.P04.End

open Common BLPRS Real Reg09
open Euclid (successiveMinimum smoothingParameter minNormalizedDet)

/-! ## Theorems 1.2, 1.3, Lemma 2.5, Remarks 1.5, 7.16, Corollary 8.4, Proposition A.1

A `BitwiseOracleProgram` runs in time `u^(P.timeExponent)` times a polynomial in the lengths of the input and of a
query, for every oracle; it is told neither `u` nor the length of a query. A query is itself short: `k, m ≤ n^c` in
Theorems 1.2, 1.3 and Corollary 8.4, `k, m ≤ e^λ` in Remark 7.16, `m ≤ m_*` and `2^k ≤ 1/ε` in Proposition A.1. The
print has one number `C` for the approximation factor and the exponent of the time; here the exponent is
`P.timeExponent`, and `TimeAtMost` gives the form with one number. The assertions that read a text with random draws
are proved under `WithReals`. -/

namespace Numbers

variable (x : Numbers)

/-- `k, m, p, 1/α ≤ n^c` -/
@[expose] def Bounded (c : ℝ) : Prop :=
  x.k ≤ (x.n : ℝ) ^ c ∧ x.m ≤ (x.n : ℝ) ^ c ∧ x.p ≤ (x.n : ℝ) ^ c ∧ 1 / x.α ≤ (x.n : ℝ) ^ c

/-- A stateless oracle that accepts (`some true`) or rejects lists of `m` pairs in `ℤ_q^(kn) × ℤ_q`. -/
abbrev Test : Type := RandomFunction x.Asked fun _ => Bool

/-- The advantage on `LWE_(kn,m,q,α)` is at least `1/p`. -/
@[expose] def Good (𝒪 : x.Test) : Prop :=
  1 / (x.p : ℝ) ≤ |𝒪.signedAdvantage (lweRounded (x.k * x.n) x.m x.q x.α) (uniformLaw _)|

/-- A number of words that hold every query. -/
@[expose] def words : ℕ := (x.m + x.k * x.n + x.q.size + 2) ^ 3

/-- Given the numbers, a basis and `d`, in time polynomial in `u` and the lengths of the input and of a query, the
algorithm `P` returns `true` with probability at least `r₁` if `yes` holds, for every stateless oracle, and `false` with
probability at least `r₂` if `no` holds and the oracle has advantage at least `1/p`. -/
@[expose] def Decides (P : BitwiseOracleProgram) (u : ℝ) (yes no : Submodule ℤ (EuclideanSpace ℝ (Fin x.n)) → ℝ → Prop)
    (r₁ r₂ : ℝ) : Prop :=
  ∀ (𝒪 : x.Test) (B : RatMatrix x.n x.n) (d : ℚ),
    HasIndependentColumns B → 0 < d → P.Runs u (x.data, B, d) x.words 𝒪.spec fun μ : PMF (Option Bool) =>
    (yes (latticeOf B) d → r₁ ≤ μ.prob {o | o = some true}) ∧
      (no (latticeOf B) d → x.Good 𝒪 → r₂ ≤ μ.prob {o | o = some false})

/-- Given the numbers, a basis and `d`, `P` executes the text `t`. -/
@[expose] def Follows (P : BitwiseOracleProgram) (t : RatMatrix x.n x.n → ℚ → Alg x.Sig Bool) : Prop :=
  ∀ B d, HasIndependentColumns B → 0 < d → P.Executes (x.data, B, d) x.words (fun _ => 8) (t B d)

/-- With the oracle `𝒪`, the output of `P` has the law of the output of the algorithm `t`, whose calls are answered
with `allowed` laws; `t` then makes at most `N` calls and rounds of loops. -/
@[expose] def InPlaceOf (P : BitwiseOracleProgram) (u : ℝ) (B : RatMatrix x.n x.n) (d : ℚ) (𝒪 : x.Test)
    {S : QL.Interface} (t : Alg S Bool) (allowed : ∀ q, PMF (S.Answer q) → Prop) (N : ℕ) : Prop :=
  ∃ K, AnsweredAs t K allowed ∧ AtMost t (.fresh K) N ∧ P.Runs u (x.data, B, d) x.words 𝒪.spec
    fun μ : PMF (Option Bool) => ∀ b, μ.prob {o | o = some b} = t.chance (.fresh K) {b}

/-- `√(kn) T₀ (T₀/α)^(1/k)` -/
@[expose] noncomputable def factor (T₀ : ℝ) : ℝ := √(x.k * x.n) * T₀ * (T₀ / x.α) ^ (1 / x.k : ℝ)

/-- `P` stands in place of Algorithm 6.2; the laws `pick` of the choices do not depend on the oracle. -/
@[expose] def InPlaceOfFine (h : x.Basic) (P : BitwiseOracleProgram) (u : ℝ) (lg : ℕ) (sharp : Bool := false) : Prop :=
  let R := x.par h lg sharp
  ∀ B d, HasIndependentColumns B → 0 < d → ∃ (ch : Choices ℚ x.n) (pick : _), ch.Fine ∧
    ∀ 𝒪, x.InPlaceOf P u B d 𝒪 (P04.fine (P := R) B.transpose d) (R.Approximates (R.oracle 𝒪) ch pick) (2 ^ lg)

/-- `P` stands in place of Algorithm 7.14; the laws `pick` of the choices and `third` of step 3 of Algorithm 7.11 do not
depend on the oracle. -/
@[expose]
def InPlaceOfCoarse (h : x.Basic) (P : BitwiseOracleProgram) (u : ℝ) (lg : ℕ) (sharp : Bool := false) : Prop :=
  let R := x.par h lg sharp
  ∀ B d, HasIndependentColumns B → 0 < d → ∃ (ch : Choices ℚ x.n) (pick : _) (third : _), ch.Coarse R 0.8 R.eps ∧
    ∀ 𝒪, x.InPlaceOf P u B d 𝒪 (coarseText (P := R) B.transpose d) (R.ApproximatesRung (R.oracle 𝒪) ch pick third)
      (2 ^ lg)

/-- If (Large rank) holds, `γ` is at most the factor of Theorem 1.3, (a) and (b) of Theorem 6.3 hold for `P`, and `P`
stands in place of Algorithm 6.2. -/
@[expose] def ByFine (h : x.Basic) (P : BitwiseOracleProgram) (u C T₀ : ℝ) (sharp : Bool := false) : Prop := ∀ lg,
  let R := x.par h lg sharp
  R.Fine → R.LargeRank → R.γ ≤ C * x.factor T₀ ∧
    x.Decides P u (fun L d => minNormalizedDet L ≤ d) (fun L d => R.γ * d < minNormalizedDet L) 0.9 0.9 ∧
    x.InPlaceOfFine h P u lg sharp

/-- If (Large rank) holds, `√n γ` is at most the factor of Theorem 1.2 (after Theorem 1.3), (a) and (b) of Theorem 7.15
hold for `P`, so does Remark 7.17 if Bost's question has a positive answer, and `P` stands in place of Algorithm
7.14. -/
@[expose] def ByCoarse (h : x.Basic) (P : BitwiseOracleProgram) (u C T₀ : ℝ) (sharp : Bool := false) : Prop := ∀ lg,
  let R := x.par h lg sharp
  R.Coarse → R.LargeRank → √x.n * R.γ ≤ C * √x.n * x.factor T₀ ∧
    x.Decides P u (fun L d => successiveMinimum L 1 ≤ d) (fun L d => R.γ * d < minNormalizedDet L) 0.9 0.8 ∧
    (BostMultiplicativity →
      x.Decides P u (fun L d => minNormalizedDet L ≤ d) (fun L d => R.γ * d < minNormalizedDet L) 0.9 0.8) ∧
    x.InPlaceOfCoarse h P u lg sharp

/-- `λ₁(L) ≤ d` or `λ₁(L) > C √k n T₀ (T₀/α)^(1/k) d` -/
@[expose] def DecidesMin (P : BitwiseOracleProgram) (u C T₀ : ℝ) : Prop :=
  x.Decides P u (fun L d => successiveMinimum L 1 ≤ d) (fun L d => C * √x.n * x.factor T₀ * d < successiveMinimum L 1)
    (2 / 3) (2 / 3)

/-- `nd_min(L) ≤ d` or `nd_min(L) > C √(kn) T₀ (T₀/α)^(1/k) d` -/
@[expose] def DecidesDet (P : BitwiseOracleProgram) (u C T₀ : ℝ) : Prop :=
  x.Decides P u (fun L d => minNormalizedDet L ≤ d) (fun L d => C * x.factor T₀ * d < minNormalizedDet L)
    (2 / 3) (2 / 3)

/-- `η_ε(L') ≤ s` or `η_ε(L') > 2 γ (10 (ln n + 2) + √(ln(1/ε))) s`, for all `0 < ε ≤ 1/2` -/
@[expose] def DecidesEta (P : BitwiseOracleProgram) (γ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ 𝒪 : x.Test, x.Good 𝒪 →
  let A := GapSPP x.n (2 * γ * (10 * (log x.n + 2) + √(log (1 / ε)))) ε
  ∀ y, A.IsInstance y → P.Runs (x.n ^ x.k) (x.data, y) x.words 𝒪.spec fun μ => 2 / 3 ≤ A.wins y μ

/-- Told `u` and given the numbers, a basis and `d > 0`, `P` decides between `yes` and `no` with every oracle whose
advantage is at least `1/p`. -/
@[expose] def DecidesTold (P : PolyOracleProgram) (u : ℕ)
    (yes no : Submodule ℤ (EuclideanSpace ℝ (Fin x.n)) → ℝ → Prop) : Prop :=
  ∀ (B : RatMatrix x.n x.n) (d : ℚ), HasIndependentColumns B → 0 < d → ∀ 𝒪 : x.Test, x.Good 𝒪 →
    P.Runs u (x.data, B, d) 𝒪.spec ⊤ ⊤ fun μ : PMF (Option Bool) =>
      (yes (latticeOf B) d → 2 / 3 ≤ μ.prob {some true}) ∧ (no (latticeOf B) d → 2 / 3 ≤ μ.prob {some false})

/-- Told `u` and given the numbers, `B` and `d`, `P` executes the text `t`. -/
abbrev ExecutesTold (P : PolyOracleProgram) (u : ℕ) (B : RatMatrix x.n x.n) (d : ℚ) (t : Alg x.Sig Bool) : Prop :=
  P.Executes u (x.data, B, d) (fun _ => 8) (t.bind fun b => .pure (some b))

/-- `λ` of Remark 7.16 for the first reduction. -/
@[expose] noncomputable def lamFine : ℝ := x.k * log (x.n * x.k * log (4 / x.α)) + log (x.m * x.p)

/-- `λ` of Remark 7.16 for the second reduction. -/
@[expose] noncomputable def lamCoarse : ℝ :=
  log (x.n * x.k * log (4 / x.α)) + x.k * log (logb 2 (4 * x.n * x.k / x.α)) + log (x.m * x.p)

end Numbers

variable [Draw.Reals] [HasApp (2 * π)]

section

variable (P : PolyOracleProgram) (c C : ℝ)

/-- No assumption. P04 Theorem 1.2, by a program that is told `n ⌈log₂ n⌉^k`. -/
@[expose] def ToldMain : Prop := ∀ (x : Numbers) (h : x.Basic), x.Bounded c →
  let u := x.n * Nat.clog 2 x.n ^ x.k
  (x.DecidesTold P u (fun L d => successiveMinimum L 1 ≤ d)
    fun L d => C * √x.n * x.factor (log x.n + √(x.k * log (log x.n))) * d < successiveMinimum L 1) ∧
  ∀ B d, HasIndependentColumns B → 0 < d → x.ExecutesTold P u B d (mainText false x h B d)

/-- No assumption. P04 Theorem 1.3, by a program that is told `n^k`. -/
@[expose] def ToldEasy : Prop := ∀ (x : Numbers) (h : x.Basic), x.Bounded c →
  (x.DecidesTold P (x.n ^ x.k) (fun L d => minNormalizedDet L ≤ d)
    fun L d => C * x.factor (log x.n + √(x.k * log x.n)) * d < minNormalizedDet L) ∧
  ∀ B d, HasIndependentColumns B → 0 < d → x.ExecutesTold P (x.n ^ x.k) B d (easyText false x h B d)

/-- No assumption. P04 Section 1.1 on the second reduction, by a program that is told `n ⌈log₂ n⌉^k` and executes the
text of Theorem 1.2. -/
@[expose] def ToldSecond : Prop := ∀ (x : Numbers) (h : x.Basic), x.Bounded c →
  let u := x.n * Nat.clog 2 x.n ^ x.k
  (x.DecidesTold P u (fun L d => successiveMinimum L 1 ≤ d)
    fun L d => C * x.factor (log x.n + √(x.k * log (log x.n))) * d < minNormalizedDet L) ∧
  ∀ B d, HasIndependentColumns B → 0 < d → x.ExecutesTold P u B d (mainText false x h B d)

/-- No assumption. P04 Corollary 8.4, by a program that is told `n^k`. -/
@[expose] def ToldSpp : Prop := ∀ (x : Numbers) (h : x.Basic), x.Bounded c →
  let γ := C * x.factor (log x.n + √(x.k * log x.n))
  (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → x.DecidesTold P (x.n ^ x.k) (fun L s => smoothingParameter ε L ≤ s) fun L s =>
    2 * γ * (10 * (log x.n + 2) + √(log (1 / ε))) * s < smoothingParameter ε L) ∧
  ∀ B (s : ℚ), HasIndependentColumns B → 0 < s → ∃ d : ℚ, 1 / (2 * γ * s) ≤ d ∧ d ≤ 2 / (3 * γ * s) ∧
    x.ExecutesTold P (x.n ^ x.k) B s (sppText x h B d)

end

section

variable (P : BitwiseOracleProgram) (c C : ℝ)

/-- No assumption. Oracles as in the theorems exist: for every `k ≥ 1` and all large `n` there are numbers with `c = 3`,
with (Large rank) for both reductions, and a test whose advantage is at least `1/p`. -/
@[expose] def TestsExist : Prop := ∀ k ≥ 1, ∀ᶠ n in Filter.atTop, ∃ (x : Numbers) (h : x.Basic), x.n = n ∧ x.k = k ∧
  x.Bounded 3 ∧ (x.fine h).LargeRank ∧ (x.coarse h).LargeRank ∧ ∃ 𝒪 : x.Test, x.Good 𝒪

/-- For the numbers in `K`, the time that `P` is allowed is at most `u^C` times the `C`-th power of the length of the
input. -/
@[expose] def TimeAtMost (K : Numbers → Prop) (u : Numbers → ℝ) : Prop := ∀ x : Numbers, x.Basic → K x →
  ∀ (y : RatMatrix x.n x.n × ℚ) (T : ℕ), u x ^ C * (bitSize (x.data, y) + 2) ^ C ≤ T →
    P.Allows (u x) (x.data, y) x.words T

/-- No assumption. P04 Theorem 1.2; with `sharp`, Remark 1.5. -/
@[expose] def ThmMain (sharp : Bool := false) : Prop := ∀ (x : Numbers) (h : x.Basic), x.Bounded c →
  let T₀ := lnLead sharp x.n + √(x.k * log (log x.n))
  x.DecidesMin P (x.n * log x.n ^ x.k) C T₀ ∧ x.Follows P (mainText sharp x h) ∧
    x.ByCoarse h P (x.n * log x.n ^ x.k) C T₀ sharp

/-- No assumption. P04 Theorem 1.3; with `sharp`, Remark 1.5. -/
@[expose] def ThmEasy (sharp : Bool := false) : Prop := ∀ (x : Numbers) (h : x.Basic), x.Bounded c →
  let T₀ := lnLead sharp x.n + √(x.k * log x.n)
  x.DecidesDet P (x.n ^ x.k) C T₀ ∧ x.Follows P (easyText sharp x h) ∧ x.ByFine h P (x.n ^ x.k) C T₀ sharp

/-- No assumption. P04 Remark 7.16 for Theorem 1.2. -/
@[expose] def GeneralMain : Prop := ∀ (x : Numbers) (h : x.Basic),
  x.DecidesMin P (exp x.lamCoarse) C (log x.n + √x.lamCoarse) ∧ x.Follows P (mainText false x h) ∧
    x.ByCoarse h P (exp x.lamCoarse) C (log x.n + √x.lamCoarse)

/-- No assumption. P04 Remark 7.16 for Theorem 1.3. -/
@[expose] def GeneralEasy : Prop := ∀ (x : Numbers) (h : x.Basic),
  x.DecidesDet P (exp x.lamFine) C (log x.n + √x.lamFine) ∧ x.Follows P (easyText false x h) ∧
    x.ByFine h P (exp x.lamFine) C (log x.n + √x.lamFine)

/-- No assumption. P04 Corollary 8.4; one algorithm for all `ε`. -/
@[expose] def CorSpp : Prop := ∀ (x : Numbers) (h : x.Basic), x.Bounded c →
  let γ := C * x.factor (log x.n + √(x.k * log x.n))
  (∀ B (s : ℚ), HasIndependentColumns B → 0 < s → P.Halts (x.n ^ x.k) (x.data, B, s) x.words ∧
    ∃ d : ℚ, 1 / (2 * γ * s) ≤ d ∧ d ≤ 2 / (3 * γ * s) ∧
      P.Executes (x.data, B, s) x.words (fun _ => 8) (sppText x h B d)) ∧ x.DecidesEta P γ

/-- No assumption. P04 Lemma 2.5: deterministic, in time `2^(c n) s^c` on a basis of `s` bits. -/
@[expose] def LemShort (P : Crypto.Prog Empty Empty) (c : ℕ) : Prop :=
  ∀ n ≥ 1, ∀ B : RatMatrix n n, HasIndependentColumns B →
  ExpTime P c n B ((SVP n 1.01).IsSolution B) ∧ BehavesOn ⊤ P B ((shortText B).Shown (.plain (ar := .empty)))

/-- No assumption. P04 Proposition A.1 for Theorem 6.3, in time polynomial in `m_*`, `1/ε` and the length of the
input. -/
@[expose]
def ImplementsFine : Prop := ∀ (x : Numbers) (h : x.Basic) (lg : ℕ), (x.par h lg).Fine → (x.par h lg).LargeRank →
  x.Decides P ((x.par h lg).ms + 2 ^ lg) (fun L d => minNormalizedDet L ≤ d)
    (fun L d => (x.par h lg).γ * d < minNormalizedDet L) 0.9 0.9 ∧
    (x.Follows P fun B d => fineHat (x.par h lg) x.a B.transpose d (x.bits B d)) ∧
    (∀ B d, HasIndependentColumns B → 0 < d → FineCount (x.par h lg) x.a B.transpose d (x.bits B d)) ∧
    x.InPlaceOfFine h P ((x.par h lg).ms + 2 ^ lg) lg

/-- No assumption. P04 Proposition A.1 for Theorem 7.15. -/
@[expose]
def ImplementsCoarse : Prop := ∀ (x : Numbers) (h : x.Basic) (lg : ℕ), (x.par h lg).Coarse → (x.par h lg).LargeRank →
  x.Decides P ((x.par h lg).ms + 2 ^ lg) (fun L d => successiveMinimum L 1 ≤ d)
    (fun L d => (x.par h lg).γ * d < minNormalizedDet L) 0.9 0.8 ∧
    (x.Follows P fun B d => coarseHat (x.par h lg) x.a B.transpose d (x.bits B d)) ∧
    (∀ B d, HasIndependentColumns B → 0 < d → CoarseCount (x.par h lg) x.a B.transpose d (x.bits B d)) ∧
    x.InPlaceOfCoarse h P ((x.par h lg).ms + 2 ^ lg) lg

end

/-! ## Regev's scheme (Definition 8.1) and Corollary 1.4 -/

/-- P04 Definition 8.1: Regev's scheme with the errors `Ψ̄_α`; the advantage of an adversary. -/
noncomputable abbrev advantage {n m q : ℕ} [NeZero q] (α : ℝ) : (View n m q → PMF Bool) → ℝ := cpaAdv (psiBar q α)

/-- The probability of a decryption error. -/
@[expose]
noncomputable def wrong (α : ℝ) (n m q : ℕ) [NeZero q] (μ : Bool) : ℝ := (roundTrip n m (psiBar q α) μ).prob {μ}ᶜ

/-- `α = 1/(8 ⌈log₂ n⌉ √m)` -/
@[expose] noncomputable def rate (n m : ℕ) : ℝ := 1 / (8 * Nat.clog 2 n * √m)

/-- No assumption. P04 Lemma 8.2. In (b), the adversary `𝒜` accepts if it answers `some true`, and `𝒪 pk` is the law of
the answer of the procedure. -/
@[expose]
def LemEnc : Prop := ∀ (k n q m : ℕ) [NeZero q], 1 ≤ k → 2 ≤ n → m = ⌈(k * n + 1) * logb 2 q⌉₊ + 2 * n → 8 * m ≤ q →
  (∀ μ, wrong (rate n m) (k * n) m q μ ≤ 2 * exp (-π * Nat.clog 2 n ^ 2)) ∧
  ∀ (p : ℝ) (𝒜 : RandomFunction (View (k * n) m q) fun _ => Bool), 1 ≤ p → p ≤ 2 ^ (n - 2) →
    1 / p ≤ advantage (rate n m) (fun x => (𝒜 x).map (· == some true)) →
      ∃ 𝒪 : RandomFunction (PublicKey (k * n) m q) fun _ => Bool,
        (∀ pk, (guessText pk).Distributed (.fresh (besideBits 𝒜)) (𝒪 pk)) ∧
        1 / (4 * p) ≤ |𝒪.signedAdvantage (lweRounded (k * n) m q (rate n m)) (uniformLaw _)|

/-- `P` runs in polynomial time on all bases, of all ranks, and all `d > 0`, whatever the oracle answers. -/
@[expose] def HaltsOnBases (P : PolyOracleProgram) : Prop :=
  ∀ n (y : RatMatrix n n × ℚ), HasIndependentColumns y.1 → 0 < y.2 → P.Halts 0 y

/-- The output of law `μ` answers GapSVP within `γ` on `y` with probability at least `2/3`. -/
@[expose] def GapAnswered {n : ℕ} (γ : ℝ) (y : RatMatrix n n × ℚ) (μ : PMF (Option Bool)) : Prop :=
  (successiveMinimum (latticeOf y.1) 1 ≤ y.2 → 2 / 3 ≤ μ.prob {some true}) ∧
    (γ * y.2 < successiveMinimum (latticeOf y.1) 1 → 2 / 3 ≤ μ.prob {some false})

/-- Without an oracle, `P` solves GapSVP in rank `n` within `γ`. -/
@[expose] def SolvesAlone (P : PolyOracleProgram) (n : ℕ) (γ : ℝ) : Prop :=
  ∀ y : RatMatrix n n × ℚ, HasIndependentColumns y.1 → 0 < y.2 → P.Returns 0 y (GapAnswered γ y)

/-- Given a basis in rank `n` and `d > 0`, `P` executes the text `T` with the oracle of Lemma 8.2 (b); it answers the
calls of the adversary by runs of its program `V`. -/
@[expose] def RunsBy (T : Texts) (P : PolyOracleProgram) (k n : ℕ) (c : ℝ) (V : Crypto.Prog Empty Empty)
    (t r : ℕ) : Prop :=
  ∃ states, Tabulates V states ∧ ∀ y : RatMatrix n n × ℚ, HasIndependentColumns y.1 → 0 < y.2 → ∃ text,
    EncText T k n c y text ∧ P.Executes (I := Empty) (O := fun _ => Unit) 0 y (fun _ => 0)
      (text.via (fun _ => 8) (callText V t r n states)).inl

/-- Security of the scheme in dimension `k(n) n` with modulus `2^n`. From the program `V` of a probabilistic
polynomial-time adversary, with the exponents `t` of its time and `r` of its random tape, `F V t r` is a
probabilistic polynomial-time algorithm. For `n ≥ n₀` it executes the text `T` (`RunsBy`), and it solves GapSVP in rank
`n` within `γ(n)` if the advantage is at least `n^(-c)`. -/
@[expose]
def Secure (T : Texts) (F : Crypto.Prog Empty Empty → ℕ → ℕ → PolyOracleProgram) (n₀ : ℕ) (k : ℕ → ℕ) (c : ℝ)
    (γ : ℕ → ℝ) : Prop :=
  ∀ (A : ∀ n, View (k n * n) (pairCount (k n) n) (2 ^ n) → PMF Bool) V t r,
    Cryptography.PPTBy V t r (ι := Σ n, View (k n * n) (pairCount (k n) n) (2 ^ n))
      (fun p => (unary p.1, p.2)) (fun p => A p.1 p.2) →
    HaltsOnBases (F V t r) ∧ ∀ n ≥ n₀, RunsBy T (F V t r) (k n) n c V t r ∧
      ((n : ℝ) ^ (-c) ≤ advantage (rate n (pairCount (k n) n)) (A n) → SolvesAlone (F V t r) n (γ n))

/-- The same as a reduction. The adversary is a stateless oracle, which accepts if it answers `some true`. The oracle
algorithm `P` runs in polynomial time; for `n ≥ n₀` it executes the text, and it solves GapSVP in rank `n` within `γ(n)`
with every adversary whose advantage is at least `n^(-c)`. -/
@[expose] def SecureBox (T : Texts) (P : PolyOracleProgram) (n₀ : ℕ) (k : ℕ → ℕ) (c : ℝ) (γ : ℕ → ℝ) : Prop :=
  HaltsOnBases P ∧ ∀ n ≥ n₀, (∀ y : RatMatrix n n × ℚ, HasIndependentColumns y.1 → 0 < y.2 →
      ∃ text, EncText T (k n) n c y text ∧ P.Executes 0 y (fun _ => 8) text) ∧
    ∀ 𝒜 : RandomFunction (View (k n * n) (pairCount (k n) n) (2 ^ n)) fun _ => Bool,
      (n : ℝ) ^ (-c) ≤ advantage (rate n (pairCount (k n) n)) (fun x => (𝒜 x).map (· == some true)) →
        ∀ y : RatMatrix n n × ℚ, HasIndependentColumns y.1 → 0 < y.2 → P.Runs 0 y 𝒜.spec ⊤ ⊤ (GapAnswered (γ n) y)

/-- No assumption. P04 Table 1.1, the row for Corollary 1.4 (a). -/
@[expose] def TableFixed (P : PolyOracleProgram) (n₀ k : ℕ) (c C : ℝ) : Prop :=
  SecureBox (mainText false) P n₀ (fun _ => k) c fun n => C * n ^ (1 + 1 / k : ℝ) * log n ^ (1 + 2 / k : ℝ)

/-- No assumption. P04 Table 1.1, the row for Corollary 1.4 (b); with `sharp`, Remark 1.5. -/
@[expose] def TableGrowing (P : PolyOracleProgram) (n₀ c₀ : ℕ) (c C : ℝ) (sharp : Bool := false) : Prop :=
  SecureBox (mainText sharp) P n₀ (growing c₀) c fun n => C * n * log n ^ ((bif sharp then 1 else 3 / 2) + 1 / c₀ : ℝ)

section
variable (T : Texts) (F : Crypto.Prog Empty Empty → ℕ → ℕ → PolyOracleProgram) (n₀ : ℕ)

/-- No assumption. P04 Corollary 1.4 (a). -/
@[expose] def CorEncFixed (k : ℕ) (c C : ℝ) : Prop :=
  Secure T F n₀ (fun _ => k) c fun n => C * n ^ (1 + 1 / k : ℝ) * log n ^ (1 + 2 / k : ℝ)

/-- No assumption. P04 Corollary 1.4 (b); with `sharp`, Remark 1.5. -/
@[expose] def CorEncGrowing (c₀ : ℕ) (c C : ℝ) (sharp : Bool := false) : Prop :=
  Secure T F n₀ (growing c₀) c fun n => C * n * log n ^ ((bif sharp then 1 else 3 / 2) + 1 / c₀ : ℝ)

end

/-- No assumption. P04, after Corollary 1.4: for large `n`, the probability of a decryption error is at most
`2 exp (-π ⌈log₂ n⌉²)`; the abstract: it is negligible. Proved for the numbers `k` of both parts. -/
@[expose] def Correct (k : ℕ → ℕ) : Prop :=
  let err n := wrong (rate n (pairCount (k n) n)) (k n * n) (pairCount (k n) n) (2 ^ n)
  (∀ᶠ n in Filter.atTop, ∀ μ, err n μ ≤ 2 * exp (-π * Nat.clog 2 n ^ 2)) ∧ ∀ μ, Crypto.Negligible (err · μ)

/-! ## Lemma A.5 and Corollary 8.3 -/

/-- No assumption. P04 Lemma A.5, in time polynomial in `t` and the length of the list `R`; `n` entries are put out. The
law `ν` of the output of the computation with real numbers has mass one. -/
@[expose] def LemMaps (P : PolyOracleProgram) : Prop :=
  P.Untold ∧ ∀ (t n : ℕ) (R : RProg), 1 ≤ t → R.Above 1 → n ≤ leafCount R →
  (P.Returns t (t, R, n) fun μ : PMF (Option (RAns (R, n))) =>
    ∃ ν, realSpec (R, n) = {ν} ∧ ν none = 0 ∧ ∀ B, |μ.prob B - ν.prob B| ≤ 1 / 2 ^ t) ∧
  P.Executes (I := Empty) (O := fun _ => Unit) t (t, R, n) (fun _ => 0) (simReal t (R, n)).inl

/-- From the program `U` that computes `q'`, `m'` and `b = β²` from `1^n` (exponent `s` of its time), `F U s` is an
oracle machine that runs in polynomial time in all ranks. In the ranks `n ≥ n₀` at which the conditions hold, it
executes the text, and it solves GapSVP within `γ(n)` with every oracle whose advantage is at least `n^(-c')`. -/
@[expose] def ModuliBox (F : Crypto.Prog Empty Empty → ℕ → PolyOracleProgram) (c c' : ℝ) (c₀ n₀ : ℕ) (γ : ℕ → ℝ) :
    Prop :=
  ∀ (q m : ℕ → ℕ) [∀ n, NeZero (q n)] (b : ℕ → ℚ) U s, FPBy U s unary (fun n => (q n, m n, b n)) →
    HaltsOnBases (F U s) ∧ ∀ n ≥ n₀, Admissible c c' c₀ n (q n) (m n) (b n) →
      (∀ y : RatMatrix n n × ℚ, HasIndependentColumns y.1 → 0 < y.2 →
        ∃ text, ModuliText c c' c₀ n (q n) (m n) (b n) y text ∧ (F U s).Executes 0 y (fun _ => 8) text) ∧
      ∀ 𝒪 : RandomFunction (Samples (ZMod (q n)) (ZMod (q n)) (m n) (dim c₀ n)) fun _ => Bool,
        (n : ℝ) ^ (-c') ≤ |𝒪.signedAdvantage (lweRounded (dim c₀ n) (m n) (q n) √(b n)) (uniformLaw _)| →
        ∀ y : RatMatrix n n × ℚ, HasIndependentColumns y.1 → 0 < y.2 →
          (F U s).Runs 0 y 𝒪.spec ⊤ ⊤ (GapAnswered (γ n) y)

/-- No assumption. P04 Corollary 8.3. Numbers and oracles as in the hypotheses exist for `c = 2`, `c' = 3`
(`moduliExist`). -/
@[expose] def CorModuli (F : Crypto.Prog Empty Empty → ℕ → PolyOracleProgram) (c c' : ℝ) (c₀ n₀ : ℕ) (C : ℝ) : Prop :=
  ModuliBox F c c' c₀ n₀ fun n => C * n * log n ^ (3 / 2 + (1 + c) / c₀ : ℝ)

end QL.P04.End
