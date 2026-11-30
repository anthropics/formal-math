/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Lemmas.Ideal
public import QLStatement.P02.PartOne
public import QLStatement.P02.Text.Given
public import QLStatement.Base.Model.Crypto
public import QLStatement.Base.Math.Coupling

/-! TRUSTED. Paper 2, Appendix A: sampling with random bits, and the trials of Part 1 with random bits. -/

public section

namespace QL.P02.End

open Common Euclid Real

/-- Told `u` and given `x`, `P` executes `t`, which uses random bits only, halts in polynomial time on every run, and
has an output whose law satisfies `Φ`. -/
@[expose] def Samples {α γ : Type} [Enc α] [Enc γ] (P : PolyOracleProgram) (u : ℕ) (x : α) (t : Alg coinSig γ)
    (Φ : PMF γ → Prop) :
    Prop :=
  P.Executes (I := Empty) (O := fun _ => Unit) u x (fun _ => 0) (t.inl.bind fun y => .pure (some y)) ∧
    P.Returns u x fun μ => ∃ ν, μ = ν.map some ∧ Φ ν

/-- No assumption. P02 Lemma A.2 (a); P03 Lemma 1.8 (a). `p` is told, and `sq = s²`. -/
@[expose] def SamplesCoset (P : PolyOracleProgram) : Prop := ∃ _ : Draw.Reals,
  ∀ (m p : ℕ) (B : List (QVec m)) (c : QVec m) (sq : ℚ), 8 ≤ p → Indep B → toSpace c ∈ spanL B → 0 < sq →
    maxGramSchmidtNorm (fam B) * √(log (2 * B.length + 4) / π) ≤ √sq →
      Samples P p (B, c, sq) (Draw.klein B sq c p) fun ν =>
      (∀ y ∈ ν.support, toSpace y - toSpace c ∈ latL B) ∧
        (ν.map toSpace).totalVariation (cosetLaw (latL B) √sq (toSpace c)) ≤ 2⁻¹ ^ p

/-- No assumption. P02 Lemma A.2 (b); P03 Lemma 1.8 (b). `p` is told. -/
@[expose] def SamplesNormal (P : PolyOracleProgram) : Prop := ∃ _ : ∀ x : ℚ, HasApp (Draw.cdf x),
  ∀ p : ℕ, 8 ≤ p → Samples P p p (Draw.cont p) fun ν => (∀ y ∈ ν.support, |y| ≤ p ∧ ∃ (a : ℤ) (e : ℕ), y = a / 2 ^ e) ∧
    (gaussianMeasure ℝ 1).Coupled (fun (x : ℝ) (y : ℚ) => |x - y| ≤ 2⁻¹ ^ p) ν.toMeasure (2⁻¹ ^ p)

/-! ## Proposition A.4

The programs are given the numbers and the pair `(B, s)`; the time is polynomial in the number `u`, which is not told,
and the length of the input, for every oracle. -/

/-- Given `a` and the pair `(B, s)`, `A` executes `t`, which uses random bits and returns a rational
matrix. With a `good` oracle it is a trial with parameters `(κ, 2 K)` that satisfies (Differences) if `diff` holds. -/
@[expose] def RunsTrial {α I : Type} {O : I → Type} [Enc α] [Enc I] [∀ x, Enc (O x)] {n : ℕ} (A : PolyOracleProgram)
    (u : ℕ) (a : α) (bd : ℕ) (t : (trialSig n).Query → Alg (Ask I O) (QOut n))
    (good : RandomFunction I O → Prop) (ε : ℝ) (b P : ℚ) (κ K : ℝ) (B : List (QVec n)) (s : ℚ) (diff : Prop) : Prop :=
  A.Untold ∧ A.Executes u (a, B, s) (fun _ => bd) ((t (B, s)).bind fun o => .pure (some o)) ∧ A.Halts u (a, B, s) ∧
    ∀ 𝒪, good 𝒪 → A.Runs u (a, B, s) 𝒪.spec ⊤ ⊤ fun μ => ∃ ν : PMF (QOut n), μ = ν.map some ∧
      IsTrial ε b P κ (2 * K) B s (realLaw ν) ∧ (diff → Spread ε P κ B s (realLaw ν))

/-- No assumption. P02 Proposition A.4 for the trial of Proposition 7.2; `βsq = β²`. -/
@[expose] def SisCoins (A : PolyOracleProgram) : Prop := ∃ (_ : Reals) (_ : Draw.Reals),
  ∀ (n m q : ℕ) [NeZero q] (βsq δ b P η : ℚ) (ε : ℝ), Params n m √βsq ε δ b P η → Drawable n b q →
    ∀ B s, TrialPair b B s → RunsTrial A m (n, m, q, βsq, b, η, δ) (sisBd m ⌊βsq⌋₊)
      (combTrial (q := fun _ : Fin m => q) 1 (sisText ⌊βsq⌋₊) δ b η 1 0) (δ ≤ ·.success (SIS n m q √βsq) (uniformLaw _))
      ε b P (0.4 * δ) (trialBound cT n m δ (ups η 1 B s)) B s False

/-- No assumption. P02 Proposition A.4 for the trial of Lemma 8.5. -/
@[expose] def UnitCoins (A : PolyOracleProgram) : Prop := ∃ (_ : Reals) (_ : Draw.Reals),
  ∀ (n m q : ℕ) [NeZero m] [NeZero q] (βsq δ b P η : ℚ) (ε : ℝ), let δ₀ : ℚ := δ / (2 * m * ⌊√βsq⌋)
    Params n m √βsq ε δ₀ b P η → Drawable n b q →
    ∀ B s, TrialPair b B s → RunsTrial A m (n, m, q, βsq, b, η, δ) (sisBd m ⌊βsq⌋₊)
      (combTrial (q := fun _ : Fin m => q) 1 (unitText ⌊βsq⌋₊) δ₀ b η 1 (n + 2))
      (δ ≤ ·.success (SIS n m q √βsq) (uniformLaw _)) ε b P (0.4 * δ₀) (trialBound cT n m δ₀ (ups η 1 B s)) B s True

/-- No assumption. P02 Proposition A.4 for the trial of Proposition 10.10; `N = 2^a`. The program is not given the prime
`p` and computes it first. -/
@[expose] def ModuleCoins (A : PolyOracleProgram) : Prop := ∃ (_ : Reals) (_ : Draw.Reals),
  ∀ (a d m p q : ℕ) [NeZero q] (βsq δ b P η : ℚ) (ε : ℝ), let n := 2 ^ a * d
    MsisNumbers a d m p q √βsq δ ε b P η → Drawable n b q → ∀ B s, TrialPair b B s →
    IsMod (xMatrix (2 ^ a) n) (latL B) → RunsTrial A m (2 ^ a, d, m, q, βsq, b, η, δ) (msisBd (2 ^ a) m ⌊βsq⌋₊)
      (fun x => withPrime q fun p' => mtrialCoins (2 ^ a) d m p' q ⌊βsq⌋₊ δ b η x)
      (δ ≤ ·.success (ModuleSIS (2 ^ a) d m q √βsq) (uniformLaw _)) ε b P (0.4 * δ)
      ((2 ^ a : ℕ) * trialBound cT n m δ (ups η 1 B s)) B s False

/-- The oracle `𝒪` gives the parts of a combining procedure; `l` bounds their number and the sizes of the answers. -/
@[expose] def GivesCombining {n m : ℕ} {q : Fin m → ℕ} [∀ j, NeZero (q j)] (r : Fin m → ℚ) (h ϱ : ℝ) (rs δ₀ : ℚ) (l : ℕ)
    (𝒪 : RandomFunction (Stage n q) fun _ => Move m) : Prop :=
  ∃ K, (∀ a, IdealLaw (fun x => (𝒪 x).map (clip l)) (givenText l a) (K a)) ∧ CombiningLaw r h ϱ rs δ₀ K

/-- No assumption. P02 Proposition A.4 for the trial of Proposition 11.5, over any combining procedure. -/
@[expose] def CombiningCoins (A : PolyOracleProgram) : Prop := ∃ (_ : Reals) (_ : Draw.Reals),
  ∀ (n m l : ℕ) (q : Fin m → ℕ) [∀ j, NeZero (q j)] (r : Fin m → ℚ) (h ϱ ε : ℝ) (δ₀ b P η rs : ℚ),
    Params n m h ε δ₀ b P η → Drawable n b ϱ → 0 < rs → (∀ j, ϱ ≤ q j * r j ∧ rs ≤ r j ∧ r j ≤ 1) →
    ∀ (B : List (QVec n)) s, TrialPair b B s → RunsTrial A (m + l) (n, m, l, q, r, b, η, δ₀, rs) l
      (givenTrial (q := q) r δ₀ b η rs l) (GivesCombining r h ϱ rs δ₀ l)
      ε b P (0.4 * δ₀) (trialBound cT n m δ₀ (ups η rs B s)) B s True

/-- No assumption. P02, after Proposition 11.5. The numbers `b ≤ 2 h √n`, `P ≤ 2` and `η̂` are given, as in Theorems 6.6
and 8.3; the time is polynomial in `m̄`, `l`, `1/δ₀` (and `b P η̂`) and the length of the input. -/
@[expose] def FromCombining (C : ℕ) (A₁ A₂ : PolyOracleProgram) : Prop := A₁.Untold ∧ ∃ (_ : Reals) (_ : Draw.Reals),
  ∀ (k m l : ℕ) (q : Fin m → ℕ) [∀ j, NeZero (q j)] (r : Fin m → ℚ) (h ϱ ε : ℝ) (δ₀ b P η rs : ℚ)
    (𝒪 : RandomFunction (Stage (k + 1) q) fun _ => Move m),
    let n := k + 1
    let u := m + l + ⌈1 / δ₀⌉₊
    let a := (n, m, l, q, r, b, P, η, δ₀, rs)
    GivesCombining r h ϱ rs δ₀ l 𝒪 → C * h * √(n * logb 2 n) ≤ ϱ → Params n m h ε δ₀ b P η → b ≤ 2 * h * √n → P ≤ 2 →
    (∀ B : RatMatrix n n, Common.HasIndependentColumns B →
      A₁.ExecutesOn u (a, B) (fun _ => l) 𝒪.spec (givenMinima r δ₀ b P η rs l B) ∧
      A₁.Runs u (a, B) 𝒪.spec ⊤ ⊤ fun μ => 1 - 2⁻¹ ^ (n + 2) ≤ (SmoothingFiltration n ε (C * h * √n)).wins B μ) ∧
    (∀ x : RatMatrix k k × QVec k, Common.HasIndependentColumns x.1 →
      A₂.ExecutesOn (u + ⌈b * P * η⌉₊) (a, x) (fun _ => l) 𝒪.spec (givenClosest r δ₀ b P η rs l x)) ∧
    FindsClosest A₂ (u + ⌈b * P * η⌉₊) a 𝒪 k (C * h * √n * integerSmoothing ε) (2⁻¹ ^ (n + 2))

end QL.P02.End
