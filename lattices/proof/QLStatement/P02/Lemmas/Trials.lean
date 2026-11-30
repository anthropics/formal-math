/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Model.Crypto
public import QLStatement.P02.Lemmas.Notions
public import QLStatement.Base.Tie.Run.Letters
public import QLStatement.Base.Tie.Text.Calls
public import QLStatement.Base.Tie.Text.Expected

/-! TRUSTED. Paper 2: Theorems 6.6 and 8.3 for any trials. Nothing is assumed. -/

public section

namespace QL.P02

open Common Euclid Matrix MeasureTheory Real Submodule
open scoped InnerProductSpace

variable {n : ℕ}

/-- The four cases of step 2 of Algorithm 6.4, for every choice of the column of `R̂`, of the column of `B` outside
`span 𝒮` and of the linearly independent vectors of `𝒮`. -/
inductive PassCase (κ : ℚ) (B : List (QVec n)) (i : ℕ) (o : List (QOut n)) : (List (QVec n) × ℕ) ⊕ Answer n → Prop
  | column {j} : κ / 4 ≤ (meanQ o).trace → (∀ l, meanQ o l l ≤ meanQ o j j) →
      PassCase κ B i o (.inr (some (.inr ((meanQ o).col j))))
  | outside {u} : (meanQ o).trace < κ / 4 → u ∈ B → u ∉ listSpan ℚ (listQ o) →
      PassCase κ B i o (.inr (some (.inr (u - projL (listQ o) *ᵥ u))))
  | list : (meanQ o).trace < κ / 4 → (∀ u ∈ B, u ∈ listSpan ℚ (listQ o)) → i = 0 →
      PassCase κ B i o (.inr (some (.inl (listQ o))))
  | next {U} : (meanQ o).trace < κ / 4 → (∀ u ∈ B, u ∈ listSpan ℚ (listQ o)) → i ≠ 0 → Indep U → U ⊆ listQ o →
      U.length = Module.finrank ℝ (spanL (listQ o)) → PassCase κ B i o (.inl (lll (basisFrom B U), i - 1))

namespace End

/-- Step 2 of Algorithm 6.4 leads from `x = (B, i)` to `y`, with outputs `o` of the runs that are `good`. -/
@[expose] def StepTwo (J : ℕ) (b κ s₀ : ℚ) (good : List (QVec n) → ℚ → List (QOut n) → Prop) (x : List (QVec n) × ℕ)
    (y : (List (QVec n) × ℕ) ⊕ Answer n) : Prop :=
  ∃ o, (runTrials J x.1 (2 ^ x.2 * s₀)).Out (trialAns b) o ∧ good x.1 (2 ^ x.2 * s₀) o ∧ PassCase κ x.1 x.2 o y

/-! ## Theorems 6.6 and 8.3

The trials are the oracle of the program, which reads each output bit by bit. Its time is polynomial in the sum `s` of
`n`, `K`, `1/κ` (and `b P η̂`), the length of the input `x` and the length of the longest output; it is told none of
these but the length of `x` (`BitwiseOracleProgram.Converses`). The number `c` is a polynomial in the size of `x`. -/

/-- Each run of a trial is a query; no answer counts as the output `(0, none)`. -/
@[expose] def askTrials {γ : Type} (t : Alg (trialSig n) γ) : Alg (askSig (List (QVec n) × ℚ) fun _ => QOut n) γ :=
  t.subst (S := trialSig n) fun q => (Alg.ask (S := askSig _ fun _ => QOut n) q).bind fun o => .pure (o.getD (0, none))

/-- Arbitrary procedures: on the pairs of size at most `c`, outputs of the form of Theorem 6.6. -/
@[expose] def Procedures (n : ℕ) (b : ℚ) (c : ℕ) : Search (List (QVec n) × ℚ) fun _ => QOut n :=
  ⟨fun q => TrialPair b q.1 q.2 ∧ leafCount q ≤ c, trialAns b⟩

/-- The two sentences of the theorems. -/
structure OverTrials {α γ : Type} [Enc α] [Enc γ] (Pr : BitwiseOracleProgram) (s : ℕ) (x : α)
    (t : Alg (trialSig n) γ) (b : ℚ)
    (c Q : ℕ) (trial : List (QVec n) → ℚ → Measure (TrialOut n) → Prop) (good : γ → Prop) : Prop where
  /-- the first sentence for the text `t`, whatever the sizes of the outputs are -/
  likely : ∀ T : List (QVec n) × ℚ → PMF (QOut n), (∀ B s, TrialPair b B s → trial B s (realLaw (T (B, s)))) →
    1 - 2⁻¹ ^ (n + 2) ≤ t.chance (.fresh T) {y | good y}
  /-- the number of runs and the sizes of the pairs in the second sentence -/
  calls : t.CallsAtMost (trialAns b) Q fun q => TrialPair b q.1 q.2 ∧ leafCount q ≤ c
  finds : ∀ T : List (QVec n) × ℚ → PMF (QOut n), (∀ B s, TrialPair b B s → trial B s (realLaw (T (B, s)))) →
    Pr.Finds x (fun q => {μ | leafCount q ≤ c → μ = (T q).map some}) (1 - 2⁻¹ ^ (n + 2)) good
  text : Pr.Converses s x ((Procedures n b c).spec 1) (askTrials t)
  any : Pr.Finds x ((Procedures n b c).spec 1) 1 fun _ : γ => True
  /-- such procedures exist -/
  exist : (Procedures n b c).Total

/-- No assumption. P02 Theorem 6.6. -/
@[expose] def FiltrationFromTrials (Pr : BitwiseOracleProgram) (c : ℕ) : Prop :=
  ∀ (n : ℕ) (ε : ℝ) (b P κ K η : ℚ) (B : List (QVec n)), TrialParams n ε b P κ K → integerSmoothing ε ≤ η →
    η ≤ 2 * integerSmoothing ε → Indep B → B.length = n → let x := (B, b, P, κ, K, η); let s := n + ⌈K⌉₊ + ⌈1 / κ⌉₊
    OverTrials Pr s x (fromTrials b P κ K η B) b (Cryptography.polyIn c x) (s ^ c) (IsTrial ε b P κ K)
      fun v => ApproxSmooth ε (latL B) (8 * b * P) (fam v)

/-- No assumption. P02 Theorem 8.3, for `n = k + 1`. -/
@[expose] def ClosestFromTrials (Pr : BitwiseOracleProgram) (c : ℕ) : Prop :=
  ∀ (k : ℕ) (ε : ℝ) (b P κ K η : ℚ) (B : List (QVec k)) (t : QVec k), TrialParams (k + 1) ε b P κ K →
    integerSmoothing ε ≤ η → η ≤ 2 * integerSmoothing ε → Indep B → B.length = k →
    let x := (B, t, b, P, κ, K, η); let s := k + 1 + ⌈K⌉₊ + ⌈1 / κ⌉₊ + ⌈b * P * η⌉₊
    OverTrials Pr s x (closest b P κ K η B t) b (Cryptography.polyIn c x) (s ^ c)
      (fun B s μ => IsTrial ε b P κ K B s μ ∧ Spread ε P κ B s μ)
      fun v => toSpace v ∈ latL B ∧ ∀ y ∈ latL B,
        ‖toSpace v - toSpace t‖ ≤ 20 * b * P * integerSmoothing ε * ‖y - toSpace t‖

end End

end QL.P02
