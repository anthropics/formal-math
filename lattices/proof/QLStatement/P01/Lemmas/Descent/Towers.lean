/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Guest.Desk
public import QLStatement.P01.Lemmas.Descent.Messages

/-! TRUSTED. Paper 1, Lemma 23.6 and Remark 23.8 on the machine: rank-two algorithms as subprograms. The bits of a
query are those of its string (`bitSize`; for Definition C.2 see `bitLength_strings_calls`). Nothing is assumed. -/

public section

namespace QL.Part3

open Crypto Common ModuleLattices _root_.QL.RankTwo Approx Real
open scoped ENNReal NNReal

variable [Facts] [Apps]

section
variable (F : Prog (Adjoin (Adjoin Empty)) Empty) (cs : ℕ)

omit [Facts] [Apps] in
/-- Given `x`, the program `F` returns `good` outputs for every sampling oracle, calls it on instances of dimension at
most `D` and of at most `B` bits, and takes at most `T` steps on average if it is Gaussian. -/
@[expose] def SolvesBySamples {α β : Type} [Enc α] [Enc β] (x : α) (good : β → Prop) (D B : ℕ) (T : ℝ≥0∞) : Prop :=
  SolvesByLetters F x (samplers cs) (gaussians cs) (bitSize · ^ cs)
    (fun I => I.Valid ∧ 1 ≤ I.D ∧ I.D ≤ D ∧ bitSize I ≤ B) good T

/-- A rank-two algorithm over `𝓞_N`, `N = 2^k` (Definition 17.7), on the inputs of at most `β'` bits. -/
@[expose] def SolvesPlanes (k β' D B : ℕ) (T : ℝ≥0∞) : Prop :=
  ∀ q : Query (EN k), bitSize q ≤ β' → SolvesBySamples F cs q (q.Correct (a0 (2 ^ k))) D B T

variable (C : ℕ)

/-- Proof of Lemma 23.6, Step 1 (i) to (iii): RankTwo_N, `N = 2^(k + 1)`, with a rank-two oracle in place of
RankTwo_(N/2). -/
@[expose] def PlaneStep : Prop :=
  ∀ k (q : Query (EN (k + 1))) β', bitSize q ≤ β' → let M := 2 * 2 ^ (k + 1)
    Consults F cs (a0 (2 ^ k)) q (step k q) (q.Correct (a0 (2 ^ (k + 1)))) (M ^ C) ((M * β') ^ C) (M ^ C) ((M * β') ^ C)

/-- Proof of Lemma 23.6, Step 1, last part: RankTwo_1 calls no oracle. That the bound holds in every run is
`AnswersAtOnce`. -/
@[expose] def PlaneBase : Prop :=
  ∀ (q : Query (EN 0)) β', bitSize q ≤ β' → Samples F cs q (base q) (q.Correct (a0 (2 ^ 0))) 0 0 (β' ^ C)

end

section
variable (H : (G B : Prog (Adjoin (Adjoin Empty)) Empty) → Prog (Adjoin (Adjoin Empty)) Empty)
  (F₀ F : Prog (Adjoin (Adjoin Empty)) Empty) (cs : ℕ)

omit [Facts] [Apps] in
/-- RankTwo_N, `N = 2^k`, as a tower of programs: `F` makes the step, and the host `H` answers its calls by runs of
RankTwo_(N/2). -/
@[expose] def planeTower : ℕ → Prog (Adjoin (Adjoin Empty)) Empty
  | 0 => F₀
  | k + 1 => H F (planeTower k)

/-- The least number `𝗍_N(β')` of steps. -/
@[expose] noncomputable def towerTime (k β' : ℕ) : ℝ≥0∞ :=
  ⨅ (T : ℝ≥0) (_ : ∃ D B, SolvesPlanes (planeTower H F₀ F k) cs k β' D B T), T

/-- LEMMA 23.6, (23.2), for `N = 2^(k + 1)` and with `M = 2N`, of the algorithms of Construction 23.4, one for each `N`.
The time of the one program of Proposition 23.5 comes from the same recurrence. -/
@[expose] def TowerTimes : Prop :=
  ∃ c c' : ℕ, ∀ k (β' : ℕ), let M := 2 * 2 ^ (k + 1)
    towerTime H F₀ F cs (k + 1) β' ≤ (M * β') ^ c * (1 + towerTime H F₀ F cs k (M ^ c)) ∧
      towerTime H F₀ F cs (k + 1) β' ≤ .ofReal (2 ^ (c' * log M ^ 2)) * β' ^ c

/-- Proof of Lemma 23.6, Steps 2 and 3: the outputs, calls and steps of these programs are as in Proposition 23.5, for
the number `a0 N` and with `M = 2N`. -/
@[expose] def TowerAnswers : Prop :=
  ∃ c : ℕ, ∀ k (β' : ℕ), let M := 2 * 2 ^ k
    SolvesPlanes (planeTower H F₀ F k) cs k β' (M ^ c) ((M * β') ^ c) (.ofReal (2 ^ (c * log M ^ 2)) * β' ^ c)

/-- REMARK 23.8 for Theorem 14.1: the calls of `F` are answered by ANY rank-two algorithm `B`. The length of the output
is bounded as in Proposition D.4 (a). -/
@[expose] def FasterApprox (C₀ C : ℕ) : Prop :=
  ∀ B k δ (U : LatData (EN k) (Fin δ)) (η : ℚ) β (t : ℝ≥0), 2 ≤ δ → 0 < η → η ≤ 1 → bits (U, η) ≤ β → 1 ≤ t →
    let m := mStarOver C k δ η
    SolvesPlanes B cs k m m (m ^ C) t →
      SolvesBySamples (H F B) cs (U, η) (fun o => Approximates C₀ U η o ∧ bitSize o ≤ (m * β) ^ C) m ((m * β) ^ C)
        (t * (m * β) ^ C)

end

variable (F₀ F : Prog (Adjoin (Adjoin Empty)) Empty) (C : ℕ → ℕ)

/-- Proof of LEMMA 23.6, Step 1, of the programs `F₀` and `F`. -/
@[expose] def PlaneSteps : Prop := (∀ cs, PlaneBase F₀ cs (C cs) ∧ PlaneStep F cs (C cs)) ∧ BothExist

/-- LEMMA 23.6 and REMARK 23.8, of the host `H` of Lemma 23.3, the programs `F₀`, `F` of Step 1 and the program `G` of
Proposition D.4 with its constants `C₀`, `C'`. The number `e` and the programs `R`, `R'` tell the host how long the
outputs of its guests may be. -/
@[expose] def Towers (G : Prog (Adjoin (Adjoin Empty)) Empty) (C₀ : ℕ) (C' : ℕ → ℕ)
    (H : ℕ → Prog Empty Empty → (G B : Prog (Adjoin (Adjoin Empty)) Empty) → Prog (Adjoin (Adjoin Empty)) Empty)
    (e : ℕ) (R R' : Prog Empty Empty) : Prop :=
  (∃ c, HostsLetters H c) ∧ PlaneSteps F₀ F C ∧ BitsAndSteps G C₀ C' ∧
    ∀ cs, TowerTimes (H e R) F₀ F cs ∧ TowerAnswers (H e R) F₀ F cs ∧ ∃ C₁, ∀ C₂ ≥ C₁, FasterApprox (H e R') G cs C₀ C₂

end QL.Part3
