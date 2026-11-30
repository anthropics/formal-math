/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Lemmas.Notions

/-! TRUSTED; no machine here. Paper 3: the answers to the calls of Algorithm 8.7, and the states of its runs. -/

public section

namespace QL.P03

open P02 Euclid Matrix Relation

section
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] (B : Matrix (Fin n) (Fin n) K) (τ2 δ H2 : K) [Emb K]

/-- The properties of Fact 1.1 (a). -/
@[expose] def lllAns : AllowedAnswers (lllSig K n) :=
  fun ψ U' => ψ.Valid → IsUnit U'.det ∧ IsSiegelReduced (Sp.c ((ψ.change U').G B τ2)) ∧
  maxGramSchmidtNorm (Sp.c ((ψ.change U').G B τ2)) ≤ maxGramSchmidtNorm (Sp.c (ψ.G B τ2))

/-- The rows of `Ĝ`. -/
noncomputable abbrev Rep.rows (ψ : Rep K n) (g : List (Fin ψ.k → K)) : Fin g.length → ψ.V B τ2 :=
  fun i => ψ.row B τ2 g[i]

/-- The alternative of step 5. -/
@[expose] def chooseAns : AllowedAnswers (chooseSig K n) := fun q o => o.elim
  (∀ x, 0.9 * re (theta n δ) * ‖x‖ ≤ ‖rowMap (q.1.rows B τ2 q.2.2) x‖) fun w =>
    0.45 ≤ ‖q.1.zeta B τ2 w‖ ^ 2 ∧ ‖q.1.zeta B τ2 w‖ ^ 2 ≤ 0.5 ∧
      ‖rowMap (q.1.rows B τ2 q.2.2) (q.1.zeta B τ2 w)‖ < re (theta n δ) * ‖q.1.zeta B τ2 w‖

/-- All values of the estimates. -/
@[expose] def anyAns : AllowedAnswers (redSig K n) := ((lllAns B τ2).add (chooseAns B τ2 δ)).add ⊤

/-- Accurate estimates. -/
@[expose] def accurate [FloorRing K] (a : Vec (Fin n) → ℝ) : AllowedAnswers (estSig K n) := fun q g =>
  ‖q.1.row B τ2 g - grd (q.1.acc B τ2 a) (q.1.zeta B τ2 q.2)‖ ≤ re (theta n δ) / (400 * √(mbar n δ))

/-- The runs with accurate estimates. -/
@[expose] def goodAns [FloorRing K] (a : Vec (Fin n) → ℝ) : AllowedAnswers (redSig K n) :=
  ((lllAns B τ2).add (chooseAns B τ2 δ)).add (accurate B τ2 δ a)

/-- The vectors and the map of `x` are a system of gradients with parameter `θ` for `a_ψ`. -/
@[expose] def Pre.IsSystem (x : Pre K n) (a : Vec (Fin n) → ℝ) : Prop :=
  P03.IsSystem (x.1.acc B τ2 a) (re (theta n δ)) (fun i : Fin x.2.length => x.1.zeta B τ2 x.2[i].1)
    fun i => x.1.row B τ2 x.2[i].2

/-- The outputs of Proposition 8.8 (b). -/
@[expose] def RedGood [FloorRing K] (a : Vec (Fin n) → ℝ) : RedOut K n → Prop
  | none => False
  | some (.inl d) => vecK d ∈ dual (latK B) ∧ vecK d ≠ 0 ∧ ‖vecK d‖ < √(re H2) / √(re τ2)
  | some (.inr x) => (∃ g, x.1.Represents B τ2 g) ∧ re δ / 2 ≤ |x.1.A B τ2 a - mean (latK B) a| ∧
      x.IsSystem B τ2 δ a ∧ x.2.length < mbar n δ

variable [Enc K]

/-- Step 2 is reached with `ψ`, in a run with answers in `ans`. -/
@[expose] def AtStep2 (hn : 0 < n) (ans : AllowedAnswers (redSig K n)) (ψ : Rep K n) : Prop :=
  ReflTransGen (fun ψ ψ' => (reduceRound B τ2 δ H2 ψ).Out ans (.inl ψ')) (.start K hn) ψ

/-- Step 4 is reached with `ψ`. -/
@[expose] def AtStep4 (hn : 0 < n) (ans : AllowedAnswers (redSig K n)) (ψ : Rep K n) : Prop :=
  ∃ ψ₀, AtStep2 B τ2 δ H2 hn ans ψ₀ ∧ (shape B τ2 H2 ψ₀).Out ans (.inr ψ)

/-- Step 3 is being carried out with `ψ`. -/
@[expose] def InStep3 (hn : 0 < n) (ans : AllowedAnswers (redSig K n)) (ψ : Rep K n) : Prop :=
  ∃ ψ₀ U', AtStep2 B τ2 δ H2 hn ans ψ₀ ∧ ans (.inl (.inl ψ₀)) U' ∧
    H2 ≤ (ψ₀.change U').gram B τ2 (ψ₀.change U').first (ψ₀.change U').first ∧
    ReflTransGen (fun ψ ψ' => (projectStep H2 ((ψ₀.change U').norms B τ2) ψ).Out ans (.inl ψ')) (ψ₀.change U') ψ

/-- The last vector of `ψ` is removed in step 3, after the first rank-one update if `ψ.W ≠ []`. -/
structure AtRemoval (hn : 0 < n) (ans : AllowedAnswers (redSig K n)) (ψ : Rep K n) : Prop where
  inStep3 : InStep3 B τ2 δ H2 hn ans ψ
  le : H2 ≤ gsSq (ψ.gram B τ2) ψ.last
  ne : ψ.k ≠ 1

end

/-- The vector consists of multiples of `2^(-h₀)`. -/
@[expose] def Dyadic (h₀ : ℕ) {k : ℕ} (w : Fin k → ℚ) : Prop := ∀ j, ∃ z : ℤ, w j = z / 2 ^ h₀

variable {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (τ2 δ H2 : ℚ) in
/-- Step 2 is reached with `ψ` in a run in which every row that a rank-one update appends to `W` is dyadic. -/
@[expose] def DyadicRun (hn : 0 < n) (h₀ : ℕ) (ψ : Rep ℚ n) : Prop := ReflTransGen (fun ψ ψ' =>
  (reduceRound B τ2 δ H2 ψ).Out (anyAns B τ2 δ) (.inl ψ') ∧ ∀ w ∈ ψ'.W.getLast?, Dyadic h₀ w) (.start ℚ hn) ψ

end QL.P03
