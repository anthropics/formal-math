/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Text.Five
public import QLStatement.P02.Text.Trial

/-! TRUSTED. Paper 2, Part 1: the programs execute the printed algorithms, with some methods for the cited tasks, under
the hypotheses of the theorems on the numbers and whatever the oracle answers. -/

public section

namespace QL.P02

open Common Alg End Matrix

/-! ## The texts of Section 9 and of the remarks after Theorem A

The remarks have no number; their marks begin with `[1, 3]`. -/

variable {n m q : ℕ}

/-- A basis of the kernel of `(A | q Id)`. -/
@[expose] def kernelGens (A : Matrix (Fin n) (Fin m) (ZMod q)) : List (QVec (m + n)) :=
  List.ofFn fun j : Fin m => Fin.append (Pi.single j 1) fun i => -((A i j).cast : ℤ) / q

/-- A basis of `Λ^⊥(𝐀)`: Fact 2.1 (c) for `ℤ^(m + n)` and the kernel of `(A | q Id)`, and the first `m` coordinates. -/
@[expose] noncomputable def perpOf [∀ h k, (smithTask h k).Method] (A : Matrix (Fin n) (Fin m) (ZMod q)) :
    RatMatrix m m :=
  (of (toFn (((adapted (cols (1 : QMat (m + n))) (kernelGens A)).take m).map fun v j => v (.castAdd n j))))ᵀ

/-- The oracle for SIS of Corollary 9.1 (c); `r` finds a short vector with the solver. -/
@[expose] noncomputable def perpText [∀ h k, (smithTask h k).Method] {I V : ℕ → Type}
    (r : ∀ m, RatMatrix m m → Alg (askSig (I m) fun _ => V m) (Option (QVec m))) (x : SisInst n m q) :
    Alg (Ask (I m) fun _ => V m) (Option (Fin m → ℤ)) :=
  .inr do
    let B ← .step [9, 1, 1] (perpOf x)
    let o ← r m B
    .step [9, 1, 2] (o.map fun v j => (v j).num)

/-- Answers of the solver are read up to this size. -/
@[expose] def solverBd (γ : ℚ) {α : Type} [Enc α] (x : α) : ℕ := solBd ⌈γ⌉₊.size x

/-- One query, whose answer is the vector. -/
@[expose] def askOne {I : Type} {m : ℕ} (x : I) : Alg (askSig I fun _ => QVec m) (Option (QVec m)) :=
  .ask (S := askSig I fun _ => QVec m) x

/-- One query, whose answer contains the vector. -/
@[expose] def askFirst {m : ℕ} (B : RatMatrix m m) :
    Alg (askSig (RatMatrix m m) fun _ => Fin m → QVec m) (Option (QVec m)) :=
  (ask (S := askSig (RatMatrix m m) fun _ => Fin m → QVec m) B).bind fun o =>
    .step [9, 1, 3] (o.bind fun v => (List.ofFn v).head?)

/-- `β² = ⌊9 γ² m⌋` is computed, and `t` is run with it. -/
@[expose] def withBound {S : Interface} {α : Type} (γ : ℚ) (m : ℕ) (t : ℕ → Alg S α) : Alg S α :=
  (Alg.step [9, 1, 0] ⌊9 * γ ^ 2 * m⌋₊).bind t

variable [Reals] [Draw.Reals]

/-- The runs with `δ = 2^(-j)`, `0 ≤ j ≤ j₀`, and the greedy algorithm. -/
@[expose] noncomputable def unknownMinima (n m q : ℕ) [NeZero q] (bsq j₀ : ℕ) (B : RatMatrix n n) :
    Alg (SisAsk n m q) (Option (Fin n → QVec n)) :=
  (mapA (List.range (j₀ + 1)) fun j => (Alg.step [1, 3, 1] (2⁻¹ ^ j)).bind (thmA₁ n m q bsq · B)).bind fun y =>
    (compute (greedyText ((y.filterMap id).flatMap List.ofFn))).bind fun T => .pure (some (toFn T))

/-- The runs with `δ = 2^(-j)`, `0 ≤ j ≤ j₀`, and a closest one among the vectors found. -/
@[expose] noncomputable def unknownClosest (k m q : ℕ) [NeZero m] [NeZero q] (bsq j₀ : ℕ) (x : RatMatrix k k × QVec k) :
    Alg (SisAsk (k + 1) m q) (Option (QVec k)) :=
  (mapA (List.range (j₀ + 1)) fun j => (Alg.step [1, 3, 1] (2⁻¹ ^ j)).bind (thmA₂ k m q bsq · x)).bind fun y =>
    .step [1, 3, 2] (Common.closest x.2 (y.filterMap id))

/-- A shortest one among the vectors of Theorem A (a). -/
@[expose] noncomputable def svpText (n m q : ℕ) [NeZero q] (bsq : ℕ) (δ : ℚ) (B : RatMatrix n n) :
    Alg (SisAsk n m q) (Option (QVec n)) :=
  (thmA₁ n m q bsq δ B).bind fun o => .step [1, 2, 3] (o.bind fun v => shortest (List.ofFn v))

/-- A rational bound for the factor of Theorem A (a). -/
@[expose] def factorBd (n m bsq : ℕ) (δ : ℚ) : ℚ := cA * bsq * n * (n * m / δ)

/-- The reduction of [DH11] with these vectors, applied as in the proof of Corollary 17.5. -/
@[expose] noncomputable def cvpText (k m q : ℕ) [NeZero q] (bsq : ℕ) (δ : ℚ) (x : RatMatrix k k × QVec k) :
    Five.Red (SisInst (k + 1) m q) (Fin m → ℤ) (QVec k) :=
  (Five.Red.cvpBySvp (factorBd (k + 1) m bsq δ) x).via (factorBd (k + 1) m bsq δ) fun B =>
    .text (svpText (k + 1) m q bsq δ B)

end QL.P02

namespace QL.P02.End

open Common Real

/-- P02 Theorem A (a). -/
@[expose] def ExecutesMinima (C : ℕ) (P : PolyOracleProgram) : Prop := ∃ (_ : Reals) (_ : Draw.Reals),
  ∀ (n m q bsq : ℕ) [NeZero q] (δ : ℚ), 2 ≤ n → 1 ≤ m → 1 ≤ bsq → 0 < δ → δ ≤ 1 → C * √bsq * √(n * logb 2 n) ≤ q →
    ∀ B : RatMatrix n n, HasIndependentColumns B →
      P.Executes (m + ⌈1 / δ⌉₊) ((n, m, q, bsq, δ), B) (fun _ => sisBd m bsq) (thmA₁ n m q bsq δ B)

/-- P02 Theorem A (b), for `n = k + 1`. -/
@[expose] def ExecutesClosest (C : ℕ) (P : PolyOracleProgram) : Prop := ∃ (_ : Reals) (_ : Draw.Reals),
  ∀ (k m q bsq : ℕ) [NeZero m] [NeZero q] (δ : ℚ), 1 ≤ k → 1 ≤ bsq → 0 < δ → δ ≤ 1 →
    C * √bsq * √((k + 1 : ℕ) * logb 2 (k + 1 : ℕ)) ≤ q → ∀ x : RatMatrix k k × QVec k, HasIndependentColumns x.1 →
      P.Executes (m + ⌈1 / δ⌉₊ + ⌈√bsq⌉₊) ((k + 1, m, q, bsq, δ), x) (fun _ => sisBd m bsq) (thmA₂ k m q bsq δ x)

/-- P02 Corollary 9.1, last claim, for the oracles of (b). -/
@[expose] def ExecutesAverage (C : ℕ) (P₁ P₂ : PolyOracleProgram) : Prop := ∃ (_ : Reals) (_ : Draw.Reals),
  ∀ (n m q : ℕ) [NeZero m] [NeZero q] (γ δ : ℚ), let bsq := ⌊9 * γ ^ 2 * m⌋₊
    (ClassNumbers n m q γ δ → C * γ * √(m * n * logb 2 n) ≤ q → ∀ B : RatMatrix n n, HasIndependentColumns B →
      P₁.Executes (m + ⌈1 / δ⌉₊) ((n, m, q, γ, δ), B) (fun _ => sisBd m bsq) (withBound γ m (thmA₁ n m q · δ B))) ∧
    (ClassNumbers (n + 1) m q γ δ → C * γ * √(m * (n + 1 : ℕ) * logb 2 (n + 1 : ℕ)) ≤ q →
      ∀ x : RatMatrix n n × QVec n,
        HasIndependentColumns x.1 → P₂.Executes (m + ⌈1 / δ⌉₊ + ⌈γ⌉₊) ((n + 1, m, q, γ, δ), x)
        (fun _ => sisBd m bsq) (withBound γ m (thmA₂ n m q · δ x)))

/-- P02 Corollary 9.1 (c), and the last claim. -/
@[expose] def ExecutesWorst {I V : ℕ → Type} [∀ m, Enc (I m)] [∀ m, Enc (V m)]
    (r : ∀ m, RatMatrix m m → Alg (askSig (I m) fun _ => V m) (Option (QVec m))) (C : ℕ) (P P₁ P₂ : PolyOracleProgram) :
    Prop :=
  ∃ (_ : Reals) (_ : Draw.Reals) (_ : ∀ h k, (smithTask h k).Method),
  ∀ (n m q : ℕ) [NeZero m] [NeZero q] (γ : ℚ),
    (ClassNumbers n m q γ (1 / 2) → (∀ x : SisInst n m q, P.Executes 0 (γ, x) (solverBd γ) (perpText r x)) ∧
      (C * γ * √(m * n * logb 2 n) ≤ q → ∀ B : RatMatrix n n, HasIndependentColumns B →
        P₁.Executes m ((n, m, q, γ), B) (solverBd γ)
        (withBound γ m fun bsq => (thmA₁ n m q bsq (1 / 2) B).via (fun _ => sisBd m bsq) (perpText r)))) ∧
    (ClassNumbers (n + 1) m q γ (1 / 2) → C * γ * √(m * (n + 1 : ℕ) * logb 2 (n + 1 : ℕ)) ≤ q →
      ∀ x : RatMatrix n n × QVec n,
        HasIndependentColumns x.1 → P₂.Executes (m + ⌈γ⌉₊) ((n + 1, m, q, γ), x) (solverBd γ)
        (withBound γ m fun bsq => (thmA₂ n m q bsq (1 / 2) x).via (fun _ => sisBd m bsq) (perpText r)))

/-- After Theorem A: unknown success probability. -/
@[expose] def ExecutesUnknown (C : ℕ) (P₁ P₂ : PolyOracleProgram) : Prop := ∃ (_ : Reals) (_ : Draw.Reals),
  ∀ (n m q bsq j₀ : ℕ) [NeZero m] [NeZero q], 1 ≤ bsq →
    (2 ≤ n → C * √bsq * √(n * logb 2 n) ≤ q → ∀ B : RatMatrix n n, HasIndependentColumns B →
      P₁.Executes (m + 2 ^ j₀) ((n, m, q, bsq, j₀), B) (fun _ => sisBd m bsq) (unknownMinima n m q bsq j₀ B)) ∧
    (1 ≤ n → C * √bsq * √((n + 1 : ℕ) * logb 2 (n + 1 : ℕ)) ≤ q →
      ∀ x : RatMatrix n n × QVec n, HasIndependentColumns x.1 →
      P₂.Executes (m + 2 ^ j₀ + ⌈√bsq⌉₊) ((n + 1, m, q, bsq, j₀), x) (fun _ => sisBd m bsq)
        (unknownClosest n m q bsq j₀ x))

/-- After Theorem A: `CVP` from part (a) and [DH11], for `n = k + 1`. -/
@[expose] def ExecutesFromMinima (C : ℕ) (P : PolyOracleProgram) (e : Five.Bounds) : Prop :=
  ∃ (_ : ∀ r ν, (smithTask r ν).Method) (_ : Reals) (_ : Draw.Reals),
    ∀ (k m q bsq : ℕ) [NeZero m] [NeZero q] (δ : ℚ), 1 ≤ k → 1 ≤ bsq → 0 < δ → δ ≤ 1 →
    C * √bsq * √((k + 1 : ℕ) * logb 2 (k + 1 : ℕ)) ≤ q → ∀ x : RatMatrix k k × QVec k, HasIndependentColumns x.1 →
      (cvpText k m q bsq δ x).ExecutedBy e P (m + ⌈1 / δ⌉₊) ((k + 1, m, q, bsq, δ), x) fun _ => sisBd m bsq

/-- P02 Theorem 10.2. -/
@[expose]
def ExecutesModules (C : ℕ) (P : PolyOracleProgram) : Prop :=
  ∃ (_ : Reals) (_ : Draw.Reals) (_ : ∀ h k, (smithTask h k).Method),
  ∀ (a d m q bsq : ℕ) [NeZero q] (δ : ℚ),
    let n := 2 ^ a * d
    2 ≤ n → 1 ≤ m → IsPrimePow q → 1 ≤ bsq → 0 < δ → δ ≤ 1 → C * √bsq * √(n * logb 2 n) ≤ q →
    ∀ B : RatMatrix n n, HasIndependentColumns B → IsModuleLattice (2 ^ a) B →
      P.Executes (m + ⌈1 / δ⌉₊) ((2 ^ a, d, m, q, bsq, δ), B)
      (fun _ => msisBd (2 ^ a) m bsq) (thmM (2 ^ a) d m q bsq δ B)

/-- After Theorem 10.2: module lattices of lower rank. -/
@[expose]
def ExecutesLowerRank (C : ℕ) (P : PolyOracleProgram) : Prop :=
  ∃ (_ : Reals) (_ : Draw.Reals) (_ : ∀ h k, (smithTask h k).Method),
  ∀ (a d e m q bsq : ℕ) [NeZero q] (δ : ℚ),
    let n := 2 ^ a * d
    2 ≤ n → 1 ≤ m → IsPrimePow q → 1 ≤ bsq → 0 < δ → δ ≤ 1 → C * √bsq * √(n * logb 2 n) ≤ q →
    ∀ B : RatMatrix n n, HasIndependentColumns B → IsModuleLattice (2 ^ a) B →
      P.Executes (m + e + ⌈1 / δ⌉₊) ((2 ^ a, d, e, m, q, bsq, δ), B)
      (fun _ => msisBd (2 ^ a) m bsq) (lowerText (2 ^ a) d e m q bsq δ B)

end QL.P02.End
