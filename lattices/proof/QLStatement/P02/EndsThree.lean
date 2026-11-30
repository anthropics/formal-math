/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Precision
public import QLStatement.P02.Text.Three.Lwe
public import PaperDetails.P02.GapRank

/-! TRUSTED. Paper 2, Part 3: the results on algorithms. Each says what the programs achieve and that they follow the
printed algorithm; `Rounding` holds the numbers and laws of the finite-precision versions (Appendix B.2), which
`Rounded` restricts. «Nothing is assumed» means: nothing but the printed hypotheses. `WellFormed` is the
convention of Section 19.1 on controls. The first argument of `Obeys` bounds the errors of the words that replace the
given gates on the machine; the number before the input only bounds the time, which is polynomial in it; it is not
told. -/

public section

namespace QL.P02.End

open Common Real Module Submodule

variable (G : Type) [Gates G] [Gates.Matrices G] [Enc G]

/-- The property holds for some choices that the changes (i)–(iv) of Appendix B.2 allow and whose samples are drawn by
the algorithms of Appendix A. -/
@[expose] def Rounded (Φ : ∀ [Rounding], Prop) : Prop :=
  ∃ (R : Precision) (_ : Rounding) (_ : Draw.Reals), R.Allowed ∧ Rounding.Makes R ∧ Rounding.ByDraws ∧ Φ

/-- The property holds for some methods and for some numbers in their windows; `c` is the exponent in `ε`. -/
@[expose] def Picked (c : ℕ) (Φ : ∀ [Picks] [Means] [Prep.Series] [TurnsOver] [Draw.Reals] [Minimal], Prop) : Prop :=
  ∃ (_ : Picks) (_ : Means) (_ : Prep.Series) (_ : TurnsOver) (_ : Draw.Reals) (_ : Minimal), Picks.Allowed c ∧ Φ

section
variable [Rounding]

/-- P02 Theorem C, which P03 reports; nothing is assumed; `c` is the printed constant. -/
@[expose] def TheoremC (Q : QProg) (c : ℕ) : Prop := Picked c <|
  ∀ (n) (I : Lwe) (B : RatMatrix n n) (C : QuantumCircuit G) (f : Form C),
    I.Numbers n → I.Given C f → HasIndependentColumns B →
    Q.Obeys (2⁻¹ ^ (n + 2)) C I.ratio (I, B) (fun _ => I.subP (failure 9 4 n) (scalesOn B)) ∧
      f.access Q I.ratio (I, B) (Likely (1 - 2⁻¹ ^ n) (SpansAll I c B))

/-- P02 Theorem 18.1; nothing is assumed. The number `c` is that of Theorem C, and `c'` is `C'`. -/
@[expose] def Sides (Q : QProg) (c c' : ℕ) : Prop := Picked c <|
  ∀ (n) (I : Lwe) (B : RatMatrix n n) (s : ℚ) (C : QuantumCircuit G) (f : Form C), I.Numbers n → I.Given C f →
    HasIndependentColumns B → 0 < s → Q.Obeys (2⁻¹ ^ (n + 2)) C I.ratio (I, B, s)
        (fun _ => I.subP (failure 8 2 n) (sides B (Picks.scale (Picks.eps I n) s))) ∧
      (I.Large c' n → f.access Q I.ratio (I, B, s) (Likely (1 - 2⁻¹ ^ n) (BetweenShort I c c' B s)))

/-- P02 Corollary 18.2; nothing is assumed. The number `c` is that of Theorem C, `f` is the degree of `φ`, and `c'` is
the constant in the approximation factor. -/
structure SearchToDecision (Q : QProg) (f c c' : ℕ) : Prop where
  alg : Picked c <| ∀ (n m) (γ : ℚ) (B : RatMatrix n n) (C : QuantumCircuit G) (F : Form C),
    GapAs f n m γ C F.test → HasIndependentColumns B → Q.Obeys (2⁻¹ ^ (n + 2)) C m ((m, γ), B) (fun _ => gapP m γ B) ∧
      F.access Q m ((m, γ), B) (Likely (1 - 2⁻¹ ^ n) ((MinimaFiltration n (c' * n * √(m * log m) * γ)).IsSolution B))
  /-- the last sentence -/
  linear : ∀ a : ℕ, ∃ n₀ M M' : ℕ, ∀ n : ℕ, 2 ≤ n → let m := gapRank a n₀ M n; max n 50 ≤ m ∧ m ≤ M * n ∧
    c' * n * √(m * log m) ≤ M' * n ^ (3 / 2 : ℝ) * √(log n) ∧ ∀ γ : ℚ, 1 ≤ γ → γ ≤ n ^ a →
    γ ≤ 1.1 ^ m ∧ (7 * γ * m ^ (3 / 2 : ℝ)) ^ (n / m : ℝ) ≤ 0.2 * √m

/-- P02 Proposition 22.2; nothing is assumed. First clause: the programs follow the algorithm if the input register has
at least `k` and at least `p` qubits, as it has if it holds a sample. Then (a), and (b) with the constant `c`. -/
@[expose] def ShortOrOrthogonal (Q : QProg) (c : ℕ) : Prop :=
  ∃ (_ : Means) (_ : Prep.Series) (_ : TurnsOver) (_ : Draw.Reals) (_ : Minimal),
  ∀ (n r) (I : Lwe) (B : RatMatrix n r) (ε ε₁ ϱ : ℚ) (C : QuantumCircuit G) (f : Form C), ShortNumbers I n r B ε ε₁ ϱ →
    C.WellFormed → let x := (I, ε, ε₁, n, r, B, ϱ)
    (I.k ≤ C.inputQubits → I.p ≤ C.inputQubits → Q.Obeys (2⁻¹ ^ (leafCount ε₁ + 3 * n + 2)) C ⌈1 / ε⌉₊ x fun _ =>
      shortOn I B ε ε₁ ϱ) ∧ (I.Distinguishes f.test → f.access Q ⌈1 / ε⌉₊ x (Likely (1 - ε₁) (ShortAllowed I B ε ϱ))) ∧
    (Rough c I B ε ϱ C → f.access Q ⌈1 / ε⌉₊ x (RarelyVectors n r))

/-- P02 Proposition 23.1; nothing is assumed. The distinguisher `T` is a stateless oracle, whose answers are read up to
the size `8`. `P` is the algorithm of (a) and `P'` that of (b); `c`, `c'` are the numbers of Theorem 18.1, and `c''` is
the constant in `γ`. -/
@[expose] def Classical (P P' : PolyOracleProgram) (c c' c'' : ℕ) : Prop := (P.Untold ∧ P'.Untold) ∧
  ∃ (_ : Picks) (_ : Minimal), Picks.Allowed c ∧
  ∀ (n) (I : Lwe) (B : RatMatrix n n), I.Numbers n → I.Large c' n → √2 ^ n ≤ I.q → HasIndependentColumns B →
    let u := I.ratio + I.k + I.p
    (∀ s : ℚ, 0 < s → P.Executes u (I.numbers, B, s) (fun _ => 8)
        ((I.forTest n (failure 8 2 n)).classical (oneCut B (Picks.scale (Picks.eps I n) s))) ∧
      ∀ T, I.Distinguishes T → P.Runs u (I.numbers, B, s) T.spec ⊤ ⊤ (Likely (1 - 2⁻¹ ^ n) (Between I c c' B s))) ∧
    P'.Executes u (I.numbers, B) (fun _ => 8)
        ((I.forTest n (failure 9 4 n)).classical ((allCuts (cols B)).bind fun y => .pure (some y))) ∧
      ∀ T, I.Distinguishes T → P'.Runs u (I.numbers, B) T.spec ⊤ ⊤ (Likely (1 - 2⁻¹ ^ n)
        fun y : List (ℚ × List (QVec n)) => ∀ r > 0, span ℝ {x | x ∈ latticeOf B ∧ ‖x‖ ≤ r} ≤ family y r ∧
          family y r ≤ span ℝ {x | x ∈ latticeOf B ∧ ‖x‖ ≤ c'' * n * integerSmoothing (I.eps c n) / I.α * r})

end

/-- P02 Section 23.1, THE REMARK AFTER PROBLEM 23.2; nothing is assumed. For `g = √(2r)` and rank `r ≥ 16` the problem
is solved in quantum polynomial time if the randomized algorithm is given as a circuit. -/
@[expose] def ShortFromCircuit (Q : QProg) : Prop := ∃ (_ : Means) (_ : Prep.Series) (_ : TurnsOver) (_ : Draw.Reals),
  ∀ (d r) (B : RatMatrix d r) (s : ℚ) (l) (C : QuantumCircuit G) (f : Form C),
    16 ≤ r → C.WellFormed → Decodes B s l f.orc →
      Q.Obeys (2⁻¹ ^ (r + 2)) C 0 (d, r, B, s, 2 ^ l) (fun _ => fromP B s l) ∧
      f.access Q 0 (d, r, B, s, 2 ^ l) (Likely (1 - 2⁻¹ ^ r) (ShortVectors B s))

/-- P02 Proposition B.2, for Propositions 22.2 and 23.1; nothing is assumed. For all numbers and laws that the changes
(i)–(iv) allow and all programs `W` that compute and draw them in polynomial time, the programs that are made from `W`
follow the finite-precision versions of the algorithms, run `W` for the samples and have the printed properties; such
choices exist. -/
structure AnyPrecision (Q : Makers → QProg) (P P' : Makers → PolyOracleProgram) (c c₁ c₂ c₃ : ℕ) : Prop where
  holds : ∀ (R : Precision) (W), R.Allowed → R.ComputedBy W → ∃ _ : Rounding, Rounding.Makes R ∧ Rounding.RunBy W ∧
    ShortOrOrthogonal G (Q W) c ∧ Classical (P W) (P' W) c₁ c₂ c₃
  exists_choice : ∃ (R : Precision) (W : Makers), R.Allowed ∧ R.ComputedBy W

end QL.P02.End
