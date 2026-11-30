/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Model.Crypto
public import QLStatement.P02.Lemmas.Notions
public import QLStatement.Base.Tie.Run.Letters
public import QLStatement.P02.Objects
public import QLStatement.Base.Tie.Text.Calls
public import QLStatement.Base.Tie.Text.Expected

/-! TRUSTED. Paper 2: Theorem 4.5, Corollary 4.6 and Proposition 10.7, for any subroutine Sub. Nothing is assumed.

Sub is the oracle of the program, which reads each answer bit by bit; a string that spells no answer counts as none. The
time is polynomial in the length of the input `x` and the length of the longest answer, which the program is not told
(`BitwiseOracleProgram.Converses`); `c` is a polynomial in the size of `x`. -/

public section

namespace QL.P02

open Common Euclid Matrix

variable {n : ℕ} {α : Type} [Enc α]

namespace End

/-- The task of Sub: the pairs in `ok` of size at most `c` get correct answers. -/
@[expose] def Answering (ε γ₀ : ℝ) (ok : List (QVec n) → ℚ → Prop) (c : ℕ) :
    Search (List (QVec n) × ℚ) fun _ => List (QVec n) ⊕ QVec n :=
  ⟨fun q => ok q.1 q.2 ∧ leafCount q ≤ c, fun q a => Correct ε γ₀ q.1 q.2 (some a)⟩

/-- Whatever Sub answers, `t` asks for pairs of size at most `c`, and `P` executes `t`, is deterministic and returns a
`good` output. -/
@[expose] def OverSub {γ : Type} [Enc γ] (P : BitwiseOracleProgram) (x : α) (t : Alg (subSig n) γ) (c : ℕ)
    (good : γ → Prop) : Prop :=
  let any : OracleClass (List (QVec n) × ℚ) fun _ => List (QVec n) ⊕ QVec n := fun _ => .univ
  t.Asks ⊤ (leafCount · ≤ c) ∧ P.Converses 1 x any t ∧ P.Finds x any 1 good

variable (D : QVec n → QMat n) (fix : Change n) (ok : List (QVec n) → ℚ → Prop) (B : List (QVec n))

/-! ## The runs of the algorithms, for every rule for ties -/

/-- The output in Theorem 4.5 (c), with `s = η d`; the lattice `{0}` is returned with two empty lists. -/
@[expose] def CutGood (ε γ₀ : ℝ) (d : ℚ) (o : QMat n × List (QVec n) × List (QVec n)) : Prop :=
  Indep o.2.1 ∧ IsSaturated (latL o.2.1) (latL B) ∧ smoothTerm ε (latL B) (integerSmoothing ε * d) ≤ latL o.2.1 ∧
    (∀ u ∈ o.2.2, toSpace u ∈ latL o.2.1 ∧ ‖toSpace u‖ ≤ 2 * γ₀ * (integerSmoothing ε * d)) ∧
      spanL o.2.2 = spanL o.2.1

/-- The conclusions of Theorem 4.5 apart from sizes and time, with `L' = A⁻¹ M` and `s = η d`. -/
structure CutRuns [Ties] (d : ℚ) : Prop where
  /-- (a) -/
  calls : (cutWith D fix B d).CallsAtMost ⊤ (3 * n ^ 2 + 1) fun q => ok q.1 q.2
  ends : ∀ O, (cutWith D fix B d).chance O .univ = 1
  any : ∀ A M, CutPoint D fix ⊤ B d A M → IsSaturated (latL (M.map (A⁻¹ *ᵥ ·))) (latL B) ∧ IsUnit A ∧
    ∀ y : Vec (Fin n), ‖toEuclideanLin (A⁻¹.map Rat.cast) y‖ ≤ ‖y‖
  /-- (b) -/
  keep : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ A M, CutPoint D fix (fun q a => ∃ γ, correctAns ε γ q a) B d A M →
    smoothTerm ε (latL B) (integerSmoothing ε * d) ≤ latL (M.map (A⁻¹ *ᵥ ·)) ∧
      ∀ y ∈ linearSpan (smoothTerm ε (latL B) (integerSmoothing ε * d)), ‖toEuclideanLin (A.map Rat.cast) y‖ ≤ 1.2 * ‖y‖
  /-- (c) -/
  out : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ γ₀,
    (cutWith D fix B d).Sure (correctAns ε γ₀) fun o => ∃ y ∈ o, CutGood B ε γ₀ d y

/-- The conclusions of Corollary 4.6 apart from sizes and time, for the algorithm `t`. -/
structure ScalesRuns (t : Alg (subSig n) (List (QVec n))) : Prop where
  calls : t.CallsAtMost ⊤ (9 * n ^ 4) fun q => ok q.1 q.2
  ends : ∀ O, t.chance O .univ = 1
  full : t.Sure ⊤ fun v => IsFull (latL B) (fam v)
  /-- (a) -/
  right : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ γ₀, t.Sure (correctAns ε γ₀) fun v => ApproxSmooth ε (latL B) (4 * γ₀) (fam v)
  /-- (b); the hypothesis concerns the calls `q` that are made, each after its history `h` -/
  prob : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ γ₀, ∀ e ≥ 0, ∀ O : (subSig n).Oracle,
    (∀ k, ∀ x ∈ (t.run O k [] 0).support, ∀ q a h, ⟨q, a⟩ :: h <:+ x.history →
      1 - e ≤ (O h q).prob {a | correctAns ε γ₀ q a}) →
    1 - 9 * n ^ 4 * e ≤ t.chance O {v | ApproxSmooth ε (latL B) (4 * γ₀) (fam v)}

/-! ## The programs -/

variable (P : BitwiseOracleProgram) (x : α) (c : ℕ)

/-- Theorem 4.5. -/
structure Cuts (d : ℚ) : Prop where
  runs : ∀ [Ties], CutRuns D fix ok B d
  /-- (a), for the rule of the program -/
  calls : OverSub P x (cutWith (τ := .upward) D fix B d) c ⊤
  /-- (a), the sizes, for every rule for ties -/
  size : ∀ [Ties], (∀ A M, CutPoint D fix ⊤ B d A M → leafCount (A, A⁻¹) ≤ c) ∧
    (cutWith D fix B d).Asks ⊤ (leafCount · ≤ c)
  /-- (c), for a subroutine that answers all pairs -/
  out : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ γ₀, P.FindsWithEvery x ((Answering ε γ₀ ok c).spec 1) 1 fun o : CutOut n =>
    ∃ y ∈ o, CutGood B ε γ₀ d y

/-- Corollary 4.6. -/
structure Scales : Prop where
  runs : ∀ [Ties], ScalesRuns ok B (scalesWith (cutWith D fix) B)
  calls : OverSub P x (scalesWith (cutWith (τ := .upward) D fix) B) c fun v => IsFull (latL B) (fam v)
  /-- (a), for a subroutine that answers all pairs -/
  right : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ γ₀, P.FindsWithEvery x ((Answering ε γ₀ ok c).spec 1) 1 fun v : List (QVec n) =>
    ApproxSmooth ε (latL B) (4 * γ₀) (fam v)
  /-- (b), for a subroutine that answers all pairs, after every history correctly with probability at least `1 - e` -/
  prob : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ γ₀, ∀ e ≥ 0, P.FindsWithEvery x ((Answering ε γ₀ ok c).spec (1 - e))
    (1 - 9 * n ^ 4 * e) fun v : List (QVec n) => ApproxSmooth ε (latL B) (4 * γ₀) (fam v)

/-- No assumption. P02 Theorem 4.5 for `P₁`; P02 Corollary 4.6, P03 Corollary 4.15 for `P₂`. -/
@[expose] def DilateReduce (P₁ P₂ : BitwiseOracleProgram) (c : ℕ) :
    Prop := ∀ (n : ℕ) (B : List (QVec n)), 2 ≤ n → Indep B →
  (∀ d > 0, Cuts dil unchanged Admissible B P₁ (UnaryNumber.mk n, B, d)
    (Cryptography.polyIn c (UnaryNumber.mk n, B, d)) d) ∧
    (B ≠ [] → Scales dil unchanged Admissible B P₂ (UnaryNumber.mk n, B) (Cryptography.polyIn c (UnaryNumber.mk n, B)))

/-- No assumption. P02 Proposition 10.7, for `N = 2^a` and `n = N k`. -/
@[expose] def DilateModules (P₁ P₂ : BitwiseOracleProgram) (c : ℕ) : Prop := ∃ _ : ∀ h k, (smithTask h k).Method,
  ∀ (a k : ℕ) (B : List (QVec (2 ^ a * k))), let N := 2 ^ a; let n := N * k; let X := xMatrix N n
    2 ≤ n → Indep B → IsMod X (latL B) →
    (∀ d > 0, Cuts (dilO N X) (fixO N X) (AdmissibleO X) B P₁ (N, UnaryNumber.mk n, B, d)
      (Cryptography.polyIn c (N, UnaryNumber.mk n, B, d)) d) ∧
      (B ≠ [] → Scales (dilO N X) (fixO N X) (AdmissibleO X) B P₂ (N, UnaryNumber.mk n, B)
        (Cryptography.polyIn c (N, UnaryNumber.mk n, B)))

end End

end QL.P02
