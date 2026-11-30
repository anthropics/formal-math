/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Text.Three.Lwe

/-! TRUSTED. Paper 2, Theorem 19.6 (b) and Corollary 19.7 (paper 3, Theorem 2.6 (b) and Corollary 2.7): their terms, and
the claims for the finite-precision version of QSample (Appendix B.1). Nothing is assumed. The list `B` is a basis
of `X`, `R = 2^l`, and vectors of `X` and of `𝔾` are given by their coefficients. -/

public section

namespace QL.P02.End

open Common Euclid Real MeasureTheory ProbabilityTheory

variable {d : ℕ}

/-- The conventions of Section 19.2. -/
structure Standing (B : List (QVec d)) (n l : ℕ) : Prop where
  indep : Indep B
  rank_pos : 1 ≤ B.length
  rank_le : B.length ≤ n
  large : 8 ≤ n
  even : 1 ≤ l

/-- Independent samples from the distributions `D_(X, r_j)`. -/
noncomputable abbrev samples (B : List (QVec d)) {N : ℕ} (r : Fin N → ℝ) : PMF (Fin N → Coefficients B.length) :=
  .pi fun j => pointGaussian (fam B) (r j)

/-- The vector lies outside `V'` and has norm at most `√(2n) / s`. -/
@[expose] def NewShort (B : List (QVec d)) (n : ℕ) (s : ℝ) (V' : Submodule ℝ (Vec (Fin d)))
    (y : Coefficients B.length) :
    Prop :=
  latticePoint (fam B) y ∉ V' ∧ ‖latticePoint (fam B) y‖ ≤ √(2 * n) / s

/-- `i` linearly independent vectors of `X` of norm at most `√(2n) / s`. -/
@[expose] def Kept (B : List (QVec d)) (n : ℕ) (s : ℝ) (i : ℕ) (U : List (QVec d)) : Prop :=
  U.length = i ∧ Indep U ∧ ∀ v ∈ U, toSpace v ∈ latL B ∧ ‖toSpace v‖ ≤ √(2 * n) / s

/-- The procedure of Corollary 19.7 with `N` runs of `t`; `b` is `2n / s²`. -/
@[expose] noncomputable def keepFrom {K : Type} [Field K] [LinearOrder K] {S : Interface} (B : List (QVec d))
    (t : Alg S (Coefficients B.length)) (b : K) (i N : ℕ) : Alg S (List (QVec d)) :=
  keepShort (t.bind fun y => .pure (xptQ B y)) b i N

/-! ## The finite-precision version -/

variable (G : Type) [Gates G]

/-- A basis, the numbers `n`, `lg R` and `s²`, and the circuit of a decoder. As in Lemma 19.4, its input register holds
`l` bits and its output register `w` bits for each coefficient. -/
structure StepIn : Type where
  (d n l w : ℕ)
  B : List (QVec d)
  sq : ℚ
  work : ℕ
  steps : List (Placed (B.length * l + B.length * w + work) G ⊕ Fin (B.length * l + B.length * w + work))

variable {G}

/-- A call to QSample for the given number `r²`. -/
@[expose, reducible] def widthSig (k : ℕ) : Interface := ⟨ℚ, fun _ => Coefficients k⟩

namespace StepIn

variable (I : StepIn G)

/-- The circuit. -/
abbrev C : QuantumCircuit G := ⟨I.B.length * I.l, I.B.length * I.w, I.work, I.steps⟩

/-- The width `s`. -/
noncomputable abbrev s : ℝ := √I.sq

/-- What the programs are given besides the circuit. -/
abbrev data : List (QVec I.d) × List Unit × List Unit × List Unit × ℚ := (I.B, unary I.n, unary I.l, unary I.w, I.sq)

/-- The hypotheses. The programs apply the gates of the circuit without its measurements, if it has any; a mixed advice
stands for its purification. -/
structure Ok : Prop extends Standing I.B I.n I.l where
  pos : 0 < I.sq
  wf : I.C.WellFormed

/-- The success probability `S` at width `s`. -/
@[expose] noncomputable def success [Gates.Matrices G] (f : Form I.C) : ℝ :=
  decodingProbability (fam I.B) I.l I.s fun c => (f.law (vecBits I.l c)).map (coefOf _ I.w)

/-- Runs of QSample for `r_j² = rq j`. -/
@[expose] def runs {N : ℕ} (rq : Fin N → ℚ) : Alg (widthSig I.B.length) (Fin N → Coefficients I.B.length) :=
  .tab fun j => .ask (S := widthSig _) (rq j)

/-- The procedure of Corollary 19.7 with `N` runs. -/
@[expose] noncomputable def keep (i N : ℕ) : Alg (widthSig I.B.length) (List (QVec I.d)) :=
  keepFrom I.B (.ask (S := widthSig _) (2 / I.sq)) (2 * I.n / I.sq) i N

/-- The calls of `t` are answered by the finite-precision version of QSample; the given circuit is the decoder. -/
@[expose] def stepP [Means] [Prep.Series] [Turns] [Draw.Reals] {γ : Type} (t : Alg (widthSig I.B.length) γ) :
    Printed (Option γ) :=
  (Printed.calling t (qsampleP I.B I.n I.l I.sq)).within fun t => t.bind fun y => .pure (some y)

end StepIn

variable (G) [Gates.Matrices G] [Enc G]

section
variable [Means] [Prep.Series] [TurnsOver] [Draw.Reals]

/-- P02 Theorem 19.6 (b); P03 Theorem 2.6 (b); in finite precision. The outputs are independent, on the machine up to
the errors of the words for the gates of the decoder. -/
@[expose] def FiniteLaw (Q : QProg) : Prop := ∀ (I : StepIn G) (f : Form I.C) (N) (rq : Fin N → ℚ), I.Ok → 1 ≤ N →
  (∀ j, 1 / I.sq ≤ rq j ∧ Fine (fam I.B) I.l I.n √(rq j)) →
    Q.Obeys (2⁻¹ ^ (2 * I.n)) I.C 0 (I.data, rq) (fun _ => I.stepP (I.runs rq)) ∧ f.access Q 0 (I.data, rq) fun μ =>
      (∃ ν : Fin N → _, μ.totalVariation ((PMF.pi ν).map some) ≤ f.loss (2⁻¹ ^ (2 * I.n))) ∧ (0 < I.success f →
        μ.totalVariation ((samples I.B fun j => √(rq j)).map some) ≤ √(3 * (1 - I.success f) * N) + N * 2⁻¹ ^ I.n)

/-- P02 Corollary 19.7; P03 Corollary 2.7; in finite precision, with `C = c`. `Q` makes one run, and `Q'` makes `N`
runs, for any `N ≥ C (i + ln (1/ε))`; on the machine the errors of the words for the gates of the decoder are added to
`ε`, or `C` is larger by a third. -/
@[expose] def FiniteShort (Q Q' : QProg) (c : ℕ) : Prop := ∀ (I : StepIn G) (f : Form I.C), I.Ok → 16 ≤ I.n →
  Fine (fam I.B) I.l I.n (√2 / I.s) →
    (1 - I.success f ≤ 0.003 → ∀ V' < linearSpan (latL I.B),
      f.access Q 0 (I.data, ![2 / I.sq]) (Likely 0.15 fun y : Fin 1 → _ => NewShort I.B I.n I.s V' (y 0))) ∧
    ∀ i ≤ I.B.length, ∀ N, Q'.Obeys (2⁻¹ ^ (N + 2)) I.C N (I.data, i, N) (fun _ => I.stepP (I.keep i N)) ∧
      (1 - I.success f ≤ 0.003 → ∀ ε ∈ Set.Ioo (0 : ℝ) 1, c * (i + log (1 / ε)) ≤ N →
        f.access Q' N (I.data, i, N) fun μ => Likely (1 - ε - f.loss (2⁻¹ ^ (N + 2))) (Kept I.B I.n I.s i) μ ∧
          (4 / 3 * c * (i + log (1 / ε)) ≤ N → Likely (1 - ε) (Kept I.B I.n I.s i) μ))

end

/-- P02 Appendix B.1, last sentence, and the remark after the proof of Theorem 19.6: Theorem 19.6 (b) and Corollary 19.7
hold for the finite-precision version of QSample; nothing is assumed. -/
@[expose] def FiniteStep (Q Q' : QProg) (c : ℕ) : Prop :=
  ∃ (_ : Means) (_ : Prep.Series) (_ : TurnsOver) (_ : Draw.Reals), FiniteLaw G Q ∧ FiniteShort G Q Q' c

end QL.P02.End
