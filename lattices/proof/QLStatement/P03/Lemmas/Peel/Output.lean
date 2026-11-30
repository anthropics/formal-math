/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Calls
public import QLStatement.Base.Tie.Text.Chance
public import QLStatement.P03.Lemmas.Peel.Quotients
public import QLStatement.P03.Text.Two.Ideal

/-! TRUSTED; no machine here. Paper 3, Section 17.2: notions for the output of Peel and the probability that it fails.
Each statement is made for the algorithm as it is printed and for the algorithm under the rules of Appendix B.3. A run
is described by the history and the basis of the last block (`Desk.runFrom`, steps 1 to 3), from which step 4 computes
the output. Nothing is assumed. -/

public section

namespace QL.P03

open InnerProductSpace (gramSchmidt)
open P02 Euclid Real
open QL.Common (RandomFunction SIVP)
open scoped ENNReal

variable {F V K : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n k : ℕ} {S : Interface}

/-! ## Vectors of blocks are represented by lifts -/

/-- The vector of the block, or of its dual, that the lift `u` represents. -/
@[expose] noncomputable def Hist.drawn (φ : V → F) (h : Hist V) (ς : Bool) (u : V) : F :=
  projAlong (spannedLattice (φ ∘ (h.held ς).get)) (φ u)

/-- The signs and the vectors that a list of signs and lifts represents. -/
@[expose] noncomputable def Hist.vectors (φ : V → F) : Hist V → Hist F
  | [] => []
  | p :: h => (p.1, Hist.drawn φ h p.1 p.2) :: vectors φ h

/-- The sublattice `X₂`. -/
@[expose] noncomputable def blockTop (X : Submodule ℤ F) : Hist F → Submodule ℤ F
  | [] => X
  | p :: h => bif p.1 then blockTop X h else hyper (blockTop X h) p.2

/-- The sublattice `X₁`. -/
@[expose] noncomputable def blockBot (X : Submodule ℤ F) : Hist F → Submodule ℤ F
  | [] => ⊥
  | p :: h => bif p.1 then preim (blockBot X h) (blockTop X h) (ℤ ∙ p.2) else blockBot X h

/-- The history as seen from `X^ς`: the sign `ς` becomes `+`. -/
@[expose] def Hist.turn {V : Type} (h : Hist V) (ς : Bool) : Hist V := h.map fun p => (p.1 == ς, p.2)

/-- The sublattice `X₂` of `X^ς`, where `M^ς = X₂/X₁`. -/
noncomputable abbrev Hist.top (φ : V → F) (X : Submodule ℤ F) (h : Hist V) (ς : Bool) : Submodule ℤ F :=
  blockTop (side X ς) ((h.vectors φ).turn ς)

/-- The computations of Algorithm 17.9 on the basis `B` of `X`; the bases are those of Lemma 1.2 and Fact 1.1 (b). -/
@[expose] noncomputable def Desk.ideal (P : PeelPar n) (t : ℝ) (X : Submodule ℤ F) (B : Fin k → F) : Desk F F ℝ where
  toRules := .ideal P t X id
  φ := id
  quot h := .pure (Classical.epsilon fun C : List F => IsBasis C.get (block X (h.vectors id)) ∧
    maxGramSchmidtNorm C.get ≤ maxGramSchmidtNorm B)
  side h ς := Classical.epsilon fun C : List F => IsBasis C.get (P03.side (block X (h.vectors id)) ς)
  ofFull C v :=
    Classical.epsilon fun C' : List F => IsBasis C'.get (spannedLattice C.get) ∧
      maxGramSchmidtNorm C'.get ≤ maxGramSchmidtNorm v.get
  lift h ς x := Classical.epsilon fun v => v ∈ h.top id X ς ∧ h.drawn id ς v = x
  shorten _ _ := .pure
  gen h y := Classical.epsilon fun v => v ∈ h.top id X true ∧ inner ℝ (h.drawn id false y) v = 1
  reduce := .pure

/-! ## Normalized log-profiles and norm concentration -/

/-- The function `Ā(t)` of a finite sequence. -/
@[expose] noncomputable def areaBar {ι : Type} [Fintype ι] (p : ι → ℝ) (t : ℝ) : ℝ := ∑ i, max (p i - t) 0

/-- P03 Definition 17.8: the normalized log-profile. -/
@[expose] noncomputable def normProfile (b : Fin k → F) (i : Fin k) : ℝ :=
  logb 2 (‖gramSchmidt ℝ b i‖ / normalizedDet (spannedLattice b))

/-- The entry of the normalized log-profile that a vector yields. -/
@[expose] noncomputable def drawnEntry (X : Submodule ℤ F) (p : Bool × F) : ℝ :=
  logb 2 ((bif p.1 then ‖p.2‖ else ‖p.2‖⁻¹) / normalizedDet X)

/-- The bound of Lemma 17.10. -/
@[expose] noncomputable def PeelPar.bound (P : PeelPar n) (t : ℝ) : ℝ :=
  P.j₁ + 1 / 2 * P.r₁ * exp (-((n / P.r₁ * t - P.w') / P.w)) + 3 / 2 * rstar P.nb

/-- (Norm concentration) for a vector that is drawn in rank `r` at the squared width `s`. -/
@[expose] def Conc (s : ℝ) (r : ℕ) (x : F) : Prop := s * (r / (8 * π)) ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ s * r

namespace Desk

variable (d : Desk F V K) (u : Subs S V K) (P : PeelPar n)

/-- The squared width after the history `h`. -/
@[expose] def widthAt (h : Hist V) (ς : Bool) : K :=
  if P.r₁ < n - h.length then d.first h else d.width h ς (d.side h ς)

/-- The probability of a dual step after the history `h`. -/
abbrev probAt (h : Hist V) : K := d.prob h (d.side h true)

/-- P03 (Norm concentration) -/
@[expose] def Flat : Hist V → Prop :=
  Hist.All fun h ς v => Conc (d.val (d.widthAt P h ς)) (n - h.length) (h.drawn d.φ ς v)

/-- The run returns `⊥` or violates (Norm concentration). -/
@[expose] def Fails (o : Option (Hist V × List V)) : Prop := ¬∃ p ∈ o, d.Flat P p.1

/-- The output `B'` of step 4 is a basis of `X`, and the conclusion of Lemma 17.10 holds for `t₊ = t`, whatever the
subroutines answer, as long as no sign of probability `0` occurs. -/
@[expose] def Profiled [Enc V] [Enc K] (t : ℝ) (X : Submodule ℤ F) : Prop :=
  ∀ (S : Interface) (u : Subs S V K) ans, (∀ h, (u.flip (d.probAt h)).Sure ans (sign (d.val (d.probAt h)) · ≠ 0)) →
    ∀ h C, (d.runFrom u P []).Out ans (some (h, C)) → ∃ B', (d.reduce (d.ordered h C)).Out ⊤ B' ∧
      IsBasis (d.fam B') X ∧ ∀ H₁, cZero ≤ H₁ → H₁ ≤ 2 * P.w - cZero → d.Flat P h →
        (∀ i, normProfile (d.fam B') i ≤ t) ∧ areaBar (normProfile (d.fam B')) (t - H₁) ≤ H₁ * P.bound t

end Desk

/-- No assumption. P03 Lemma 17.10: with real numbers, for every lattice; with real numbers and the computations on
vectors of Appendix B.3; under all rules of Appendix B.3, where `W = 4^w` and `T = 4^(t₊)` are rational. -/
@[expose] def PeelProfile : Prop := ∀ [SivpMethods] [Enc ℝ] n (P : PeelPar n), P.Valid →
  (∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Enc F] X (B : Fin n → F) t,
    IsBasis B X → P.w ≤ t → (Desk.ideal P t X B).Profiled P t X) ∧
  ∀ Θ B : List (QVec n), Indep Θ → Θ.length = n → IsBasis (fam B) (latL Θ) →
    (∀ t, P.w ≤ t → (idealDesk P t Θ B).Profiled P t (latL Θ)) ∧
    ∀ W T : ℚ, 0 < W → W ≤ T → P.w = logb 2 W / 2 →
      (Desk.rat (ratRules P.nb W T Θ) Θ B).Profiled P (logb 2 T / 2) (latL Θ)

/-! ## The probability of failure -/

/-- The number `ε = 3 · 2^(-5n)` of Appendix B.3. -/
@[expose] noncomputable def epsB (n : ℕ) : ℝ := 3 * 2⁻¹ ^ (5 * n)

/-- The bound `e^(-ε) 2^(t₊) nd(X)/(ω √n)` for the Gram-Schmidt norms of the input of Peel. -/
@[expose] noncomputable def PeelPar.input (P : PeelPar n) (t ε : ℝ) (X : Submodule ℤ F) : ℝ :=
  exp (-ε) * 2 ^ t * normalizedDet X / (omega P.nb * √n)

/-- `𝒜`, which may use coins and `ℛ`, solves SIVP within `γ` in every rank `r ≤ r₁`, except with probability
`2^(-r)`. -/
@[expose] def SolvesSivpWith (ℛ : RandomFunction TransQ TransA)
    (𝒜 : ∀ r, QMat r → Alg TransAsk (Option (Fin r → QVec r))) (γ : ℝ) (r₁ : ℕ) : Prop :=
  ∀ r M, 1 ≤ r → r ≤ r₁ → Common.HasIndependentColumns M →
  ∃ μ, (𝒜 r M).Distributed (.fresh (besideBits ℛ)) μ ∧ 1 - 2⁻¹ ^ r ≤ (SIVP r γ).wins M μ

/-- The probability that Peel returns `⊥` or violates (Norm concentration), for `Θ ∼ ν`, independent answers with the
laws `A` and the worst basis `B` of `X` with `‖B̃‖ ≤ e^(-ε) 2^t nd(X)/(ω √n)`. This covers every dependence
of `B` on the random variables of (Perturbed Haar) and on coins that are independent of those of Peel. -/
@[expose] noncomputable def peelFailure [Enc K] (A : ∀ q, PMF (S.Answer q)) (ν : PMF (QMat n)) (P : PeelPar n) (t ε : ℝ)
    (d : List (QVec n) → List (QVec n) → Desk (Vec (Fin n)) (QVec n) K) (u : Subs S (QVec n) K) : ℝ≥0∞ :=
  ∑' Θ, ν Θ * ⨆ (B) (_ : IsBasis (fam B) (latL (cols Θ)) ∧ maxGramSchmidtNorm (fam B) ≤ P.input t ε (latL (cols Θ))),
    .ofReal (((d (cols Θ) B).runFrom u P []).chance (.fresh A) {o | (d (cols Θ) B).Fails P o})

/-- No assumption. P03 Lemma 17.12, as printed and under the rules of Appendix B.3, where `W = 4^w` and `T = 4^(t₊)` are
rational. -/
@[expose] def PeelRarelyFails : Prop :=
  ∀ [SivpMethods] [Enc ℝ] n (P : PeelPar n) (ν : PMF (QMat n)) (ℛ : RandomFunction TransQ TransA),
    P.Valid → End.Perturbed ν → (∀ 𝒜 t, SolvesSivp 𝒜 P.γ P.r₁ → P.w ≤ t →
      peelFailure (S := TransAsk ⊞ idealSig n) (Sum.rec (besideBits ℛ) (idealAnswers 𝒜)) ν P t 0 (idealDesk P t)
        (idealSubs _ n) ≤ .ofReal (6 * 0.74 ^ rstar P.nb)) ∧
    ∀ 𝒜 (W T : ℚ), SolvesSivpWith ℛ 𝒜 P.γ P.r₁ → 0 < W → W ≤ T → P.w = logb 2 W / 2 →
      peelFailure (besideBits ℛ) ν P (logb 2 T / 2) (epsB n) (fun Θ => .rat (ratRules P.nb W T Θ) Θ) (ratSubs 𝒜 W) ≤
        .ofReal (6 * 0.74 ^ rstar P.nb)

end QL.P03
