/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Lemmas.Peel.Output

/-! TRUSTED; no machine here. Paper 3, Appendix B: bi-Lipschitz isomorphisms; the peeling of `X` that Peel defines and
its coupling with a peeling of `Y`. Nothing is assumed. -/

public section

namespace QL.P03

open P02 Euclid Real Submodule
open QL.Common (RandomFunction)
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator

/-! ## Bi-Lipschitz isomorphisms -/

section
variable {E E' : Type} [NormedAddCommGroup E] [NormedAddCommGroup E'] {X : Submodule ℤ E} {Y : Submodule ℤ E'}

/-- P03 Definition B.2: `f` is `e^(ε/2)`-bi-Lipschitz. -/
@[expose] def BiLip (ε : ℝ) (f : X ≃+ Y) : Prop :=
  ∀ x : X, exp (-ε) * ‖x‖ ^ 2 ≤ ‖f x‖ ^ 2 ∧ ‖f x‖ ^ 2 ≤ exp ε * ‖x‖ ^ 2

/-- The image `f(X₁)` of a sublattice. -/
@[expose] def image (f : X ≃+ Y) (X₁ : Submodule ℤ E) : Submodule ℤ E' := span ℤ {y | ∃ x : X, x.1 ∈ X₁ ∧ (f x).1 = y}

end

/-! ## Peelings with the choices of Peel -/

variable {F V K : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ} {S : Interface}

/-- Choices as in Peel: the sign is `-` with probability `p`, and the width depends on the sign. -/
structure RandStrategy (E : Type) : Type where
  go : Hist E → Prop
  p : Hist E → ℝ
  s : Hist E → Bool → ℝ

open Classical in
/-- One step, given the history but not the coins. -/
@[expose] noncomputable def RandStrategy.step (ρ : RandStrategy F) (X : Submodule ℤ F) (h : Hist F) : PMF (Hist F) :=
  if Defined X h ∧ ρ.go h then
    (sign (ρ.p h)).bind fun ς => (cosetLaw (side (block X h) ς) (ρ.s h ς) 0).map fun x => (ς, x) :: h
  else .pure h

/-- The number of vectors that are drawn until the rank is `r_* - 1`. -/
@[expose] noncomputable def PeelPar.steps (P : PeelPar n) : ℕ := n + 1 - rstar P.nb

/-- The choices of Algorithm 17.9 for a lattice of determinant `v`, with `U₀ - U` lowered by `η`. -/
@[expose] noncomputable def PeelPar.strategy (P : PeelPar n) (t η v : ℝ) : RandStrategy F where
  go h := h.length + rstar P.nb ≤ n
  p h := if P.r₁ < n - h.length then 0 else
    min 1 (2 ^ n * max (t - P.w' - logb 2 (vol v h ^ ((n - h.length : ℕ) : ℝ)⁻¹ / v ^ (n : ℝ)⁻¹) - η) 0)
  s h ς := (if P.r₁ < n - h.length then 2 ^ t * v ^ (n : ℝ)⁻¹ else
    2 ^ P.w * (bif ς then vol v h else (vol v h)⁻¹) ^ ((n - h.length : ℕ) : ℝ)⁻¹) / √(n - h.length : ℕ)

/-- (Norm concentration) for the vector `x` drawn after `h`, at the width of Algorithm 17.9 rounded down by a factor in
`[e^(-ε), 1]`. -/
@[expose] def ConcAt (P : PeelPar n) (t ε : ℝ) (X : Submodule ℤ F) (h : Hist F) (ς : Bool) (x : F) : Prop :=
  ∃ s ∈ Set.Icc ((exp (-ε) * (P.strategy t 0 (covolume X)).s h ς) ^ 2) ((P.strategy t 0 (covolume X)).s h ς ^ 2),
    Conc s (n - h.length) x

/-- The sign `ς` has positive probability after `h`, if `U₀ - U` is lowered by at most `η`. -/
@[expose] def Possible (P : PeelPar n) (t η : ℝ) (X : Submodule ℤ F) (h : Hist F) (ς : Bool) : Prop :=
  ∃ a ∈ Set.Icc ((P.strategy t η (covolume X)).p h) ((P.strategy t 0 (covolume X)).p h), sign a ς ≠ 0

/-- The last inequality of Definition 17.11, with `b` for `8.27`. -/
@[expose] def Balanced (b : ℝ) (Λ : Submodule ℤ F) : Prop :=
  successiveMinimum Λ (latticeRank Λ) ≤ b * √(latticeRank Λ) * normalizedDet Λ

/-- P03 Definition 17.11: a step in which `x` is drawn from `Λ` at width `s` is good. -/
structure GoodStep (Λ : Submodule ℤ F) (s : ℝ) (x : F) : Prop where
  prim : IsPrim Λ x
  lt : 0.26 * s ^ 2 * latticeRank Λ / (2 * π) < ‖x‖ ^ 2
  le : ‖x‖ ^ 2 ≤ 0.99 ^ 2 * s ^ 2 * latticeRank Λ
  bal : Balanced 8.27 Λ

/-- Every step of the history satisfies `R`, a condition on the lattice `Λ`, the width and the vector. -/
@[expose] def AllSteps (R : Submodule ℤ F → ℝ → F → Prop) (c : RandStrategy F) (X : Submodule ℤ F) : Hist F → Prop :=
  Hist.All fun h ς x => R (side (block X h) ς) (c.s h ς) x

/-- All `N` steps of the peeling and its last block are good. -/
@[expose] def AllGood (N : ℕ) (c : RandStrategy F) (X : Submodule ℤ F) (h : Hist F) : Prop :=
  h.length = N ∧ AllSteps GoodStep c X h ∧ Balanced 8.27 (block X h)

/-- The probability that a step or the last block of the peeling of `Y` with the choices of Peel is not good. -/
@[expose] noncomputable def badProb (P : PeelPar n) (t : ℝ) (Y : Submodule ℤ F) : ℝ≥0∞ :=
  (markov ((P.strategy t 0 (covolume Y)).step Y) P.steps []).toOuterMeasure
    {h | ¬AllGood P.steps (P.strategy t 0 (covolume Y)) Y h}

open Classical in
/-- A step of a peeling whose vectors are drawn by an algorithm, which returns `⊥` or fixes the distribution of the
vector, according to `A h ς`. From `⊥` on the samples are exact; the bit is `true` until then. -/
@[expose] noncomputable def stepTill (X : Submodule ℤ F) (c : RandStrategy F) (A : Hist F → Bool → PMF (Option (PMF F)))
    (p : Hist F × Bool) : PMF (Hist F × Bool) :=
  if Defined X p.1 ∧ c.go p.1 then
    (sign (c.p p.1)).bind fun ς => (bif p.2 then A p.1 ς else .pure none).bind fun o =>
      (o.getD (cosetLaw (side (block X p.1) ς) (c.s p.1 ς) 0)).map fun x => ((ς, x) :: p.1, o.isSome)
  else .pure p

/-- A distribution of the output for each text. -/
abbrev OutLaw (S : Interface) : Type 1 := ∀ (α : Type) [Nonempty α], Alg S α → PMF α

open Classical in
/-- The distribution of the output, if there is one, for independent answers with the laws `A`. -/
@[expose] noncomputable def outLaw (A : ∀ q, PMF (S.Answer q)) : OutLaw S := fun _ _ t =>
  if h : ∃ μ, t.Distributed (.fresh A) μ then h.choose else .pure ofNonempty

namespace Desk

variable (d : Desk F V K) (u : Subs S V K) (P : PeelPar n) (Λ : OutLaw S)

/-- The signs and vectors drawn so far. -/
noncomputable abbrev hist (h : Hist V) : Hist F := h.vectors d.φ

/-- The probability of the sign `-`. -/
@[expose] noncomputable def p (h : Hist V) : ℝ := if P.r₁ < n - h.length then 0 else d.val (d.probAt h)

/-- The members of the history are the lifts that the algorithm computes. -/
@[expose] def Kept : Hist V → Prop :=
  Hist.All fun h ς v => ∃ x, d.φ x = h.drawn d.φ ς v ∧ (d.shorten h ς (d.lift h ς x)).Out ⊤ v

/-- The lifts that Peel holds after the history `h`. -/
@[expose] noncomputable def record (h : Hist F) : Hist V := Classical.epsilon fun h' => d.Kept h' ∧ d.hist h' = h

/-- The choices of Peel as functions of the history. -/
@[expose] noncomputable def strat : RandStrategy F where
  go h := h.length + rstar P.nb ≤ n
  p h := d.p P (d.record h)
  s h ς := √(d.val (d.widthAt P (d.record h) ς))

/-- The distribution of the vector that is drawn with the basis `C` at the squared width `s`. -/
@[expose] noncomputable def sampleLaw (C : List V) (s : K) : PMF F := Λ F ((u.draw C s).bind fun x => .pure (d.φ x))

variable [Enc V]

/-- The basis for the sampler: that of Lemma 1.2 in step 1, computed with `𝒜` in step 2. -/
@[expose] noncomputable def basis (h : Hist V) (ς : Bool) : Alg S (Option (List V)) :=
  if P.r₁ < n - h.length then (Alg.compute (d.quot h)).bind fun C => pure (some C)
  else d.withSivp u (d.side h ς) (d.val d.om2) (d.val (d.widthAt P h ς))

open Classical in
/-- Peel returns `⊥` because of an output of `𝒜`, or it has a basis for the sampler, which fixes the distribution of
the vector. In step 1 all signs are `+`. -/
@[expose] noncomputable def drawLaw (h : Hist V) (ς : Bool) : PMF (Option (PMF F)) :=
  if P.r₁ < n - h.length → ς = true ∧ ∀ p ∈ h, p.1 = true then
    (Λ _ (d.basis u P h ς)).map (Option.map fun C => d.sampleLaw u Λ C (d.widthAt P h ς))
  else .pure none

/-- One step of the peeling of `X` that Peel defines; `a = false` stands for the input `B = ⊥`. -/
@[expose] noncomputable def till (X : Submodule ℤ F) (a : Bool) : Hist F × Bool → PMF (Hist F × Bool) :=
  stepTill X (d.strat P) fun h ς => bif a then d.drawLaw u P Λ (d.record h) ς else .pure none

/-- This peeling: it goes on with exact samples if `B = ⊥` or once Peel returns `⊥` because of an output of `𝒜`. -/
@[expose] noncomputable def peelTraj (X : Submodule ℤ F) (a : Bool) : PMF (Hist F) :=
  (markov (d.till u P Λ X a) P.steps ([], true)).map Prod.fst

end Desk

/-! ## The coupling -/

/-- The signs agree, and `e^(ε/2)`-bi-Lipschitz isomorphisms between the blocks, or their duals, map the vectors drawn
from `Y` to those drawn from `X`. -/
@[expose] def Corr (ε : ℝ) (Y X : Submodule ℤ F) : Hist F → Hist F → Prop
  | [], [] => ∃ f : Y ≃+ X, BiLip ε f
  | p :: h, p' :: h' => Corr ε Y X h h' ∧ p.1 = p'.1 ∧
    (∃ f : side (block Y h) p.1 ≃+ side (block X h') p'.1, BiLip ε f ∧ ∃ x, x.1 = p.2 ∧ (f x).1 = p'.2) ∧
    (Defined Y (p :: h) → ∃ f : block Y (p :: h) ≃+ block X (p' :: h'), BiLip ε f)
  | _, _ => False

/-- No assumption. P03 Proposition B.4, given `Y`, `T`, `Θ` and `B`; under the rules `W = 4^w` and `W' = 4^(t₊)` are
rational. The first clause ties `ν` to the runs of Peel: a run that does not return `⊥` draws its vectors. By the
second, `ν` is the peeling of `X` with the choices of Peel, up to the errors of the sampler. The third is the
coupling. -/
@[expose] def PeelCoupling : Prop :=
  ∀ [SivpMethods] n (P : PeelPar n) (ℛ : RandomFunction TransQ TransA) 𝒜 (W W' : ℚ) (Y : Submodule ℤ (Vec (Fin n)))
    (T : Matrix (Fin n) (Fin n) ℝ) (Θ : List (QVec n)) (B : Option (List (QVec n))),
    P.Valid → SolvesSivpWith ℛ 𝒜 P.γ P.r₁ → 0 < W → W ≤ W' → P.w = logb 2 W / 2 → IsDiscreteLattice Y →
      latticeRank Y = n →
    ‖T - 1‖ ≤ 2⁻¹ ^ (5 * n) → let X := linearImage T.lin Y; let t := logb 2 W' / 2; IsBasis (fam Θ) X →
    (∀ b ∈ B, IsBasis (fam b) X ∧ maxGramSchmidtNorm (fam b) ≤ P.input t (epsB n) X) →
      let d := Desk.rat (ratRules P.nb W W' Θ) Θ (B.getD Θ)
      let ν := d.peelTraj (ratSubs 𝒜 W) P (outLaw (besideBits ℛ)) X B.isSome
      (B.isSome → ∀ A : Set _, (d.runFrom (ratSubs 𝒜 W) P []).chance (.fresh (besideBits ℛ))
        {o | ∃ p ∈ o, d.hist p.1 ∈ A} ≤ ν.prob A) ∧
      (markov ((d.strat P).step X) P.steps []).totalVariation ν ≤ P.steps * 2⁻¹ ^ (5 * n) ∧
      ∃ ω : PMF (Hist _ × Hist _), ω.map Prod.fst = markov ((P.strategy t 0 (covolume Y)).step Y) P.steps [] ∧
        ω.map Prod.snd = ν ∧ ω.prob {p | ¬Corr (epsB n) Y X p.1 p.2} ≤ 2⁻¹ ^ (3 * n)

end QL.P03
