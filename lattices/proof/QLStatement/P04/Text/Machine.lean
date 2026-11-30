/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P04.Text.Estimate
public import PaperDetails.P04.Algorithms

/-! TRUSTED; no machine here. Paper 4, Proposition A.1: the machines in place of Algorithms 6.2 and 7.14. -/

public section

namespace QL.P04

open Matrix Real

variable {n f : ℕ}

/-- The vector `v = Σ̂ ξ`, for `Σ̂ = R` and `ξ = 2^(-⌊ν/4⌋) z`. -/
@[expose] def drawn (ν : ℕ) (R : Op n f ℚ) (z : Fin n × Fin f → ℤ) : Matrix (Fin n) (Fin f) ℚ :=
  Matrix.ofPairs (R *ᵥ fun p => z p / 2 ^ (ν / 4))

/-- Appendix A.3, sampling of `x`: the approximation `Σ̂` of `Σ^(1/2)`. -/
@[expose] def rootHat (ν : ℕ) (S : Op n f ℚ) : Alg coinSig (Op n f ℚ) := do
  .step [9, 3, 7] (roundMat (ν / 4) ((← diagonalize ν S).sqrt ν))

/-- `v = Σ̂ ξ` for `Σ̂ = R`, where `2^⌊ν/4⌋ ξ` has independent discrete Gaussian entries of width `√w`. -/
@[expose] noncomputable def drawV [Draw.Reals] (ν : ℕ) (w : ℚ) (R : Op n f ℚ) :
    Alg coinSig (Matrix (Fin n) (Fin f) ℚ) := do
  let z ← Alg.tab fun _ => sampleZ w 0 ν
  .step [9, 3, 13] (drawn ν R z)

variable (P : Par) (ν : ℕ)

/-- The procedures of Appendices A.1 to A.3 that make the choices, with precision `ν`: a reduced basis, an approximate
square root, the vector `z` in step 4 of Algorithm 5.5, the dichotomy, the case (Dual), the number `c` in `x = c v`, and
a place in a list (of several candidates the first is taken). -/
@[expose] noncomputable def pickHat : ∀ q, Alg coinSig ((pickSig ℚ P.n).Answer q)
  | .inl x => lllText x.2
  | .inr (.inl x) => Alg.tick.bind fun _ => chooseRoot ν x.2
  | .inr (.inr (.inl x)) => chooseFlat ν x.2.1 x.2.2
  | .inr (.inr (.inr (.inl x))) => dichotomy P.h ν x.2
  | .inr (.inr (.inr (.inr (.inl x)))) => dualCase P.h P.eps ν x.2.1 x.2.2
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => chooseScale P.s ν x.2
  | .inr (.inr (.inr (.inr (.inr (.inr _))))) => Alg.tick.bind fun _ => .pure (0 : ℕ)

/-- Step 3 of Algorithm 7.11: `Σ̂` and a width near `2^⌊ν/4⌋ √(2π)` (its square `w`) are computed, and the matrices `v`
are drawn as in Appendix A.3. -/
@[expose]
noncomputable def candidateHat [Draw.Reals] [HasApp (2 * π)] (x : Cand ℚ P.n) :
    Alg coinSig ((candSig ℚ P.n).Answer x) := do
  let R ← rootHat ν x.S
  let w ← .step [9, 3, 7, 1] (4 ^ (ν / 4) * app (2 * π) ν)
  candidate P x (drawV ν w R)

/-- The polynomial that defines the precision. -/
@[expose] def precision (N : ℕ) : ℕ := N ^ 11

/-- The precision `ν`, for inputs of bit length `β`. -/
@[expose] def Par.prec (β : ℕ) : ℕ := precision (P.ms + 2 ^ P.lg + β)

/-- The numbers `r_*, M, ε, T, s, α̂, g`. -/
@[expose] noncomputable def Par.numbers : ℕ × ℕ × ℚ × ℕ × ℕ × ℚ × ℕ := (P.rs, P.M, P.eps, P.T, P.s, P.ah, P.g)

variable [Draw.Reals] [HasApp (2 * π)] (a : ℚ) (L : Matrix (Fin P.n) (Fin P.n) ℚ) (d : ℚ)

/-- The estimates are computed as in Appendix A.5, for `a = α²`; the choices are made as in Appendices A.1 to A.3. -/
@[expose] noncomputable def stepHat : ∀ q, Alg P.Coins ((stepSig ℚ P.n).Answer q)
  | .inl x => estimateHat P a ν x
  | .inr q => (pickHat P ν q).inl

/-- The same, and step 3 of Algorithm 7.11 is carried out. -/
@[expose] noncomputable def rungHat : ∀ q, Alg P.Coins ((rungSig ℚ P.n).Answer q)
  | .inl q => stepHat P ν a q
  | .inr x => (candidateHat P ν x).inl

variable (β : ℕ)

/-- The machine in place of Algorithm 6.2, for an input of bit length `β`. -/
@[expose] noncomputable def fineHat : Alg P.Coins Bool := do
  let _ ← .step [9, 0, 1] (P.numbers, P.J)
  let ν ← .step [9, 0] (P.prec β)
  (fine L d).subst (stepHat P ν a)

/-- The machine in place of Algorithm 7.14. -/
@[expose] noncomputable def coarseHat : Alg P.Coins Bool := do
  let _ ← .step [9, 0, 2] (P.numbers, P.h, P.W)
  let ν ← .step [9, 0] (P.prec β)
  (coarseText L d).subst (rungHat P ν a)

/-- The text `t`, with a further call at the beginning of each round of a loop. -/
@[expose] def marked {S : Interface} : {α : Type} → Alg S α → Alg (S ⊞ .fn Unit fun _ => Unit) α
  | _, .pure a => .pure a
  | _, .note v => .note v
  | _, .ask q => (Alg.ask q).inl
  | _, .bind t k => (marked t).bind fun a => marked (k a)
  | _, .loop b s => .loop (fun s => (Alg.ask ()).inr.bind fun _ => marked (b s)) s

/-- If the calls of `t` are answered by the procedures `h`, no run makes more than `N` calls and rounds of loops. -/
@[expose] def Counted {S S' : Interface} {α : Type} (t : Alg S α) (h : ∀ q, Alg S' (S.Answer q)) (N : ℕ) : Prop :=
  ¬(((marked t).budget N).subst (Alg.either h fun _ => .pure ())).Out ⊤ none

/-- In every run of the first machine, there are at most `1/ε` estimates, choices and rounds. -/
@[expose] def FineCount : Prop := Counted (fine L d) (stepHat P (P.prec β) a) (2 ^ P.lg)

/-- In every run of the second machine, there are at most `1/ε` estimates, choices, steps 3 of Algorithm 7.11 and
rounds; so each step is carried out at most `1/ε` times. -/
@[expose] def CoarseCount : Prop := Counted (coarseText L d) (rungHat P (P.prec β) a) (2 ^ P.lg)

end QL.P04
