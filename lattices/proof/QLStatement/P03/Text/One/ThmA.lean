/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Text.Three.Algorithms
public import QLStatement.P03.Text.One.Decode
public import QLStatement.P03.Text.One.Reversed
public import QLStatement.P03.Text.One.Shot

/-! TRUSTED; no machine here. Paper 3, Section 11.4: the algorithms of Proposition 11.7 and of Theorem A;
the repetitions in the text after Theorem A. -/

public section

namespace QL.P03

open P02 Alg

variable {n p : ℕ}

/-- What follows the preprocessing: a vector is returned, a string is given to the sampler `u`. -/
@[expose] def afterPrep {S : Interface} {p : ℕ} (u : Str n p → Alg S (Fin n → ℚ)) :
    PrepOut n p → Alg S (Option (Fin n → ℚ))
  | none => .pure none
  | some (.inl d) => .pure (some d)
  | some (.inr s) => thrice (u s)

/-- Calls for means, and calls for a sample, given an advice string. -/
abbrev dualSig (n p : ℕ) : Interface := meanSig n ⊞ ⟨Str n p, fun _ => Fin n → ℚ⟩

variable [Reals]

/-- The preprocessing with `ε = 0.02`, and what follows it. -/
@[expose] noncomputable def dualText (hn : 0 < n) (B : Matrix (Fin n) (Fin n) ℚ) (τ2 δ : ℚ) (p : ℕ) :
    Alg (dualSig n p) (Option (Fin n → ℚ)) :=
  (prep B τ2 δ 0.02 p hn).inl.bind (afterPrep fun s => .ask (S := dualSig n p) (.inr s))

variable [Turns]

/-- The decoder is obtained from `decodeGiven`, with quantum estimates: Hadamard gates generate the random bits, the
deterministic parts are reversible circuits, the measurements are omitted. The number `r` of runs of the circuit of
Fact A.3 depends on the string only. `coset` reads the input register, and `code` writes the output with `w` bits for
each coefficient. -/
@[expose] def Str.decoderOf (s : Str n p) {k : ℕ} (e : k = s.ψ.k) (w : ℕ) : Construction := fun _ _ 𝓢 _ _ 𝓤 =>
  ∃ (r : ℕ) (coset : (Fin (k * s.lgR) → Bool) → Coset k s.lgR) (code : Coefficients s.ψ.k → Fin (k * w) → Bool)
    (C : ∀ ⦃a o⦄ (𝓢 : Socket a o), _ → (Fin s.noise₀.len → Bool) → Caller 𝓢.W r (Coefficients s.ψ.k)),
    (∀ c, coset (vecBits s.lgR c) = c) ∧
    (∀ x ω, let t := (s.decodeGiven (coset x ∘ Fin.cast e.symm) ω).subst meanAE
      t.Reversed (aeRun p 𝓢) (C 𝓢 x ω) ∧ ∀ y, t.Out ⊤ y → coefOf k w (code y) = y ∘ Fin.cast e) ∧
    purification (fun _ _ 𝓢 x => ((Caller.of (.coins s.noise₀.len)).bind (C 𝓢 x)).map code) 𝓢 𝓤

variable [Alphabet] [Means] [Prep.Series] [Draw.Reals]

/-- P03 Proposition 11.7, the algorithm: the basis of `X` and `lg R`; the decoder `𝒰`, which is written down once;
`QSample(𝒰, τ/κ, κ/τ)`; then `∑ x_j d_j`. -/
@[expose]
def Str.samplerP (s : Str n p) : Printed (Fin n → ℚ) := fun _ _ 𝓢 script => ∃ (e : s.basis.length = s.ψ.k) (w : ℕ),
  ((qsampleP s.basis s.n₈ s.lgR (s.τ2 / s.κ ^ 2) (s.κ ^ 2 / s.τ2)).afterWriting [11, 7, 2] (s.decoderOf e w)).within
    (fun t => (Alg.step [11, 7, 1] (s.basis, s.lgR)).bind fun _ => t.bind fun x =>
      .step [11, 7, 6] (s.pointOf (x ∘ Fin.cast e.symm))) 𝓢 script

/-- P03 Theorem A, the algorithm: the means are estimated by amplitude estimation, the samples come from the algorithm
of Proposition 11.7. -/
@[expose]
def thmA (B : Matrix (Fin n) (Fin n) ℚ) (τ2 δ : ℚ) (p : ℕ) : Printed (Option (Fin n → ℚ)) := fun _ _ 𝓢 script =>
  ∃ hn, Printed.calling (dualText hn B τ2 δ p) (Sum.rec (meanP p) Str.samplerP) 𝓢 script

/-! ### After Theorem A: repetition, and unknown advantage

`up δ` is a rational number between the bound on the norm and twice this bound. -/

variable (up : ℚ → ℚ) (B : Matrix (Fin n) (Fin n) ℚ) (τ2 : ℚ) (p k : ℕ)

/-- `Bᵀ d` is an integer vector, `d ≠ 0` and `‖d‖ ≤ r`. -/
@[expose] def dualTest (r : ℚ) (d : Fin n → ℚ) : Bool :=
  decide ((∀ j, ((B.transpose.mulVec d) j).den = 1) ∧ d ≠ 0 ∧ normSq d ≤ r ^ 2)

/-- At most `k` runs of `t`, until an output passes the check. -/
@[expose] def checkedRuns (r : ℚ) {S : Interface} (t : Alg S (Option (Fin n → ℚ))) : Alg S (Option (Fin n → ℚ)) := do
  let r ← .step [5, 0, 1] r
  tries k do
    let d ← t
    .step [5, 0, 2] (d.filter (dualTest B r))

/-- The algorithm of Theorem A is repeated. -/
@[expose] def amplifiedA (δ : ℚ) : Printed (Option (Fin n → ℚ)) := (thmA B τ2 δ p).within (checkedRuns B k (up δ))

/-- The value `δ = 2^(-j)` is tried; the output is this `δ` with the vector that the call returns. -/
@[expose] def halving (n j : ℕ) : Alg (.fn ℚ fun _ => Option (Fin n → ℚ)) (Option (ℚ × (Fin n → ℚ))) := do
  let δ ← .step [5, 0, 3] (2⁻¹ ^ j : ℚ)
  let d ← .ask (S := .fn ℚ fun _ => Option (Fin n → ℚ)) δ
  .pure (d.map (δ, ·))

/-- The advantage is not known: the round `j`. -/
@[expose] def halvedA (j : ℕ) : Printed (Option (ℚ × (Fin n → ℚ))) := .calling (halving n j) (amplifiedA up B τ2 p k)

/-- The rounds `j = 0, …, J` in turn, until one of them returns a vector. -/
@[expose] def untoldA (J : ℕ) : Printed (Option (ℚ × (Fin n → ℚ))) :=
  .calling (firstSome (.range (J + 1)) (halving n)) (amplifiedA up B τ2 p k)

end QL.P03
