/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Applied
public import QLStatement.Base.Tie.Given.Made
public import QLStatement.P03.Text.One.Fixed
public import QLStatement.P03.Text.One.Shot

/-! TRUSTED. Paper 3, Part 1: Fact A.3 and the size of the distinguisher in the proof of Corollary 5.2. Nothing is
assumed. -/

public section

namespace QL.P03

open QL.Common Real

variable (G : Type) [Gates G] [Gates.Matrices G] [Enc G]

/-! ## Fact A.3 -/

open _root_.Classical in
/-- The circuit of Fact A.3, with `T = 2^l` and phase shifts within `2^(-q)`. The unitary `𝒜` is the given
circuit, and the fixed qubit is its first output qubit. -/
@[expose] noncomputable def estimator [P02.Turns] (q l : ℕ) ⦃a o : ℕ⦄ (𝓢 : Socket a o) : Caller 𝓢.W 1 (ZMod (2 ^ l)) :=
  AE.circuit (𝓢.call fun _ => false) (fun _ => false) 𝓢.zero (fun y => (List.ofFn y).headD false) (AE.fourier q l)

/-- It is run once. -/
@[expose] def estimating [P02.Turns] (q l : ℕ) : Printed (Option (ZMod (2 ^ l))) :=
  (Printed.once (estimator q l)).within fun t => t.bind fun y => .pure (some y)

/-- P03 Fact A.3, for `T = 2^l`. The circuit consists of gates in `G`, so that the phase shifts are approximated, by
`τ`; this lowers the probability by at most `2^(-k)`, for a given `k`. In the forms of Theorem A: `P` generates the
circuit without being given `𝒜`, `R` writes it out, and `P'` applies it to the qubits of the machine, in time `T |𝒜|`
times a polynomial in `l`, `k` and `lg |𝒜|`. The records of gates are longer by `e` for longer gates, and `C` is the
degree of the polynomial in the size `N` of the circuit, where a call is one step. -/
@[expose] def AmplitudeEstimation (P R : PolyOracleProgram) (P' : PolyQuantumProgram) (C : ℕ) : Prop :=
  ∃ e Z width, ∃ τ : P02.Turns, ∀ (l k : ℕ) (A : QuantumCircuit G), IsTest A 0 → ∃ μ,
    let x := (unary l, unary k)
    let Q := 2 * 2 ^ l - 1
    let N := 2 ^ l * ((bitsOf x).length + 2) ^ C
    let a₀ := A.prob (fun _ => false) fun _ => true
    let Φ (μ : PMF (Option (ZMod (2 ^ l)))) := 8 / π ^ 2 - 2⁻¹ ^ k ≤ μ.prob {o | ∃ y ∈ o,
      |sin (π * y.val / 2 ^ l) ^ 2 - a₀| ≤ 2 * π * √(a₀ * (1 - a₀)) / 2 ^ l + π ^ 2 / (2 ^ l) ^ 2}
    Φ μ ∧ P.Coherent 0 x A Q N (· = μ) G ∧
      (∀ E, P.Asks 0 x (A.spec G) E → R.Unrolls e Z width P x A (.basis 0) N E (· = μ)) ∧
      P'.Applies e Z P x A Q (2 ^ l) (2⁻¹ ^ (bitsOf x).length) Φ ∧ P.Follows A 0 x (@estimating τ (k + l + 6) l) G

/-! ## The proof of Corollary 5.2 -/

/-- P03 Corollary 5.2, last sentence of the proof: the size of `𝒟` is that of `𝒟₀` plus a polynomial in `m`, `n`,
`log q`, `p` and `j`. `M` computes the template `S` of `𝒟` without being given `𝒟₀`, and `𝒟` is `S`, written out. -/
@[expose] def FeedingSize (M : PolyOracleProgram) (C : ℕ) : Prop :=
  ∀ (m n q g : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (α2 δ : ℚ), 1 ≤ m → 1 ≤ n → 2 ≤ q → 1 ≤ g → 0 < α2 → 0 < δ → δ ≤ 1 →
    let p := fixP m q g α2 δ
    let j := fixJ n q δ
    ∃ S : Template G, M.Maps 0 (A, q, g, α2, δ) S ∧ ∀ D₀ : QuantumCircuit G, IsTest D₀ (m * Nat.clog 2 (g * q)) →
      S.WellFormed D₀.inputQubits D₀.outputQubits ∧
        S.Builds D₀ (feeding q g (qBasisQ q A) (reduceMod q A) p j) (m * p) 1 ∧
      ∃ D Z, IsTest D (m * p) ∧ Copied S D₀ D Z ∧ D.size ≤ D₀.size + (m + n + q.size + p + j) ^ C

end QL.P03
