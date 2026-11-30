/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Lemmas.GoodString
public import QLStatement.P03.PartOne

/-! TRUSTED. Paper 3, Section 11: the algorithms of Proposition 11.4, of the proof of Theorem 5.1 (a), of Lemma 11.6 and
of Proposition 11.7. Nothing is assumed. -/

public section

namespace QL.P03

open QL.Common Real

variable (G : Type) [Gates G] [Gates.Matrices G] [Enc G] {n : ℕ} {α γ : Type} [Enc α] [Enc γ]

/-- Given `x`, the program `P` follows `A`, with circuits over `G`, for every distinguisher `𝒟` with `p` bits of
precision: at most `Q` coherent calls, circuits of size at most `N` times a polynomial in the size of `x` (a call or a
reflection is one step), an output whose law satisfies `Φ`; `e` is the degree of the polynomial. A second program is
given `𝒟` and has these circuits run gate by gate: `W` says so, for `𝒟`, the size of the circuits, a property of their
list, and the law. -/
@[expose] def WithCalls (P : PolyOracleProgram) (e p : ℕ) (x : α) (A : Printed γ) (Q N : ℕ)
    (W : QuantumCircuit G → ℕ → (List (Template G) → Prop) → (PMF (Option γ) → Prop) → Prop)
    (Φ : (Grid p n → PMF Bool) → PMF (Option γ) → Prop) : Prop :=
  ∀ (D : QuantumCircuit G) acc, IsTest D (n * p) → Tests D (fun y => List.ofFn (vecBits p y)) acc →
    let N := N * ((bitsOf x).length + 2) ^ e
    P.Coherent 0 x D Q N (Φ acc) G ∧ (∀ E, P.Asks 0 x (D.spec G) E → W D N E (Φ acc)) ∧
      P.Follows D 0 x (A.within fun t => t.bind fun y => .pure (some y)) G

/-- A probabilistic algorithm `P₁` that runs `𝒟`, and a quantum algorithm that makes coherent calls: `P₂` generates the
circuits, `R₂` is given `𝒟` and has them run gate by gate. `e` is the degree of the polynomial in `WithCalls`, and the
records of gates are longer by `l` for longer gates. -/
structure Twin : Type 1 where
  P₁ : Runner
  (P₂ R₂ : PolyOracleProgram)
  (e l : ℕ)

variable {G} in
/-- P03 (Time), (Worst-case bounds). Both algorithms carry out the text `t`, whose calls ask for means with no better
accuracy than `ε₀`: `P₁` with at most `R` runs, each of which costs a polynomial in the size of `x`; `P₂` with at most
`c` coherent calls, in circuits of size `c + 1` times such a polynomial. Gate by gate (`R₂`), a call costs such a
polynomial plus a constant times the number of qubits of `𝒟`; on the machine, one more than the number of calls times
such a polynomial plus a constant times `|𝒟|`, times the words `ω` for the number of a qubit. The number `T` of Fact A.3
for `ε₀` fixes `ω` and the format of the queries; `R₂` is not told it. -/
@[expose] def Twin.Estimates [Reals] [P02.Turns] (T : Twin) (Z : Glue G) (width : Crypto.LenExpr) (p : ℕ) (x : α)
    (t : Alg (meanSig n) γ) (ε₀ : ℚ) (R c : ℝ) (Φ : (Grid p n → PMF Bool) → PMF (Option γ) → Prop) : Prop :=
  (∀ acc, T.P₁.Runs ⌈R⌉₊ x acc (Φ acc)) ∧ T.P₁.Executes x (t.subst (meanC p)) ∧
    WithCalls G T.P₂ T.e p x (.calling t (meanP p)) ⌈c⌉₊ (⌈c⌉₊ + 1)
      (fun D _ => T.R₂.UnrollsPerCall T.l Z width T.P₂ x D (.basis 0) (2 ^ lgT ε₀) ⌈c⌉₊) Φ

variable {G} in
/-- The same for a text that asks for `k` means with the accuracy `ε₀` and the error probability `ε'/k`: the times are
bounded in terms of the numbers of runs and of calls (`2 T` for the `2 T - 1` of Fact A.3); these are at most `R`
and `c`. -/
@[expose] def Twin.EstimatesEach [Reals] [P02.Turns] (T : Twin) (Z : Glue G) (width : Crypto.LenExpr) (p : ℕ) (x : α)
    (t : Alg (meanSig n) γ) (k : ℕ) (ε₀ ε' : ℚ) (R c : ℝ) (Φ : (Grid p n → PMF Bool) → PMF (Option γ) → Prop) : Prop :=
  let runs : ℕ := k * copies ε₀ (ε' / k)
  let calls : ℕ := k * (2 * reps (ε' / k) * 2 ^ lgT ε₀)
  runs ≤ R ∧ calls ≤ c ∧ T.Estimates Z width p x t ε₀ runs calls Φ

/-- A circuit with an input register, which NOT gates load: for `(k, g, g')`, the gate `g` is applied if the bit number
`k` of the input is set, and `g'` if it is not. -/
structure Reading : Type where
  rest : Template G
  load : List (ℕ × Placed rest.qubits G × Placed rest.qubits G)
  nots : ∀ c ∈ load, ∀ g ∈ [c.2.1, c.2.2], ∃ g₀ : Placed rest.qubits, g₀.gate = .x ∧ g.operator = g₀.operator

variable {G} in
/-- The circuit with the input `y`. -/
@[expose] def Reading.on (S : Reading G) (y : List Bool) : Template G :=
  ⟨_, _, (1, S.load.map fun c => .gate (bif y.getD c.1 false then c.2.1 else c.2.2)) :: S.rest.blocks⟩

/-- P03 (Oblivious circuits). Given `x t`, the program `P` has the same circuits run in all runs and for all
distinguishers on `a` input qubits; they are chosen by the length of the target `t`, which they read from a register. -/
@[expose] def Oblivious (P : PolyOracleProgram) (a : ℕ) (x : γ → α) : Prop :=
  ∃ S : ℕ → List (Reading G), ∀ t (D : QuantumCircuit G), IsTest D a →
    P.Asks 0 (x t) (D.spec G) (· = (S (bitsOf t).length).map (·.on (bitsOf t)))

/-- P03 (Precision), (Worst-case bounds). The output has at most `b` bits in every run, and it is `good` except with
probability `ε'`. -/
@[expose] def Mostly (b : ℕ) (ε' : ℝ) (good : γ → Prop) (μ : PMF (Option γ)) : Prop :=
  (∀ y, some y ∈ μ.support → (bitsOf y).length ≤ b) ∧ 1 - ε' ≤ μ.prob {o | ∃ y ∈ o, good y}

/-- `m`, `p`, `h_ψ` and the logarithms of `J`, `1/ε` and `1/ε'`. -/
@[expose] def precSize (m p hψ J : ℕ) (ε ε' : ℚ) : ℕ := m + p + hψ + J.size + ⌈1 / ε⌉₊.size + ⌈1 / ε'⌉₊.size + 2

/-! The methods that fix `H²`, `J` and `κ`, hence which strings are good, are the same in the four statements. -/

variable [Reals]

/-- P03 Proposition 11.4; a bit of the input chooses the part, `g` chooses between `Y^g` and `Y^w`, `H` computes `h₁`,
`C` is the constant in the numbers of runs and calls, and `d` the degree of the polynomials in (Precision). In the order
of the clauses: (Precision) for `h₁`, (Oblivious circuits), part (a), part (b). The gates `Z` around the copies may
depend on the programs. -/
@[expose] def Estimation (T : Twin) (H : PolyOracleProgram) (C d : ℕ) : Prop :=
  ∃ (Z : Glue G) (width : Crypto.LenExpr) (_ : P02.Turns),
  ∀ n p (B : RatMatrix n n) (τ2 : ℚ) (J hψ : ℕ) (ψ : Rep ℚ n) (ε ε' : ℚ) m, Site B τ2 J hψ ψ → Errs ε ε' →
    let h₁ := hTarget n p m J hψ ε
    H.Maps 0 ((n, p, hψ), m, J, ε) h₁ ∧ h₁ ≤ hTarget n p (m + 1) J hψ ε ∧ h₁ ≤ precSize m.size p hψ J ε ε' ^ d ∧
    ∀ w₀ (w : Fin m → _) g, ψ.Mid B τ2 w₀ → (∀ i, ψ.Mid B τ2 (w i)) →
      let x t := ((B, τ2, ψ), (UnaryNumber.mk p, UnaryNumber.mk J, UnaryNumber.mk hψ), (ε, ε'), (w₀, w), g, t)
      let k := ψ.k
      let f (acc : Grid p n → PMF Bool) := ψ.acc B τ2 (accOf B acc)
      let b := precSize m p hψ J ε ε' ^ d
      (∀ part : Bool, Oblivious G T.P₂ (n * p) fun t => (part, x t)) ∧ ∀ t,
      (T.EstimatesEach Z width p (true, x t) (rowEst B τ2 J hψ ψ w₀ ε ε') k (rowErr k ε) ε'
        (C * k ^ 2 / ε ^ 2 * log (2 * k / ε')) (C * k * √k / ε * log (2 * k / ε')) fun acc =>
          Mostly b ε' fun y => ‖ψ.row B τ2 y - grd (f acc) (ψ.zeta B τ2 w₀)‖ ≤ ε) ∧
      T.EstimatesEach Z width p (false, x t) (tiltEst B τ2 J hψ ψ w g t ε ε') m (tiltErr m J ε) ε'
        (C * m ^ 2 * (1 + cJ J) ^ 2 / ε ^ 2 * log (2 * m / ε')) (C * m * √m * (1 + cJ J) / ε * log (2 * m / ε'))
        fun acc μ => ∀ u, (∀ i, |t i - Sp.co u i| ≤ 2⁻¹ ^ h₁) →
          Mostly b ε' (fun y => ‖toSpace y - extraVec g J (f acc) (fun i => ψ.zeta B τ2 (w i)) u‖ ≤ ε) μ

/-- P03 Theorem 5.1, proof of (a): the first algorithm and its quantum variant, with the steps «The estimates» (the
numbers of runs and calls, (11.3)), «The output» and «Running time»; `C` and `C'` are the constants in the numbers of
runs and of calls. -/
@[expose] def FirstAlgorithm (T : Twin) (C C' : ℕ) : Prop := ∃ (Z : Glue G) (width : Crypto.LenExpr) (_ : P02.Turns),
  ∀ n p (hn : 0 < n) (B : RatMatrix n n) (τ2 δ ε : ℚ), HasIndependentColumns B → 0 < τ2 → 0 < δ → δ ≤ 1 →
    0 < ε → ε < 1 → let ℓ := log (2 * n / δ)
    T.Estimates Z width p (B, τ2, δ, ε, UnaryNumber.mk p) (prep B τ2 δ ε p hn) (rowErr n (prepErr n δ))
      (C * (n * ⌈1 / δ⌉₊) ^ 14 * (1 + ⌈1 / ε⌉₊.size)) (C' * n ^ 7 / δ * ℓ ^ (3 / 2 : ℝ) * (ℓ + log (1 / ε)))
      fun acc μ => δ ≤ advantage B p √τ2 acc → (1 : ℝ) - ε ≤ μ.prob {o | match o.join with
        | none => False
        | some (.inl d) => ShortDual B (√(kappa n δ) / √τ2) d
        | some (.inr s) => s.Good acc ∧ s.B = B ∧ s.τ2 = τ2 ∧ s.δ = δ}

omit [Reals] in
/-- `n^4.5 δ⁻¹ ℓ^(5/2) log(2ℓ) log(2nℓ)` with `ℓ = ln(2n/δ)`. -/
@[expose] noncomputable def decodingCalls (n : ℕ) (δ : ℝ) : ℝ :=
  let ℓ := log (2 * n / δ)
  n ^ (4.5 : ℝ) / δ * ℓ ^ (5 / 2 : ℝ) * log (2 * ℓ) * log (2 * n * ℓ)

/-- P03 Lemma 11.6; `H` computes `h₂`, `d` is the degree of the bound for `h₂`, `C` is the constant in the numbers of
runs and of calls, and `l` is `λ`. A string is read as a `Str` with `n ≥ 1`, `0 < δ ≤ 1`; the rest of Definition 11.5 is
checked by the text. -/
@[expose] def Decoding (T : Twin) (H : PolyOracleProgram) (C d : ℕ) : Prop :=
  ∃ (Z : Glue G) (width : Crypto.LenExpr) (_ : P02.Turns),
  ∀ n p (s : Str n p), Range n s.δ → H.Maps 0 s s.hTwo ∧ s.hTwo ≤ ((bitsOf (s.B, s.τ2, s.δ)).length + p + 2) ^ d ∧
    ∀ t, T.Estimates Z width p (s, t) (s.decodeFin t) (tiltErr s.rows.length s.J s.ε) (C * (n * ⌈1 / s.δ⌉₊) ^ 14)
      (C * decodingCalls n s.δ) fun acc μ =>
      μ none = 0 ∧ ∀ (l : Fin s.ψ.k → ℤ) u, s.Good acc → (∀ i, |t i - (l i + Sp.co u i)| ≤ 2⁻¹ ^ s.hTwo) →
        GoodErr s.J s.θ (s.f acc) s.ζ s.row u → 1 - 1e-5 ≤ μ.prob {some l}

/-- P03 Proposition 11.7. The decoder is written down over `G`; `P`, `R`, `e`, `l` and `Z` are as in `ThmA`, where `Z`
may depend on the programs, and `C` is the constant in the number of calls. -/
@[expose] def Sampling (P R : PolyOracleProgram) (e l C : ℕ) : Prop :=
  ∃ (Z : Glue G) (width : Crypto.LenExpr) (_ : Means) (_ : P02.Prep.Angles) (_ : Draw.Reals),
  ∀ n p (s : Str n p), s.Formed →
    let _ := Alphabet.of G
    WithCalls G P e p s s.samplerP ⌊C * decodingCalls n s.δ⌋₊ ⌈1 / s.δ⌉₊
      (fun D N E Φ => R.Unrolls l Z width P s D (.basis 0) N E Φ) fun acc μ =>
      (∀ o ∈ μ.support, ∃ x, o = some (s.pointOf x)) ∧ (s.Good acc → μ.totalVariation (s.gauss.map some) ≤ 1 / 40)

end QL.P03
