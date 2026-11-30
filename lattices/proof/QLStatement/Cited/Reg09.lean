/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Ring
public import QLStatement.Cited.Reaches
public import PaperDetails.Common.Residues
public import PaperDefs.Common.Probability

/-! TRUSTED. Regev, On lattices, learning with errors, random linear codes, and cryptography [Reg09], with explicit
constants. Nothing is assumed. Distances are statistical distances; the modulus, `p` in the source, is `q`. -/

public section

namespace QL.Reg09

open Common Cryptography Real Matrix Filter Crypto
open Euclid (smoothingParameter)
open Lwe (absoluteResidue)

/-! ## Theorem 3.1, and the algorithms for `GIVP`, `SIVP`, `GapSVP` by Lemmas 3.17, 2.12 and 3.20 -/

/-- An algorithm that is given `m` samples, whose second components have `p` binary digits, and returns a secret. -/
abbrev Solver (n m q p : ℕ) : Type := RandomFunction (Samples (ZMod q) (ZMod (2 ^ p)) m n) fun _ => Fin n → ZMod q

/-- The hypotheses of Theorem 3.1. The algorithms are given a rational number `a` close to `α`. If `α` is rational, take
`a = α`: then `W` is to find every secret with probability `2/3`. Otherwise probability `3/4` and the first
`lg (12 m q)` binary digits of `α` suffice (`Setting.of_digits`). -/
structure Setting {n m q p : ℕ} [NeZero q] (α : ℝ) (a : ℚ) (W : Solver n m q p) : Prop where
  n_pos : 1 ≤ n
  α_pos : 0 < α
  lt : α < 1
  le : α ≤ a
  le_one : a ≤ 1
  large : 2 * √n < α * q
  finds : ∀ s, 2 / 3 + m * (a / α - 1) ≤ ((lweTorusAt m q p α s).bind W).prob {o | o = some s}

/-- The distance from `D_(L,r)`, for `r > √(2 n) η_ε(L)/α`. The algorithm makes `κ` attempts in Lemma 3.7 and takes `k`
samples in Lemma 3.6 (printed: `κ = k = n`). -/
@[expose] noncomputable def distance (n m k κ : ℕ) (ε : ℝ) : ℝ :=
  2 ^ 30 * (n + m + κ + 12) ^ 9 * (√ε + 1 / 2 ^ n + 1 / √2 ^ κ + exp (-k / 40000))

/-- The dimension and the numbers of repetitions are large compared with `(n + m + 12)^c`. -/
structure Large (n m k κ c : ℕ) : Prop where
  le : κ ≤ 2 * n
  dim : (n + m + 12) ^ c ≤ 2 ^ n
  reps : 1 / √2 ^ κ + exp (-k / 40000) ≤ 2 / (n + m + 12) ^ c

/-- The factor `Õ(n/α)` for `SIVP`. -/
@[expose] noncomputable def factor (n m : ℕ) (α : ℝ) : ℝ := 12 * n * √(log (n + m + 12)) / α

/-- Nothing is assumed; the bounds say something only in large ranks (for example `n = 4096`, `κ = 2 n`, `k = 40000 n`:
`exists_setting_circuit`; for `k = κ = n` see `FromCircuits`).
Reg09 Theorem 3.1 (`Q₁`); with Lemma 3.17, `GIVP` within `2 √2 n η_ε(L)/α`, and with Lemma 2.12, `SIVP`
within `Õ(n/α)` (`Q₂`); with Lemmas 3.20 and 2.11, `GapSVP` within `100 √2 n/α` (`Q₃`). The algorithms are given a
quantum circuit over `G` (a standard set of gates, see `AsPrinted`) that solves `LWE`; `k ≤ 20000 κ`. They are given
the numbers `z`; their time is polynomial in `u` and the length of the input. -/
@[expose] def FromCircuit (G : Type) [Gates G] [Gates.Matrices G] [Enc G] (Q₁ Q₂ Q₃ : QProg) : Prop :=
  ∀ (n m q p k κ : ℕ) [NeZero q] (α : ℝ) (a : ℚ) (b : QBox G),
  Setting (n := n) (m := m) (q := q) (p := p) α a b.orc → k ≤ 20000 * κ →
    let u := n + m + p + k + κ
    let z := (n, m, q, p, k, κ, a)
    (∀ ε > 0, Access.Samples b.access Q₁ u z n (√(2 * n) * smoothingParameter ε · / α < ·) (distance n m k κ ε)) ∧
    (∀ ε > 0, Access.Solves b.access Q₂ u z (GIVP n (2 * √2 * n / α) (smoothingParameter ε))
      (1 - givpErr n (distance n m k κ ε))) ∧
    (Large n m k κ 28 → Access.Solves b.access Q₂ u z (SIVP n (factor n m α)) (2 / 3)) ∧
    Access.Solves b.access Q₃ u z (GapSVP n (100 * √2 * n / α)) (1 - gapErr n (distance n m k κ (2⁻¹ ^ n))) ∧
    (Large n m k κ 64 → Access.Solves b.access Q₃ u z (GapSVP n (100 * √2 * n / α)) (2 / 3))

/-- Nothing is assumed. The same in the printed form: the circuits `b n` use polynomially many samples, the numbers of
repetitions are `k = κ = n`, and the errors are negligible. -/
@[expose] def FromCircuits (G : Type) [Gates G] [Gates.Matrices G] [Enc G] (Q₁ Q₂ Q₃ : QProg) : Prop :=
  ∀ (m q p : ℕ → ℕ) [∀ n, NeZero (q n)] (α : ℕ → ℝ) (a : ℕ → ℚ) (b : ℕ → QBox G), PolyBounded m →
    Reaches (fun n => (b n).access) (fun n => n + m n + p n + n + n) (fun n => (n, m n, q n, p n, n, n, a n))
      (fun n => Setting (n := n) (m := m n) (q := q n) (p := p n) (α n) (a n) (b n).orc) (· < ·) α
      (fun n => factor n (m n) (α n)) Q₁ Q₂ Q₃

/-! ## Section 5: the public key cryptosystem -/

section
variable {n m q : ℕ}

/-- Public keys `(a_i, b_i)`, `i = 1, …, m`. -/
abbrev PublicKey (n m q : ℕ) : Type := Samples (ZMod q) (ZMod q) m n

/-- Encryptions `(a, b)` of a bit. -/
abbrev Encryption (n q : ℕ) : Type := (Fin n → ZMod q) × ZMod q

/-- What an adversary is given: the public key and an encryption. -/
abbrev View (n m q : ℕ) : Type := PublicKey n m q × Encryption n q

/-- `⌊q/2⌋` -/
@[expose] def half (q : ℕ) : ZMod q := (q / 2 : ℕ)

/-- The encryption of the bit `c` with the subset `S`. -/
@[expose] def encryptWith (pk : PublicKey n m q) (c : Bool) (S : Fin m → Bool) : Encryption n q :=
  (∑ i with S i, pk.1 i, (if c then half q else 0) + ∑ i with S i, pk.2 i)

/-- Encryption: the subset is uniform. -/
@[expose] noncomputable def encrypt (pk : PublicKey n m q) (c : Bool) : PMF (Encryption n q) :=
  (uniformLaw (Fin m → Bool)).map (encryptWith pk c)

/-- Decryption: the bit is `0` (`false`) if `b - ⟨a, s⟩` is closer to `0` than to `⌊q/2⌋`. -/
@[expose] def decrypt (s : Fin n → ZMod q) (x : Encryption n q) : Bool :=
  ¬absoluteResidue (x.2 - x.1 ⬝ᵥ s) < absoluteResidue (x.2 - x.1 ⬝ᵥ s - half q)

/-- `Ψ̄_α`: the integer nearest to a Gaussian of width `α q`, modulo `q`. -/
noncomputable abbrev psiBar (q : ℕ) (α : ℝ) : PMF (ZMod q) := (floorLaw (α * q) (1 / 2)).map (↑)

/-- `χ^(⋆k)`: the sum of `k` independent samples from `χ`. -/
@[expose] noncomputable def sumLaw (χ : PMF (ZMod q)) (k : ℕ) : PMF (ZMod q) := (iid χ k).map fun e => ∑ i, e i

/-- A public key with the law `R` and an encryption of `c`. -/
@[expose] noncomputable def view (R : PMF (PublicKey n m q)) (c : Bool) : PMF (View n m q) :=
  R.bind fun pk => (encrypt pk c).map (pk, ·)

variable [NeZero q]

/-- The public key and the private key. -/
@[expose] noncomputable def keyGen (n m : ℕ) (χ : PMF (ZMod q)) : PMF (PublicKey n m q × (Fin n → ZMod q)) :=
  (uniformLaw _).bind fun s => (lweSamplesAt (iid χ m) s).map (·, s)

/-- The decryption of an encryption of `c`. -/
@[expose] noncomputable def roundTrip (n m : ℕ) (χ : PMF (ZMod q)) (c : Bool) : PMF Bool :=
  (keyGen n m χ).bind fun k => (encrypt k.1 c).map (decrypt k.2)

/-- The advantage `|p₀(W) - p₁(W)|` (proof of Lemma 5.4). -/
@[expose] noncomputable def cpaAdv (χ : PMF (ZMod q)) (W : View n m q → PMF Bool) : ℝ :=
  testAdvantage W (view ((keyGen n m χ).map Prod.fst) false) (view ((keyGen n m χ).map Prod.fst) true)

end

end QL.Reg09
