/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Reaches
public import QLStatement.Base.Model.Unreadable
public import PaperDefs.Common.Probability

/-! TRUSTED. Peikert, Regev, Stephens-Davidowitz, Pseudorandomness of Ring-LWE for any ring and modulus [PRS17], in the
full version of June 4, 2020, which papers 2 and 3 name. Papers 1 and 4 cite ePrint 2017/258; the numbers and
statements (2.2), 2.14, 2.15, 5.1, 5.2 are the same there, the parameters in Section 4 are not. -/

public section

namespace QL.PRS17

open Common Cryptography Real NumberField Module MeasureTheory NumberFields Filter
open Euclid (smoothingParameter)
open scoped nonZeroDivisors

/-! ## Plain `LWE`

Theorem 5.1 and Corollary 5.2 (hardness of plain decision `LWE` for every modulus), with explicit constants. Nothing is
assumed. Distances are statistical distances. -/

/-- A test that is given `m` samples, whose second components have `p` binary digits. -/
abbrev Test (n m q p : ℕ) : Type := RandomFunction (Samples (ZMod q) (ZMod (2 ^ p)) m n) fun _ => Bool

/-- The hypotheses of Theorem 5.1; `κ` is the number in the proof of Lemma 5.4. The algorithms are given a rational
number `a < 1` close to `α`. If `α` is rational, take `a = α`: then the advantage of `W` is to be at least `1/κ`.
Otherwise the advantage `2/κ` and the first `lg (κ m q)` binary digits of `α` suffice (`Setting.of_digits`). -/
structure Setting {n m q p : ℕ} [NeZero q] (κ : ℕ) (α : ℝ) (a : ℚ) (W : Test n m q p) : Prop where
  rank : 1 ≤ n
  samples : 1 ≤ m
  conf : 100 * n ^ 2 * m ≤ κ
  α_pos : 0 < α
  le : α ≤ a
  lt : a < 1
  large : 2 * √n ≤ α * q
  adv : 1 / κ + m * (a / α - 1) ≤ |W.signedAdvantage (lweTorus n m q p α) (uniformLaw _)|

/-- The distance from `D_(L,r)`; as `κ ≥ 100 n²`, it is below 1 only for large `n`. -/
@[expose] noncomputable def distance (n κ : ℕ) (ε : ℝ) : ℝ := κ ^ 182 * (√ε + 1 / 2 ^ n)

/-- `γ' = 31 n √(ln κ) / α` -/
@[expose] noncomputable def factor (n κ : ℕ) (α : ℝ) : ℝ := 31 * n * √(log κ) / α

/-- Nothing is assumed; the bounds say something only for large `n` (`PRS17.exists_setting_circuit` in
`QL/Consistency`), see `FromCircuits`.
PRS17 Theorem 5.1 (`Q₁`) and Corollary 5.2: `GIVP` within `2 √2 n η_ε(L)/α` and `SIVP` within `Õ(n/α)`
(`Q₂`), `GapSVP` within `O(n/α)` (`Q₃`). The algorithms are given a quantum circuit over `G` that solves decision
`LWE`; `G` is a standard set of gates, here and below (see `AsPrinted`). They are given `z`; their time is polynomial
in `u` and the length of their input. -/
@[expose] def FromCircuit (G : Type) [Gates G] [Gates.Matrices G] [Enc G] (Q₁ Q₂ Q₃ : QProg) : Prop :=
  ∀ (n m q p κ : ℕ) [NeZero q] (α : ℝ) (a : ℚ) (b : QBox G),
  Setting (n := n) (m := m) (q := q) (p := p) κ α a b.test →
    let u := n + m + p + κ
    let z := (n, m, q, p, κ, a)
    (∀ ε > 0, Access.Samples b.access Q₁ u z n (√(2 * n) * smoothingParameter ε · / α ≤ ·) (distance n κ ε)) ∧
    (∀ ε > 0, Access.Solves b.access Q₂ u z (GIVP n (2 * √2 * n / α) (smoothingParameter ε))
      (1 - Reg09.givpErr n (distance n κ ε))) ∧
    (κ ^ 184 ≤ 2 ^ n → Access.Solves b.access Q₂ u z (SIVP n (factor n κ α)) (2 / 3)) ∧
    Access.Solves b.access Q₃ u z (GapSVP n (100 * √2 * n / α)) (1 - κ ^ 186 / √2 ^ n)

/-- Nothing is assumed. The same in the printed form: the advantage of the circuits `b n` is at least the inverse of a
polynomial, and the errors are negligible. -/
@[expose] def FromCircuits (G : Type) [Gates G] [Gates.Matrices G] [Enc G] (Q₁ Q₂ Q₃ : QProg) : Prop :=
  ∀ (m q p κ : ℕ → ℕ) [∀ n, NeZero (q n)] (α : ℕ → ℝ) (a : ℕ → ℚ) (b : ℕ → QBox G), PolyBounded κ →
    Reg09.Reaches (fun n => (b n).access) (fun n => n + m n + p n + κ n) (fun n => (n, m n, q n, p n, κ n, a n))
      (fun n => Setting (n := n) (m := m n) (q := q n) (p := p n) (κ n) (α n) (a n) (b n).test) (· ≤ ·) α
      (fun n => factor n (κ n) (α n)) Q₁ Q₂ Q₃

end QL.PRS17
