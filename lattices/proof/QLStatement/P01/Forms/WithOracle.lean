/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tasks.Quick
public import QLStatement.Base.Tie.Run.Replies
public import QLStatement.Base.Tie.Text.Queries
public import QLStatement.P01.Data.Formats
public import QLStatement.Base.Lattice.Realized
public import QLStatement.P01.Text.Decoding.Samples
public import QLStatement.Base.Math.ListSpan

/-! TRUSTED. Part 2 of paper 1: classical algorithms with a filtration oracle (Definition 9.10). Nothing is assumed. -/

public section

namespace QL.ModuleLattices

open Common Real
open Crypto (Prog Adjoin)

/-- A chain of sublattices as it is sent: generators of each term. -/
abbrev SentChain (x : FiltQuery) : Type := List (List (Fin x.r → ℤ))

/-- The oracle `f` sends the HNF bases of the terms. -/
noncomputable abbrev sending (f : ∀ y, filtSig.Answer y) (y : FiltQuery) : SentChain y := (f y).map basisRows

/-- The text `t`, for an oracle whose message might spell no answer; that of the filtration oracle always does. -/
@[expose] def hearing {γ : Type} (t : Alg filtSig γ) : Alg (askSig FiltQuery SentChain) γ :=
  t.subst (S := filtSig) fun y =>
    (Alg.ask (S := askSig FiltQuery SentChain) y).bind fun o => .pure ((o.getD []).map (listSpan ℤ))

/-- Given `x`, the deterministic program `P` executes `t` with the filtration oracle, whose queries and answers travel
bit by bit, and returns a `good` output within `T β^C` steps, those of the exchanges included. At most `Q` queries
are asked, at most `d m` of ring degree `m`, all nonzero module lattices, `ok` and of at most `(j β)^C` bits. -/
@[expose] def WithOracle {α γ : Type} [Enc α] [Enc γ] (P : Prog (Adjoin (Adjoin Empty)) Empty) (C j T : ℕ) (x : α)
    (t : Alg filtSig γ) (ok : FiltQuery → Prop) (Q : ℕ) (d : ℕ → ℕ) (good : γ → Prop) : Prop :=
  filtrationProblem.Total ∧ ∀ f, (∀ y, filtrationProblem.IsInstance y → filtrationProblem.IsSolution y (f y)) →
    AsksInBits (sending f) P x (hearing t) (T * (bitSize x + 2) ^ C : ℕ) good ∧
    ∀ l o, t.Shown (.queries (Alg.graph f)) l (some o) → l.length ≤ Q ∧ (∀ m, (l.map (·.n)).count m ≤ d m) ∧
      ∀ y ∈ l, filtrationProblem.IsInstance y ∧ ok y ∧ bitSize y ≤ (j * (bitSize x + 2)) ^ C

variable (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) (ϱ : ℝ)

/-- `l` is the list of all `x ∈ Λ` with `‖t - x‖ ≤ ϱ`. -/
@[expose] def ModuleLattice.Lists (l : List (Fin Λ.r → ℤ)) : Prop :=
  l.Nodup ∧ ∀ x, x ∈ l ↔ ‖rationalPoint Λ.b t - latticePoint Λ.b x‖ ≤ ϱ

/-- The outputs in Theorem 11.14 (a). -/
@[expose] def ModuleLattice.Decodes (J : ℕ) (y : QL.Decoding Λ.r) : Prop :=
  y.elim (Λ.Lists t ϱ) (fun W => W ≠ ⊥ ∧ normalizedDet (latOf Λ.b W) ≤ decodingRatio J * ϱ) ∧
    (decodingRatio J * ϱ < minNormalizedDet (spannedLattice Λ.b) →
      ∃ l, y = .inl l ∧ (l.length : ℝ) ≤ (1 + 2 / decodingRatio J) ^ (J - 1))

variable (P : Prog (Adjoin (Adjoin Empty)) Empty) (C : ℕ)

/-- Theorem 11.14, of Construction 11.13; the input is `(Λ, t, ϱ², J)`. -/
@[expose] def ListDecoding : Prop := ∀ (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) (R : ℚ) (J : ℕ), 0 < R → 1 ≤ J →
  WithOracle P C 1 (2 ^ (J + 1) ^ 2) (Λ.data, t, R, J) (decode Λ.n Λ.query.q t R J) (IsDecodingQuery Λ.n Λ.k J)
    (1 + Λ.n.log2) 1 (Λ.Decodes t √R J)

/-- Corollary 12.2; the input is `(q, A, u, ω², J, ϱ²)`, with the rank `d`. -/
@[expose] def Solutions : Prop :=
  ∀ (a d m q : ℕ) (A : Rows (m * d) (2 ^ a)) (u : Rows m (2 ^ a)) (ωsq : ℚ) (J : ℕ) (R : ℚ),
    1 ≤ d → 1 ≤ m → 2 ≤ q → 1 ≤ ωsq → 1 ≤ J → 0 < R →
    WithOracle P C 1 (2 ^ (J + 1) ^ 2) (d, q, A, u, ωsq, J, R) (solutionRows q A u ωsq J R)
      (IsDecodingQuery (2 ^ a) (d + m) J) (1 + a) 1 (IsAnswer q A u √ωsq √R (decodingRatio J * √R))

/-- Corollary 11.15, of Construction 11.13 for `J = 1`; the input is `(Λ, t, ϱ²)`. -/
@[expose] def UniqueDecoding : Prop := ∀ (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) (R : ℚ), 0 < R →
  WithOracle P C 1 1 (Λ.data, t, R) (decode Λ.n Λ.query.q t R 1) (fun y => y.n = Λ.n ∧ y.k = Λ.k + 1) 1 1
    fun y => y.elim (Λ.Lists t √R) (fun W => W ≠ ⊥ ∧ normalizedDet (latOf Λ.b W) ≤ 2 * √R) ∧
      (2 * √R < minNormalizedDet (spannedLattice Λ.b) → ∃ l, y = .inl l ∧ l.length ≤ 1)

/-- The number `ϱ²` in the proof of Corollary 11.17 is computed in time polynomial in `g`, `J` and the bit length. -/
@[expose] def QuickGap [gapTask.Method] : Prop := gapTask.Quick fun (_, g, _, J) => g + J

/-- Corollary 11.17, with the queries as in the text after Theorem B; the input is `(Λ, t, γ)`, the output is
`(ϱ², list)`. -/
@[expose] def DecodingBelow : Prop := ∃ _ : gapTask.Method, QuickGap ∧
  ∀ (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) (γ : ℚ), 1 < γ →
  WithOracle P C (leastListIndex γ) (2 ^ (C * (leastListIndex γ + 1) ^ 2)) (Λ.data, t, γ)
    (decodeBelow Λ.n Λ.query.q t γ)
    (fun y => y = Λ.query ∨ IsDecodingQuery Λ.n Λ.k (leastListIndex γ) y ∧ (2 < γ → y.n = Λ.n ∧ y.k = Λ.k + 1))
    (if 2 < γ then 2 else 2 + Λ.n.log2) (if Λ.n = · then 2 else 1)
    fun y => minNormalizedDet (spannedLattice Λ.b) / γ ≤ √y.1 ∧ Λ.Lists t √y.1 y.2 ∧
      y.2.length ≤ (1 + 2 / decodingRatio (leastListIndex γ)) ^ (leastListIndex γ - 1)

end QL.ModuleLattices
