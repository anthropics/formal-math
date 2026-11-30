/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Gauss.Form.SamplingInstance
public import QL.Text.Alg.Semantics.Wp
public import QL.Text.Alg.Semantics.Rules
public import QLStatement.Base.Tie.Gauss.Oracle

/-! # Algorithms with a sampling oracle (P01 Definition 9.5; Definition 9.7) -/

public section

open scoped ENNReal

namespace QL

variable {I : SamplingInstance} {n : ℕ} {ans : AllowedAnswers SamplingAndCoins} {p : SamplingAndCoins.Query → ℝ≥0∞}
  {τ : ℝ≥0∞}

theorem OnInstance.mono {D D' : ℕ} (h : D ≤ D') : ∀ q, OnInstance D q → OnInstance D' q
  | .inl _, hq => ⟨hq.1, hq.2.1, hq.2.2.trans h⟩
  | .inr _, hq => hq

theorem asks_sample {ok} (h : ok (.inl I)) : (sample I).Asks ans ok := .ask h
theorem asks_coins {ok} (h : ok (.inr n)) : (coins n).Asks ans ok := .ask h
theorem wp_sample (E : Fn SamplingAndCoins) (f) : (sample I).wp E τ f = E (.inl I) f := rfl
theorem wp_coins (E : Fn SamplingAndCoins) (f) : (coins n).wp E τ f = E (.inr n) f := rfl

/-- A function that is at most `x + y` on an event of probability `r` under the discrete Gaussian, else at most `y`. -/
theorem wp_sample_le (h : I.Valid) {A : Set (Fin I.D → ℤ)} {r : ℝ} {x y : ℝ≥0∞} {f} (hr : I.law.prob A ≤ r)
    (hx : ∀ a ∈ A, f a ≤ x + y) (hy : ∀ a ∉ A, f a ≤ y) :
    (sample I).wp (gauss.fn p) τ f ≤ p (.inl I) + (.ofReal (r + I.eps) * x + y) :=
  Laws.fn_le_of_pr (L := gauss) (q := .inl I) (fun _ hμ => ((hμ.1 h).pr_le A).trans (by gcongr)) hx hy

theorem wp_coins_le {A : Set (Fin n → Bool)} {r : ℝ} {x y : ℝ≥0∞} {f}
    (hr : (PMF.uniformOfFintype (Fin n → Bool)).prob A ≤ r) (hx : ∀ a ∈ A, f a ≤ x + y) (hy : ∀ a ∉ A, f a ≤ y) :
    (coins n).wp (gauss.fn p) τ f ≤ p (.inr n) + (.ofReal r * x + y) :=
  Laws.fn_le_of_pr (L := gauss) (q := .inr n) (fun _ hμ => hμ ▸ hr) hx hy

/-! ## Short answers -/

/-- P01 Definition 9.5: a sampling oracle returns at most `β' ^ c_s` bits on an instance of bit length `β'`. -/
@[expose] def sampAns (cs : ℕ) : AllowedAnswers sampSig := fun I y => leafCount y ≤ leafCount I ^ cs

/-- The answers of a sampling oracle, and any random bits. -/
@[expose] def baseAns (cs : ℕ) : AllowedAnswers SamplingAndCoins := (sampAns cs).add ⊤

/-- Gaussian sampling oracles for the constant `c_s` (P01 Definition 9.5), and fair bits. -/
@[expose] noncomputable def gaussBits (cs : ℕ) : Laws SamplingAndCoins := (gaussOn (sampAns cs)).add .fair

theorem gaussBits_subset (cs : ℕ) : ∀ q, gaussBits cs q ⊆ gauss q
  | .inl _ => fun _ h => ⟨h.1, fun _ _ => trivial⟩
  | .inr _ => fun _ h => h

theorem gaussBits_ans (cs : ℕ) : ∀ q a, (gaussBits cs).ans q a → baseAns cs q a
  | .inl _ => fun a ⟨_, h, e⟩ => h.2 a e
  | .inr _ => fun _ _ => trivial

instance {cs : ℕ} : (gaussBits cs).Within (baseAns cs) := ⟨gaussBits_ans cs⟩

theorem good_gaussBits (cs : ℕ) (p) : ((gaussBits cs).fn p).Good (baseAns cs) := Laws.Within.good p

end QL
