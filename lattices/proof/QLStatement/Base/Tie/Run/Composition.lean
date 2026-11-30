/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Vegas

/-! TRUSTED; no machine here. Paper 1, Lemma 23.3. Nothing is assumed. -/

public section

open scoped ENNReal

namespace QL.Counting

/-- The situation of Lemma 23.3. 𝔄 is the text `t`, which calls the oracles of `S` (sampling oracle, random bits) and of
`S'`; a query `q` to `S'` is an input of P_i, `i = kind q`, with the correct answers `cor q`, and 𝔅_i is the text `h q`.
The oracles with answers in `ans` are the sampling oracles, those with laws in `L` the Gaussian ones. -/
structure Composes {S S' : Interface} {α ι : Type} [DecidableEq ι] (ans : AllowedAnswers S) (L : Laws S)
    (p : S.Query → ℕ)
    (t : Alg (S ⊞ S') α) (h : ∀ q : S'.Query, Alg S (S'.Answer q)) (kind : S'.Query → ι) (cor : AllowedAnswers S')
      (ok : S'.Query → Prop)
    (P : α → Prop) (T₀ : ℝ≥0∞) (I T : ι → ℝ≥0∞) : Prop where
  /-- Gaussian oracles are sampling oracles, and one exists (the text before Lemma 23.3) -/
  gaussian : ∀ q, L q ⊆ Laws.on ans q ∧ (L q).Nonempty
  /-- a correct answer exists on the inputs without `ok`; on the other inputs one exists by (iii) -/
  answerable : ∀ q, ¬ok q → ∃ a, cor q a
  /-- (i) -/
  out : ∀ O : (S ⊞ S').Oracle, (∀ k q, O k q ∈ (Laws.on ans).add (.on cor) q) →
    ∀ n x a, t.run O n [] 0 x ≠ 0 → x.out = some a → P a
  /-- (ii); to make a call to a 𝔅_i counts as one step of 𝔄 outside the calls, here and in `Alg.answer` -/
  outside : ∀ O : (S ⊞ S').Oracle, (∀ k q, O k q ∈ L.add (.on cor) q) → ∀ n,
    ∑' x, t.run O n [] 0 x * steps (Sum.elim p 1) x ≤ T₀ ∧ ∀ i, ∑' x, t.run O n [] 0 x * calls kind i x.history ≤ I i
  /-- (iii), the inputs -/
  inputs : ∀ O : (S ⊞ S').Oracle, (∀ k q, O k q ∈ (Laws.on ans).add (.on cor) q) →
    ∀ n x, t.run O n [] 0 x ≠ 0 → ∀ q a, ⟨.inr q, a⟩ ∈ x.history → ok q
  /-- (iii), the algorithms -/
  inside : ∀ q, ok q → LasVegas ans L p (h q) (cor q) (T (kind q))

/-- LEMMA 23.3. The bounds are numbers, so their sum is finite. -/
@[expose] def Composition : Prop :=
  ∀ (S S' : Interface) (α ι : Type) [Fintype ι] [DecidableEq ι] (ans : AllowedAnswers S) L p (t : Alg (S ⊞ S') α)
    h (kind : S'.Query → ι)
    cor ok P T₀ I T, Composes ans L p t h kind cor ok P T₀ I T → T₀ + ∑ i, I i * T i ≠ ⊤ →
      LasVegas ans L p (t.answer h) P (T₀ + ∑ i, I i * T i)

end QL.Counting
