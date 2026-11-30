/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Memory.Keeper.Carried

/-! # The same calls among more -/

public section

namespace QL

open Alg Keeper

/-- The same calls, among more. -/
@[expose] def wider (S D₀ D : Interface) : ∀ q : (S ⊞ D).Query, Alg ((S ⊞ D₀) ⊞ D) ((S ⊞ D).Answer q)
  | .inl q => ask (S := (S ⊞ D₀) ⊞ D) (.inl (.inl q))
  | .inr q => ask (S := (S ⊞ D₀) ⊞ D) (.inr q)

theorem sure_wider {S D₀ D : Interface} {ans : AllowedAnswers S} {ans₀ : AllowedAnswers D₀}
    {ansD : AllowedAnswers D} (q) :
    (wider S D₀ D q).Sure ((ans.add ans₀).add ansD) (ans.add ansD q) := by
  cases q <;> exact fun _ => id

theorem asked_wider {S D₀ D : Interface} {α : Type} {ans : AllowedAnswers S} {ans₀ : AllowedAnswers D₀}
    {ansD : AllowedAnswers D} {t : Alg (S ⊞ D) α}
    {q} (o : (t.subst (wider S D₀ D)).Asked ((ans.add ans₀).add ansD) (.inr q)) :
    t.Asked (ans.add ansD) (.inr q) := by
  obtain ⟨_ | _, o, ⟨⟩⟩ := asked_subst o
  exact o.mono sure_wider

theorem answer_wider {S D₀ D : Interface} {α : Type} (t : Alg (S ⊞ D) α)
    (h : ∀ q : D.Query, Alg (S ⊞ D₀) (D.Answer q)) :
    (t.subst (wider S D₀ D)).answer h = t.subst (carry fun q => tick.bind fun _ => h q) := by
  rw [Alg.answer, subst_subst]
  congr 1
  funext q
  cases q <;> rfl

end QL
