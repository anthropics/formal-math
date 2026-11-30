/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Long.Closings.Opens

/-! # Levels that depend on the numbers that are told -/

public section

namespace QL.Long

open scoped Function

/-- One level for each list of numbers. -/
abbrev Tiers : Type := {Λ : List ℕ → Set ℕ // ∀ ps, (Λ ps).Subsingleton}

theorem Levels.exists_tiers {ι : Type} {ps : ι → List ℕ} {Λ : ι → Set ℕ} (h : Levels (Eq on ps) Λ) :
    ∃ τ : Tiers, Λ = fun i => τ.1 (ps i) := by
  have found i : Function.extend ps Λ (fun _ => ∅) (ps i) = Λ i :=
    Function.FactorsThrough.extend_apply (fun i i' => h.1 i i') ..
  refine ⟨⟨Function.extend ps Λ fun _ => ∅, fun l => ?_⟩, (funext found).symm⟩
  by_cases told : ∃ i, ps i = l
  · obtain ⟨i, rfl⟩ := told
    exact found i ▸ h.2 i
  · simp [Function.extend_apply' _ _ _ told]

/-- The calls of the text are runs of circuits in `R`, by plans that depend on the numbers only. -/
theorem Tiers.exists_books (τ : Tiers) {S : Interface} {R : ∀ q, Set (InputTrial (S.Answer q))}
    {t : ∀ q, Alg runSig (S.Answer q)} {kind : S.Query → ℕ} (answers : AnswersOn R t kind) :
    ∃ books : Books, ∀ {ps P input} {m : ℕ} {α : Type} {u : Alg S α} {spells : BitVec m → α → Prop},
      (∀ B, Sees B (τ.1 ps) → Executes .empty ⊤ ps input P ((u.subst t).Shown (display B)) spells) →
        RunsOnInputs P ps input R u spells (books ps .nil).1 kind :=
  (Long.exists_books (ps := id) (key := fun _ => .nil) answers ⟨fun _ _ e => congrArg (τ.1 ·.1) e, τ.2⟩).imp
    fun _ runs ps => runs ps

/-- The same for a family of situations. -/
theorem Levels.exists_books {ι : Type} {ps : ι → List ℕ} {Λ : ι → Set ℕ} (h : Levels (Eq on ps) Λ) {S : Interface}
    {R : ∀ q, Set (InputTrial (S.Answer q))} {t : ∀ q, Alg runSig (S.Answer q)} {kind : S.Query → ℕ}
    (answers : AnswersOn R t kind) :
    ∃ books : Books, ∀ i {P input} {m : ℕ} {α : Type} {u : Alg S α} {spells : BitVec m → α → Prop},
      (∀ B, Sees B (Λ i) → Executes .empty ⊤ (ps i) input P ((u.subst t).Shown (display B)) spells) →
        RunsOnInputs P (ps i) input R u spells (books (ps i) .nil).1 kind :=
  Long.exists_books (key := fun _ => .nil) answers (h.mono fun _ _ => congrArg Prod.fst)

/-- The first of the numbers is told. -/
theorem indifferent_head {ι : Type} {m : ι → ℕ} {more : ι → List ℕ} : Indifferent (Eq on fun i => m i :: more i) m :=
  fun _ _ e => (List.cons.inj e).1

end QL.Long
