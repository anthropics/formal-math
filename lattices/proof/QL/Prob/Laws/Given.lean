/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Distance.Rules

/-! # The law given an event, also for events of probability zero -/

public section

namespace PMF

variable {α β γ : Type*} {μ : PMF α} {A : Set α} {a : α}

open Classical in
/-- The law given `A`; the law itself if `A` has probability zero. -/
@[expose] noncomputable def given (μ : PMF α) (A : Set α) : PMF α :=
  if h : ∃ a ∈ A, a ∈ μ.support then μ.filter A h else μ

theorem exists_of_pr_ne_zero (h : μ.prob A ≠ 0) : ∃ a ∈ A, a ∈ μ.support := by
  by_contra! none
  exact h (pr_eq_zero fun a ha hA => none a hA ha)

theorem given_of_pr_ne_zero (h : μ.prob A ≠ 0) : μ.given A = μ.filter A (exists_of_pr_ne_zero h) :=
  dite_eq_left (exists_of_pr_ne_zero h)

theorem given_of_pr_eq_zero (h : μ.prob A = 0) : μ.given A = μ :=
  dite_eq_right fun ex => (μ.pr_pos ex).ne' h

theorem mem_support_of_given (h : a ∈ (μ.given A).support) : a ∈ μ.support := by
  by_cases zero : μ.prob A = 0
  · exact given_of_pr_eq_zero zero ▸ h
  · exact ((mem_support_filter_iff _).1 (given_of_pr_ne_zero zero ▸ h)).2

theorem mem_of_given (pos : μ.prob A ≠ 0) (h : a ∈ (μ.given A).support) : a ∈ A :=
  ((mem_support_filter_iff _).1 (given_of_pr_ne_zero pos ▸ h)).1

theorem pr_mul_real_given [Decidable (a ∈ A)] : μ.prob A * (μ.given A).real a = if a ∈ A then μ.real a else 0 := by
  by_cases zero : μ.prob A = 0
  · rw [zero, zero_mul]
    split_ifs with mem
    · exact (real_eq_zero fun ha => (μ.pr_pos ⟨a, mem, ha⟩).ne' zero).symm
    · rfl
  · rw [given_of_pr_ne_zero zero, real_filter]
    by_cases mem : a ∈ A <;> simp [mem, mul_div_cancel₀ _ zero]

theorem tv_given (μ : PMF α) (A : Set α) : (μ.given A).totalVariation μ ≤ μ.prob Aᶜ := by
  by_cases zero : μ.prob A = 0
  · simp [given_of_pr_eq_zero zero, pr_nonneg]
  · exact given_of_pr_ne_zero zero ▸ tv_filter ..

/-- First the value of `f`, then the sample given that value. -/
theorem map_eq_bind_given (μ : PMF α) (f : α → β) :
    (μ.map fun x => (f x, x)) = (μ.map f).bind fun y => (μ.given {x | f x = y}).map (y, ·) := by
  classical
  refine ext_real fun ⟨y, x⟩ => ?_
  rw [real_bind_map_prod, real_map _ f, pr_mul_real_given]
  split_ifs with value
  · exact value ▸ μ.real_map_of_injective (e := fun x => (f x, x)) (fun _ _ e => congrArg Prod.snd e) x
  · exact (real_map ..).trans (pr_eq_zero fun _ _ e => value (by cases e; rfl))

@[inherit_doc map_eq_bind_given]
theorem bind_given (μ : PMF α) (f : α → β) (k : β → α → PMF γ) :
    ((μ.map f).bind fun y => (μ.given {x | f x = y}).bind (k y)) = μ.bind fun x => k (f x) x := by
  simpa only [pmf] using congrArg (·.bind fun p => k p.1 p.2) (μ.map_eq_bind_given f).symm

/-- The second component first, then the first component with its conditional law. -/
theorem exists_eq_bind_cond (μ : PMF (α × β)) : ∃ W : β → PMF α, (∀ a b, μ (a, b) = μ.map Prod.snd b * W b a) ∧
    μ = (μ.map Prod.snd).bind fun b => (W b).map (·, b) := by
  let W (b) := (μ.given {x | x.2 = b}).map Prod.fst
  have joint : μ = (μ.map Prod.snd).bind fun b => (W b).map (·, b) := by
    simpa only [W, pmf] using (μ.bind_given Prod.snd fun b x => pure (x.1, b)).symm
  exact ⟨W, fun a b => (congrFun (congrArg _ joint) _).trans
    (bind_map_apply _ W (a₀ := b) (b₀ := a) (by simp [and_comm])), joint⟩

open Finset in
theorem given_uniformOfFinset {s : Finset α} (hs : s.Nonempty) {p : α → Prop} [DecidablePred p]
    (h : (s.filter p).Nonempty) : (uniformOfFinset s hs).given {x | p x} = uniformOfFinset _ h := by
  classical
  have pos : (uniformOfFinset s hs).prob {x | p x} ≠ 0 := by simp [pr_uniformOfFinset, h.ne_empty, hs.ne_empty]
  refine ext_real fun x => mul_left_cancel₀ pos (pr_mul_real_given.trans ?_)
  by_cases x ∈ s <;> by_cases p x <;> simp [pr_uniformOfFinset, real, h.ne_empty, div_eq_inv_mul, *]

end PMF
