/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Asking
public import QL.Prob.Pmf.Mean
public import QL.Tree.Size.Basic

/-! # Answers that are read up to a bound -/

public section

namespace QL.Common

variable {I : Type} {O : I → Type} [∀ x, Enc (O x)]

/-- The oracle `𝒪`, read up to `bd`. -/
@[expose] noncomputable def RandomFunction.clip (bd : I → ℕ) (𝒪 : RandomFunction I O) : RandomFunction I O :=
  fun x => (𝒪 x).map (Common.clip (bd x))

variable {A : Search I O} {bd bd' : I → ℕ} {x : I} {p : ℝ}

/-- Solutions of an instance `x` have size at most `bd x`. -/
@[expose] def Search.Fits (A : Search I O) (bd : I → ℕ) : Prop :=
  ∀ x y, A.IsInstance x → A.IsSolution x y → leafCount y ≤ bd x

theorem Search.Fits.mono (h : A.Fits bd) (le : ∀ x, A.IsInstance x → bd x ≤ bd' x) : A.Fits bd' :=
  fun x y hx hy => (h x y hx hy).trans (le x hx)

section
variable {α : Type} [Enc α] {b : ℕ} {o : Option α} {y : α}

@[simp] theorem mem_clip : y ∈ clip b o ↔ y ∈ o ∧ leafCount y ≤ b := by simp [clip, Option.filter_eq_some_iff]
@[simp] theorem clip_eq_some : clip b o = some y ↔ o = some y ∧ leafCount y ≤ b := mem_clip
theorem clip_of_le (h : ∀ y ∈ o, leafCount y ≤ b) : clip b o = o := by cases o <;> simp_all [clip]
theorem map_clip_eq_self {μ : PMF (Option α)} (h : ∀ y, μ (some y) ≠ 0 → leafCount y ≤ b) : μ.map (clip b) = μ := by
  conv_rhs => rw [← μ.map_id]
  refine PMF.ext fun o => tsum_congr fun o' => ?_
  by_cases h0 : μ o' = 0
  · simp [h0]
  · rw [Function.comp_apply, clip_of_le fun y hy => h y (hy ▸ h0)]; rfl

theorem clip_bool (h : 2 ≤ b) (o : Option Bool) : clip b o = o := clip_of_le fun y _ => (leafCount_bool_le y).trans h

/-- Events that are made of small answers keep their probability. -/
theorem prob_map_clip (μ : PMF (Option α)) {P : α → Prop} (h : ∀ y, P y → leafCount y ≤ b) :
    (μ.map (clip b)).prob {o | ∃ y ∈ o, P y} = μ.prob {o | ∃ y ∈ o, P y} := by
  rw [PMF.pr_map]
  exact congrArg _ (Set.ext fun o => ⟨fun ⟨y, hy, e⟩ => ⟨y, (mem_clip.1 hy).1, e⟩,
    fun ⟨y, hy, e⟩ => ⟨y, mem_clip.2 ⟨hy, h y e⟩, e⟩⟩)

end

theorem Search.Fits.wins_clip (h : A.Fits bd) (hx : A.IsInstance x) (μ : PMF (Option (O x))) :
    A.wins x (μ.map (clip (bd x))) = A.wins x μ := prob_map_clip μ fun y => h x y hx

theorem Search.Fits.solves_clip (h : A.Fits bd) {𝒪 : RandomFunction I O} : (𝒪.clip bd).Solves A p ↔ 𝒪.Solves A p :=
  forall₂_congr fun x hx => by rw [RandomFunction.clip, h.wins_clip hx]

theorem Search.Fits.success_clip (h : A.Fits bd) (𝒪 : RandomFunction I O) {ν : PMF I}
    (hν : ∀ x ∈ ν.support, A.IsInstance x) :
    (𝒪.clip bd).success A ν = 𝒪.success A ν := by
  simp only [RandomFunction.success, PMF.pr_bind, PMF.pr_map, PMF.expectation]
  refine tsum_congr fun x => ?_
  by_cases h0 : ν x = 0
  · simp [PMF.real, h0]
  · exact congrArg _ (h.wins_clip (hν x h0) _)

theorem RandomFunction.clip_bool (𝒪 : RandomFunction I fun _ => Bool) (h : ∀ x, 2 ≤ bd x) : 𝒪.clip bd = 𝒪 :=
  funext fun x => map_clip_eq_self fun y _ => (leafCount_bool_le y).trans (h x)

theorem RandomFunction.clip_eq {𝒪 : RandomFunction I O} (h : ∀ y, 𝒪 x (some y) ≠ 0 → leafCount y ≤ bd x) :
    𝒪.clip bd x = 𝒪 x :=
  map_clip_eq_self h

end QL.Common
