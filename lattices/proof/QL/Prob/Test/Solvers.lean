/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Probability
public import QLStatement.Base.Model.Unreadable
import QL.Prob.Distance.Rules
public import QL.Prob.Pmf.TwoSteps
import QL.Prob.Measure.Mixture

/-! # Tests and solvers on random inputs: `accepts`, `signedAdvantage` (`adv` in names), `success`, `finds` -/

public section

namespace QL.Common.RandomFunction

variable {I J S γ : Type} {O : I → Type}

theorem acc_test (𝒪 : RandomFunction I fun _ => Bool) (ν : PMF I) :
    Cryptography.acceptProbability (ν.bind 𝒪.test) = 𝒪.accepts ν := by
  rw [show ν.bind 𝒪.test = (ν.bind 𝒪).map (·.getD false) from (PMF.map_bind ..).symm, Cryptography.acceptProbability,
    PMF.pr_map]
  exact congrArg _ (Set.ext fun o => by rcases o with _ | _ | _ <;> simp)

/-- A test as an oracle. -/
@[expose] noncomputable def ofTest (𝒪 : I → PMF Bool) : RandomFunction I fun _ => Bool :=
  fun q => (𝒪 q).map some

@[simp] theorem test_ofTest (𝒪 : I → PMF Bool) : (ofTest 𝒪).test = 𝒪 :=
  funext fun _ => (PMF.map_comp ..).trans (PMF.map_id _)

theorem signedAdvantage_test (𝒪 : RandomFunction I fun _ => Bool) (ν₁ ν₀ : PMF I) :
    Cryptography.signedAdvantage 𝒪.test ν₁ ν₀ = 𝒪.signedAdvantage ν₁ ν₀ := congrArg₂ _ (acc_test ..) (acc_test ..)

theorem testAdvantage_test (𝒪 : RandomFunction I fun _ => Bool) (ν₁ ν₀ : PMF I) :
    Cryptography.testAdvantage 𝒪.test ν₁ ν₀ = |𝒪.signedAdvantage ν₁ ν₀| := congrArg _ (signedAdvantage_test ..)

theorem testAdvantage_eq (D : I → PMF Bool) (ν₁ ν₀ : PMF I) :
    Cryptography.testAdvantage D ν₁ ν₀ = |(ofTest D).signedAdvantage ν₁ ν₀| := by
  rw [← testAdvantage_test, test_ofTest]

section
variable (𝒪 : RandomFunction I fun _ => Bool) (ν ν₀ ν₁ : PMF I)

theorem accepts_eq_ex : 𝒪.accepts ν = ν.expectation fun x => (𝒪 x).real (some true) :=
  ν.real_bind 𝒪 _ ▸ (PMF.pr_singleton ..)

open Classical in
/-- The advantage of the test for membership in a set. -/
theorem adv_decide_mem (A : Set I) :
    signedAdvantage (fun x => .pure (some (decide (x ∈ A)))) ν₁ ν₀ = ν₁.prob A - ν₀.prob A := by
  have accepts_eq (ν : PMF I) : accepts (fun x => .pure (some (decide (x ∈ A)))) ν = ν.prob A :=
    (PMF.pr_map ν (fun x => some (decide (x ∈ A))) _).trans (congrArg _ (Set.ext fun x => by simp))
  rw [signedAdvantage, accepts_eq, accepts_eq]

theorem accepts_nonneg : 0 ≤ 𝒪.accepts ν :=
  PMF.pr_nonneg ..

theorem accepts_le_one : 𝒪.accepts ν ≤ 1 :=
  PMF.pr_le_one ..

/-- The acceptance probability is linear in the law of the input. -/
theorem accepts_bind (μ : PMF γ) (f : γ → PMF I) : 𝒪.accepts (μ.bind f) = μ.expectation fun a => 𝒪.accepts (f a) := by
  simp only [accepts, PMF.bind_bind]
  exact PMF.pr_bind ..

theorem accepts_map (f : J → I) (μ : PMF J) : 𝒪.accepts (μ.map f) = RandomFunction.accepts (fun x => 𝒪 (f x)) μ := by
  simp only [accepts, PMF.bind_map]
  rfl

theorem abs_adv_le_tv : |𝒪.signedAdvantage ν₁ ν₀| ≤ ν₁.totalVariation ν₀ :=
  (PMF.abs_pr_sub_le_tv ..).trans (PMF.tv_bind_left ..)

theorem abs_adv_le_one : |𝒪.signedAdvantage ν₁ ν₀| ≤ 1 :=
  (abs_adv_le_tv ..).trans (PMF.tv_le_one ..)

end

section
variable (𝒪 : RandomFunction I O) (A : Search I O) (ν ν' : PMF I)

@[fun_prop] theorem _root_.QL.Common.Search.bdd_wins (x : γ → I) (μ : ∀ c, PMF (Option (O (x c)))) :
    PMF.Bdd fun c => A.wins (x c) (μ c) := by
  unfold Search.wins
  bdd

theorem success_eq_ex : 𝒪.success A ν = ν.expectation fun x => A.wins x (𝒪 x) := by
  simp only [success, Search.wins, PMF.pr_bind, PMF.pr_map]
  rfl

theorem success_le_one : 𝒪.success A ν ≤ 1 :=
  PMF.pr_le_one ..

theorem success_bind (μ : PMF γ) (f : γ → PMF I) :
    𝒪.success A (μ.bind f) = μ.expectation fun a => 𝒪.success A (f a) := by
  simp only [success, PMF.bind_bind]
  exact PMF.pr_bind ..

theorem abs_success_sub_le_tv : |𝒪.success A ν - 𝒪.success A ν'| ≤ ν.totalVariation ν' :=
  (PMF.abs_pr_sub_le_tv ..).trans (PMF.tv_bind_left ..)

theorem success_mono {B : Search I O} (h : ∀ x y, A.IsSolution x y → B.IsSolution x y) :
    𝒪.success A ν ≤ 𝒪.success B ν :=
  PMF.pr_mono _ fun _ ⟨y, hy, hs⟩ => ⟨y, hy, h _ _ hs⟩

/-- A reduction that maps the instance by `f` and the solution back by `g`. -/
theorem success_map_le {O' : J → Type} {B : Search J O'} (μ : PMF J) (f : J → I) (g : ∀ x, O (f x) → O' x)
    (h : ∀ x y, A.IsSolution (f x) y → B.IsSolution x (g x y)) :
    𝒪.success A (μ.map f) ≤ RandomFunction.success (fun x => (𝒪 (f x)).map (Option.map (g x))) B μ := by
  rw [success_eq_ex, success_eq_ex, PMF.ex_map_eq (f := fun x => A.wins x (𝒪 x))]
  refine PMF.ex_le_ex fun x _ => ?_
  rw [Search.wins, Search.wins, PMF.pr_map]
  exact PMF.pr_mono _ fun _ ⟨y, hy, hs⟩ => ⟨_, Option.mem_map_of_mem _ hy, h _ _ hs⟩

theorem Solves.le_success {𝒪 : RandomFunction I O} {A : Search I O} {p : ℝ} (h : 𝒪.Solves A p)
    (hν : ∀ x ∈ ν.support, A.IsInstance x) :
    p ≤ 𝒪.success A ν := by
  rw [success_eq_ex]
  exact PMF.le_ex fun x hx => h x (hν x hx)

end

variable (𝒪 : RandomFunction I fun _ => S) (σ : PMF S) (ν : S → PMF I)

theorem finds_eq_ex : 𝒪.finds σ ν = σ.expectation fun s => ((ν s).bind 𝒪).real (some s) := by
  simp only [finds, PMF.pr_bind, PMF.pr_map, ← PMF.pr_singleton]
  rfl

theorem finds_nonneg : 0 ≤ 𝒪.finds σ ν :=
  PMF.pr_nonneg ..

theorem finds_le_one : 𝒪.finds σ ν ≤ 1 :=
  PMF.pr_le_one ..

open MeasureTheory in
theorem accepts_eq_integral {Y I : Type} [MeasurableSpace Y] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] {μ : Measure Y} {ν : PMF I} {f : Y → I} (𝒪 : RandomFunction I fun _ => Bool)
    (hf : Measurable f) (h : μ.map f = ν.toMeasure) :
    𝒪.accepts ν = ∫ y, (𝒪 (f y)).real (some true) ∂μ := by
  rw [𝒪.accepts_eq_ex, ← PMF.integral_comp_eq_ex hf h]

end QL.Common.RandomFunction
