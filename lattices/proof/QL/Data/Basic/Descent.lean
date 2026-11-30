/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Basic.Loop

/-! # Polynomial time: recursions with one call -/

public section

namespace QL

section Descent

variable {σ τ : Type} {F : σ → τ} {T I : σ → Prop} {h : σ → σ} {step : σ → τ → τ} {goal : τ}

/-- The descent `y, h y, h (h y), …` keeps `I` and meets `T` for the first time after at most `μ y` steps. -/
private theorem exists_depth {μ : σ → ℕ} (go : ∀ y, I y → ¬T y → I (h y) ∧ μ (h y) < μ y) {y : σ} (hy : I y) :
    ∃ n ≤ μ y, (∀ j ≤ n, I (h^[j] y)) ∧ (∀ j < n, ¬T (h^[j] y)) ∧ T (h^[n] y) := by
  induction e : μ y using Nat.strong_induction_on generalizing y with
  | _ m ih =>
    by_cases stops : T y
    · exact ⟨0, by simp, by simpa, by simp, stops⟩
    obtain ⟨next, lt⟩ := go y hy stops
    obtain ⟨n, le, keeps, goes, ends⟩ := ih _ (e ▸ lt) next rfl
    refine ⟨n + 1, by omega, fun j hj => ?_, fun j hj => ?_, ends⟩ <;> cases j
    exacts [hy, keeps _ (by omega), stops, goes _ (by omega)]

/-- The first `j` arguments on the way down from `x`, the latest first. -/
private def visited (h : σ → σ) (x : σ) : ℕ → List σ
  | 0 => []
  | j + 1 => h^[j] x :: visited h x j

private theorem length_visited (x : σ) (j : ℕ) : (visited h x j).length = j := by
  induction j <;> simp [visited, *]

/-- `z` is the value for which the arguments `l` wait: the steps at them, in turn, lead from `z` to `goal`. -/
private def Waiting (F : σ → τ) (I : σ → Prop) (h : σ → σ) (step : σ → τ → τ) (goal : τ) : List σ → τ → Prop
  | [], z => z = goal
  | y :: l, z => (I y ∧ z = F (h y)) ∧ step y z = F y ∧ Waiting F I h step goal l (F y)

private theorem Waiting.foldl {l : List σ} {z : τ} (H : Waiting F I h step goal l z) :
    l.foldl (fun z y => step y z) z = goal := by
  induction l generalizing z with
  | nil => exact H
  | cons y l ih =>
    obtain ⟨-, next, rest⟩ := H
    rw [List.foldl_cons, next]
    exact ih rest

private theorem Waiting.mem {l : List σ} {z : τ} (H : Waiting F I h step goal l z) : ∀ y ∈ l, I y := by
  induction l generalizing z with
  | nil => nofun
  | cons y l ih =>
    obtain ⟨⟨hy, -⟩, -, rest⟩ := H
    exact List.forall_mem_cons.2 ⟨hy, ih rest⟩

private theorem waiting_visited {x : σ} {n : ℕ}
    (go : ∀ j < n, I (h^[j] x) ∧ F (h^[j] x) = step (h^[j] x) (F (h (h^[j] x)))) :
    Waiting F I h step (F x) (visited h x n) (F (h^[n] x)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨keeps, recurs⟩ := go n n.lt_succ_self
    rw [Function.iterate_succ_apply']
    exact ⟨⟨keeps, rfl⟩, recurs.symm, ih fun j hj => go j (by omega)⟩

end Descent

namespace Poly

variable {Γ : Ctx} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]

/-- The way up: the steps are made at the arguments `l` that wait for `z`. -/
private theorem ascend {F : ∀ i, α i → β i} {I : ∀ i, α i → Prop} {h : ∀ i, α i → α i}
    {step : ∀ i, α i → β i → β i} {goal z : ∀ i, β i} {l : ∀ i, List (α i)} (hl : Poly Γ l)
    (length : PBd Γ fun i => (l i).length) (hz : Poly Γ z) (value : ∀ i, ∃ y, I i y ∧ z i = F i y)
    (waiting : ∀ i, Waiting (F i) (I i) (h i) (step i) (goal i) (l i) (z i)) (small : Small Γ α I)
    (small' : Small Γ β fun i z => ∃ y, I i y ∧ z = F i y)
    (hstep : Poly (Γ.ext (fun i => α i × β i) fun i p => I i p.1 ∧ p.2 = F i (h i p.1))
      fun p => step p.1 p.2.1.1 p.2.1.2) : Poly Γ goal := by
  refine (foldl_inv' (f := fun i z y => step i y z)
    (fun i u z => (∃ y, I i y ∧ z = F i y) ∧ ∀ v, l i = u ++ v → Waiting (F i) (I i) (h i) (step i) (goal i) v z)
    hl length (hz.resize_small small' value) ?start ?next (small'.mono ?small) ?round).congr
    fun i => (waiting i).foldl
  case start => exact fun i => ⟨value i, fun v (e : l i = v) => e ▸ waiting i⟩
  case next =>
    intro i u y v z split ⟨_, waits⟩
    obtain ⟨⟨hy, -⟩, next, rest⟩ := waits _ split
    refine ⟨⟨y, hy, next⟩, fun w split' => ?_⟩
    obtain rfl : v = w := by simpa using split.symm.trans split'
    exact next ▸ rest
  case small => exact fun i z ⟨_, _, value, _⟩ => value
  case round =>
    refine feed₂ hstep Ctx.Le.refl.ext (resize_small (snd var) small.weaken fun p => ?_)
      (resize_small (fst var) small'.weaken fun p => ?_) fun p => ?_ <;> obtain ⟨_, _, split, value, waits⟩ := p.2.2
    exacts [(waits _ split).1.1, value, (waits _ split).1]

/-- A recursion with one call: `F a` is `base a` if `T a`, else `step a (F (h a))`; `μ` bounds its depth. -/
theorem recDown {x : ∀ i, α i} (F : ∀ i, α i → β i) (T : ∀ i, α i → Prop) (h : ∀ i, α i → α i)
    (base : ∀ i, α i → β i) (step : ∀ i, α i → β i → β i) (I : ∀ i, α i → Prop) (μ : ∀ i, α i → ℕ) (hx : Poly Γ x)
    (hμ : PBd Γ fun i => μ i (x i)) (h₀ : ∀ i, I i (x i)) (stop : ∀ i y, I i y → T i y → F i y = base i y)
    (go : ∀ i y, I i y → ¬T i y → F i y = step i y (F i (h i y)) ∧ I i (h i y) ∧ μ i (h i y) < μ i y)
    (small : Small Γ α I) (small' : Small Γ β fun i z => ∃ y, I i y ∧ z = F i y)
    (hT : Poly (Γ.ext α I) fun p => T p.1 p.2.1) (hh : Poly (Γ.ext α I) fun p => h p.1 p.2.1)
    (hbase : Poly (Γ.ext α I) fun p => base p.1 p.2.1)
    (hstep : Poly (Γ.ext (fun i => α i × β i) fun i p => I i p.1 ∧ p.2 = F i (h i p.1))
      fun p => step p.1 p.2.1.1 p.2.1.2) : Poly Γ fun i => F i (x i) := by
  classical
  choose n depth_le keeps goes ends using fun i => exists_depth (fun y hy hT => (go i y hy hT).2) (h₀ i)
  have waiting (i) (j) (hj : j ≤ n i) :
      Waiting (F i) (I i) (h i) (step i) (F i (x i)) (visited (h i) (x i) j) (F i ((h i)^[j] (x i))) :=
    waiting_visited fun k hk => ⟨keeps i k (by omega), (go i _ (keeps i k (by omega)) (goes i k (by omega))).1⟩
  have length_le (i) (j) (hj : j ≤ n i) : (visited (h i) (x i) j).length ≤ μ i (x i) :=
    (length_visited ..).trans_le (hj.trans (depth_le i))
  have descend : Poly Γ fun i => (F i ((h i)^[n i] (x i)), visited (h i) (x i) (n i)) := by
    refine loop (fun i s => if T i s.1 then .inr (base i s.1, s.2) else .inl (h i s.1, s.1 :: s.2))
      (fun i j => ((h i)^[j] (x i), visited (h i) (x i) j)) (hμ.of_le depth_le) (hx.mk nil)
      (fun i j hj => ⟨keeps i j hj, length_le i j hj, (waiting i j hj).mem⟩) (small.prod (small.list hμ))
      ?next ?last ?round
    case next =>
      intro i j hj
      rw [ite_eq_right (goes i j hj), Function.iterate_succ_apply', visited]
    case last =>
      intro i
      rw [ite_eq_left (ends i), stop i _ (keeps i _ le_rfl) (ends i)]
    case round =>
      refine ite' (atExt (f := T) hT ?top fun p => p.2.2.1) (inr (mk (atExt hbase ?top fun p => p.2.2.1) (snd var)))
        (inl (mk (atExt hh ?top fun p => p.2.2.1) (cons (fst var) (snd var))))
      exact (fst var).resize_small small.weaken fun p => p.2.2.1
  exact ascend descend.snd (hμ.of_le fun i => length_le i _ le_rfl) descend.fst
    (fun i => ⟨_, keeps i _ le_rfl, rfl⟩) (fun i => waiting i _ le_rfl) small small' hstep

end Poly

end QL
