/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Stacks.Basic

/-! # The rounds of the machine with stacks and their value -/

public section

open scoped ENNReal

namespace QL.Tape

open QL.BinaryTree

variable {ω : Type} {w : ℕ} {v k : BinaryTree} {a a' : Act} {nx nx' : Sym → BinaryTree × BinaryTree}

theorem Does.unique (h : Does w v k a nx) (h' : Does w v k a' nx') : (a, nx) = (a', nx') := by
  generalize ev : v = v' at h'
  generalize ek : k = k' at h'
  cases h <;> cases h' <;> simp only [cons.injEq, reduceCtorEq] at ek <;> (try obtain ⟨ec, rfl⟩ := ek) <;>
    first
    | rfl
    | (subst ev; rfl)
    | (subst ev ec; rfl)
    | (cases Enc.Injective.inj ev; rfl)
    | (subst ec; contradiction)
    | (exact absurd (congrArg BinaryTree.op ec) (by simp [pushC, popC, extC, stampC]))

open Classical in
/-- The action in a configuration. -/
@[expose] noncomputable def plan (w : ℕ) (v k : BinaryTree) : Act × (Sym → BinaryTree × BinaryTree) :=
  if h : ∃ p : Act × (Sym → BinaryTree × BinaryTree), Does w v k p.1 p.2 then h.choose else (.stay, fun _ => (v, k))

theorem Does.plan_eq (h : Does w v k a nx) : plan w v k = (a, nx) :=
  have e : ∃ p : Act × (Sym → BinaryTree × BinaryTree), Does w v k p.1 p.2 := ⟨(a, nx), h⟩
  (dite_eq_left e).trans (e.choose_spec.unique h)

section
variable (O : FnT outerSig ω) (τ : ℝ≥0∞)

/-- The value of the first rounds from a configuration, with at most `cap` cells and stacks of height at most `Y`; a
round is worth `τ`, the output and the stacks below it `F`. -/
@[expose] noncomputable def rounds (w cap : ℕ) (Y : ℕ∞) (F : List Bool × St → ω → ℝ≥0∞) :
    ℕ → BinaryTree → BinaryTree → St → ω → ℝ≥0∞
  | 0, _, _, _, _ => 0
  | n + 1, v, k, σ, μ => ⨅ _ : dag (v ⫶ k) ≤ cap ∧ ∃ a nx, Does w v k a nx ∧ a.Ok σ w Y,
      τ * (plan w v k).1.cost σ + (plan w v k).1.value O σ
        (Sum.elim (fun p => rounds w cap Y F n ((plan w v k).2 p.2).1 ((plan w v k).2 p.2).2 p.1) F) μ

end

variable {O : FnT outerSig ω} {τ : ℝ≥0∞} {cap n : ℕ} {Y : ℕ∞} {F : List Bool × St → ω → ℝ≥0∞} {σ : St} {μ : ω}

theorem rounds_succ (h : Does w v k a nx) (d : dag (v ⫶ k) ≤ cap) (ok : a.Ok σ w Y) :
    rounds O τ w cap Y F (n + 1) v k σ μ = τ * a.cost σ +
      a.value O σ (Sum.elim (fun p => rounds O τ w cap Y F n (nx p.2).1 (nx p.2).2 p.1) F) μ := by
  rw [rounds, iInf_pos ⟨d, a, nx, h, ok⟩, h.plan_eq]

/-- More rounds and lower stacks are worth more. -/
theorem rounds_mono (hO : O.Good ⊤) {Y' : ℕ∞} {n'} (hY : Y ≤ Y') (hn : n' ≤ n) :
    rounds O τ w cap Y' F n' v k σ μ ≤ rounds O τ w cap Y F n v k σ μ := by
  induction n' generalizing n v k σ μ with
  | zero => exact zero_le
  | succ n' ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt hn)
    refine le_iInf fun ⟨d, a, nx, h, ok⟩ => ?_
    rw [rounds_succ h d (by cases a <;> first | exact ok | exact ⟨ok.1, ok.2.trans_le hY⟩), h.plan_eq]
    refine add_le_add_right ((Act.value_le (c := 0) hO ?_ a μ).trans_eq (zero_add _)) _
    rintro (p | o) μ
    exacts [le_add_left (ih (by omega)), le_add_self]

/-- What is paid after the output may be paid before. -/
theorem rounds_add (hO : O.Good ⊤) {x : ℝ≥0∞} (n) :
    rounds O τ w cap Y (fun p μ => x + F p μ) n v k σ μ ≤ x + rounds O τ w cap Y F n v k σ μ := by
  induction n generalizing v k σ μ with
  | zero => exact zero_le
  | succ n ih =>
    simp only [rounds, ENNReal.add_iInf, add_left_comm x]
    exact iInf_mono fun _ => add_le_add_right (Act.value_le hO (Sum.rec (fun _ _ => ih) fun _ _ => le_rfl) _ μ) _

end QL.Tape
