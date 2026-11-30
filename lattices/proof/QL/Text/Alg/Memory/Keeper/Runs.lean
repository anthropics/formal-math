/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Memory.Keeper.Value
public import QL.Text.Alg.Semantics.Padding
import QL.Comb.List.Basic
import QL.Comb.List.Split

/-! # Runs of a text over a data structure that calls nothing else -/

public section

open scoped ENNReal

namespace QL.Keeper

open Alg

variable {S D : Interface} {σ ω α β γ : Type} {δ : Keeper D σ} {pre : D.Query → σ → Prop}
  {E : FnT S ω} {ans : AllowedAnswers S} {x : ℝ≥0∞}

/-- From the state `s` the text returns `a` in the state `s'` after at most `n` operations and rounds, and `pre` holds
at each operation. -/
inductive Runs (δ : Keeper D σ) (pre : D.Query → σ → Prop) : {α : Type} → Alg (S ⊞ D) α → σ → α → σ → ℕ → Prop
  | pure {α : Type} {a : α} {s n} : Runs δ pre (.pure a) s a s n
  | note {v s n} : Runs δ pre (.note v) s () s n
  | ask {q s n} : pre q s → Runs δ pre (.ask (S := S ⊞ D) (.inr q)) s (δ q s).1 (δ q s).2 (n + 1)
  | bind {α β : Type} {t : Alg (S ⊞ D) α} {k : α → Alg (S ⊞ D) β} {s a s' b s'' n m} :
      Runs δ pre t s a s' n → Runs δ pre (k a) s' b s'' m → Runs δ pre (t.bind k) s b s'' (n + m)
  | last {γ α : Type} {b : γ → Alg (S ⊞ D) (γ ⊕ α)} {y s a s' n} :
    Runs δ pre (b y) s (.inr a) s' n → Runs δ pre (.loop b y) s a s' (n + 1)
  | more {γ α : Type} {b : γ → Alg (S ⊞ D) (γ ⊕ α)} {y y' s s' a s'' n m} :
      Runs δ pre (b y) s (.inl y') s' n → Runs δ pre (.loop b y') s' a s'' m →
        Runs δ pre (.loop b y) s a s'' (n + m + 1)

namespace Runs

variable {t : Alg (S ⊞ D) α} {s s' : σ} {a : α} {n m : ℕ}

theorem le (h : δ.Runs pre t s a s' n) (hn : n ≤ m := by omega) : δ.Runs pre t s a s' m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction h with
  | pure => exact pure
  | note => exact note
  | ask p => exact Nat.add_right_comm .. ▸ ask p
  | bind h _ _ ih => exact Nat.add_assoc .. ▸ bind h ih
  | last _ ih => exact Nat.add_right_comm .. ▸ last ih
  | more h _ _ ih => convert more h ih using 1; omega

theorem map {g : α → β} (h : δ.Runs pre t s a s' n) : δ.Runs pre (t.bind fun a => .pure (g a)) s (g a) s' n :=
  bind (m := 0) h pure

/-- A loop with an invariant `I y s k`, where `k` bounds what is left to do. -/
theorem loop {b : γ → Alg (S ⊞ D) (γ ⊕ α)} {P : α → σ → Prop} (I : γ → σ → ℕ → Prop)
    (round : ∀ y s k, I y s k → ∃ r s' n, δ.Runs pre (b y) s r s' n ∧
      r.elim (fun y' => ∃ k', I y' s' k' ∧ n + k' < k) fun a => P a s' ∧ n < k) {y k} (start : I y s k) :
    ∃ a s', δ.Runs pre (.loop b y) s a s' k ∧ P a s' := by
  induction k using Nat.strong_induction_on generalizing y s with | _ k ih =>
  obtain ⟨y' | a, s', n, run, next⟩ := round y s k start
  · obtain ⟨k', inv, less⟩ := next
    obtain ⟨a, s'', rest, done⟩ := ih k' (by omega) inv
    exact ⟨a, s'', (more run rest).le, done⟩
  · exact ⟨a, s', (last run).le next.2, next.1⟩

/-- The round for the member `z` takes at most `c z` operations and rounds. -/
theorem forEach_sum {f : β → γ → Alg (S ⊞ D) γ} (I : List β → γ → σ → Prop) (c : β → ℕ) {l : List β}
    (round : ∀ u z v y s, l = u ++ z :: v → I u y s → ∃ y' s', δ.Runs pre (f z y) s y' s' (c z) ∧ I (u ++ [z]) y' s')
    {y} (start : I [] y s) : ∃ y' s', δ.Runs pre (.forEach l y f) s y' s' ((l.map (c · + 1)).sum + 1) ∧ I l y' s' := by
  refine loop (fun p s k => ∃ u, l = u ++ p.1 ∧ I u p.2 s ∧ k = (p.1.map (c · + 1)).sum + 1) ?_ ⟨[], rfl, start, rfl⟩
  rintro ⟨_ | ⟨z, v⟩, y⟩ s _ ⟨u, e, inv, rfl⟩
  · exact ⟨_, s, 0, pure, by simpa [e] using inv, by omega⟩
  · obtain ⟨y', s', run, inv'⟩ := round u z v y s e inv
    exact ⟨_, s', _, run.map, _, ⟨u ++ [z], by simp [e], inv', rfl⟩, by simp; omega⟩

theorem forEach {f : β → γ → Alg (S ⊞ D) γ} (I : List β → γ → σ → Prop) {l : List β}
    (round : ∀ u z v y s, l = u ++ z :: v → I u y s → ∃ y' s', δ.Runs pre (f z y) s y' s' n ∧ I (u ++ [z]) y' s') {y}
    (start : I [] y s) : ∃ y' s', δ.Runs pre (forEach l y f) s y' s' (l.length * (n + 1) + 1) ∧ I l y' s' := by
  simpa using forEach_sum I (fun _ => n) round start

section
variable {k : ℕ}

theorem forRange {f : ℕ → γ → Alg (S ⊞ D) γ} (I : ℕ → γ → σ → Prop)
    (round : ∀ j < n, ∀ y s, I j y s → ∃ y' s', δ.Runs pre (f j y) s y' s' k ∧ I (j + 1) y' s') {y} (start : I 0 y s) :
    ∃ y' s', δ.Runs pre (.forEach (.range n) y f) s y' s' (n * (k + 1) + 1) ∧ I n y' s' := by
  simpa using forEach (l := .range n) (fun u => I u.length) (fun u j v y s e inv => by
    obtain ⟨rfl, lt⟩ := List.range_eq_append_cons e
    simpa using round _ lt y s inv) start

/-- Rounds that do not change the state. -/
theorem collect {f : ℕ → Alg (S ⊞ D) β} {g : ℕ → β} (round : ∀ j < n, δ.Runs pre (f j) s (g j) s k) :
    δ.Runs pre (collect n f) s ((List.range n).map g) s (n * (k + 1) + 1) := by
  suffices ∃ l s', δ.Runs pre (Alg.collect n f) s l s' (n * (k + 1) + 1) ∧ l = (List.range n).map g ∧ s' = s by
    obtain ⟨_, _, run, rfl, rfl⟩ := this
    exact run
  refine loop (fun p s' m => p.1 ≤ n ∧ p.2.reverse = (List.range p.1).map g ∧ s' = s ∧ m = (n - p.1) * (k + 1) + 1) ?_
    ⟨zero_le, rfl, rfl, rfl⟩
  rintro ⟨j, l⟩ s _ ⟨le, done, rfl, rfl⟩
  obtain rfl | lt := le.eq_or_lt
  · exact ⟨.inr l.reverse, s, 0, by simpa using pure, ⟨done, rfl⟩, by omega⟩
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt lt
    exact ⟨.inl (j + 1, g j :: l), s, k, by simpa [lt] using (round j lt).map, _,
      ⟨lt, by simp [List.range_succ, ← done], rfl, rfl⟩, by
        simp [show j + r + 1 - j = r + 1 by omega, Nat.add_mul]; omega⟩

end

/-! ## What a run tells of outputs and values -/

/-- The run is the only execution of the text that passes the state on. -/
theorem always_withState (h : δ.Runs pre t s a s' n) : (t.withState δ s).Always (a, s') := by
  constructor
  induction h with
  | pure => rfl
  | note => exact ⟨(), rfl, rfl⟩
  | ask => exact ⟨(), out_tick, rfl⟩
  | bind _ _ first rest => exact ⟨_, first, rest⟩
  | last _ round => exact .stop ⟨_, round, rfl⟩
  | more _ _ round rest => exact .more ⟨_, round, rfl⟩ rest

theorem out_of_inv {ans' : AllowedAnswers D} {I : σ → Prop} (run : δ.Runs pre t s a s' n)
    (keeps : ∀ q s, pre q s → I s → ans' q (δ q s).1 ∧ I (δ q s).2) (h₀ : I s) : t.Out (ans.add ans') a ∧ I s' := by
  induction run with
  | pure | note => exact ⟨rfl, h₀⟩
  | ask p => exact keeps _ _ p h₀
  | bind _ _ ih ih' => exact ⟨⟨_, (ih h₀).1, (ih' (ih h₀).2).1⟩, (ih' (ih h₀).2).2⟩
  | last _ ih => exact ⟨⟨_, .refl, (ih h₀).1⟩, (ih h₀).2⟩
  | more _ _ ih ih' => exact (ih' (ih h₀).2).imp_left (.imp fun _ h => ⟨.head (ih h₀).1 h.1, h.2⟩)

theorem out {ans' : AllowedAnswers D} (fits : ∀ q s, pre q s → ans' q (δ q s).1) (run : δ.Runs pre t s a s' n) :
    t.Out (ans.add ans') a :=
  (run.out_of_inv (I := ⊤) (fun q s p _ => ⟨fits q s p, trivial⟩) trivial).1

section
variable {m : Marking (σ × ω → ℝ≥0∞)} {F : FnT (S ⊞ D) (σ × ω)} (run : δ.Runs pre t s a s' n)
  (quiet : t.Unmarked ∨ m = .unseen) (good : F.Good ⊤)
include run quiet good

/-- A run whose records do not count is worth what its end is worth, and at most `n` events. -/
private theorem wp_le_of_op (op : ∀ q s f μ, pre q s → F (.inr q) f (s, μ) ≤ x + f (δ q s).1 ((δ q s).2, μ)) (f μ) :
    t.wp F x f (s, μ) ≤ n * x + f a (s', μ) := by
  induction run with
  | pure => exact le_add_self
  | note => exact quiet.elim nofun fun e => e ▸ le_add_self
  | ask p => exact (op _ _ _ _ p).trans (add_le_add_left (by simp [add_mul]) _)
  | bind _ _ ih ih' =>
    exact (ih (quiet.imp_left (·.1)) _).trans
      ((add_le_add_right (ih' (quiet.imp_left (·.2 _)) f) _).trans_eq (by push_cast; ring))
  | last _ ih =>
    exact (wp_loop_eq_apply good ..).trans_le
      ((add_le_add_right (ih (quiet.imp_left (· _)) _) x).trans_eq (by push_cast; simp; ring))
  | more _ _ ih ih' =>
    exact (wp_loop_eq_apply good ..).trans_le ((add_le_add_right ((ih (quiet.imp_left (· _)) _).trans
      (add_le_add_right (ih' quiet f) _)) x).trans_eq (by push_cast; ring))

/-- It is worth no less than its end. -/
private theorem le_wp_of_op (op : ∀ q s f μ, f (δ q s).1 ((δ q s).2, μ) ≤ F (.inr q) f (s, μ)) (f μ) :
    f a (s', μ) ≤ t.wp F x f (s, μ) := by
  induction run with
  | pure => exact le_rfl
  | note => exact quiet.elim nofun fun e => e ▸ le_rfl
  | ask => exact op ..
  | @bind _ _ _ k _ _ _ _ _ _ _ _ _ ih ih' =>
    exact (ih' (quiet.imp_left (·.2 _)) f).trans (ih (quiet.imp_left (·.1)) fun a => (k a).wp F x f)
  | @last _ _ b _ _ _ _ _ _ ih =>
    exact (le_add_left (ih (quiet.imp_left (· _)) (Sum.elim _ f))).trans (le_wp_loop_apply good b f _ _)
  | @more _ _ b _ _ _ _ _ _ _ _ _ _ ih ih' =>
    exact (ih' quiet f).trans ((le_add_left (ih (quiet.imp_left (· _))
      (Sum.elim (fun y => (Alg.loop b y).wp F x f) f))).trans (le_wp_loop_apply good b f _ _))

end

theorem wp_le (h : δ.Runs pre t s a s' n) (hE : E.Good ⊤) (f : α → σ × ω → ℝ≥0∞) (μ) :
    t.wp ((δ.fnOn pre E).price x) x f (s, μ) ≤ n * x + f a (s', μ) :=
  h.wp_le_of_op (.inr rfl) ((good_top hE).price x) (fun _ _ _ _ p => add_le_add_right (iInf_le _ p) x) f μ

theorem le_wp (h : δ.Runs pre t s a s' n) (hE : E.Good ⊤) (f : α → σ × ω → ℝ≥0∞) (μ) :
    f a (s', μ) ≤ t.wp ((δ.fn E).price x) x f (s, μ) :=
  h.le_wp_of_op (.inr rfl) ((good_top hE).price x) (fun _ _ _ _ => le_add_left (fn_inr ..).ge) f μ

section
variable {m : Marking (ω → ℝ≥0∞)} (run : δ.Runs pre t s a s' n) (quiet : t.Unmarked ∨ m = .unseen) (hE : E.Good ans)
include run quiet hE

theorem wp_withState_le (x f μ) : (t.withState δ s).wp E x f μ ≤ n * x + f (a, s') μ :=
  (Keeper.wp_withState E x t (fun a ν => f (a, ν.1) ν.2) s μ).trans_le (run.wp_le_of_op (m := .beside σ)
    (quiet.imp_right fun e => e ▸ rfl) (good_paid hE.top) (fun _ _ _ _ _ => le_rfl) _ μ)

theorem le_wp_withState (x f μ) : f (a, s') μ ≤ (t.withState δ s).wp E x f μ :=
  (run.le_wp_of_op (m := .beside σ) (quiet.imp_right fun e => e ▸ rfl) (good_paid hE.top)
    (fun _ _ _ _ => le_add_self) _ μ).trans_eq (Keeper.wp_withState E x t (fun a ν => f (a, ν.1) ν.2) s μ).symm

end

end Runs

end QL.Keeper
