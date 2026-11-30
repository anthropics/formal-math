/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Party.Monad

/-! # What a party may return, ask and say next -/

public section

namespace QL.Cryptography.Process

variable {S S' : Interface} {α β σ : Type} {ans ans₁ : AllowedAnswers S} {ans' : AllowedAnswers S'} {t : Process S α}

@[simp] theorem out_ret {a b : α} : (ret a : Process S α).CanReturn ans b ↔ b = a := .rfl
@[simp] theorem out_bind {k : α → Process S β} {b} :
    (t.bind k).CanReturn ans b ↔ ∃ a, t.CanReturn ans a ∧ (k a).CanReturn ans b := by
  induction t <;> simp [*, CanReturn] <;> grind
@[simp] theorem out_lift {μ : PMF α} {a} : (lift μ : Process S α).CanReturn ans a ↔ a ∈ μ.support := by
  simp [lift, CanReturn]
@[simp] theorem out_query {q : S.Query} {a} : (query q).CanReturn ans a ↔ ans q a := by simp [query, CanReturn]
@[simp] theorem not_asked_ret {a : α} {q} : ¬(ret a : Process S α).Asked ans q := id
@[simp] theorem asked_bind {k : α → Process S β} {q} :
    (t.bind k).Asked ans q ↔ t.Asked ans q ∨ ∃ a, t.CanReturn ans a ∧ (k a).Asked ans q := by
  induction t <;> simp [*, CanReturn, Asked] <;> grind
@[simp] theorem not_asked_lift {μ : PMF α} {q} : ¬(lift μ : Process S α).Asked ans q := by simp [lift, Asked]
@[simp] theorem asked_query {q q' : S.Query} : (query q').Asked ans q ↔ q = q' := by simp [query, Asked]
theorem CanReturn.mono {a} (h : t.CanReturn ans a) (e : ∀ q a, ans q a → ans₁ q a) : t.CanReturn ans₁ a := by
  induction t <;> simp only [CanReturn] at * <;> grind
theorem Asked.mono {q} (h : t.Asked ans q) (e : ∀ q a, ans q a → ans₁ q a) : t.Asked ans₁ q := by
  induction t <;> simp only [Asked] at * <;> grind

theorem exists_out (total : ∀ q, ∃ a, ans q a) (t : Process S α) : ∃ a, t.CanReturn ans a := by
  induction t with
  | ret a => exact ⟨a, rfl⟩
  | ask q k ih => obtain ⟨a, ha⟩ := total q; exact (ih a).imp fun _ h => ⟨a, ha, h⟩
  | draw μ k ih => obtain ⟨a, ha⟩ := μ.support_nonempty; exact (ih a).imp fun _ h => ⟨a, ha, h⟩

theorem out_of_mem_support_call {K : ∀ q, PMF (S.Answer q)} (H : ∀ q, t.Asked ans q → ∀ a ∈ (K q).support, ans q a) {a}
    (ha : a ∈ (t.call K).support) : t.CanReturn ans a := by
  induction t <;> simp [CanReturn, Asked] at * <;> grind

theorem mem_support_call {K : ∀ q, PMF (S.Answer q)} {a} :
    a ∈ (t.call K).support ↔ t.CanReturn (fun q a => a ∈ (K q).support) a := by
  induction t <;> simp [*, CanReturn]

theorem out_iff_next {a} : t.CanReturn ans a ↔ ∃ l, t.Next ans l (.inr a) := by
  induction t <;> simp [*, CanReturn, Next]
  grind

theorem asked_iff_next {q} : t.Asked ans q ↔ ∃ l, t.Next ans l (.inl q) := by
  induction t <;> simp [*, Asked, Next] <;> grind

theorem next_iff_top {l x} : t.Next ans l x ↔ t.Next ⊤ l x ∧ ∀ e ∈ l, ans e.1 e.2 := by
  induction t generalizing l with
  | ask q k ih =>
    simp only [Next, ih]
    refine ⟨?_, ?_⟩
    · rintro (⟨rfl, h⟩ | ⟨a, l, ha, rfl, h, hl⟩)
      exacts [⟨.inl ⟨rfl, h⟩, nofun⟩, ⟨.inr ⟨_, _, trivial, rfl, h⟩, List.forall_mem_cons.2 ⟨ha, hl⟩⟩]
    · rintro ⟨h | ⟨a, l, -, rfl, h⟩, hl⟩
      exacts [.inl h, .inr ⟨_, _, (List.forall_mem_cons.1 hl).1, rfl, h, (List.forall_mem_cons.1 hl).2⟩]
  | ret => simp +contextual [Next, iff_def]
  | draw μ k ih => simp only [Next, ih]; grind

theorem Next.prefix {l₁ e l₂ x} (h : t.Next ans (l₁ ++ e :: l₂) x) : t.Next ans l₁ (.inl e.1) := by
  induction t generalizing l₁ with
  | ret a => simpa using h.1
  | ask q k ih =>
    obtain ⟨h, -⟩ | ⟨a, l, ha, e, h⟩ := h
    · simp at h
    rcases l₁ with _ | ⟨_, l₁⟩ <;> cases e
    exacts [.inl ⟨rfl, rfl⟩, .inr ⟨_, _, ha, rfl, ih _ h⟩]
  | draw μ k ih => exact h.imp fun b hb => ⟨hb.1, ih _ hb.2⟩

theorem next_bind {k : α → Process S β} {l x} : (t.bind k).Next ans l x ↔ (∃ q, x = .inl q ∧ t.Next ans l (.inl q)) ∨
    ∃ l₁ l₂ a, l = l₁ ++ l₂ ∧ t.Next ans l₁ (.inr a) ∧ (k a).Next ans l₂ x := by
  induction t generalizing l with
  | ret a => simp [Next]
  | ask q k ih =>
    simp only [ask_bind, Next, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨a, l, ha, rfl, ⟨q, rfl, h⟩ | ⟨l₁, l₂, b, rfl, h, h'⟩⟩)
      · exact .inl ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩
      · exact .inl ⟨_, rfl, .inr ⟨_, _, ha, rfl, h⟩⟩
      · exact .inr ⟨_ :: l₁, l₂, b, rfl, .inr ⟨_, _, ha, rfl, h⟩, h'⟩
    · rintro (⟨q, rfl, ⟨rfl, ⟨⟩⟩ | ⟨a, l, ha, rfl, h⟩⟩ | ⟨l₁, l₂, b, rfl, ⟨-, ⟨⟩⟩ | ⟨a, l, ha, rfl, h⟩, h'⟩)
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨_, _, ha, rfl, .inl ⟨_, rfl, h⟩⟩
      · exact .inr ⟨_, _, ha, rfl, .inr ⟨_, _, _, rfl, h, h'⟩⟩
  | draw μ k ih => simp only [draw_bind, Next, ih]; grind

/-! ## Loops and substitutions -/

variable {h : ∀ q, Process S' (S.Answer q)} {n : ℕ}

/-- An invariant of the rounds holds of the result. -/
theorem out_iter {f : ℕ → σ → Process S σ} {s : σ} (I : ℕ → σ → Prop) (h₀ : I 0 s)
    (hI : ∀ j x, j < n → I j x → ∀ y, (f j x).CanReturn ans y → I (j + 1) y) {x} (H : (iter f s n).CanReturn ans x) :
    I n x := by
  induction n generalizing x with
  | zero => exact H ▸ h₀
  | succ n ih =>
    obtain ⟨y, hy, hx⟩ := out_bind.1 H
    exact hI n y n.lt_succ_self (ih (fun j x hj => hI j x (by omega)) hy) x hx

theorem out_of_subst {a} (H : (t.subst h).CanReturn ans' a) : t.CanReturn (fun q => (h q).CanReturn ans') a := by
  induction t <;> simp only [subst, out_bind, CanReturn] at * <;> grind

theorem asked_mapM {f : α → Process S β} {l : List α} {q} (H : (l.mapM f).Asked ans q) :
    ∃ x ∈ l, (f x).Asked ans q := by
  induction l with
  | nil => cases H
  | cons a l ih =>
    simp only [List.mapM_cons, bind_eq, pure_eq, asked_bind, not_asked_ret, and_false, exists_false, or_false] at H
    obtain H | ⟨_, -, H⟩ := H
    · exact ⟨a, by simp, H⟩
    · obtain ⟨x, hx, H⟩ := ih H
      exact ⟨x, by simp [hx], H⟩

theorem asked_iter {f : ℕ → σ → Process S σ} {s : σ} {q} (H : (iter f s n).Asked ans q) :
    ∃ j < n, ∃ y, (iter f s j).CanReturn ans y ∧ (f j y).Asked ans q := by
  induction n with
  | zero => exact H.elim
  | succ n ih =>
    obtain H | ⟨y, hy, H⟩ := asked_bind.1 H
    · obtain ⟨j, hj, H⟩ := ih H
      exact ⟨j, by omega, H⟩
    · exact ⟨n, by omega, y, hy, H⟩

theorem asked_subst {q'} (H : (t.subst h).Asked ans' q') :
    ∃ q, t.Asked (fun q => (h q).CanReturn ans') q ∧ (h q).Asked ans' q' := by
  induction t <;> simp only [subst, asked_bind, Asked] at * <;> grind

theorem out_times_iff {l} :
    (times n t).CanReturn ans l ↔ l.length = n ∧ ∀ a ∈ l, t.CanReturn ans a := by
  induction n generalizing l with
  | zero =>
    simp [times]
    rintro rfl
    simp
  | succ n ih =>
    simp only [times] at ih
    cases l <;> simp [times, List.replicate_succ, ih]
    grind

theorem out_times {l} (h : (times n t).CanReturn ans l) :
    l.length = n ∧ ∀ a ∈ l, t.CanReturn ans a :=
  out_times_iff.1 h

theorem asked_times {q} (h : (times n t).Asked ans q) : t.Asked ans q :=
  have ⟨_, _, asked⟩ := asked_mapM h
  asked

end QL.Cryptography.Process
