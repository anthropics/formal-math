/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Calls
public import QL.Text.Alg.Semantics.Subst
public import QL.Tactic.Small

/-! # Algorithms with oracles (P01 Definition 9.7; Convention 17.8)

An algorithm is a term of `Alg S α`: it calls the oracles of `S`, may repeat a part until an output is returned, and
returns an element of `α`. `Out ans t a`: some execution of `t` whose calls have answers in `ans` returns `a`.
`Asked ans t q`: some such execution makes the call `q`. "For every oracle" is `ans = ⊤`. -/

public section

namespace QL

namespace Alg

variable {S S' : Interface} {α β σ : Type}

@[simp] theorem pure_eq (a : α) : (Pure.pure a : Alg S α) = .pure a := rfl
@[simp] theorem bind_eq (t : Alg S α) (k : α → Alg S β) : t >>= k = .bind t k := rfl
@[simp] theorem map_eq (f : α → β) (t : Alg S α) : f <$> t = .bind t fun a => .pure (f a) := rfl

/-! ## Outputs and calls -/

variable {ans ans' : AllowedAnswers S} {t : Alg S α} {k : α → Alg S β} {b : σ → Alg S (σ ⊕ α)} {s s' : σ} {a a' : α}
  {q : S.Query}

@[simp] theorem out_pure : (pure a : Alg S α).Out ans a' ↔ a' = a := .rfl
@[simp] theorem out_ask {x} : (ask q).Out ans x ↔ ans q x := .rfl
@[simp] theorem out_bind {y} : (bind t k).Out ans y ↔ ∃ a, t.Out ans a ∧ (k a).Out ans y := .rfl
@[simp] theorem out_note {v u} : (note v : Alg S Unit).Out ans u := rfl
@[simp] theorem out_step [Enc α] {l} : (Alg.step l a : Alg S α).Out ans a' ↔ a' = a := by simp [Alg.step]
theorem out_step_bind [Enc α] {l b} : ((Alg.step l a).bind k).Out ans b ↔ (k a).Out ans b := by simp
theorem out_loop : (loop b s).Out ans a ↔ ∃ s', Reach ans b s s' ∧ (b s').Out ans (.inr a) := .rfl
@[simp] theorem out_ite {c : Prop} [Decidable c] {t' : Alg S α} :
    (if c then t else t').Out ans a ↔ if c then t.Out ans a else t'.Out ans a := by split <;> rfl

theorem Out.stop (h : (b s).Out ans (.inr a)) : (loop b s).Out ans a := ⟨s, .refl, h⟩

theorem Out.more (h : (b s).Out ans (.inl s')) : (loop b s').Out ans a → (loop b s).Out ans a :=
  fun ⟨_, r, h'⟩ => ⟨_, .head h r, h'⟩

theorem Asked.left (o : t.Asked ans q) : (t.bind k).Asked ans q := .inl o

theorem Asked.right (o : (k a).Asked ans q) (out : t.Out ans a) : (t.bind k).Asked ans q := .inr ⟨a, out, o⟩

theorem Asked.body (o : (b s').Asked ans q) (r : Reach ans b s s') : (loop b s).Asked ans q := ⟨s', r, o⟩

theorem out_round : ((b s).bind (Sum.elim (loop b) .pure)).Out ans a ↔ (loop b s).Out ans a := by
  refine ⟨?_, fun ⟨s', r, o⟩ => ?_⟩
  · rintro ⟨s' | a', first, rest⟩
    exacts [first.more rest, rest ▸ first.stop]
  · obtain rfl | ⟨x, first, rest⟩ := r.cases_head
    exacts [⟨_, o, rfl⟩, ⟨_, first, s', rest, o⟩]

theorem asked_round : ((b s).bind (Sum.elim (loop b) .pure)).Asked ans q ↔ (loop b s).Asked ans q := by
  refine ⟨?_, fun ⟨s', r, o⟩ => ?_⟩
  · rintro (o | ⟨s' | a', first, rest⟩)
    exacts [⟨s, .refl, o⟩, have ⟨x, r, o⟩ := rest; ⟨x, .head first r, o⟩, rest.elim]
  · obtain rfl | ⟨x, first, rest⟩ := r.cases_head
    exacts [.inl o, .inr ⟨_, first, s', rest, o⟩]

theorem not_out_stuck : ¬(stuck : Alg S α).Out ans a := nofun

theorem not_asked_stuck : ¬(stuck : Alg S α).Asked ans q := nofun

/-- Induction on the rounds of a loop that puts out `a`. -/
@[elab_as_elim] theorem Out.loop_rec {I : σ → Prop} (o : (loop b s).Out ans a)
    (stop : ∀ s, (b s).Out ans (.inr a) → I s)
    (more : ∀ s s', (b s).Out ans (.inl s') → (loop b s').Out ans a → I s' → I s) : I s := by
  obtain ⟨s', r, o⟩ := o
  induction r using Relation.ReflTransGen.head_induction_on with
  | refl => exact stop _ o
  | head o' r ih => exact more _ _ o' ⟨s', r, o⟩ ih

/-- Only the answers to the calls that are made matter. -/
theorem mono_of_asked_both (h : ∀ q, t.Asked ans q → t.Asked ans' q → ∀ a, ans q a → ans' q a) :
    (∀ a, t.Out ans a → t.Out ans' a) ∧ ∀ q, t.Asked ans q → t.Asked ans' q := by
  induction t with
  | pure | note => exact ⟨fun _ => id, fun _ => id⟩
  | ask q => exact ⟨h q rfl rfl, fun _ => id⟩
  | bind t k ih ih' =>
    have ⟨out, asked⟩ := ih fun q o o' => h q (.inl o) (.inl o')
    have rest z (hz : t.Out ans z) := ih' z fun q o o' => h q (.inr ⟨z, hz, o⟩) (.inr ⟨z, out z hz, o'⟩)
    exact ⟨fun _ ⟨z, h₁, h₂⟩ => ⟨z, out z h₁, (rest z h₁).1 _ h₂⟩,
      fun q => .imp (asked q) fun ⟨z, h₁, h₂⟩ => ⟨z, out z h₁, (rest z h₁).2 _ h₂⟩⟩
  | loop b s ih =>
    have round s' (r : Reach ans b s s') (r' : Reach ans' b s s') := ih s' fun q o o' => h q ⟨s', r, o⟩ ⟨s', r', o'⟩
    have reach s' (r : Reach ans b s s') : Reach ans' b s s' := by
      induction r with
      | refl => exact .refl
      | tail r o r' => exact r'.tail ((round _ r r').1 _ o)
    exact ⟨fun _ ⟨s', h₁, h₂⟩ => ⟨s', reach _ h₁, (round _ h₁ (reach _ h₁)).1 _ h₂⟩,
      fun _ ⟨s', h₁, h₂⟩ => ⟨s', reach _ h₁, (round _ h₁ (reach _ h₁)).2 _ h₂⟩⟩

theorem mono_of_asked (h : ∀ q, t.Asked ans' q → ∀ a, ans q a → ans' q a) :
    (∀ a, t.Out ans a → t.Out ans' a) ∧ ∀ q, t.Asked ans q → t.Asked ans' q := mono_of_asked_both fun q _ => h q

theorem Out.mono (h : ∀ q x, ans q x → ans' q x) : t.Out ans a → t.Out ans' a := (mono_of_asked fun q _ => h q).1 a

theorem Asked.mono (h : ∀ q x, ans q x → ans' q x) : t.Asked ans q → t.Asked ans' q :=
  (mono_of_asked fun q _ => h q).2 q

theorem Reach.inv {I : σ → Prop} (r : Reach ans b s s') (h₀ : I s)
    (h : ∀ s s', I s → (b s).Out ans (.inl s') → I s') : I s' := by
  induction r with
  | refl => exact h₀
  | tail _ h' ih => exact h _ _ ih h'

@[simp] theorem out_subst {ans : AllowedAnswers S'} {h : ∀ q : S.Query, Alg S' (S.Answer q)} :
    (t.subst h).Out ans a ↔ t.Out (fun q => (h q).Out ans) a := by
  induction t <;> simp_all [subst, Out]

theorem asked_subst {ans : AllowedAnswers S'} {h : ∀ q : S.Query, Alg S' (S.Answer q)} {q' : S'.Query} :
    (t.subst h).Asked ans q' → ∃ q, t.Asked (fun q => (h q).Out ans) q ∧ (h q).Asked ans q' := by
  induction t with
  | pure | note => exact False.elim
  | ask q => exact fun h => ⟨q, rfl, h⟩
  | bind t k ih ih' =>
    rintro (h₁ | ⟨x, h₁, h₂⟩)
    · exact (ih h₁).imp fun _ h => ⟨.inl h.1, h.2⟩
    · exact (ih' x h₂).imp fun _ h => ⟨.inr ⟨x, out_subst.1 h₁, h.1⟩, h.2⟩
  | loop b s ih =>
    exact fun ⟨s', h₁, h₂⟩ => (ih s' h₂).imp fun _ h => ⟨⟨s', .mono (fun _ _ => out_subst.1) _ _ h₁, h.1⟩, h.2⟩

@[simp] theorem out_inl {ans : AllowedAnswers (S ⊞ S')} : t.inl.Out ans a ↔ t.Out (fun q => ans (.inl q)) a := out_subst
@[simp] theorem out_inr {ans : AllowedAnswers (S' ⊞ S)} : t.inr.Out ans a ↔ t.Out (fun q => ans (.inr q)) a := out_subst

@[simp] theorem out_tick {u} : (tick : Alg S Unit).Out ans u := .stop rfl

theorem not_asked_step [Enc α] {l} : ¬(Alg.step l a : Alg S α).Asked ans q := fun h => h.elim id fun ⟨_, _, h⟩ => h

theorem not_asked_tick : ¬(tick : Alg S Unit).Asked ans q := fun ⟨_, _, h⟩ => h

@[simp] theorem out_retry {t : Alg S (Option α)} : (retry t).Out ans a ↔ t.Out ans (some a) :=
  ⟨fun ⟨_, _, h⟩ => have ⟨o, h, e⟩ := out_bind.1 h; by cases o <;> simp_all, fun h => .stop (out_bind.2 ⟨_, h, rfl⟩)⟩

end Alg

end QL
