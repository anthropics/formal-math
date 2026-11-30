/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Semantics.Rules
public import QL.Text.Alg.Semantics.Wp

/-! # The values that an algorithm records; texts that record nothing -/

public section

namespace QL.Alg

/-! ## The values that an algorithm records -/

section

variable {S S' : Interface} {α β : Type}
  {ans ans' : AllowedAnswers S} {t : Alg S α} {k : α → Alg S β} {v : BinaryTree} {P P' : BinaryTree → Prop}

/-- Only the answers to the calls that are made matter. -/
theorem Noted.mono_of_asked (h : ∀ q, t.Asked ans' q → ∀ a, ans q a → ans' q a) :
    t.Noted ans v → t.Noted ans' v := by
  induction t with
  | pure | note | ask => exact id
  | bind t k ih ih' =>
    rintro (noted | ⟨a, out, noted⟩)
    · exact .inl (ih (fun q o => h q o.left) noted)
    · have out' := (Alg.mono_of_asked (t := t) fun q o => h q (.inl o)).1 a out
      exact .inr ⟨a, out', ih' a (fun q o => h q (.inr ⟨a, out', o⟩)) noted⟩
  | loop b s ih =>
    rintro ⟨s', r, noted⟩
    have r' : Reach ans' b s s' :=
      r.inv .refl fun x y rx out => rx.tail ((Alg.mono_of_asked (t := b x) fun q o => h q ⟨x, rx, o⟩).1 _ out)
    exact ⟨s', r', ih s' (fun q o => h q ⟨s', r', o⟩) noted⟩

theorem Noted.mono (h : ∀ q a, ans q a → ans' q a) : t.Noted ans v → t.Noted ans' v := mono_of_asked fun q _ => h q

/-- A record is made by the text or by an algorithm that answers one of its calls. -/
theorem noted_subst {ans : AllowedAnswers S'} {h : ∀ q : S.Query, Alg S' (S.Answer q)} : (t.subst h).Noted ans v →
    t.Noted (fun q => (h q).Out ans) v ∨ ∃ q, t.Asked (fun q => (h q).Out ans) q ∧ (h q).Noted ans v := by
  induction t with
  | pure => exact False.elim
  | note => exact .inl
  | ask q => exact fun noted => .inr ⟨q, rfl, noted⟩
  | bind t k ih ih' =>
    rintro (noted | ⟨a, out, noted⟩)
    · exact (ih noted).imp .inl fun ⟨q, o, h⟩ => ⟨q, .inl o, h⟩
    · have out := out_subst.1 out
      exact (ih' a noted).imp (fun h => .inr ⟨a, out, h⟩) fun ⟨q, o, h⟩ => ⟨q, .inr ⟨a, out, o⟩, h⟩
  | loop b s ih =>
    rintro ⟨s', r, noted⟩
    have r : Reach (fun q => (h q).Out ans) b s s' := .mono (fun _ _ => out_subst.1) _ _ r
    exact (ih s' noted).imp (⟨s', r, ·⟩) fun ⟨q, o, h⟩ => ⟨q, ⟨s', r, o⟩, h⟩

namespace Notes

theorem mono (h : Notes ans t P) (h' : ∀ v, P v → P' v) : Notes ans t P' := fun v o => h' v (h v o)

theorem pure {a : α} : Notes ans (.pure a) P := fun _ => False.elim

theorem ask {q} : Notes ans (.ask q) P := fun _ => False.elim

theorem tick : Notes ans tick P := fun _ ⟨_, _, h⟩ => h.elim

theorem bind (h : Notes ans t P) (h' : ∀ a, t.Out ans a → Notes ans (k a) P) : Notes ans (.bind t k) P :=
  fun v => Or.rec (h v) fun ⟨a, o, o'⟩ => h' a o v o'

theorem subst_asked {ans' : AllowedAnswers S'} {h : ∀ q : S.Query, Alg S' (S.Answer q)} (ht : Notes ans t P)
    (hh : ∀ q, t.Asked ans q → (h q).Sure ans' (ans q)) (h' : ∀ q, t.Asked ans q → (h q).Notes ans' P) :
    (t.subst h).Notes ans' P := fun v noted =>
  (noted_subst noted).elim (fun o => ht v (o.mono_of_asked hh))
    fun ⟨q, o, o'⟩ => h' q ((mono_of_asked hh).2 q o) v o'

theorem answer_asked {ans' : AllowedAnswers S'} {t : Alg (S ⊞ S') α} {h : ∀ q : S'.Query, Alg S (S'.Answer q)}
    (ht : Notes (ans.add ans') t P) (hh : ∀ q, t.Asked (ans.add ans') (.inr q) → (h q).Sure ans (ans' q))
    (h' : ∀ q, t.Asked (ans.add ans') (.inr q) → (h q).Notes ans P) : (t.answer h).Notes ans P :=
  ht.subst_asked (S := S ⊞ S') (sure_answer hh) fun
    | .inl _, _ => ask
    | .inr q, o => tick.bind fun _ _ => h' q o

end Notes

end

/-! ## Texts that record nothing -/

open scoped ENNReal

variable {S S' : Interface} {α β σ V : Type} {t : Alg S α} {ans : AllowedAnswers S} {a : α} {q : S.Query}

/-- The text has no instruction that records. -/
@[expose] def Unmarked : {α : Type} → Alg S α → Prop
  | _, pure _ | _, ask _ => True
  | _, bind t k => t.Unmarked ∧ ∀ a, (k a).Unmarked
  | _, loop b _ => ∀ s, (b s).Unmarked
  | _, note _ => False

/-- The records do not matter for the value of the text. -/
@[expose]
def Silent (ans : AllowedAnswers S) (t : Alg S α) : Prop := ∀ (ω : Type) (m : Marking (ω → ℝ≥0∞)) (E : FnT S ω) f μ,
  E.Good ans → @wp _ _ _ _ m E 0 _ t f μ = @wp _ _ _ _ .unseen E 0 _ t f μ

@[simp] theorem unmarked_pure : (pure a : Alg S α).Unmarked := trivial
@[simp] theorem unmarked_ask : (ask q).Unmarked := trivial
@[simp] theorem unmarked_bind {k : α → Alg S β} : (t.bind k).Unmarked ↔ t.Unmarked ∧ ∀ a, (k a).Unmarked := .rfl
@[simp] theorem unmarked_loop {b : σ → Alg S (σ ⊕ α)} {s} : (loop b s).Unmarked ↔ ∀ s, (b s).Unmarked := .rfl
@[simp] theorem unmarked_tick : (tick : Alg S Unit).Unmarked := fun _ => trivial

@[simp] theorem unmarked_forEach {l : List β} {s : σ} {f : β → σ → Alg S σ} :
    (forEach l s f).Unmarked ↔ ∀ x s, (f x s).Unmarked :=
  ⟨fun h x s => (h ([x], s)).1, fun h => fun | ([], _) => trivial | (_ :: _, _) => ⟨h .., fun _ => trivial⟩⟩

theorem Unmarked.subst {g : ∀ q, Alg S' (S.Answer q)} (h : t.Unmarked) (hg : ∀ q, (g q).Unmarked) :
    (t.subst g).Unmarked := by
  induction t with
  | pure => trivial
  | ask q => exact hg q
  | bind t k ih ih' => exact ⟨ih h.1, fun a => ih' a (h.2 a)⟩
  | loop b s ih => exact fun s => ih s (h s)
  | note => exact h

theorem Unmarked.answer {t : Alg (S ⊞ S') α} {g : ∀ q, Alg S (S'.Answer q)} (h : t.Unmarked)
    (hg : ∀ q, (g q).Unmarked) : (t.answer g).Unmarked :=
  h.subst fun | .inl _ => trivial | .inr q => ⟨unmarked_tick, fun _ => hg q⟩

variable [CompleteLattice V] [HAdd ℝ≥0∞ V V] {E : Fn S V} {τ : ℝ≥0∞} {f : α → V}

theorem Unmarked.wp_eq (h : t.Unmarked) (m : Marking V) :
    @wp _ _ _ _ m E τ _ t f = @wp _ _ _ _ .unseen E τ _ t f := by
  induction t with
  | pure | ask => rfl
  | bind t k ih ih' => simp only [wp_bind, ih h.1, fun a f => @ih' a f (h.2 a)]
  | loop b s ih => simp only [wp, fun s f => @ih s f (h s)]
  | note => exact h.elim

theorem Unmarked.silent (h : t.Unmarked) : t.Silent ans := fun _ m _ _ μ _ => congrFun (h.wp_eq m) μ

end QL.Alg
