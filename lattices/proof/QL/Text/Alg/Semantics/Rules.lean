/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Semantics.Basic

/-! # Rules for outputs and queries -/

public section

namespace QL.Alg

variable {S S' : Interface} {α β σ : Type}

/-- With answers in `ans`, the queries lie in `ok` and the outputs in `P`. -/
structure Abides (ans : AllowedAnswers S) (ok : S.Query → Prop) (t : Alg S α) (P : α → Prop) : Prop where
  sure : Sure ans t P
  asks : Asks ans t ok

variable {ans ans' : AllowedAnswers S} {t : Alg S α} {k : α → Alg S β} {b : σ → Alg S (σ ⊕ α)} {s s' : σ} {a : α}
  {P : α → Prop} {ok : S.Query → Prop} {q : S.Query}

/-! ## Rules for `Sure` -/

namespace Sure

@[gcongr] theorem mono {P' : α → Prop} (h : Sure ans t P) (hP : ∀ a, P a → P' a) : Sure ans t P' :=
  fun a o => hP a (h a o)
theorem and {P' : α → Prop} (h : Sure ans t P) (h' : Sure ans t P') : Sure ans t fun a => P a ∧ P' a :=
  fun a o => ⟨h a o, h' a o⟩
/-- What holds for every oracle holds for those with answers in `ans`. -/
theorem of_top (h : Sure ⊤ t P) : Sure ans t P := fun a o => h a (o.mono fun _ _ _ => trivial)
theorem pure (h : P a) : Sure ans (.pure a) P := fun _ e => e ▸ h
theorem step [Enc α] {l} (h : P a) : Sure ans (.step l a) P := fun _ e => out_step.1 e ▸ h
theorem ask {q : S.Query} {P : S.Answer q → Prop} (h : ∀ a, ans q a → P a) : Sure ans (.ask q) P := h

theorem bind {R : β → Prop} (h : Sure ans t P) (h' : ∀ a, P a → Sure ans (k a) R) : Sure ans (.bind t k) R :=
  fun y ⟨a, o, o'⟩ => h' a (h a o) y o'
theorem step_bind [Enc α] {l} {R : β → Prop} (h : Sure ans (k a) R) : Sure ans ((Alg.step l a).bind k) R :=
  fun y ⟨_, o, o'⟩ => h y (out_step.1 o ▸ o')
theorem tick_bind (ht : Sure ans t P) : Sure ans (tick.bind fun _ => t) P :=
  Sure.bind (P := fun _ => True) (fun _ _ => trivial) fun _ _ => ht

theorem ite {c : Prop} {_ : Decidable c} {t' : Alg S α} (h : c → Sure ans t P) (h' : ¬c → Sure ans t' P) :
    Sure ans (if c then t else t') P := by
  split <;> simp_all

theorem dite {c : Prop} {_ : Decidable c} {t : c → Alg S α} {t' : ¬c → Alg S α} (h : ∀ x, Sure ans (t x) P)
    (h' : ∀ x, Sure ans (t' x) P) :
    Sure ans (_root_.dite c t t') P := by split <;> simp_all

theorem loop (I : σ → Prop) (h₀ : I s) (h : ∀ s, I s → Sure ans (b s) (Sum.elim I P)) : Sure ans (.loop b s) P :=
  fun _ ⟨_, r, o⟩ => h _ (Reach.inv r h₀ fun s _ hs => h s hs _) _ o

theorem retry {t : Alg S (Option α)} (h : ∀ a, t.Out ans (some a) → P a) : Sure ans (retry t) P :=
  fun a o => h a (out_retry.1 o)
/-- Only the calls that are made need an answer. -/
theorem subst_asked {ans' : AllowedAnswers S'} {h : ∀ q : S.Query, Alg S' (S.Answer q)} (ht : t.Sure ans P)
    (hh : ∀ q, t.Asked ans q → (h q).Sure ans' (ans q)) : (t.subst h).Sure ans' P :=
  fun a o => ht a ((mono_of_asked hh).1 a (out_subst.1 o))
theorem subst {ans' : AllowedAnswers S'} {h : ∀ q : S.Query, Alg S' (S.Answer q)} (hh : ∀ q, Sure ans' (h q) (ans q))
    (ht : Sure ans t P) : Sure ans' (t.subst h) P := ht.subst_asked fun q _ => hh q
theorem inl {ans : AllowedAnswers (S ⊞ S')} (ht : Sure (fun q => ans (.inl q)) t P) : Sure ans t.inl P :=
  fun a o => ht a (out_inl.1 o)

theorem inr {ans : AllowedAnswers (S' ⊞ S)} (ht : Sure (fun q => ans (.inr q)) t P) :
    Sure ans t.inr P :=
  fun a o => ht a (out_inr.1 o)

theorem _root_.QL.Alg.sure_answer {t : Alg (S ⊞ S') α} {ans' : AllowedAnswers S'}
    {h : ∀ q : S'.Query, Alg S (S'.Answer q)}
    (hh : ∀ q, t.Asked (ans.add ans') (.inr q) → (h q).Sure ans (ans' q)) :
    ∀ q, t.Asked (ans.add ans') q → Sure ans (match q with | .inl q => .ask q | .inr q => tick.bind fun _ => h q :
      Alg S ((S ⊞ S').Answer q)) (ans.add ans' q)
  | .inl _, _ => fun _ => id
  | .inr q, o => fun a ⟨_, _, h⟩ => hh q o a h

theorem answer_asked {t : Alg (S ⊞ S') α} {ans' : AllowedAnswers S'} {h : ∀ q : S'.Query, Alg S (S'.Answer q)}
    (ht : t.Sure (ans.add ans') P) (hh : ∀ q, t.Asked (ans.add ans') (.inr q) → (h q).Sure ans (ans' q)) :
    (t.answer h).Sure ans P :=
  ht.subst_asked (sure_answer hh)

theorem answer {t : Alg (S ⊞ S') α} {ans' : AllowedAnswers S'} {h : ∀ q : S'.Query, Alg S (S'.Answer q)}
    (hh : ∀ q, Sure ans (h q) (ans' q)) (ht : Sure (ans.add ans') t P) : Sure ans (t.answer h) P :=
  ht.answer_asked fun q _ => hh q

end Sure

/-! ## Rules for `Asks` -/

namespace Asks

@[gcongr] theorem mono {ok' : S.Query → Prop} (h : Asks ans t ok) (h' : ∀ q, ok q → ok' q) : Asks ans t ok' :=
  fun q o => h' q (h q o)
theorem and {ok' : S.Query → Prop} (h : Asks ans t ok) (h' : Asks ans t ok') : Asks ans t fun q => ok q ∧ ok' q :=
  fun q o => ⟨h q o, h' q o⟩
theorem of_top (h : Asks ⊤ t ok) : Asks ans t ok := fun q o => h q (o.mono fun _ _ _ => trivial)
theorem pure : Asks ans (.pure a) ok := fun _ => False.elim
theorem note {v} : Asks ans (.note v) ok := fun _ => False.elim

theorem step [Enc α] {l} : Asks ans (.step l a) ok := fun _ h => (not_asked_step h).elim
theorem tick : Asks ans tick ok := fun _ h => (not_asked_tick h).elim
theorem ask (h : ok q) : Asks ans (.ask q) ok := fun _ e => e ▸ h
theorem bind (h : Asks ans t ok) (h' : ∀ a, t.Out ans a → Asks ans (k a) ok) : Asks ans (.bind t k) ok :=
  fun q => Or.rec (h q) fun ⟨a, o, o'⟩ => h' a o q o'
theorem step_bind [Enc α] {l} (h : Asks ans (k a) ok) : Asks ans ((Alg.step l a).bind k) ok :=
  bind step fun _ o => out_step.1 o ▸ h
theorem ite {c : Prop} {_ : Decidable c} {t' : Alg S α} (h : c → Asks ans t ok) (h' : ¬c → Asks ans t' ok) :
    Asks ans (if c then t else t') ok := by
  split <;> simp_all

theorem loop (I : σ → Prop) (h₀ : I s) (hI : ∀ s s', I s → (b s).Out ans (.inl s') → I s')
    (h : ∀ s, I s → Asks ans (b s) ok) : Asks ans (.loop b s) ok := fun q ⟨_, r, o⟩ => h _ (Reach.inv r h₀ hI) q o
theorem loop_forall (h : ∀ s, Asks ans (b s) ok) :
    Asks ans (.loop b s) ok := .loop ⊤ trivial (fun _ _ _ _ => trivial) fun s _ => h s

theorem retry {t : Alg S (Option α)} (h : Asks ans t ok) : Asks ans (retry t) ok :=
  loop_forall fun _ => h.bind fun _ _ => pure
/-- Only the calls that are made need an answer. -/
theorem subst_asked {ans' : AllowedAnswers S'} {ok' : S'.Query → Prop} {h : ∀ q : S.Query, Alg S' (S.Answer q)}
    (hh : ∀ q, t.Asked ans q → (h q).Sure ans' (ans q)) (h' : ∀ q, t.Asked ans q → (h q).Asks ans' ok') :
    (t.subst h).Asks ans' ok' :=
  fun q' o => have ⟨q, o, o'⟩ := asked_subst o; h' q ((mono_of_asked hh).2 q o) q' o'
theorem subst {ans' : AllowedAnswers S'} {ok' : S'.Query → Prop} {h : ∀ q : S.Query, Alg S' (S.Answer q)}
    (hh : ∀ q, Sure ans' (h q) (ans q)) (ht : Asks ans t ok) (h' : ∀ q, ok q → Asks ans' (h q) ok') :
    Asks ans' (t.subst h) ok' := subst_asked (fun q _ => hh q) fun q o => h' q (ht q o)
theorem inl {ans : AllowedAnswers (S ⊞ S')} {ok : (S ⊞ S').Query → Prop}
    (ht : Asks (fun q => ans (.inl q)) t fun q => ok (.inl q)) :
    Asks ans t.inl ok := subst (fun _ _ h => h) ht fun _ h => ask (S := S ⊞ S') h

theorem inr {ans : AllowedAnswers (S' ⊞ S)} {ok : (S' ⊞ S).Query → Prop}
    (ht : Asks (fun q => ans (.inr q)) t fun q => ok (.inr q)) : Asks ans t.inr ok :=
  subst (fun _ _ h => h) ht fun _ h => ask (S := S' ⊞ S) h

theorem answer_asked {t : Alg (S ⊞ S') α} {ans' : AllowedAnswers S'} {h : ∀ q : S'.Query, Alg S (S'.Answer q)}
    (hh : ∀ q, t.Asked (ans.add ans') (.inr q) → (h q).Sure ans (ans' q))
    (hl : ∀ q, t.Asked (ans.add ans') (.inl q) → ok q) (hr : ∀ q, t.Asked (ans.add ans') (.inr q) → (h q).Asks ans ok) :
    (t.answer h).Asks ans ok :=
  subst_asked (S := S ⊞ S') (sure_answer hh) fun
    | .inl q, o => ask (hl q o)
    | .inr q, o => bind tick fun _ _ => hr q o

theorem answer {t : Alg (S ⊞ S') α} {ans' : AllowedAnswers S'} {ok' : S'.Query → Prop}
    {h : ∀ q : S'.Query, Alg S (S'.Answer q)} (hh : ∀ q, Sure ans (h q) (ans' q))
    (ht : Asks (ans.add ans') t (Sum.elim ok ok')) (h' : ∀ q, ok' q → Asks ans (h q) ok) : Asks ans (t.answer h) ok :=
  answer_asked (fun q _ => hh q) (fun q => ht (.inl q)) fun q o => h' q (ht (.inr q) o)

end Asks

/-! ## Rules for `Abides` -/

namespace Abides

variable {P' : α → Prop} {R : β → Prop} {ok' : S.Query → Prop}

theorem imp (h : Abides ans ok t P) (hP : ∀ a, P a → P' a) : Abides ans ok t P' := ⟨h.sure.mono hP, h.asks⟩
theorem weaken (h : Abides ans ok t P) (h' : ∀ q, ok q → ok' q) : Abides ans ok' t P := ⟨h.sure, h.asks.mono h'⟩
theorem and (h : Abides ans ok t P) (h' : Sure ans t P') : Abides ans ok t fun a => P a ∧ P' a :=
  ⟨h.sure.and h', h.asks⟩
/-- Fewer answers. -/
theorem anti (h : Abides ans ok t P) (le : ∀ q a, ans' q a → ans q a) : Abides ans' ok t P :=
  ⟨fun a o => h.sure a (o.mono le), fun q o => h.asks q (o.mono le)⟩

theorem of_sure (h : Sure ans t P) : Abides ans ⊤ t P := ⟨h, fun _ _ => trivial⟩
theorem of_asks (h : Asks ans t ok) : Abides ans ok t (t.Out ans) := ⟨fun _ => id, h⟩
theorem pure (h : P a) : Abides ans ok (.pure a) P := ⟨.pure h, .pure⟩
theorem step [Enc α] {l} (h : P a) : Abides ans ok (.step l a) P := ⟨.step h, .step⟩
theorem call (hq : ok q) : Abides ans ok (.ask q) (ans q) := ⟨fun _ => id, .ask hq⟩
theorem bind (h : Abides ans ok t P) (h' : ∀ a, P a → Abides ans ok (k a) R) : Abides ans ok (.bind t k) R :=
  ⟨h.sure.bind fun a p => (h' a p).sure, h.asks.bind fun a o => (h' a (h.sure a o)).asks⟩
theorem step_bind [Enc α] {l} (h : Abides ans ok (k a) R) : Abides ans ok ((Alg.step l a).bind k) R :=
  ⟨.step_bind h.sure, .step_bind h.asks⟩
theorem tick_bind {k : Unit → Alg S β} (h : Abides ans ok (k ()) R) : Abides ans ok (tick.bind k) R :=
  bind (of_asks .tick) fun _ _ => h
theorem map {f : α → β} (h : Abides ans ok t P) (h' : ∀ a, P a → R (f a)) :
    Abides ans ok (.bind t fun a => .pure (f a)) R := h.bind fun a p => pure (h' a p)
theorem ask {k : S.Answer q → Alg S β} (hq : ok q) (h : ∀ a, ans q a → Abides ans ok (k a) R) :
    Abides ans ok (.bind (.ask q) k) R := (call hq).bind h
theorem ite {c : Prop} [Decidable c] {t' : Alg S α} (h : c → Abides ans ok t P) (h' : ¬c → Abides ans ok t' P) :
    Abides ans ok (if c then t else t') P := by
  split
  exacts [h ‹_›, h' ‹_›]

theorem loop (I : σ → Prop) (h₀ : I s) (h : ∀ s, I s → Abides ans ok (b s) (Sum.elim I P)) :
    Abides ans ok (.loop b s) P :=
  ⟨.loop I h₀ fun s i => (h s i).sure, .loop I h₀ (fun s _ i o => (h s i).sure _ o) fun s i => (h s i).asks⟩
/-- The first round of a loop, and the rounds that follow it. -/
theorem unroll (h : Abides ans ok (b s) (Sum.elim (fun s' => Abides ans ok (.loop b s') P) P)) :
    Abides ans ok (.loop b s) P := by
  refine ⟨fun a ⟨u, reach, out⟩ => ?_, fun q ⟨u, reach, asked⟩ => ?_⟩
  all_goals obtain rfl | ⟨_, first, later⟩ := reach.cases_head
  exacts [h.sure _ out, (h.sure _ first).sure a ⟨u, later, out⟩,
    h.asks q asked, (h.sure _ first).asks q ⟨u, later, asked⟩]
theorem retry {t : Alg S (Option α)} (h : Abides ans ok t fun o => o.elim True P) : Abides ans ok (retry t) P :=
  ⟨.retry fun _ o => h.sure _ o, h.asks.retry⟩
/-- The texts that answer need to be right, and to ask in `ok'`, only on the queries in `ok`. -/
theorem subst {ans' : AllowedAnswers S'} {ok' : S'.Query → Prop} {h : ∀ q : S.Query, Alg S' (S.Answer q)}
    (ht : Abides ans ok t P) (hh : ∀ q, ok q → Abides ans' ok' (h q) (ans q)) : Abides ans' ok' (t.subst h) P :=
  have right q o := hh q (ht.asks q o)
  ⟨ht.sure.subst_asked fun q o => (right q o).sure,
    .subst_asked (fun q o => (right q o).sure) fun q o => (right q o).asks⟩
theorem inl {ans : AllowedAnswers (S ⊞ S')} {ok : (S ⊞ S').Query → Prop}
    (h : Abides (fun q => ans (.inl q)) (fun q => ok (.inl q)) t P) : Abides ans ok t.inl P :=
  h.subst fun _ => call (S := S ⊞ S')
theorem inr {ans : AllowedAnswers (S' ⊞ S)} {ok : (S' ⊞ S).Query → Prop}
    (h : Abides (fun q => ans (.inr q)) (fun q => ok (.inr q)) t P) : Abides ans ok t.inr P :=
  h.subst fun _ => call (S := S' ⊞ S)

theorem answer {t : Alg (S ⊞ S') α} {ans' : AllowedAnswers S'} {ok' : S'.Query → Prop}
    {h : ∀ q : S'.Query, Alg S (S'.Answer q)} (ht : Abides (ans.add ans') (Sum.elim ok ok') t P)
    (hh : ∀ q, ok' q → Abides ans ok (h q) (ans' q)) :
    Abides ans ok (t.answer h) P :=
  ht.subst fun | .inl _ => call | .inr q => fun o => tick_bind (hh q o)

/-- The invariant speaks of the members already treated. -/
theorem forEachUntil {l : List β} {f : β → σ → Alg S (σ ⊕ α)} (I : List β → σ → Prop) (h₀ : I [] s)
    (h : ∀ u x v s, l = u ++ x :: v → I u s → Abides ans ok (f x s) (Sum.elim (I (u ++ [x])) P)) :
    Abides ans ok (forEachUntil l s f) (Sum.elim (I l) P) := by
  refine loop (fun p => ∃ u, l = u ++ p.1 ∧ I u p.2) ⟨[], rfl, h₀⟩ ?_
  rintro ⟨_ | ⟨x, v⟩, s⟩ ⟨u, e, hu⟩
  · exact pure (by simpa [e] using hu)
  · refine (h u x v s e hu).bind fun r hr => pure ?_
    cases r; exacts [⟨_, by simp [e], hr⟩, hr]

theorem forEach {l : List β} {f : β → σ → Alg S σ} (I : List β → σ → Prop) (h₀ : I [] s)
    (h : ∀ u x v s, l = u ++ x :: v → I u s → Abides ans ok (f x s) (I (u ++ [x]))) :
    Abides ans ok (forEach l s f) (I l) := by
  refine loop (fun p => ∃ u, l = u ++ p.1 ∧ I u p.2) ⟨[], rfl, h₀⟩ ?_
  rintro ⟨_ | ⟨x, v⟩, s⟩ ⟨u, e, hu⟩
  · exact pure (by simpa [e] using hu)
  · exact (h u x v s e hu).bind fun r hr => pure ⟨_, by simp [e], hr⟩

end Abides

/-- If the calls of an execution have no other answers, there is no other execution. -/
theorem Out.abides (o : t.Out ans' a) (one : ∀ q x y, ans' q x → ans q y → y = x) :
    t.Abides ans (fun q => ∃ x, ans' q x) (· = a) := by
  induction t with
  | pure => exact .pure o.symm
  | note => exact ⟨fun _ _ => rfl, nofun⟩
  | ask q => exact (Abides.call ⟨a, o⟩).imp fun y => one q a y o
  | bind t k ih ih' =>
    obtain ⟨x, first, second⟩ := o
    exact (ih first).bind fun _ e => e ▸ ih' x second
  | loop b s ih =>
    exact o.loop_rec (fun _ last => .unroll ((ih _ last).imp fun _ e => e ▸ rfl))
      fun _ _ round _ rest => .unroll ((ih _ round).imp fun _ e => e ▸ rest)

theorem Sure.forEachUntil {l : List β} {f : β → σ → Alg S (σ ⊕ α)} (I : List β → σ → Prop) (h₀ : I [] s)
    (h : ∀ u x v s, l = u ++ x :: v → I u s → Sure ans (f x s) (Sum.elim (I (u ++ [x])) P)) :
    Sure ans (forEachUntil l s f) (Sum.elim (I l) P) :=
  (Abides.forEachUntil I h₀ fun u x v s e hs => .of_sure (h u x v s e hs)).sure

theorem Sure.forEach {l : List β} {f : β → σ → Alg S σ} (I : List β → σ → Prop) (h₀ : I [] s)
    (h : ∀ u x v s, l = u ++ x :: v → I u s → Sure ans (f x s) (I (u ++ [x]))) : Sure ans (forEach l s f) (I l) :=
  (Abides.forEach I h₀ fun u x v s e hs => .of_sure (h u x v s e hs)).sure

theorem Asks.forEachUntil {l : List β} {f : β → σ → Alg S (σ ⊕ α)} (I : List β → σ → Prop) (h₀ : I [] s)
    (hI : ∀ u x v s s', l = u ++ x :: v → I u s → (f x s).Out ans (.inl s') → I (u ++ [x]) s')
    (h : ∀ u x v s, l = u ++ x :: v → I u s → Asks ans (f x s) ok) : Asks ans (forEachUntil l s f) ok :=
  (Abides.forEachUntil (P := ⊤) I h₀ fun u x v s e hs =>
    ⟨fun | .inl s' => hI u x v s s' e hs | .inr _ => fun _ => trivial, h u x v s e hs⟩).asks

theorem Asks.forEach {l : List β} {f : β → σ → Alg S σ} (I : List β → σ → Prop) (h₀ : I [] s)
    (hI : ∀ u x v s, l = u ++ x :: v → I u s → Sure ans (f x s) (I (u ++ [x])))
    (h : ∀ u x v s, l = u ++ x :: v → I u s → Asks ans (f x s) ok) : Asks ans (forEach l s f) ok :=
  (Abides.forEach I h₀ fun u x v s e hs => ⟨hI u x v s e hs, h u x v s e hs⟩).asks

theorem Asks.forEach_of_forall {l : List β} {f : β → σ → Alg S σ} (h : ∀ x s, Asks ans (f x s) ok) :
    Asks ans (Alg.forEach l s f) ok :=
  .forEach (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial) fun _ x _ s _ _ => h x s

section
variable {line : List ℕ} {c : Prop} {t' : Alg S α}

theorem Sure.whether (h : c → t.Sure ans P) (h' : ¬c → t'.Sure ans P) : (whether line c t t').Sure ans P :=
  .step_bind (by by_cases c <;> simp [*])

theorem Asks.whether (h : c → t.Asks ans ok) (h' : ¬c → t'.Asks ans ok) : (whether line c t t').Asks ans ok :=
  .step_bind (by by_cases c <;> simp [*])

theorem Abides.whether (h : c → t.Abides ans ok P) (h' : ¬c → t'.Abides ans ok P) :
    (whether line c t t').Abides ans ok P :=
  .step_bind (by by_cases c <;> simp [*])

end

theorem out_forEachUntil_snoc {f : β → σ → Alg S (σ ⊕ α)} {u : List β} {x : β} {s s' s'' : σ}
    (h : (forEachUntil u s f).Out ans (.inl s')) (h' : (f x s').Out ans (.inl s'')) :
    (forEachUntil (u ++ [x]) s f).Out ans (.inl s'') := by
  induction u generalizing s with
  | nil =>
    obtain rfl : s' = s := Sure.forEachUntil (P := ⊤) (fun _ t => t = s) rfl (by simp) _ h
    exact .more (s' := ([], s'')) ⟨_, h', rfl⟩ (.stop rfl)
  | cons y u ih =>
    obtain ⟨p, r, o⟩ := h
    rcases r.cases_head with rfl | ⟨_, ⟨t | a, h₁, ⟨⟩⟩, r⟩
    · obtain ⟨_ | _, -, ⟨⟩⟩ := o
    · exact .more (s' := (u ++ [x], t)) ⟨_, h₁, rfl⟩ (ih ⟨p, r, o⟩)

theorem out_forEach_snoc {f : β → σ → Alg S σ} {u : List β} {x : β} {s s' s'' : σ}
    (h : (forEach u s f).Out ans s') (h' : (f x s').Out ans s'') : (forEach (u ++ [x]) s f).Out ans s'' := by
  induction u generalizing s with
  | nil =>
    obtain rfl : s' = s := Sure.forEach (fun _ t => t = s) rfl (by simp) _ h
    exact .more (s' := ([], s'')) ⟨_, h', rfl⟩ (.stop rfl)
  | cons y u ih =>
    obtain ⟨p, r, o⟩ := h
    rcases r.cases_head with rfl | ⟨_, ⟨t, h₁, ⟨⟩⟩, r⟩
    · obtain ⟨_, -, ⟨⟩⟩ := o
    · exact .more (s' := (u ++ [x], t)) ⟨_, h₁, rfl⟩ (ih ⟨p, r, o⟩)

end QL.Alg
