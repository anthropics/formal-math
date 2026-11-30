/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Loops.Intervals
public import QL.Text.Alg.Course.Plain
public import QL.Comb.Iterate
public import QL.Comb.List.Fold

/-! # Texts whose course is determined

If the oracles have one answer for each query that is asked, a text has one execution. -/

public section

namespace QL

namespace Alg

variable {S S' : Interface} {α β σ : Type}

/-- With answers in `ans` the text `t` returns `a`, and nothing else; its calls are made on queries in `ok` whose
weights `w` add up to at most `c`. -/
structure Yields (ans : AllowedAnswers S) (ok : S.Query → Prop) (w : S.Query → ℕ) (t : Alg S α) (a : α) (c : ℕ) : Prop
    extends toCosts : Costs ans ok w 0 t c (· = a) where
  out : t.Out ans a

namespace Yields

variable {ans : AllowedAnswers S} {ok : S.Query → Prop} {w : S.Query → ℕ} {t : Alg S α} {a a' : α} {b : β} {c c' : ℕ}
  {k : α → Alg S β}

theorem mono (h : Yields ans ok w t a c) (le : c ≤ c') : Yields ans ok w t a c' := ⟨h.toCosts.le le, h.out⟩

/-- The calls that are made weigh nothing. -/
theorem weightless {w' : S.Query → ℕ} (h : Yields ans ok w t a c) (zero : ∀ q, ok q → w' q = 0) :
    Yields ans ok w' t a 0 := ⟨h.toCosts.scale (x := 0) (fun q hq => (zero q hq).le) le_rfl, h.out⟩

/-- A text that makes no call. -/
theorem silent {w'} (h : Yields ans (fun _ => False) w t a c) : Yields ans ok w' t a c' :=
  ⟨.of_silent h.toAbides, h.out⟩

theorem always (h : Yields ⊥ ok w t a c) : Always t a := ⟨h.out⟩

theorem congr (h : Yields ans ok w t a c) (e : a = a') : Yields ans ok w t a' c := e ▸ h

theorem out_iff (h : Yields ans ok w t a c) : t.Out ans a' ↔ a' = a := ⟨h.sure a', fun e => e ▸ h.out⟩

theorem pure : Yields ans ok w (.pure a) a c := ⟨.pure rfl, rfl⟩

theorem step [Enc α] {line} : Yields ans ok w (.step line a) a c := ⟨.step rfl, out_step.2 rfl⟩

theorem ask {q} {x} (h : ok q) (one : ∀ y, ans q y ↔ y = x) : Yields ans ok w (.ask q) x (w q) :=
  ⟨(Spends.call h).imp fun y => (one y).1, (one x).2 rfl⟩

theorem bind (h : Yields ans ok w t a c) (h' : Yields ans ok w (k a) b c') : Yields ans ok w (t.bind k) b (c + c') :=
  ⟨h.toCosts.bind_eq h'.toCosts, a, h.out, h'.out⟩

/-- The first part makes no call that weighs. -/
theorem first (h : Yields ans ok w t a 0) (h' : Yields ans ok w (k a) b c) : Yields ans ok w (t.bind k) b c :=
  (h.bind h').mono (Nat.zero_add c).le

theorem map (h : Yields ans ok w t a c) (f : α → β) : Yields ans ok w (t.bind fun x => .pure (f x)) (f a) c :=
  h.bind (c' := 0) pure

/-- A loop stops in the round that returns `.inr a`. -/
theorem stop {body : σ → Alg S (σ ⊕ α)} {s : σ} (h : Yields ans ok w (body s) (.inr a) c) :
    Yields ans ok w (.loop body s) a c :=
  ⟨.unroll (r' := 0) (h.toCosts.imp fun _ e => e ▸ rfl), .stop h.out⟩

/-- A round that returns `.inl s'` is followed by the rounds from `s'`. -/
theorem more {body : σ → Alg S (σ ⊕ α)} {s s' : σ} (h : Yields ans ok w (body s) (.inl s') c)
    (h' : Yields ans ok w (.loop body s') a c') : Yields ans ok w (.loop body s) a (c + c') :=
  ⟨.unroll (h.toCosts.imp fun _ e => e ▸ h'.toCosts), .more h.out h'.out⟩

theorem forEach {l : List β} {s : σ} {f : β → σ → Alg S σ} {g : σ → β → σ} {d : σ → β → ℕ}
    (h : ∀ u y v, l = u ++ y :: v → Yields ans ok w (f y (u.foldl g s)) (g (u.foldl g s) y) (d (u.foldl g s) y)) :
    Yields ans ok w (forEach l s f) (l.foldl g s) (foldCost g d s l) := by
  induction l generalizing s with
  | nil => exact stop pure
  | cons y l ih => exact more ((h [] y l rfl).map _) (ih fun u z v e => h (y :: u) z v (congrArg _ e))

/-- The first member for which a round returns `.inr` ends the loop; the state is not used. -/
theorem forEachUntil {l : List β} {f : β → Unit → Alg S (Unit ⊕ α)} {g : β → Option α} {d : β → ℕ}
    (h : ∀ y ∈ l, Yields ans ok w (f y ()) ((g y).elim (.inl ()) .inr) (d y)) :
    Yields ans ok w (forEachUntil l () f) ((l.findSome? g).elim (.inl ()) .inr) (l.map d).sum := by
  induction l with
  | nil => exact stop pure
  | cons y l ih =>
    have round := h y (.head _)
    rw [List.findSome?_cons, List.map_cons, List.sum_cons]
    cases e : g y <;> rw [e] at round
    · exact more (round.map _) (ih fun z hz => h z (.tail _ hz))
    · exact (stop (round.map _)).mono (Nat.le_add_right ..)

/-- The calls are carried out by texts whose calls weigh at most as much. -/
theorem subst {ans' : AllowedAnswers S'} {ok' : S'.Query → Prop} {w' : S'.Query → ℕ} {u : ∀ q, Alg S' (S.Answer q)}
    (h : Yields ans ok w t a c) (hu : ∀ q, ok q → ∃ x, (∀ y, ans q y ↔ y = x) ∧ Yields ans' ok' w' (u q) x (w q)) :
    Yields ans' ok' w' (t.subst u) a c := by
  have right q (hq : ok q) : Costs ans' ok' w' 0 (u q) (w q) (ans q) :=
    have ⟨_, one, run⟩ := hu q hq
    run.toCosts.imp fun y => (one y).2
  refine ⟨h.toCosts.subst right, out_subst.2 ((mono_of_asked_both fun q asked _ y hy => ?_).1 _ h.out)⟩
  obtain ⟨x, one, run⟩ := hu q (h.asks q asked)
  exact (one y).1 hy ▸ run.out

theorem tick : Yields ans ok w tick () 0 := stop pure

/-- The calls to `S'` are answered by texts whose calls weigh at most as much; those to `S` have one answer. -/
theorem answer {t : Alg (S ⊞ S') α} {ans' : AllowedAnswers S'} {ok' : S'.Query → Prop} {w' : S'.Query → ℕ}
    {u : ∀ q, Alg S (S'.Answer q)} (h : Yields (ans.add ans') (Sum.elim ok ok') (Sum.elim w w') t a c)
    (one : ∀ q, ok q → ∃ x, ∀ y, ans q y ↔ y = x)
    (hu : ∀ q, ok' q → ∃ x, (∀ y, ans' q y ↔ y = x) ∧ Yields ans ok w (u q) x (w' q)) :
    Yields ans ok w (t.answer u) a c := by
  refine h.subst (S := S ⊞ S') ?_
  rintro (q | q) hq
  · exact (one q hq).imp fun _ e => ⟨e, ask hq e⟩
  · exact (hu q hq).imp fun _ run => ⟨run.1, tick.first run.2⟩

end Yields

end Alg

end QL
