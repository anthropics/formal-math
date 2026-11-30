/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Memory.Array.Basic
public import QL.Text.Alg.Memory.Keeper.Beside
public import QL.Text.Alg.Semantics.Event

/-! # Two arrays in one -/

public section

namespace QL

open Alg Keeper

variable {S : Interface} {α β : Type} {ans : AllowedAnswers S} {ok : α → Prop} {ok' : β → Prop} {R R' : ℕ}

/-- Two arrays in one: the first at the even places, the second at the odd ones. -/
@[expose] def weave : ∀ q : (arrSig α ⊞ arrSig β).Query, Alg (S ⊞ arrSig (α ⊕ β)) ((arrSig α ⊞ arrSig β).Answer q)
  | .inl (.get i) => (Alg.get (2 * i)).bind fun o => .pure (o.bind Sum.getLeft?)
  | .inl (.set i a) => .set (2 * i) (.inl a)
  | .inr (.get i) => (Alg.get (2 * i + 1)).bind fun o => .pure (o.bind Sum.getRight?)
  | .inr (.set i b) => .set (2 * i + 1) (.inr b)

theorem carried_weave :
    (array.add array).Carried (Keeper.both (within ok R) (within ok' R')) array
      (within (Sum.elim ok ok') (2 * max R R')) (weave (S := S))
      (fun m₀ m => ∀ i, m₀ (2 * i) = (m.1 i).map .inl ∧ m₀ (2 * i + 1) = (m.2 i).map .inr) 1 := by
  have read {m₀ i} (lt : i < 2 * max R R') :
      array.Runs (within (Sum.elim ok ok') (2 * max R R')) (.get i : Alg (S ⊞ _) _) m₀ (m₀ i) m₀ 1 := .get lt
  rintro ((i | ⟨i, a⟩) | (i | ⟨i, b⟩)) m₀ ⟨m, m'⟩ rel p
  · have run := (read (m₀ := m₀) (i := 2 * i) (by have : i < R := p; omega)).map (g := (·.bind Sum.getLeft?))
    rw [(rel i).1, show ((m i).map .inl).bind Sum.getLeft? = m i by cases m i <;> rfl] at run
    exact ⟨m₀, run, rel⟩
  · refine ⟨_, .set ⟨by have := p.1; omega, p.2⟩, fun j => ?_⟩
    simp only [Keeper.add, array, Function.update_apply, rel j]
    grind
  · have run := (read (m₀ := m₀) (i := 2 * i + 1) (by have : i < R' := p; omega)).map (g := (·.bind Sum.getRight?))
    rw [(rel i).2, show ((m' i).map .inr).bind Sum.getRight? = m' i by cases m' i <;> rfl] at run
    exact ⟨m₀, run, rel⟩
  · refine ⟨_, .set ⟨by have := p.1; omega, p.2⟩, fun j => ?_⟩
    simp only [Keeper.add, array, Function.update_apply, rel j]
    grind

theorem sure_weave (q) :
    (weave q).Sure (ans.add (arrAns (Sum.elim ok ok'))) ((arrAns ok).add (arrAns ok') q) := by
  rcases q with (i | _) | (i | _)
  case inl.set | inr.set => exact fun _ _ => trivial
  all_goals
    rintro _ ⟨_ | _ | _, o, rfl⟩ a ⟨⟩
    exact o _ rfl

theorem abides_weave {q} (h : Sum.elim (·.Within ok R) (·.Within ok' R') q) :
    (weave q).Abides (ans.add (arrAns (Sum.elim ok ok'))) (WithinCells (Sum.elim ok ok') (2 * max R R'))
      ((arrAns ok).add (arrAns ok') q) := by
  refine ⟨sure_weave q, ?_⟩
  rcases q with (i | _) | (i | _)
  · exact (Asks.ask (by have : i < R := h; change _ < _; omega)).bind fun _ _ => .pure
  · exact .ask ⟨by have := h.1; omega, h.2⟩
  · exact (Asks.ask (by have : i < R' := h; change _ < _; omega)).bind fun _ _ => .pure
  · exact .ask ⟨by have := h.1; omega, h.2⟩

theorem unmarked_weave (q) : (weave q : Alg (S ⊞ arrSig (α ⊕ β)) _).Unmarked := by
  rcases q with (_ | _) | (_ | _)
  exacts [⟨trivial, fun _ => trivial⟩, trivial, ⟨trivial, fun _ => trivial⟩, trivial]

theorem event_weave (q) : (weave q : Alg (S ⊞ arrSig (α ⊕ β)) _).Event := by
  rcases q with (_ | _) | (_ | _) <;> trivial

end QL
