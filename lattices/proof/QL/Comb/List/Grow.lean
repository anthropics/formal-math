/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.List.Infix
public import QL.Tactic.Small
import QL.Comb.List.Fold
import QL.Comb.Iterate

/-! # Lists that grow by members that are new

`keepNew` goes through a given list; `saturate` draws its candidates from the list that it builds. `old L x`
says that `x` adds nothing to `L` (it lies in the span, in the group, in an orbit ..). -/

public section

namespace QL

section
variable {α : Type*} (old : List α → α → Prop) [∀ L x, Decidable (old L x)] (cands : List α → List α)

/-- The members of `l` that are new for the members kept before them. -/
@[expose] def keepNew (l : List α) : List α := l.foldl (fun L x => if old L x then L else L ++ [x]) []

/-- `L` with the first candidate that is new, if there is one. -/
@[expose] def adjoinNew (L : List α) : List α := L ++ ((cands L).find? fun c => ¬old L c).toList

/-- `T` with at most `n` new candidates, one after the other. -/
@[expose] def saturate (n : ℕ) (T : List α) : List α := (adjoinNew old cands)^[n] T

end

section
variable {α : Type*} {old : List α → α → Prop} [∀ L x, Decidable (old L x)] {cands : List α → List α}
  {l T L : List α} {x : α} {n : ℕ}

theorem keepNew_concat :
    keepNew old (l ++ [x]) = if old (keepNew old l) x then keepNew old l else keepNew old l ++ [x] :=
  List.foldl_concat ..

/-- `P l L` relates the part `l` that was read to the list `L` that was kept. -/
theorem keepNew_induction {P : List α → List α → Prop} (nil : P [] [])
    (drop : ∀ u x L, u ++ [x] <+: l → P u L → old L x → P (u ++ [x]) L)
    (keep : ∀ u x L, u ++ [x] <+: l → P u L → ¬old L x → P (u ++ [x]) (L ++ [x])) : P l (keepNew old l) := by
  refine List.foldl_prefix_induction P nil (fun u x v L e h => ?_) (List.append_nil l).symm
  split
  exacts [drop _ _ _ ⟨v, by simp [e]⟩ h ‹_›, keep _ _ _ ⟨v, by simp [e]⟩ h ‹_›]

theorem keepNew_sublist : (keepNew old l).Sublist l :=
  keepNew_induction (P := fun u L => L.Sublist u) .slnil (fun _ _ _ _ h _ => h.trans (List.sublist_append_left ..))
    fun _ _ _ _ h _ => h.append (.refl _)

theorem keepNew_prefix {u : List α} (h : u <+: l) : keepNew old u <+: keepNew old l := by
  obtain ⟨v, rfl⟩ := h
  rw [keepNew, keepNew, List.foldl_append]
  refine v.foldlRecOn (motive := (_ <+: ·)) _ List.prefix_rfl fun L h x _ => ?_
  split
  exacts [h, h.trans (List.prefix_append ..)]

theorem adjoinNew_cases : adjoinNew old cands L = L ∧ (∀ c ∈ cands L, old L c) ∨
    ∃ c ∈ cands L, ¬old L c ∧ adjoinNew old cands L = L ++ [c] := by
  unfold adjoinNew
  cases e : List.find? _ _ with
  | none => exact .inl ⟨by simp, by simpa using e⟩
  | some c => exact .inr ⟨c, List.mem_of_find?_eq_some e, by simpa using List.find?_some e, rfl⟩

theorem saturate_succ : saturate old cands (n + 1) T = adjoinNew old cands (saturate old cands n T) :=
  Function.iterate_succ_apply' ..

theorem saturate_induction {P : List α → Prop} (start : P T)
    (step : ∀ L, P L → ∀ c ∈ cands L, ¬old L c → P (L ++ [c])) : P (saturate old cands n T) := by
  refine Function.Iterate.rec P start (fun L h => ?_) n
  obtain ⟨e, -⟩ | ⟨c, hc, new, e⟩ := adjoinNew_cases (old := old) (cands := cands) (L := L)
  exacts [e.symm ▸ h, e ▸ step _ h c hc new]

theorem forall_mem_saturate {P : α → Prop} (start : ∀ x ∈ T, P x) (step : ∀ L, (∀ x ∈ L, P x) → ∀ c ∈ cands L, P c) :
    ∀ x ∈ saturate old cands n T, P x :=
  saturate_induction (P := fun L => ∀ x ∈ L, P x) start fun L h c hc _ =>
    List.forall_mem_append.2 ⟨h, by simpa using step L h c hc⟩

theorem prefix_saturate : T <+: saturate old cands n T :=
  saturate_induction (P := (T <+: ·)) List.prefix_rfl fun _ h _ _ _ => h.trans (List.prefix_append ..)

theorem length_saturate_le : (saturate old cands n T).length ≤ T.length + n := by
  induction n with
  | zero => rfl
  | succ n ih => grw [saturate_succ, adjoinNew, List.length_append, Option.length_toList_le, ih, Nat.add_assoc]

/-- Every round has added a member, or no candidate is new. -/
theorem length_saturate_or : (saturate old cands n T).length = T.length + n ∨
    ∀ c ∈ cands (saturate old cands n T), old (saturate old cands n T) c := by
  refine (le_measure_iterate_or_fixed (f := adjoinNew old cands) (μ := List.length) (fun L ne => ?_) T n).imp
    length_saturate_le.antisymm fun fixed => ?_
  · obtain ⟨e, -⟩ | ⟨c, -, -, e⟩ := adjoinNew_cases (old := old) (cands := cands) (L := L)
    exacts [absurd e ne, by simp [e]]
  · obtain ⟨-, h⟩ | ⟨c, -, -, e⟩ := adjoinNew_cases (old := old) (cands := cands) (L := saturate old cands n T)
    exacts [h, absurd (e.symm.trans fixed) (by simp [saturate])]

end

end QL
