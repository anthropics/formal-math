/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.List.Forall2
public import QL.Tactic.Small
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Lists that are related entry by entry -/

public section

namespace List

variable {α β : Type*} {l : List α} {d : α}

theorem Forall₂.getD {R : α → β → Prop} {l' : List β} {d' : β} (h : Forall₂ R l l') (r : R d d') (i : ℕ) :
    R (l.getD i d) (l'.getD i d') := by
  induction h generalizing i with
  | nil => exact r
  | cons h _ ih => cases i with
    | zero => exact h
    | succ i => exact ih i

theorem Forall₂.eq {l' : List α} (h : Forall₂ Eq l l') : l = l' := forall₂_eq_eq_eq.le _ _ h

theorem Forall₂.eq_map {g : α → β} {u : List β} (h : Forall₂ (fun x y => y = g x) l u) : u = l.map g :=
  (forall₂_map_left_iff.2 h).flip.eq

end List
