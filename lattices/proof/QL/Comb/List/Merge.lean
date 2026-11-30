/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Comb.List.Sorted
public import QL.Comb.List.Lookup

/-! # Two lists are read side by side: merging, and lookups in a batch

A table is a list of pairs of a key and a value. Positions in a list are keys. -/

public section

namespace QL

section
variable {α β γ : Type*}

/-- `step` sees the first members of two lists, emits an object and says in which lists to go on. -/
@[expose] def walkBoth (step : Option α → Option β → Option (γ × Bool × Bool)) (u : List α) (v : List β) : List γ :=
  match step u.head? v.head? with
  | none => []
  | some (c, x, y) =>
    if x ∧ u ≠ [] ∨ y ∧ v ≠ [] then c :: walkBoth step (bif x then u.tail else u) (bif y then v.tail else v) else []
termination_by u.length + v.length
decreasing_by cases x <;> cases y <;> cases u <;> cases v <;> simp_all; omega

theorem length_walkBoth_le (step : Option α → Option β → Option (γ × Bool × Bool)) (u : List α) (v : List β) :
    (walkBoth step u v).length ≤ u.length + v.length := by
  fun_induction walkBoth step u v with
  | case2 u v c x y _ moves ih => cases x <;> cases y <;> cases u <;> cases v <;> simp_all <;> omega
  | _ => exact Nat.zero_le _

theorem mem_walkBoth {step : Option α → Option β → Option (γ × Bool × Bool)} {u : List α} {v : List β} {c : γ}
    (h : c ∈ walkBoth step u v) : ∃ a b x y, (∀ z ∈ a, z ∈ u) ∧ (∀ z ∈ b, z ∈ v) ∧ step a b = some (c, x, y) := by
  fun_induction walkBoth step u v with
  | case2 u v c' x y e _ ih =>
    obtain rfl | h := List.mem_cons.1 h
    · exact ⟨_, _, x, y, fun _ => List.mem_of_mem_head?, fun _ => List.mem_of_mem_head?, e⟩
    · obtain ⟨a, b, x', y', ha, hb, e'⟩ := ih h
      refine ⟨a, b, x', y', fun z hz => ?_, fun z hz => ?_, e'⟩
      · cases x
        exacts [ha z hz, List.mem_of_mem_tail (ha z hz)]
      · cases y
        exacts [hb z hz, List.mem_of_mem_tail (hb z hz)]
  | _ => cases h

/-- The next member is taken from one of the two lists. -/
@[expose] def mergeStep (le : α → α → Bool) (a b : Option α) : Option (α × Bool × Bool) :=
  a.elim (b.map (·, false, true)) fun a =>
    some (b.elim (a, true, false) fun b => if le a b then (a, true, false) else (b, false, true))

theorem walkBoth_mergeStep (le : α → α → Bool) (u v : List α) : walkBoth (mergeStep le) u v = u.merge v le := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => simp [walkBoth, mergeStep]
    | cons b v ih => rw [walkBoth]; simpa [mergeStep] using ih
  | cons a u ihu =>
    induction v with
    | nil => rw [walkBoth]; simpa [mergeStep] using ihu []
    | cons b v ihv =>
      rw [walkBoth, List.cons_merge_cons]
      cases e : le a b
      · simpa [mergeStep, e] using ihv
      · simpa [mergeStep, e] using ihu (b :: v)

end

variable {α β κ : Type*} [LinearOrder κ] [DecidableEq κ]

private theorem lookup_sortBy (tb : List (κ × β)) (k : κ) : (tb.sortBy Prod.fst).lookup k = tb.lookup k := by
  rw [List.lookup_eq_head?_filter, List.filter_sortBy fun _ h => (eq_of_beq h).symm, List.lookup_eq_head?_filter]

/-- A query `(q, a)` meets an entry of the table: if the query is answered, the mark `a` and the value. -/
@[expose] def lookupStep (a : Option (κ × α)) (b : Option (κ × β)) : Option (Option (α × Option β) × Bool × Bool) :=
  a.map fun a => b.elim (some (a.2, none), true, false) fun y =>
    if a.1 ≤ y.1 then (some (a.2, if y.1 ≤ a.1 then some y.2 else none), true, false) else (none, false, true)

private theorem walkBoth_lookupStep {u : List (κ × α)} {tb : List (κ × β)}
    (hu : u.Pairwise fun a b => a.1 ≤ b.1) (h : tb.Pairwise fun a b => a.1 ≤ b.1) :
    (walkBoth lookupStep u tb).filterMap id = u.map fun x => (x.2, tb.lookup x.1) := by
  induction u generalizing tb with
  | nil => simp [walkBoth, lookupStep]
  | cons x u ihu =>
    obtain ⟨least, hu'⟩ := List.pairwise_cons.1 hu
    induction tb with
    | nil => rw [walkBoth]; simpa [lookupStep] using ihu hu' (tb := []) .nil
    | cons y tb ihv =>
      obtain ⟨k, y⟩ := y
      obtain ⟨below, h'⟩ := List.pairwise_cons.1 h
      rw [walkBoth]
      rcases lt_trichotomy k x.1 with c | rfl | c
      · have skip z (hz : z ∈ x :: u) : ((k, y) :: tb).lookup z.1 = tb.lookup z.1 :=
          List.lookup_cons_ne (c.trans_le ((List.mem_cons.1 hz).elim (· ▸ le_rfl) (least z))).ne'
        rw [List.map_congr_left fun z hz => congrArg (z.2, ·) (skip z hz)]
        simpa [lookupStep, c.not_ge] using ihv h'
      · simpa [lookupStep] using ihu hu' h
      · have missing : ((k, y) :: tb).lookup x.1 = none := List.lookup_eq_none_iff.2 <|
          List.forall_mem_cons.2 ⟨bne_iff_ne.2 c.ne, fun z hz => bne_iff_ne.2 (c.trans_le (below z hz)).ne⟩
        simpa [lookupStep, c.le, c.not_ge, missing] using ihu hu' h

/-- The queries are marked by their positions; queries and table are sorted and read side by side, and the answers are
put back into the order of the queries. -/
theorem lookups_eq (qs : List κ) (tb : List (κ × β)) :
    (((walkBoth lookupStep (qs.zipIdx.sortBy Prod.fst) (tb.sortBy Prod.fst)).filterMap id).sortBy Prod.fst).map
      (·.2) = qs.map fun k => tb.lookup k := by
  rw [walkBoth_lookupStep List.pairwise_sortBy List.pairwise_sortBy]
  simp only [lookup_sortBy]
  have increasing : (qs.zipIdx.map fun x => (x.2, tb.lookup x.1)).Pairwise fun a b => a.1 < b.1 := by
    rw [List.pairwise_map, ← List.pairwise_map (f := Prod.snd) (R := (· < ·)), List.zipIdx_map_snd]
    exact List.pairwise_lt_range'
  rw [((List.mergeSort_perm ..).map _).sortBy_eq increasing, List.map_map]
  conv_rhs => rw [← List.zipIdx_map_fst 0 qs, List.map_map]
  rfl

end QL
