/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Stack.Contents
import QL.Poly.Tactic.Enc.Derive

/-! # Frames

A frame says on which stacks the long variables lie and where the result goes. A program numbers the stacks that it
works on locally: `0` is the one for the result, `1` the one on which calls pass long data, the others are free. -/

public section

namespace QL

open QL.BinaryTree

namespace Tape

/-- Where the long variables lie, where the result goes, from where on the stacks are free; the stacks, their height. -/
structure Frame : Type where
  vars : List ℕ
  dst : ℕ
  top : ℕ
  st : St
  h : ℕ∞

@[fields] instance : Enc Frame := ⟨fun F => enc (F.vars, F.dst, F.top)⟩

/-- The trees `V` lie on top of different stacks. -/
structure Frame.Ok (F : Frame) (V : List BinaryTree) : Prop where
  holds : List.Forall₂ (fun j v => seg v <+: F.st j) F.vars V
  nodup : (F.dst :: F.vars).Nodup
  range : ∀ j ∈ F.dst :: F.vars, 0 < j ∧ j < F.top
  le : F.st.Le F.h

/-- The stack with the local number `c`. -/
@[expose] def Frame.addr (F : Frame) (c : ℕ) : ℕ := if c = 0 then F.dst else if c = 1 then 0 else F.top + c

/-- The symbols `L c` have been put on the stacks `F.addr c`. -/
@[expose] def Frame.over (F : Frame) (L : St) : St := fun j =>
  (if j = F.dst then L 0 else if j = 0 then L 1 else if F.top + 2 ≤ j then L (j - F.top) else []) ++ F.st j

/-- The frame of an inner computation: further variables on the stacks `xs`, the result on the stack `d`. -/
@[expose] def Frame.inner (F : Frame) (xs : List ℕ) (d : ℕ) (L : St) (n : ℕ) : Frame :=
  ⟨xs.map F.addr ++ F.vars, F.addr d, F.top + 9, F.over L, F.h + n⟩

/-- The stacks from a table. -/
@[expose] def tab (l : List (List Sym)) : St := fun c => l.getD c []

/-- The stack `j` holds `l`. -/
@[expose] def St.set (σ : St) (j : ℕ) (l : List Sym) : St := Function.update σ j l

/-- A tree with its first symbol on top, above the mark. -/
@[expose] def cur (v : BinaryTree) : List Sym := v.prefixCode.map some ++ [none]

/-- Different local numbers of stacks, among the first nine. -/
abbrev Distinct (l : List ℕ) : Prop := l.Nodup ∧ ∀ c ∈ l, c < 9

@[simp] theorem St.set_self (σ : St) (j l) : σ.set j l j = l := Function.update_self ..

@[simp] theorem St.set_ne (σ : St) {j k} (l) (h : k ≠ j) : σ.set j l k = σ k := Function.update_of_ne h ..

theorem St.put_set {σ : St} {j x r} (e : σ j = x ++ r) : (σ.set j r).put j x = σ := by
  ext k : 1
  by_cases h : k = j <;> simp [h, e]

theorem St.set_put {σ : St} {j x} : (σ.put j x).set j (σ j) = σ :=
  (Function.update_idem ..).trans (Function.update_eq_self ..)

@[simp] theorem length_cur (v : BinaryTree) : (cur v).length = 2 * v.size := by simp [cur, length_prefixCode]

theorem length_prefixCode_le (v : BinaryTree) : v.prefixCode.length ≤ 2 * v.size :=
  (Nat.le_succ _).trans_eq v.length_prefixCode

theorem St.ndrec_self {a : ℕ} {x : List Sym} (h : a = a) : @Eq.ndrec ℕ a (fun _ => List Sym) x a h = x := rfl

/-- Equality of two families of stacks with local numbers. -/
macro "stacks" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  ext k : 1
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> first
    | rfl
    | (dsimp only [St.set, St.put, Function.update, dreduceDIte, Nat.reduceEqDiff, Nat.reduceAdd, St.ndrec_self,
        Tape.tab, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_nil, Option.getD]
       simp [$ts,*]
       done)
    | simp [Tape.tab, St.put_apply, $ts,*]))

namespace Frame

variable {F : Frame} {V V' W : List BinaryTree} {v : BinaryTree} {L : St} {c d n k : ℕ} {x : List Sym}

theorem Ok.dst_pos (h : F.Ok V) : 0 < F.dst := (h.range _ List.mem_cons_self).1

theorem Ok.dst_lt (h : F.Ok V) : F.dst < F.top := (h.range _ List.mem_cons_self).2

theorem Ok.var_ne (h : F.Ok V) {j} (hj : j ∈ F.vars) : j ≠ F.dst := fun e => (List.nodup_cons.1 h.nodup).1 (e ▸ hj)

theorem Ok.addr_injective (h : F.Ok V) : Function.Injective F.addr := fun c d e => by
  have := h.dst_pos
  have := h.dst_lt
  unfold addr at e
  split_ifs at e <;> omega

theorem Ok.addr_lt (h : F.Ok V) (e : c < k) : F.addr c < F.top + k := by
  have := h.dst_lt
  unfold addr
  split_ifs <;> omega

theorem Ok.over_addr (h : F.Ok V) : F.over L (F.addr c) = L c ++ F.st (F.addr c) := by
  have := h.dst_pos
  have := h.dst_lt
  unfold over addr
  split_ifs <;> first | omega | simp [*]

theorem Ok.over_var (h : F.Ok V) {j} (hj : j ∈ F.vars) : F.over L j = F.st j := by
  have := h.range j (.tail _ hj)
  rw [over, ite_eq_right (h.var_ne hj), ite_eq_right (by omega), ite_eq_right (by omega), List.nil_append]

theorem Ok.over_put (h : F.Ok V) : F.over (L.put c x) = (F.over L).put (F.addr c) x := by
  have := h.dst_pos
  have := h.dst_lt
  ext j : 1
  simp only [over, addr, St.put_apply]
  split_ifs <;> first | omega | simp

theorem Ok.over_le (h : F.Ok V) (e : ∀ c, (L c).length ≤ n) : (F.over L).Le (F.h + n) := fun j => by
  rw [over, List.length_append, Nat.cast_add, add_comm]
  refine add_le_add (h.le j) (Nat.cast_le.2 ?_)
  split_ifs
  exacts [e _, e _, e _, Nat.zero_le _]

@[simp] theorem over_nil : F.over (tab []) = F.st := by
  ext j : 1
  simp [over, Tape.tab]

theorem over_result : F.over (tab [x]) = F.st.put F.dst x := by
  ext j : 1
  simp only [over, St.put_apply]
  split_ifs with _ _ far
  exacts [rfl, rfl, by rw [show j - F.top = j - F.top - 1 + 1 by omega]; rfl, rfl]

theorem Ok.over_call (h : F.Ok V) : F.over (tab [[], x]) = F.st.put 0 x := by
  have same : tab [[], x] = (tab []).put 1 x := by stacks []
  rw [same, h.over_put, over_nil]
  rfl

theorem Ok.inner (h : F.Ok V) {xs : List ℕ} (apart : Distinct (1 :: d :: xs))
    (holds : List.Forall₂ (fun c v => L c = seg v) xs W) (low : ∀ c, (L c).length ≤ n) :
    (F.inner xs d L n).Ok (W ++ V) := by
  have dst_pos := h.dst_pos
  have dst_lt := h.dst_lt
  have new c (hc : c ∈ d :: xs) : 0 < F.addr c ∧ F.addr c < F.top + 9 ∧ F.addr c ∉ F.vars := by
    have ne : c ≠ 1 := fun e => (List.nodup_cons.1 apart.1).1 (e ▸ hc)
    refine ⟨?_, h.addr_lt (apart.2 c (.tail _ hc)), fun m => ?_⟩
    · unfold addr; split_ifs <;> omega
    · have := h.range _ (.tail _ m)
      have := h.var_ne m
      unfold addr at *; split_ifs at * <;> omega
  refine ⟨List.rel_append ?_ ?_, ?_, fun j hj => ?_, h.over_le low⟩
  · refine List.forall₂_map_left_iff.2 (holds.imp fun c v e => ?_)
    change _ <+: F.over L _
    rw [h.over_addr, e]
    exact List.prefix_append ..
  · refine List.forall₂_iff_zip.2 ⟨h.holds.length_eq, fun m => ?_⟩
    change _ <+: F.over L _
    rw [h.over_var (List.of_mem_zip m).1]
    exact (List.forall₂_iff_zip.1 h.holds).2 m
  · change ((d :: xs).map F.addr ++ F.vars).Nodup
    refine List.nodup_append.2 ⟨apart.1.of_cons.map h.addr_injective, h.nodup.of_cons, fun a ha b hb e => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    exact (new c hc).2.2 (e ▸ hb)
  · obtain hj | hj := List.mem_append.1 (show j ∈ (d :: xs).map F.addr ++ F.vars from hj)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hj
      exact ⟨(new c hc).1, (new c hc).2.1⟩
    · exact (h.range j (.tail _ hj)).imp_right (·.trans_le (Nat.le_add_right ..))

/-- What the inner computation puts on its result stack lies on the stack `d`. -/
theorem Ok.inner_result (h : F.Ok V) {xs} : (F.inner xs d L n).over (tab [x]) = F.over (L.put d x) :=
  over_result.trans h.over_put.symm

theorem Ok.head (h : F.Ok (v :: V)) : F.vars.headD 0 ∈ F.vars ∧ seg v <+: F.st (F.vars.headD 0) := by
  have := h.holds
  generalize F.vars = l at this
  cases this
  exact ⟨List.mem_cons_self, ‹_›⟩

/-- The stack of the newest variable, without it, takes the place of the stack for the result. -/
theorem Ok.atHead (h : F.Ok (v :: V)) : Ok ⟨[], F.vars.headD 0, F.top, F.st.cut (F.vars.headD 0) n, F.h⟩ [] := by
  refine ⟨.nil, by simp, List.forall_mem_singleton.2 (h.range _ (.tail _ h.head.1)), fun j => le_trans ?_ (h.le j)⟩
  generalize F.vars.headD 0 = k
  by_cases e : j = k <;> simp [e]

/-- The variables with the numbers `ix`, in this order. -/
theorem Ok.pick (h : F.Ok V') {ix : List ℕ} (nodup : ix.Nodup)
    (e : List.Forall₂ (fun j v => V'[j]? = some v) ix V) : Ok { F with vars := ix.map (F.vars.getD · 0) } V := by
  obtain ⟨len, get⟩ := List.forall₂_iff_get.1 h.holds
  have lt : ∀ j ∈ ix, j < F.vars.length := by
    clear nodup
    induction e with
    | nil => simp
    | cons e _ ih => exact List.forall_mem_cons.2 ⟨len ▸ (List.getElem?_eq_some_iff.1 e).1, ih⟩
  have mem : ∀ j ∈ ix.map (F.vars.getD · 0), j ∈ F.vars := List.forall_mem_map.2 fun j hj => by simp [lt j hj]
  refine ⟨List.forall₂_map_left_iff.2 (e.imp fun j v e => ?_), List.nodup_cons.2 ⟨fun hd => h.var_ne (mem _ hd) rfl,
    nodup.map_on fun j hj k hk e => ?_⟩, List.forall_mem_cons.2 ⟨⟨h.dst_pos, h.dst_lt⟩, fun j hj =>
      h.range j (.tail _ (mem j hj))⟩, h.le⟩
  · obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 e
    simpa [len, hj] using get j (len ▸ hj) hj
  · simpa [lt j hj, lt k hk, (List.nodup_cons.1 h.nodup).2.getElem_inj_iff] using e

/-- The same among the first `n` variables; the others stay. -/
theorem Ok.pick_first (h : F.Ok V) {ix : List ℕ} (nodup : ix.Nodup) (lt : ∀ j ∈ ix, j < n) (le : n ≤ V.length) :
    Ok { F with vars := ix.map (F.vars.getD · 0) ++ F.vars.drop n } (ix.map (V.getD · nil) ++ V.drop n) := by
  have rest {α : Type} (l : List α) (a : α) (len : l.length = V.length) :
      l.drop n = (List.range' n (V.length - n)).map (l.getD · a) :=
    List.ext_getElem (by simp [len]) fun i h₁ _ => by
      simp at h₁
      simp [List.getElem?_eq_getElem (show n + i < l.length by omega)]
  rw [rest F.vars 0 h.holds.length_eq, rest V nil rfl, ← List.map_append, ← List.map_append]
  refine h.pick (nodup.append List.nodup_range' fun j hj hj' => ?_)
    (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun j hj => ?_))
  · exact (lt j hj).not_ge (List.mem_range'_1.1 hj').1
  · have : j < V.length := by
      obtain hj | hj := List.mem_append.1 hj
      exacts [(lt j hj).trans_le le, by have := List.mem_range'_1.1 hj; omega]
    simp [this]

end Frame

end Tape

open Tape

/-- The long objects `V i` lie somewhere on the stacks. -/
abbrev Ctx.frame (Γ : Ctx) (V : Γ.ι → List BinaryTree) : Ctx := Γ.ext (fun _ => Frame) fun i F => F.Ok (V i)

namespace Poly

variable {Γ : Ctx} {F : Γ.ι → Frame}

theorem frame_mk {l : Γ.ι → List ℕ} {d u : Γ.ι → ℕ} {s : Γ.ι → St} {h : Γ.ι → ℕ∞} (hl : Poly Γ l) (hd : Poly Γ d)
    (hu : Poly Γ u) : Poly Γ fun i => Frame.mk (l i) (d i) (u i) (s i) (h i) := hl.mk (hd.mk hu)

theorem frame_addr (h : Poly Γ F) {c : Γ.ι → ℕ} (hc : Poly Γ c) : Poly Γ fun i => (F i).addr (c i) :=
  .ite' (hc.eq (const 0)) (Frame.poly_dst h) (.ite' (hc.eq (const 1)) (const 0) ((Frame.poly_top h).nat_add hc))

theorem frame_inner (h : Poly Γ F) (xs : List ℕ) (d : ℕ) {L : Γ.ι → St} {n : Γ.ι → ℕ} :
    Poly Γ fun i => (F i).inner xs d (L i) (n i) :=
  frame_mk (((const xs).list_map (h.weaken.frame_addr var)).list_append (Frame.poly_vars h)) (h.frame_addr (const d))
    ((Frame.poly_top h).nat_add (const 9))

end Poly

end QL
