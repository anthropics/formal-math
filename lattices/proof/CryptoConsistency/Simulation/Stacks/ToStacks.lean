/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Stacks.Tables

/-! # Numbers and tables, carried out on stacks

Each action on numbers is a routine (`impl`, `carries`), so a run on numbers is one on stacks (`exec_toStacks`). -/

namespace Crypto.Complexity.Stacks

open Function Commands

variable {R T τ : Type} [DecidableEq R] [DecidableEq T]

/-- Replace stack `k` by a copy of `k'`, which may be the same. -/
def replace (k k' : StackId R T) : StackCmd (StackId R T) Letter τ :=
  copy k' (.tmp .a) (.tmp .c) ;; drop k ;; move (.tmp .a) (.tmp .b) ;; move (.tmp .b) k

/-- Each action on numbers as a routine on stacks. -/
public def impl : NumOp R T τ → StackCmd (StackId R T) Letter τ
  | .load f => .act (.load fun w => { w with v := f w.v })
  | .read f => .act (.read fun w o => { w with v := f w.v o })
  | .write b => .act (.write fun w => b w.v)
  | .zero r => drop (.num r)
  | .copy r a => replace (.num r) (.num a)
  | .shift r b => appendBit (.num r) fun w => b w.v
  | .half r f => .act (.pop (.num r) fun w o => { w with v := f w.v (isOne o) })
  | .add r a => copy (.num a) (.tmp .a) (.tmp .c) ;; add (.num r) (.tmp .a) (.tmp .b)
  | .sub r a => copy (.num a) (.tmp .a) (.tmp .c) ;; sub (.num r) (.tmp .a) (.tmp .b)
  | .eq a b f => copy (.num a) (.tmp .a) (.tmp .c) ;; copy (.num b) (.tmp .b) (.tmp .c) ;; same (.tmp .a) (.tmp .b) ;;
      .act (.load fun w => { w with v := f w.v w.bit })
  | .get r t k => take t k ;; drop (.num r) ;; copy (.tmp .val) (.num r) (.tmp .c) ;; give t
  | .put t k a => take t k ;; drop (.tmp .val) ;; copy (.num a) (.tmp .val) (.tmp .c) ;; give t
  | .clear t => drop (.tab t)
  | .copyTab t t' => replace (.tab t) (.tab t')
  | .tick u => mark (.un u) .mid
  | .reset u => drop (.un u)
  | .ask ρ f => .act (.ask .un (ρ ·.v) fun w m => { w with v := f w.v m })

/-- A command on numbers as one on stacks. -/
@[expose] public def toStacks (c : Cmd (NumOp R T τ) τ) : StackCmd (StackId R T) Letter τ := c.bind Work.v impl

/-- The stacks hold the numbers in binary, the tables by entries, the counters as heights. -/
public structure OnStacks (s : NumState R T τ) (t : StackState (StackId R T) Letter (Work Letter τ)) : Prop where
  v : t.v.v = s.v
  u : t.v.u = none
  num : ∀ r, t.stk (.num r) = binary (s.num r)
  tab : ∀ i, ∃ es, Spells es (s.tab i) ∧ t.stk (.tab i) = table es
  un : ∀ u, t.stk (.un u) = .replicate (s.un u) .mid
  tmp : ∀ i, t.stk (.tmp i) = []
  inp : t.inp = s.inp
  out : t.out = s.out
  talk : t.talk = s.talk

/-- A bound on the turns of a routine on states of size `Z`: `take` needs `20 (Z + 1) ^ 2`,
the rest of a routine less. -/
@[expose] public def routineTurns (Z : ℕ) : ℕ := 40 * (Z + 1) ^ 2

/-- A bound on the heights during a routine. They start at `3 (Z + 1) ^ 2`, each step adds at most a letter,
and a routine has length at most 200: `3 (Z + 1) ^ 2 + 200 (routineTurns Z + 1) ≤ 10000 (Z + 1) ^ 2`. -/
@[expose] public def heightBound (Z : ℕ) : ℕ := 10000 * (Z + 1) ^ 2

variable {s s' : NumState R T τ} {t : StackState (StackId R T) Letter (Work Letter τ)}
  {c : Cmd (NumOp R T τ) τ} {Z m : ℕ}

omit [DecidableEq R] [DecidableEq T] in
/-- Empty stacks hold the start. -/
public theorem OnStacks.blank (v : τ) (x : List Bool) (d) :
    OnStacks (.blank v x d : NumState R T τ) ⟨⟨v, none, none, false⟩, fun _ => [], x, [], d⟩ :=
  ⟨rfl, rfl, fun _ => binary_zero.symm, fun _ => ⟨[], ⟨.nil, by simp [NumState.blank]⟩, rfl⟩, fun _ => rfl,
    fun _ => rfl, rfl, rfl, rfl⟩

omit [DecidableEq R] [DecidableEq T] in
/-- The heights between two routines. -/
theorem OnStacks.heightLe_start (h : OnStacks s t) (small : SizeLe Z s) : t.HeightLe (3 * (Z + 1) ^ 2) := by
  have : 3 * (Z + 1) ^ 2 = Z * (2 * Z + 3) + (Z * Z + 3 * Z + 3) := by ring
  refine ⟨fun k => ?_, by have := small.inp; rw [h.inp]; omega, by have := small.out; rw [h.out]; omega⟩
  cases k with
  | num r => have := length_binary_le (small.num r); rw [h.num]; omega
  | tab i =>
    obtain ⟨es, spells, e⟩ := h.tab i
    have ⟨few, short⟩ := spells.small (small.tab i)
    have := (length_table_le short).trans (Nat.mul_le_mul_right _ few)
    rw [e]; omega
  | un u => have := small.un u; simp only [h.un, List.length_replicate]; omega
  | tmp i => simp [h.tmp]

omit [DecidableEq R] [DecidableEq T] in
/-- Stacks that hold a state of size `Z` are within the bound. -/
public theorem OnStacks.heightLe (h : OnStacks s t) (small : SizeLe Z s) : t.HeightLe (heightBound Z) :=
  (h.heightLe_start small).mono (Nat.mul_le_mul_right _ (by decide))

theorem run_replace {k k' : StackId R T} (hk : ∀ i, k ≠ .tmp i) (hk' : ∀ i, k' ≠ .tmp i)
    (free : ∀ i, t.stk (.tmp i) = []) :
    Run pushPop (replace k k') t { t with v := { t.v with t := none }, stk := update t.stk k (t.stk k') }
      (4 * (t.stk k').length + (t.stk k).length) := by
  refine .as (.seq (run_copy (hk' _) (hk' _) (by simp) (free _)) <| .seq (run_drop ..) <| .seq (run_move (by simp) _)
    (run_move (hk _).symm _)) ?_ (by simp [hk, (hk _).symm, free]; omega)
  simp [hk, (hk _).symm, free, funext_iff, update_apply]; grind

namespace OnStacks

variable (h : OnStacks s t) {w : Work Letter τ} {v : τ}
include h

omit [DecidableEq R] [DecidableEq T] in
theorem ctl (hv : w.v = v) (hu : w.u = t.v.u) : OnStacks { s with v := v } { t with v := w } :=
  { h with v := hv, u := hu.trans h.u }

theorem setNum (r n) : OnStacks { s with num := update s.num r n } { t with stk := update t.stk (.num r) (binary n) } :=
  { h with
    num := fun _ => by have := h.num; simp only [update_apply]; grind
    tab := by simpa using h.tab, un := by simpa using h.un, tmp := by simpa using h.tmp }

theorem setTab (i) {es f} (spells : Spells es f) :
    OnStacks { s with tab := update s.tab i f } { t with stk := update t.stk (.tab i) (table es) } :=
  { h with
    tab := fun i' => by have := h.tab i'; simp only [update_apply]; grind
    num := by simpa using h.num, un := by simpa using h.un, tmp := by simpa using h.tmp }

theorem setUn (u n) :
    OnStacks { s with un := update s.un u n } { t with stk := update t.stk (.un u) (.replicate n .mid) } :=
  { h with
    un := fun _ => by have := h.un; simp only [update_apply]; grind
    num := by simpa using h.num, tab := by simpa using h.tab, tmp := by simpa using h.tmp }

end OnStacks

/-- The routine carries out the action. -/
abbrev Carries (a : NumOp R T τ) (Z : ℕ) (s : NumState R T τ)
    (t : StackState (StackId R T) Letter (Work Letter τ)) : Prop :=
  ∃ t', Run pushPop (impl a) t t' (routineTurns Z) ∧ OnStacks (a.step s) t'

/-- An operation that uses up a copy of its second operand. -/
theorem carries_binary (h : OnStacks s t) (small : SizeLe Z s) {r a : R} {n k : ℕ}
    {c : StackCmd (StackId R T) Letter τ}
    (run : ∀ {t}, t.stk (.num r) = binary (s.num r) → t.stk (.tmp .a) = binary (s.num a) → t.stk (.tmp .b) = [] →
      ∃ β, Run pushPop c t { t with
        v := { t.v with t := none, u := none, bit := β }
        stk := update (update t.stk (.num r) (binary n)) (.tmp .a) [] } k)
    (hk : k ≤ 6 * Z + 1) : ∃ t', Run pushPop (copy (.num a) (.tmp .a) (.tmp .c) ;; c) t t' (routineTurns Z) ∧
      OnStacks { s with num := update s.num r n } t' := by
  have := length_binary_le (small.num a)
  have : routineTurns Z = 40 * (Z * Z) + 80 * Z + 40 := by rw [routineTurns]; ring
  obtain ⟨β, run⟩ := run (t := { t with
    v := { t.v with t := none }, stk := update t.stk (.tmp .a) (t.stk (.num a) ++ t.stk (.tmp .a)) })
    (by simp [h.num]) (by simp [h.num, h.tmp]) (by simp [h.tmp])
  exact ⟨_, ((run_copy (by simp) (by simp) (by simp) (h.tmp _)).seq run).as
    (by simp [funext_iff, update_apply]; grind [h.tmp]) (by rw [h.num]; omega),
    (h.setNum r _).ctl (w := { t.v with t := none, u := none, bit := β }) h.v h.u.symm⟩

theorem carries_eq (h : OnStacks s t) (small : SizeLe Z s) (a b : R) (f) : Carries (.eq a b f) Z s t := by
  have := length_binary_le (small.num a); have := length_binary_le (small.num b)
  have : routineTurns Z = 40 * (Z * Z) + 80 * Z + 40 := by rw [routineTurns]; ring
  refine ⟨_, .as (.seq (run_copy (by simp) (by simp) (by simp) (h.tmp _)) <|
    .seq (run_copy (by simp) (by simp) (by simp) (by simp [h.tmp])) <| .seq (run_same (by simp) _) (.loopFree rfl _)) ?_
    (by simp [h.num, h.tmp]; omega), h.ctl (w := ⟨_, none, t.v.u, decide (s.num a = s.num b)⟩) rfl rfl⟩
  simp [Cmd.eval, h.num, h.tmp, h.v, funext_iff, update_apply]; grind [h.tmp]

theorem carries_table (h : OnStacks s t) (small : SizeLe Z s) (i : T) (k r : R) :
    Carries (.get r i k) Z s t ∧ Carries (.put i k r) Z s t := by
  obtain ⟨es, spells, e⟩ := h.tab i
  obtain ⟨β, take⟩ := run_take spells (small.tab i) e (h.num k) (small.num k) h.tmp
  have value := (small.tab i).lt (s.num k)
  have := length_binary_le value; have := length_binary_le (small.num r)
  have : routineTurns Z = 20 * (Z + 1) ^ 2 + (20 * (Z * Z) + 40 * Z + 20) := by rw [routineTurns]; ring
  have written v := (h.setTab i ((spells.erase (s.num k)).cons v)).ctl (w := { t.v with t := none, bit := β }) h.v rfl
  have read := (written (s.tab i (s.num k))).setNum r (s.tab i (s.num k))
  simp only [update_eq_self] at read
  constructor
  · refine ⟨_, .as (take.seq <| .seq (run_drop ..) <| .seq (run_copy (by simp) (by simp) (by simp) (by simp [h.tmp])) <|
      run_give (by simp; rfl) (by simp) (by simp) ⟨small.num k, value⟩ (by simp +contextual [h.tmp])) ?_ ?_, read⟩
    · simp [funext_iff, update_apply]; grind [h.tmp]
    · simp [h.num]; omega
  · refine ⟨_, .as (take.seq <| .seq (run_drop ..) <| .seq (run_copy (by simp) (by simp) (by simp) (by simp [h.tmp])) <|
      run_give (by simp; rfl) (by simp) (by simp [h.num]) ⟨small.num k, small.num r⟩ (by simp +contextual [h.tmp]))
      ?_ ?_, written _⟩
    · simp [funext_iff, update_apply]; grind [h.tmp]
    · simp [h.num]; omega

/-- Every routine carries out its action. -/
theorem carries (h : OnStacks s t) (small : SizeLe Z s) (a : NumOp R T τ) : Carries a Z s t := by
  have short k : (t.stk k).length ≤ 3 * (Z + 1) ^ 2 := (h.heightLe_start small).1 k
  have drop k := (run_drop k t).mono (n := routineTurns Z) (by have := short k; rw [routineTurns]; omega)
  have replace k k' hk hk' := (run_replace (k := k) (k' := k') hk hk' h.tmp).mono (n := routineTurns Z)
    (by have := short k; have := short k'; rw [routineTurns]; omega)
  have digits r := length_binary_le (small.num r)
  cases a with
  | load f => exact ⟨_, .act trivial, h.ctl (congrArg f h.v) rfl⟩
  | read f => exact ⟨_, .act trivial, { h with v := by simp [h.v, h.inp], inp := by simp [h.inp] }⟩
  | write b => exact ⟨_, .act trivial, { h with out := by simp [h.v, h.out] }⟩
  | zero r => exact ⟨_, drop _, binary_zero ▸ (h.setNum r 0).ctl h.v rfl⟩
  | copy r a => exact ⟨_, replace _ _ (by simp) (by simp), h.num a ▸ (h.setNum r _).ctl h.v rfl⟩
  | shift r b =>
    refine ⟨_, (Exec.loopFree rfl t).mono (Nat.zero_le _), ?_⟩
    rw [impl, eval_appendBit fun _ _ => rfl, h.num, h.v, ← binary_bit]
    exact (h.setNum r _).ctl h.v h.u.symm
  | half r f =>
    refine ⟨_, .act trivial, ?_⟩
    simp only [StackOp.step, h.num, head_tail_binary, h.v]
    exact (h.setNum r _).ctl rfl rfl
  | add r a => exact carries_binary h small (run_add (by simp) (by simp) (by simp)) (by grind)
  | sub r a => exact carries_binary h small (run_sub (by simp) (by simp) (by simp)) (by grind)
  | eq a b f => exact carries_eq h small a b f
  | get r i k => exact (carries_table h small i k r).1
  | put i k a => exact (carries_table h small i k a).2
  | clear i => exact ⟨_, drop _, (h.setTab i (es := []) ⟨.nil, by simp⟩).ctl h.v rfl⟩
  | copyTab i i' =>
    exact have ⟨_, spells, e⟩ := h.tab i'; ⟨_, replace _ _ (by simp) (by simp), e ▸ (h.setTab i spells).ctl h.v rfl⟩
  | tick u => exact ⟨_, .act trivial, by simpa [h.un, List.replicate_succ] using h.setUn u (s.un u + 1)⟩
  | reset u => exact ⟨_, drop _, (h.setUn u 0).ctl h.v rfl⟩
  | ask ρ f => exact ⟨_, .act trivial, { h with v := by simp [h.v, h.talk], talk := by simp [h.v, h.talk, h.un] }⟩

omit [DecidableEq R] [DecidableEq T] in
/-- A bound on the length of the routines. -/
theorem len_impl (a : NumOp R T τ) : (impl a).len ≤ 200 := by
  cases a <;> simp [impl, replace, take, give, sift, store, add, sub, ripple, settle, appendBit, same, copy, pour, drop,
    each, Cmd.len]

/-- A run on states of size `Z` is carried out on stacks of height `heightBound Z`. -/
public theorem exec_toStacks (h : Exec nums (SizeLe Z) c s s' m) (ht : OnStacks s t) :
    ∃ t', Exec pushPop (StackState.HeightLe (heightBound Z)) (toStacks c) t t'
      (m + c.len * (m + 1) * routineTurns Z) ∧ OnStacks s' t' := by
  refine h.bind OnStacks.v (fun a _ s t small held => ?_) ht
  obtain ⟨t', run, held'⟩ := carries held small a
  have := Nat.mul_le_mul_right (routineTurns Z) (len_impl a)
  have := len_impl a
  have : 0 < (Z + 1) ^ 2 := Nat.pos_of_ne_zero (by simp)
  exact ⟨t', ((run.grows stackHeight).within (z' := heightBound Z) (held.heightLe_start small)
    (by unfold routineTurns heightBound at *; omega)).1, held'⟩

end Crypto.Complexity.Stacks
