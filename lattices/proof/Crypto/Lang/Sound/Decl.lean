/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Compile.Decl
public import Crypto.Lang.Sound.Expr
public import Crypto.Lang.Sound.Loop
public import Crypto.Lang.Sound.Variables
import Crypto.Words.WriteAt
import Crypto.Asm.Lift

/-! # Assignments and declarations -/

namespace Crypto.Lang

open Asm
open Prog (Store)

variable {S : Set Cell} {C D : Store} {E E' : Env} {A : Bounds} {n wd td ta T N K K' hi : ℕ} {R W : Ctx}
  {Q : List Shape} {r : R.Val} {w : W.Val} {k : Kind} {l : Loc} {a : Access}

/-! ## Assignments -/

/-- The number `v` fits the cell, or is the literal. -/
@[expose] public def Spot.Admits (v : ℕ) : Spot → Prop
  | .inl x => v < 2 ^ wordBits ∨ x.1 = .addr
  | .inr n => n = v

/-- Storing in the first cell; a literal is already there. -/
theorem Access.Valid.store_first {fresh : Bool} {e : Arith} {v t₀ : ℕ} (h : a.Valid S td ta T N C 1 hi)
    (out : Disjoint (cellsAt (a.site C) 1) (Asm.temps td ta)) (acc : (a.site C 0).Admits v)
    (he : Evaluates e td t₀ T N false C v) (ht : t₀ ≤ ta) (hf : fresh → ∀ t, a.site C 0 = .inl (.addr, t) → t₀ ≤ t) :
    ∃ D, Exec (a.store fresh e td ta) (cellsAt (a.site C) 1 ∪ Asm.temps td ta) T C D N ∧ (a.site C 0).get D = v := by
  cases hx : a.site C 0 with
  | inl x =>
    rw [hx] at acc
    obtain ⟨D, y, val⟩ := h.store hx (Set.disjoint_left.1 out ⟨0, Nat.one_pos, hx⟩) (he.mono le_rfl ht)
      (fun f t e => he.below.mono le_rfl (hf f t (e ▸ hx))) acc
    exact ⟨D, y.enlarge (Set.insert_subset (.inl ⟨0, Nat.one_pos, hx⟩) Set.subset_union_right), val⟩
  | inr m =>
    obtain ⟨_ | _ | _ | _, _⟩ := a <;> cases hx
    exact ⟨C, .nil, acc⟩

section Runs

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {p : Prices Ω Ξ} {M : WriteSet}

theorem runs_fill {z : Arith} {m : ℕ} {b : AOp} (ha : a.Valid S E.nd E.na T K C m hi) (hb : a.loc = .mem b)
    (hz : Evaluates z E.nd E.na T K' true C m) (hN : K + K' ≤ N) (hS : cellsAt (a.site C) m ⊆ S)
    (hM : ⟨cellsAt (a.site C) m ∪ temps E.nd E.na, 0⟩ ≤ M) :
    ((fillSlots a z).loop E (.atom (.st (.reg E.na) (.lit 0)))).Runs Θ p M wd C (.done ()) fun _ D c =>
      Agree (cellsAt (a.site C) m ∪ temps E.nd E.na) C D ∧ (∀ j < m, (a.site C j).get D = 0) ∧
        c ≤ (fillSlots a z).loopCost E T (N, 1) m 1 := by
  obtain ⟨_, off⟩ := a; subst hb
  refine ((Slots.runs_loop (σ := fillSlots _ z) (S := S) (n := m) (T := T) (N := (N, 1)) (V := fun _ => True)
    (g := fun _ _ => .done ()) (J := fun i _ D c =>
      Agree (cellsAt (Access.site C · ⟨.mem b, off⟩) m ∪ temps E.nd E.na) C D ∧
      (∀ j < i, D.mem (b.eval C.aregs + off.eval C + j) = 0) ∧ c ≤ i) (x₀ := ())
    ?valid ha.temps (fun _ _ _ _ => trivial) rfl
    ⟨Set.subset_union_right.trans hM.cells, zero_le⟩
    (fun i _ D c D' h hD => ⟨h.1.trans (hD.mono Set.subset_union_right), fun j hj =>
      (hD.mem _ id).trans (h.2.1 j hj), h.2.2⟩) (fun _ _ _ _ _ => trivial)
    ⟨.refl _ _, nofun, Nat.zero_le _⟩ fun i _ D c h hat => ?round).mono ?post).congr (forM_done (fun _ => id) ())
  case valid =>
    rintro _ (_ | ⟨_, ⟨⟩⟩)
    exact ⟨⟨_, rfl⟩, ⟨K, K', hN, by simpa [Arith.eval] using ha.toPeak, by simpa [Arith.eval] using hz⟩,
      fun _ _ => .lit (.inr (by decide)) fun _ => le_rfl⟩
  case round =>
    have e : D.aregs E.na = b.eval C.aregs + off.eval C + i := by
      simpa [Slot.At, (ha.addr rfl).eval, Arith.eval, Slot.during] using hat 0 _ rfl
    have mem : (.mem, D.aregs E.na) ∈ cellsAt (Access.site C · ⟨.mem b, off⟩) m := ⟨i, i.2, by rw [e]; rfl⟩
    have agree : Agree {(.mem, D.aregs E.na)} D (D.write (D.aregs E.na) [0]) :=
      .write (by simp)
    refine .atom (hM.cells (.inl mem)) ⟨⟨h.1.trans (agree.mono (Set.singleton_subset_iff.2 (.inl mem))), fun j hj => ?_,
      ?_⟩, agree.mono (Set.singleton_subset_iff.2 ⟨hS mem, fun h => h.1⟩)⟩
    · by_cases hj' : j = i <;> simp [e, hj', h.2.1 j, show j ≠ i → j < i by omega]
    · exact Nat.succ_le_succ h.2.2
  case post =>
    rintro _ D c ⟨c', h, le⟩
    refine ⟨h.1, fun j hj => congrArg BitVec.toNat (h.2.1 j hj), ?_⟩
    have := h.2.2
    simp only [Slots.loopCost, Nat.mul_add] at le this ⊢; omega

/-- The value is stored in the cells the access reaches. -/
public theorem Exp.runs_store (h : E.Models C n A wd Q r w) (hA : A.Within T 0 0) (e : Exp R W k) {fresh : Bool}
    (hT : e.demand.peak ≤ T) (hd : E.nd ≤ E'.nd) (ha' : E.na ≤ E'.na) (ha : a.Valid S E'.nd E'.na T K C k.size hi)
    (fits : a.loc.Suits k) (out : Disjoint (cellsAt (a.site C) k.size) (temps E'.nd E'.na))
    (acc : ∀ j < k.size, (a.site C j).Admits (k.flat (e.eval r w) j))
    (hf : fresh → ∀ t, a.site C 0 = .inl (.addr, t) → E.na ≤ t) (hN : K + e.demand.addend ≤ N)
    (hS : cellsAt (a.site C) k.size ⊆ S) (hM : ⟨cellsAt (a.site C) k.size ∪ temps E'.nd E'.na, 0⟩ ≤ M) :
    (e.store E E' fresh a).Runs Θ p M wd C (.done ()) fun _ D c =>
      Agree (cellsAt (a.site C) k.size ∪ temps E'.nd E'.na) C D ∧
      (∀ j < k.size, (a.site C j).get D = k.flat (e.eval r w) j) ∧ c ≤ e.storeCost E E' fresh a T N := by
  have scalar {x : Arith} (hk : k.size = 1) (hx : Evaluates x E.nd E.na T e.demand.addend false C
    (k.flat (e.eval r w) 0))
      (plan : e.plan E E'.nd E'.na fresh a = .inl (a.store fresh x E'.nd E'.na)) : ∃ b D,
      e.plan E E'.nd E'.na fresh a = .inl b ∧ Exec b (cellsAt (a.site C) k.size ∪ temps E'.nd E'.na) T C D N ∧
        ∀ j < k.size, (a.site C j).get D = k.flat (e.eval r w) j :=
    have ⟨D, y, val⟩ := ((hk ▸ ha).mono (le_of_add_le_left hN)).store_first (hk ▸ out) (acc 0 (by omega))
      (hx.mono hd (hN := le_of_add_le_right hN)) ha' hf
    ⟨_, D, plan, hk ▸ y, fun j hj => by obtain rfl : j = 0 := by omega
                                        exact val⟩
  suffices (∃ b D, e.plan E E'.nd E'.na fresh a = .inl b ∧
      Exec b (cellsAt (a.site C) k.size ∪ temps E'.nd E'.na) T C D N ∧
      ∀ j < k.size, (a.site C j).get D = k.flat (e.eval r w) j) ∨ ∃ z b, e.plan E E'.nd E'.na fresh a = .inr z ∧
      a.loc = .mem b ∧ Evaluates z E.nd E.na T e.demand.addend true C k.size ∧
        ∀ j < k.size, k.flat (e.eval r w) j = 0 by
    unfold store storeCost
    obtain ⟨b, D, plan, y, val⟩ | ⟨z, b, plan, hb, hz, val⟩ := this <;> rw [plan]
    · exact y.runs hM fun _ hm => .skip ⟨y.agree, val, hm⟩
    · exact (runs_fill ha hb (hz.mono hd ha') hN hS hM).mono fun _ _ _ h =>
        ⟨h.1, fun j hj => (h.2.1 j hj).trans (val j hj).symm, h.2.2⟩
  cases e with
  | word e => exact .inl (scalar rfl (e.evaluates h hA hT) rfl)
  | idx i => exact .inl (scalar rfl (Num.evaluates h hA i hT false) rfl)
  | nat z => exact .inl (scalar rfl (z.evaluates h hA hT false) rfl)
  | zero s z =>
    have val j (hj : j < s.size) : (Kind.data s).flat (s.const (0 : Word)) j = 0 :=
      congrArg BitVec.toNat (Shape.flat_const _ hj)
    by_cases hb : ∃ b, a.loc = .mem b
    · obtain ⟨b, hb⟩ := hb
      exact .inr ⟨_, b, by rw [plan, hb], hb, z.evaluates h hA hT true, val⟩
    · obtain rfl := fits.resolve_right hb
      refine .inl (scalar (x := .lit 0) rfl .zero ?_)
      rw [plan]; split
      exacts [(hb ⟨_, ‹_›⟩).elim, rfl]

end Runs

/-! ## Declarations -/

/-- The new variable's storage is set aside: the stack top has moved past it. -/
public structure Exp.Allocated (e : Exp R W k) (E : Env) (A : Bounds) (C : Store) (n wd : ℕ) (Q : List Shape)
    (r : R.Val) (w : W.Val) : Prop where
  parent : E.Models C (e.stack + n) A wd Q r w
  top : (e.alloc E).2.top.eval C.aregs = E.top.eval C.aregs + e.stack
  base : ∀ a, (e.alloc E).2.top = .reg a → (a = E.na ∧ a < (e.alloc E).2.na ∧ (e.alloc E).2.top ≠ E.top) ∨
    (.addr, a) ∉ E.writes C (e.stack + n) W

namespace Exp

variable (e : Exp R W k) (wr : Bool)

theorem alloc_R (E : Env) : (e.alloc E).2.R = E.R := by cases e <;> rfl

public theorem alloc_W (E : Env) : (e.alloc E).2.W = E.W := by cases e <;> rfl

public theorem alloc_Q (E : Env) : (e.alloc E).2.Q = E.Q := by cases e <;> rfl

theorem alloc_nd (E : Env) : E.nd ≤ (e.alloc E).2.nd := by cases e <;> simp [alloc]

theorem alloc_na (E : Env) : E.na ≤ (e.alloc E).2.na := by cases e <;> simp [alloc]

theorem loc_suits : (e.loc E wr).Suits k := by
  cases e <;> simp only [loc, numLoc, Loc.Suits] <;> (repeat' split) <;> simp_all

theorem loc_writable : (e.loc E true).Writable k := by
  cases e with
  | idx i small fits =>
    cases small; exacts [⟨nofun, fun _ _ => .inr ⟨_, rfl⟩⟩, ⟨nofun, by rintro _ ⟨⟩; exact .inl (fits rfl)⟩]
  | _ => exact ⟨nofun, nofun⟩

/-- The new variable is a literal, or in the registers or on the stack that `alloc` sets aside. -/
theorem loc_cases : (∃ v, e.loc E wr = .lit v) ∨
    (e.loc E wr = .reg E.nd ∧ E.nd + k.size ≤ (e.alloc E).2.nd) ∨
    (e.loc E wr = .areg E.na ∧ E.na + k.size ≤ (e.alloc E).2.na ∧ (e.alloc E).2.top = E.top) ∨
    (e.loc E wr = .mem E.top ∧ e.stack = k.size) := by
  cases e <;> simp only [loc, numLoc] <;> (repeat' split) <;> simp [alloc, stack]

theorem exec_alloc (h : E.Models C (e.stack + n) A wd Q r w) (hA : (A.push e.stack).Within T 0 0)
    (hT : e.demand.peak ≤ T) : ∃ D, Exec (e.alloc E).1 (temps E.nd E.na) T C D e.demand.addend ∧
      e.Allocated E A D n wd Q r w := by
  have same : ∀ a, E.top = .reg a → (.addr, a) ∉ E.writes C (e.stack + n) W :=
    fun a e => h.stableTop a (congrArg _ e)
  cases e with
  | zero s z =>
    have hz := z.evaluates h ⟨le_of_add_le_left hA.mem, hA.wires⟩ hT true
    have ha : (Access.mk (.mem E.top) (z.e.erase E)).Valid (E.writes C (s.size + n) W) E.nd E.na T (z.e.addend true) C
        0 T :=
      ⟨Env.temps_subset_writes, h.stableTop, by
        rintro _ ⟨⟩; have := h.boundTop; have := hA.mem
        exact ⟨hz.cast hz.eval.symm, by rw [hz.eval]; simp only [stack] at this; omega⟩, le_rfl⟩
    obtain ⟨D, y, sites⟩ := Slot.exec_bind ha (.refl _ _) le_rfl le_rfl (Nat.lt_succ_self _)
    replace y := y.enlarge (Set.insert_subset (by simp) (temps_mono le_rfl (Nat.le_succ _)))
    have hD := y.agree.mono (Env.temps_subset_writes (C := C) (n := s.size + n) (W := W))
    refine ⟨D, y, h.temps y.agree, h.top_eq hD ▸ ?_, fun a e => h.writes_eq hD _ ▸ ?_⟩
    · exact (Loc.base_of_site (sites 0)).trans (congrArg _ hz.eval)
    · simp only [alloc] at e ⊢
      obtain ⟨-, -, e' | ⟨_, _, _, e'⟩⟩ | ⟨_, _, e'⟩ :=
        (Access.mk (.mem E.top) (z.e.erase E)).bind_cases E.na E.nd (E.na + 1) <;> rw [e'] at e ⊢
      · exact .inr (same a e)
      · cases e
      · cases e; exact .inl ⟨rfl, Nat.lt_succ_self _, fun e => same _ e.symm (Env.temps_subset_writes (by simp))⟩
  | _ => exact ⟨C, .nil, h, rfl, fun a e => .inr (same a e)⟩

namespace Allocated

variable {e} (h : e.Allocated E A C n wd Q r w)
include h

theorem scratch_subset : (e.alloc E).2.scratch C n ⊆ E.scratch C (e.stack + n) :=
  have := h.top
  Env.scratch_mono (e.alloc_nd E) (e.alloc_na E) (by omega) (by omega)

theorem writes_subset : (e.alloc E).2.writes C n W ⊆ E.writes C (e.stack + n) W :=
  Set.union_subset_union (by rw [e.alloc_W]) h.scratch_subset

theorem cells_subset :
    cellsAt ((e.loc E wr).site C) k.size ⊆ E.scratch C (e.stack + n) \ (e.alloc E).2.scratch C n := by
  rintro x ⟨j, hj, hx⟩
  have := h.top; have := h.parent.na_pos
  obtain ⟨_, e'⟩ | ⟨e', _⟩ | ⟨e', _⟩ | ⟨e', _⟩ := e.loc_cases (E := E) wr <;> rw [e'] at hx <;> cases hx
  · exact ⟨Nat.le_add_right .., Nat.not_le.2 (by omega)⟩
  · exact ⟨.inl (Nat.le_add_right ..), not_or.2 ⟨by omega, by omega⟩⟩
  · exact ⟨⟨by omega, by omega⟩, fun h => by have := h.1; omega⟩

theorem stable : (e.loc E wr).Stable (E.writes C (e.stack + n) W) := fun a e' => by
  obtain ⟨_, e''⟩ | ⟨e'', _⟩ | ⟨e'', _⟩ | ⟨e'', _⟩ := e.loc_cases (E := E) wr <;> rw [e''] at e' <;>
    first | exact h.parent.stableTop a e' | cases e'

theorem ends : (e.loc E wr).EndsBy C k.size (A.mem + e.stack) := fun b e' => by
  obtain ⟨_, e''⟩ | ⟨e'', _⟩ | ⟨e'', _⟩ | ⟨e'', e₃⟩ := e.loc_cases (E := E) wr <;> rw [e''] at e' <;> cases e'
  exact e₃ ▸ Nat.add_le_add_right h.parent.boundTop _

theorem out : Disjoint (cellsAt ((e.loc E wr).site C) k.size) ((e.alloc E).2.writes C n W) :=
  Set.disjoint_union_right.2 ⟨by
    rw [e.alloc_W]; exact h.parent.keptW.out.symm.mono_left ((h.cells_subset wr).trans Set.sdiff_subset),
    Set.disjoint_sdiff_left.mono_left (h.cells_subset wr)⟩

theorem stableTop :
    (Loc.mem (e.alloc E).2.top).Stable (cellsAt ((e.loc E wr).site C) k.size ∪ (e.alloc E).2.writes C n W) := by
  intro a e'
  obtain ⟨rfl, lt, ne⟩ | ha := h.base a (Loc.mem.inj e')
  · rintro (⟨j, _, hx⟩ | hx | hx)
    · obtain ⟨_, e''⟩ | ⟨e'', _⟩ | ⟨e'', _, e₃⟩ | ⟨e'', _⟩ := e.loc_cases (E := E) wr <;> rw [e''] at hx <;>
        first | exact ne e₃ | cases hx
    · exact Set.disjoint_left.1 h.parent.keptW.out (e.alloc_W E ▸ hx) (Or.inl le_rfl)
    · have := h.parent.na_pos; rcases hx with hx | hx <;> omega
  · exact fun hx => ha (hx.elim (fun hx => .inr (h.cells_subset wr hx).1) fun hx => h.writes_subset hx)

theorem models : (e.alloc E).2.Models C n (A.push e.stack) wd Q r w :=
  h.parent.shrink (e.alloc_R E) (e.alloc_W E) (e.alloc_Q E) (Nat.le_add_right ..) le_rfl h.scratch_subset
    ((h.stableTop true).mono Set.subset_union_right) (h.top ▸ Nat.add_le_add_right h.parent.boundTop _)
    (h.parent.na_pos.trans_le (e.alloc_na E))

theorem step (hD : Agree (cellsAt ((e.loc E wr).site C) k.size ∪ (e.alloc E).2.scratch C n) C D) :
    e.Allocated E A D n wd Q r w :=
  have hD' := hD.mono (Set.union_subset ((h.cells_subset wr).trans Set.sdiff_subset) h.scratch_subset)
  have hD'' := hD'.mono (Env.scratch_subset_writes (W := W))
  ⟨h.parent.scratch hD', h.parent.top_eq hD'' ▸ ((h.stableTop wr).base
    (hD.mono (Set.union_subset_union_right _ Env.scratch_subset_writes))).trans h.top,
    h.parent.writes_eq hD'' _ ▸ h.base⟩

public theorem writesR : (e.envR E).writes C n W ⊆ E.writes C (e.stack + n) W := h.writes_subset

public theorem writesW : (e.envW E).writes C n (k :: W) ⊆ E.writes C (e.stack + n) W := by
  rw [Env.writes, envW, Ctx.cells_cons]
  exact Set.union_subset (Set.union_subset (fun _ hx => .inr (h.cells_subset true hx).1) Set.subset_union_left)
    (h.scratch_subset.trans Env.scratch_subset_writes)

variable {x : k.Val}

/-- With the new location holding `x`, the store represents the extended read-only context. -/
public theorem modelsR (holds : ∀ j < k.size, ((e.loc E false).site C j).get C = k.flat x j) :
    (e.envR E).Models (R := k :: R) C n (A.push e.stack) wd Q (x, r) w := by
  have := h.models.consR ⟨e.loc_suits _, h.ends _⟩ holds (h.out _) ((h.stable _).mono h.writes_subset)
  rwa [(e.alloc_R E)] at this

/-- With the new location holding `x`, the store represents the extended writable context. -/
public theorem modelsW (holds : ∀ j < k.size, ((e.loc E true).site C j).get C = k.flat x j) :
    (e.envW E).Models (W := k :: W) C n (A.push e.stack) wd Q r (x, w) := by
  have sub : cellsAt ((e.loc E true).site C) k.size ⊆ E.writes C (e.stack + n) W :=
    fun _ hx => .inr (h.cells_subset _ hx).1
  have := h.models.consW ⟨e.loc_suits _, h.ends _⟩ holds e.loc_writable (h.out _)
    (by rw [e.alloc_R]; exact h.parent.keptR.out.mono_right sub) ((h.stable _).mono h.writes_subset) fun l hl => by
      rcases hl with _ | ⟨_, _ | ⟨_, hl⟩⟩
      · exact (h.stable _).mono sub
      · exact (h.stableTop _).mono Set.subset_union_left
      · rw [(e.alloc_R E), (e.alloc_W E), (e.alloc_Q E)] at hl
        exact (h.parent.stable hl).mono sub
  rwa [(e.alloc_W E)] at this

theorem admits (j : ℕ) : ((e.loc E wr).site C j).Admits (k.flat (e.eval r w) j) := by
  have hA := Bounds.within_upTo (A := A) (n := e.demand.peak)
  have hT := Bounds.le_upTo (A := A) (n := e.demand.peak)
  have num {small : Bool} {x v T N} (hx : Evaluates x E.nd E.na T N false C v) (hs : small → v < 2 ^ wordBits) :
      ((numLoc E small x).site C j).Admits v := by
    unfold numLoc; split
    · exact hx.eval
    · split
      exacts [.inl (hs ‹_›), .inr rfl]
  cases e with
  | word e => cases wr; exacts [num (e.evaluates h.parent hA hT) fun _ => BitVec.isLt _, .inl (BitVec.isLt _)]
  | idx i small fits =>
    have lt c := (i.ok r w).2.trans_le (fits c)
    cases wr
    · have hi := Num.evaluates h.parent hA i hT false
      exact num hi fun c => (Bool.or_eq_true_iff.1 c).elim lt fun c => hi.eval.ge.trans_lt (Arith.eval_lt_of_isWord c)
    · cases small; exacts [.inr rfl, .inl (lt rfl)]
  | nat z => cases wr; exacts [num (z.evaluates h.parent hA hT false) nofun, .inr rfl]
  | zero => exact .inl (BitVec.isLt _)

end Allocated

/-- The declaration sets the storage aside and stores the initial value. -/
public theorem runs_declare {Ω Ξ : Type} {Θ : QSig Ω Ξ} {p : Prices Ω Ξ} {M : WriteSet}
    (h : E.Models C (e.stack + n) A wd Q r w) (hM : ⟨E.scratch C (e.stack + n), 0⟩ ≤ M) :
    (e.declare E wr).Runs Θ p M wd C (.done ()) fun _ D c => Agree (E.scratch C (e.stack + n)) C D ∧
      e.Allocated E A D n wd Q r w ∧ (∀ j < k.size, ((e.loc E wr).site D j).get D = k.flat (e.eval r w) j) ∧
        c ≤ e.declareCost E A wr := by
  have hA := Bounds.within_upTo (A := A.push e.stack) (n := e.demand.peak)
  obtain ⟨D, y, hD⟩ := e.exec_alloc h hA Bounds.le_upTo
  have hC := y.agree.mono (Env.temps_subset_scratch (C := C) (n := e.stack + n))
  have scr := h.scratch_eq (hC.mono Env.scratch_subset_writes) (e.stack + n)
  have cells : cellsAt ((Access.mk (e.loc E wr) (.lit 0)).site D) k.size = cellsAt ((e.loc E wr).site D) k.size := by
    simp only [cellsAt, Access.site_zero]
  have sub := (hD.cells_subset wr).trans Set.sdiff_subset
  have tmp := temps_mono (e.alloc_nd E) (e.alloc_na E)
  refine y.runs ⟨Env.temps_subset_scratch.trans hM.cells, zero_le⟩ fun m hm =>
    (e.runs_store hD.parent ⟨le_of_add_le_left hA.mem, hA.wires⟩ Bounds.le_upTo (e.alloc_nd E) (e.alloc_na E)
      ⟨tmp.trans Env.temps_subset_writes, hD.stable wr, fun b hb => ⟨.zero, hD.ends wr b hb⟩, hA.mem⟩
      (e.loc_suits wr) (cells ▸ (hD.out wr).mono_right Env.temps_subset_writes)
      (fun j _ => Access.site_zero _ j ▸ hD.admits wr j)
      (fun _ t ht => ?_) (Nat.zero_add _).le (cells ▸ sub.trans Env.scratch_subset_writes)
      ⟨cells ▸ (Set.union_subset sub (tmp.trans Env.temps_subset_scratch)).trans (scr ▸ hM.cells), zero_le⟩).mono
      fun _ F c ⟨hF, val, le⟩ => ?_
  · rw [Access.site_zero] at ht
    obtain ⟨_, e'⟩ | ⟨e', _⟩ | ⟨e', _⟩ | ⟨e', _⟩ := e.loc_cases (E := E) wr <;> rw [e'] at ht <;> cases ht
    rfl
  · rw [cells] at hF
    have hF' := hF.mono (Set.union_subset sub (tmp.trans Env.temps_subset_scratch))
    exact ⟨hC.trans (scr ▸ hF'), hD.step wr (hF.mono (Set.union_subset_union_right _ Env.temps_subset_scratch)),
      fun j hj => (hD.stable wr).site (hF'.mono Env.scratch_subset_writes) j ▸ Access.site_zero _ j ▸ val j hj,
      Nat.add_le_add hm le⟩

end Exp

end Crypto.Lang
