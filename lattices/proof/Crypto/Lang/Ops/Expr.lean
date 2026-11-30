/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Compile.Decl
public import Crypto.Asm.Small
public import Crypto.Util.List
import CryptoMeta.IndexBound

/-! # Operation counts of expressions and arguments

Each count bounds the nodes of the arithmetic, or the length of the code, that the compiler makes of the term. -/

namespace Crypto

open Prog (awt)

namespace Lang

open Asm Arith

variable {R W Γ R' W' : Ctx} {Q Q' : List Shape} {E : Env} {k : Kind} {s t : Shape} {n T td ta : ℕ} {k₀ : Kind}

/-! ## Sizes of expressions -/

theorem size_arith (e : LenExpr) {x : Arith} {m : ℕ} (h : x.size ≤ m) : (e.arith x).size ≤ e.ops m := by
  induction e with
  | const => rfl
  | var => exact h
  | add => exact size_mkAdd.trans (by rw [LenExpr.ops]; omega)
  | mul => exact size_mkMul.trans (by rw [LenExpr.ops]; omega)
  | sub => exact size_mkSub.trans (by rw [LenExpr.ops]; omega)
  | div => exact (size_mkDiv _).trans (by rw [LenExpr.ops]; omega)
  | log2 => exact size_mkLog2.trans (by rw [LenExpr.ops]; omega)
  | nextPow2 => exact size_mkNextPow2.trans (by rw [LenExpr.ops]; omega)
  | pow a k ih =>
    induction k with
    | zero => exact Nat.le_add_right ..
    | succ k ih' =>
      refine size_mkMul.trans ((Nat.succ_le_succ (Nat.add_le_add ih' ih)).trans ?_)
      simp only [LenExpr.ops, Nat.succ_mul]; omega

/-- A bound on the nodes of the address. -/
@[expose] public def Access.size (a : Access) : ℕ := a.off.size + 2

public theorem Loc.size_load (l : Loc) : l.load.size ≤ 2 := by cases l <;> simp [load, size, size_ofAOp]

public theorem Ix.size_erase (e : Ix R W) : (e.erase E).size ≤ e.ops := by
  induction e with
  | lit => exact Nat.le_succ _
  | idx | nat => exact Loc.size_load _
  | word x =>
    rw [erase]; unfold mkLow
    cases x.loc E <;> simp [Loc.load, isWord, size, size_ofAOp, apply_ite size]
    split <;> simp
  | add => exact size_mkAdd.trans (by rw [ops]; omega)
  | mul => exact size_mkMul.trans (by rw [ops]; omega)
  | sub => exact size_mkSub.trans (by rw [ops]; omega)
  | div | mod | diff => exact (size_mkOp _).trans (by rw [ops]; omega)
  | small => exact size_mkLow.trans (by rw [ops]; omega)
  | len e _ ih => exact size_arith e ih

theorem Stride.size_scale (z : Stride R W n s) (i : Arith) : (z.scale E i).size ≤ i.size + z.z.e.ops + 2 := by
  have := z.z.e.size_erase (E := E); have := size_mkMul (x := i) (y := z.z.e.erase E)
  have := size_mkLow (x := i.mkMul (z.z.e.erase E))
  unfold scale; split <;> index_bound

public theorem Step.size_erase (st : Step R W s t) : (st.erase E).size ≤ st.demand.size := by
  cases st with
  | fst | iso | sized => rfl
  | snd z => exact z.e.size_erase
  | elem i z | slice _ i z =>
    exact (z.size_scale _).trans (by have := i.e.size_erase (E := E); simp only [demand]; index_bound)

theorem Access.size_shift (a : Access) (x : Arith) : (a.shift x).size ≤ a.size + x.size + 1 := by
  have := size_mkAdd (x := a.off) (y := x); simp only [size, shift]; omega

public theorem Access.size_addr (a : Access) : a.addr.size ≤ a.size := by
  have := size_mkAdd (x := ofAOp a.loc.base) (y := a.off); rw [size_ofAOp] at this; rw [addr, size]; omega

public theorem Access.size_load (a : Access) : a.load.mkLow.size ≤ a.size + 1 := by
  unfold load; split
  · exact Nat.succ_le_succ (size_addr _)
  · exact size_mkLow.trans (Nat.succ_le_succ ((Loc.size_load _).trans (Nat.le_add_left ..)))

theorem Access.addr_eq {a : Access} (h : a.off = .lit 0) : a.addr = ofAOp a.loc.base := by
  rw [addr, h]; cases a.loc.base <;> rfl

public theorem Loc.copyFree_load (l : Loc) {c : Bool} : l.load.CopyFree c := by
  cases l <;> first | trivial | exact ⟨_, rfl⟩

public theorem Access.copyFree_load {a : Access} (h : a.off = .lit 0) : a.load.CopyFree false := by
  unfold load; split
  exacts [⟨_, addr_eq h⟩, Loc.copyFree_load _]

public theorem Access.small_addr (a : Access) : (a.addr.addr td ta).1.Small (2 * a.size) (a.off = .lit 0) :=
  (a.addr.small_gen.addr ..).mono (Nat.mul_le_mul_left _ a.size_addr) fun h => addr_eq h ▸ copyFree_ofAOp _

public theorem Access.small_bind (a : Access) (t : ℕ) : (a.bind t td ta).1.Small (2 * a.size) (a.off = .lit 0) := by
  unfold bind; split
  exacts [.nil, .nil, ((small_gen _).toA ..).mono (Nat.mul_le_mul_left _ (size_addr _)) (absurd · ‹_›), .nil]

public theorem Access.small_store (a : Access) (fresh : Bool) (x : Arith) :
    (a.store fresh x td ta).Small (2 * (a.size + x.size) + 1) (a.off = .lit 0 ∧ x.CopyFree false ∧ x.isWord) := by
  unfold store; split
  · exact .nil
  · exact (x.small_gen.toD ..).mono (by omega) (·.2.1)
  · split; exacts [(x.small_gen.toA ..).mono (by omega) And.right, small_assignA.mono (by omega) And.right]
  · exact ((x.small_gen.opnd ..).both a.small_addr).snoc.mono (by omega) fun h => ⟨h.2.1, h.1⟩

public theorem Path.size_erase (p : Path R W k₀ k) (l : Loc) : (p.erase E l).size ≤ p.demand.size := by
  induction p with
  | nil => rfl
  | snoc p st ih => exact (Access.size_shift ..).trans (Nat.succ_le_succ (Nat.add_le_add ih st.size_erase))

public theorem Src.size_erase (p : Src R W k) : (p.erase E).size ≤ p.demand.size := by
  cases p <;> first | rfl | exact Path.size_erase ..

public theorem WExp.size_erase (e : WExp R W) : (e.erase E).size ≤ e.demand.size := by
  induction e with
  | get p => exact (Access.size_load _).trans (Nat.succ_le_succ p.size_erase)
  | ix e => exact size_mkLow.trans (Nat.succ_le_succ e.e.size_erase)
  | op _ _ _ ih ih' => exact (size_mkOp _).trans (Nat.succ_le_succ (Nat.add_le_add ih ih'))

/-! ## Arguments -/

/-- A bound on the nodes of its arithmetic. -/
@[expose] public def Slot.size : Slot → ℕ
  | fixed a => a.size
  | walk _ _ a z len => a.size + z.size + len.size + 1
  | count _ n => n.size + 1

@[expose, inherit_doc Slot.size] public def Slots.size (σ : Slots) : ℕ := (σ.all.map Slot.size).sum

/-- It names a variable itself, so that nothing is set up. -/
@[expose] public def Slot.Direct : Slot → Prop
  | fixed a => a.off = .lit 0
  | _ => False

/-- Its stride, if it has one, is added and subtracted without a copy. -/
@[expose] public def Slot.Steady : Slot → Prop
  | walk _ _ _ z _ => z.CopyFree true
  | _ => True

public theorem Slot.small_setup (d t td ta : ℕ) (x : Slot) : (x.setup d t td ta).Small (2 * x.size) x.Direct := by
  cases x with
  | fixed a => exact a.small_bind _
  | walk _ up a z len =>
    have := a.size_shift len
    refine ((small_gen _).toA ..).mono (Nat.mul_le_mul_left _ ((Access.size_addr _).trans ?_)) nofun
    rw [size]; split <;> omega
  | count up n => exact ((small_gen _).toD ..).mono (by cases up <;> simp [size, Arith.size]) nofun

public theorem Slot.small_before (d t td ta : ℕ) (x : Slot) : (x.before d t td ta).Small (2 * x.size) x.Steady := by
  unfold before; split
  exacts [((small_gen _).subFrom ..).mono (by rw [size]; omega), .mono .one (by rw [size]; omega), .nil]

public theorem Slot.small_after (d t td ta : ℕ) (x : Slot) : (x.after d t td ta).Small (2 * x.size) x.Steady := by
  unfold after; split
  exacts [((small_gen _).addTo ..).mono (by rw [size]; omega), .mono .one (by rw [size]; omega), .nil]

public theorem Slot.length_exit {d t e : ℕ} {x : Slot} {b : Block × Test} (h : x.exit d t td ta e = some b) :
    b.1.length ≤ 2 * x.size := by
  unfold exit at h; split at h <;> cases h
  · rename_i up a _ len
    have := a.size_shift len
    refine (Access.small_bind ..).length.trans (Nat.mul_le_mul_left _ ?_)
    rw [size]; split <;> index_bound
  · exact Nat.zero_le _

public theorem Slots.small_block (σ : Slots) {f} {P : Slot → Prop}
    (h : ∀ d t td ta x, (f d t td ta x).Small (2 * x.size) (P x)) :
    (σ.block E f).Small (2 * σ.size) (∀ x ∈ σ.all, P x) := by
  simp only [block, size]
  generalize E.nd + σ.all.length = td, E.na + σ.all.length + 1 = ta
  generalize E.nd = d, E.na = t
  induction σ.all generalizing d t with
  | nil => exact .nil
  | cons x l ih => exact ((h ..).both (ih ..)).mono (Nat.mul_add ..).ge List.forall_mem_cons.1

public theorem Slots.length_exit (σ : Slots) : ((σ.exit E).getD ([], .always)).1.length ≤ 2 * σ.size := by
  simp only [exit, size]
  generalize E.nd + σ.all.length = td, E.na + σ.all.length + 1 = ta
  generalize E.na + σ.all.length = e
  generalize E.nd = d, E.na = t
  induction σ.all generalizing d t with
  | nil => rfl
  | cons x l ih =>
    have := ih (d + 1) (t + 1)
    simp only [mapSlots, List.findSome?_cons, List.map_cons, List.sum_cons, id]
    split
    · have := Slot.length_exit ‹_›; simp only [Option.getD_some]; index_bound
    · index_bound

public theorem Args.sum_size_le {κ : Type} {B : κ → Type 1} {Γ : List κ} (σ : Args B Γ) {f : ∀ {k}, B k → Slot}
    {g : ∀ {k}, B k → ℕ} (h : ∀ k (a : B k), (f a).size ≤ g a) :
    ((σ.toList f).map Slot.size).sum ≤ (σ.toList g).sum := by
  induction σ with
  | nil => rfl
  | cons a _ ih => exact Nat.add_le_add (h _ a) ih

public theorem Slot.size_index (up small : Bool) (c : Arith) : (index up small c).size ≤ c.size + 5 := by
  unfold index; split <;> simp only [size, Access.size, Arith.size] <;> omega

theorem Walk.size_erase (a : Walk R W n k₀ k) {c : Arith} {m : Demand ℕ} (hc : c.size ≤ m.size) (l : Loc) :
    (a.erase E c l).size ≤ (a.demand m).size := by
  cases a with
  | fix p => exact p.size_erase _
  | cur up p z =>
    have := z.size_scale (E := E) c; have := z.z.e.size_erase (E := E); have := p.size_erase (E := E) l
    simp only [erase, Slot.size, demand]; omega

public theorem LoopArgs.size_slotsWith (σ : LoopArgs R W Q n R' W' Q') {c : Arith} {m : Demand ℕ}
    (hc : c.size ≤ m.size) : (σ.slotsWith E c []).size ≤ (σ.before m).size := by
  simp only [Slots.size, Slots.all, slotsWith, before, Demand.join, List.append_assoc, List.map_append, List.sum_append,
    List.append_nil]
  refine Nat.add_le_add (σ.r.sum_size_le fun _ a => ?_) (Nat.add_le_add
    (σ.w.sum_size_le fun _ a => a.walk.size_erase hc _) (σ.q.sum_size_le fun _ a => a.walk.size_erase hc _))
  cases a
  exacts [Src.size_erase _, Walk.size_erase _ hc _, Walk.size_erase _ hc _,
    (Slot.size_index ..).trans (Nat.add_le_add_right hc 5)]

public theorem LoopArgs.size_slots (σ : LoopArgs R W Q n R' W' Q') {c : Arith} {m : Demand ℕ}
    (hc : c.size ≤ m.size) : (σ.slots E c).size ≤ (σ.before m).size + (m.size + 5) := by
  have := σ.size_slotsWith (E := E) hc; have := Slot.size_index false c.isWord c
  unfold slots Slots.withCounter; split
  · omega
  · simp only [Slots.size, Slots.all, slotsWith, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.map_nil, List.sum_nil] at *; omega

end Lang

end Crypto
