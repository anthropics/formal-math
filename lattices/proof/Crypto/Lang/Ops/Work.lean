/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Ops.Expr
import Crypto.Asm.Exec

/-! # The steps of expressions, arguments and declarations

Each operation takes at most 30 steps, and one that may copy an address `copyCost T` more. A variable itself,
or a cursor of a loop, is reached without a copy; a part further on needs its address set up. -/

namespace Crypto.Lang

open Asm Arith
open Magnitude (num)

variable {R W R' W' : Ctx} {Q Q' : List Shape} {E : Env} {A : Bounds} {k : Kind}
  {s t : Shape} {n T T' stack anc td ta : ℕ} {c : Bool} {k₀ : Kind} {α : Type}
  [Add α] [Mul α] [Max α] [Min α] [Magnitude α]

/-- The operations of code that asks for `d`. -/
@[expose, simp] public def Demand.work (d : Demand ℕ) : Work ℕ := .block d.size d.copyFree d.addend

/-! ## Expressions and places -/

/-- The code that computes the address of the part. -/
@[expose, simp] public def Path.address (p : Path R W k₀ k) (ν : Numbers α R W := by exact .self) : Demand α :=
  { p.demand ν with size := 2 * (p.demand ν).size }

/-- The operations that decide it before each of `n` rounds and leave the loop. -/
@[expose, simp] public def Cond.exitWork (c : Cond R W) (n : ℕ) : Work ℕ :=
  ⟨n * c.demand.work.ops + 1, n * c.demand.work.copies + 1, by gcongr; exact c.demand.work.le⟩

theorem Ix.copyFree_erase {e : Ix R W} (h : e.copyFree c) : (e.erase E).CopyFree c := by
  induction e generalizing c <;> simp only [copyFree, Bool.and_eq_true, Bool.not_eq_true', Bool.false_eq_true] at h
  case lit => trivial
  case idx | nat => exact Loc.copyFree_load _
  case word => exact (Loc.copyFree_load _).mkLow
  case add ih ih' => exact h.1.1 ▸ (ih h.1.2).mkAdd (ih' h.2)
  case mul ih ih' => exact (ih h.1).mkMul (ih' h.2)
  case small ih => exact (ih h).mkLow
  case div ih ih' | mod ih ih' | diff ih ih' => exact (ih h.1).mkOp _ (ih' h.2)

theorem Step.erase_of_direct {st : Step R W s t} (h : st.demand.copyFree) : st.erase E = .lit 0 := by
  cases st <;> first | rfl | cases h

public theorem Path.off_of_direct {p : Path R W k₀ k} (h : p.demand.copyFree) (l : Loc) :
    (p.erase E l).off = .lit 0 := by
  induction p with
  | nil => rfl
  | snoc p st ih =>
    replace h := Bool.and_eq_true_iff.1 h
    rw [erase, Access.shift, ih h.1, Step.erase_of_direct h.2]; rfl

/-- The steps that compute the address. -/
public theorem Path.cost_le (p : Path R W k₀ k) (l : Loc) (hT : T' ≤ T) (td ta : ℕ) :
    ((p.erase E l).addr.addr td ta).1.cost T' p.demand.addend ≤ p.address.work.steps T :=
  ((p.erase E l).small_addr.mono (Nat.mul_le_mul_left _ (p.size_erase l)) (off_of_direct · l)).cost_le hT _

theorem Src.off_of_direct {p : Src R W k} (h : p.demand.copyFree) : (p.erase E).off = .lit 0 := by
  cases p <;> first | rfl | exact Path.off_of_direct h _

theorem WExp.copyFree_erase {e : WExp R W} (h : e.demand.copyFree) : (e.erase E).CopyFree false := by
  induction e with
  | get p => exact (Access.copyFree_load (Src.off_of_direct h)).mkLow
  | ix e => exact (Ix.copyFree_erase h).mkLow
  | op f _ _ ih ih' => replace h := Bool.and_eq_true_iff.1 h; exact (ih h.1).mkOp f (ih' h.2)

theorem WExp.isWord_erase (e : WExp R W) : (e.erase E).isWord := by
  have low (x : Arith) : x.mkLow.isWord := by unfold mkLow; split; exacts [‹_›, rfl]
  cases e
  case op => rw [erase]; unfold mkOp; split; exacts [decide_eq_true (BitVec.isLt _), rfl]
  all_goals exact low _

theorem Cond.small_guard (c : Cond R W) : ∃ l, c.demand.size = l + 1 ∧ (c.guard E).pre.Small l c.demand.copyFree := by
  induction c with
  | zero e => exact ⟨_, rfl, Guard.small_zero.mono (Nat.mul_le_mul_left _ e.size_erase) WExp.copyFree_erase⟩
  | eq x y =>
    have := x.e.size_erase (E := E); have := y.e.size_erase (E := E)
    exact ⟨_, rfl, Guard.small_eq.mono (by omega)
      fun h => (Bool.and_eq_true_iff.1 h).imp Ix.copyFree_erase Ix.copyFree_erase⟩
  | lt x y =>
    have := x.e.size_erase (E := E); have := y.e.size_erase (E := E)
    exact ⟨_, rfl, Guard.small_lt.mono (by omega) nofun⟩
  | not _ ih => exact ih

/-- The steps of a condition. -/
public theorem Cond.cost_le (c : Cond R W) (hA : A.Within T stack anc) (h : c.demand.peak ≤ T) :
    (c.guard E).cost (A.upTo c.demand.peak) c.demand.addend ≤ c.demand.work.steps T := by
  obtain ⟨l, length, small⟩ := c.small_guard (E := E)
  have := small.cost_le (hA.upTo_le h) c.demand.addend
  have := addendOps_pos c.demand.addend
  simp only [Demand.work, Work.steps_nat, Work.block_ops, Work.block_copies, length, Nat.add_mul, Nat.one_mul] at *
  unfold Guard.cost; split <;> omega

/-- The steps of the tests of a loop that is left early, and of the last jumps. -/
public theorem Cond.exitCost_le (c : Cond R W) (hA : A.Within T stack anc) (h : c.demand.peak ≤ T) (hT : T' ≤ T)
    (n : ℕ) :
    n * (c.guard E).around (A.upTo c.demand.peak) c.demand.addend false false + (2 + Prog.awt T') ≤
      (c.exitWork n).steps T := by
  have := awt_le_copyCost hT
  have := Nat.mul_le_mul_left n (le_trans (a := Guard.around _ _ _ false false) (Nat.sub_le ..)
    (c.cost_le (E := E) hA h))
  simp only [exitWork, Work.steps_nat, Nat.mul_add n, Nat.add_mul, Nat.mul_assoc] at this ⊢; omega

/-! ## Arguments -/

/-- The steps that pass the arguments of a call. -/
public theorem Actuals.setupCost_le (σ : Actuals R W Q R' W' Q') (hA : A.Within T stack anc) (h : σ.setup.peak ≤ T) :
    ((σ.slots E).block E Slot.setup).cost (A.upTo σ.setup.peak) σ.setup.addend ≤ σ.setup.work.steps T := by
  refine (((σ.slots E).small_block Slot.small_setup).mono (Nat.mul_le_mul_left _ (σ.once.size_slotsWith le_rfl))
    fun e => ?_).cost_le (hA.upTo_le h) _
  simp only [setup, LoopArgs.before, Demand.join, foldr_and, and_true, List.forall_mem_append,
    Slots.all, slots, LoopArgs.slotsWith, once, Args.toList_map] at e ⊢
  exact ⟨σ.r.forall_toList e.1.1 fun _ _ => Src.off_of_direct,
    σ.w.forall_toList e.1.2 fun _ _ => (Path.off_of_direct · _),
    σ.q.forall_toList e.2 fun _ _ => (Path.off_of_direct · _), fun _ => nofun⟩

theorem LoopArgs.steady_slots {σ : LoopArgs R W Q n R' W' Q'} (h : σ.during.copyFree) (c : Arith) :
    ∀ x ∈ (σ.slots E c).all, x.Steady := by
  have index up small : (Slot.index up small c).Steady := by unfold Slot.index; split <;> trivial
  have walk {k₀ k} (a : Walk R W n k₀ k) (l : Loc) (h : a.perRound.copyFree) : (a.erase E c l).Steady := by
    cases a; exacts [trivial, Ix.copyFree_erase h]
  simp only [during, Demand.join, foldr_and, and_true, List.forall_mem_append] at h
  have hr := σ.r.forall_toList (g := ReadArg.erase E c) (P' := Slot.Steady) h.1.1 fun _ a h => by
    cases a; exacts [trivial, walk _ _ h, walk _ _ h, index ..]
  have hw := σ.w.forall_toList (g := PlaceArg.erase E c E.W) (P' := Slot.Steady) h.1.2 fun _ a => walk a.walk _
  have hq := σ.q.forall_toList (g := WireArg.erase E c) (P' := Slot.Steady) h.2 fun _ a => walk a.walk _
  unfold slots Slots.withCounter; split <;> simp only [Slots.all, List.forall_mem_append]
  exacts [⟨hr, hw, hq, fun _ => nofun⟩, ⟨hr, hw, hq, List.forall_mem_singleton.2 (index ..)⟩]

theorem Slots.loopCost_le (σ : Slots) (h : c → ∀ x ∈ σ.all, x.Steady) {m : ℕ} (hT : T' ≤ T) (hm : σ.size ≤ m)
    (N : ℕ × ℕ) (n body : ℕ) : σ.loopCost E T' N n body ≤
      (Work.block (4 * m + 1) false N.1).steps T + n * ((Work.block (4 * m + 1) c N.2).steps T + body) := by
  have le {b : Block} (small : b.Small (2 * σ.size) (∀ x ∈ σ.all, x.Steady)) :=
    (small.mono (Nat.mul_le_mul_left 2 hm) h).cost_le hT N.2
  have once {b : Block} (h : b.length ≤ 2 * σ.size) := b.cost_le_copying hT (h.trans (Nat.mul_le_mul_left 2 hm)) N.1
  have := once (σ.small_block (E := E) Slot.small_setup).length
  have := once (σ.length_exit (E := E))
  have := le (σ.small_block (E := E) Slot.small_before)
  have := le (σ.small_block (E := E) Slot.small_after)
  have : ((σ.exit E).getD ([], .always)).2.size ≤ 1 := by cases ((σ.exit E).getD ([], .always)).2 <;> simp
  have := addendOps_pos N.1; have := addendOps_pos N.2
  simp only [loopCost, Block.cost_append, Work.steps_nat, Work.block_ops, Work.block_copies, Nat.add_mul,
    Nat.mul_assoc, Nat.one_mul] at *
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))

/-- The steps of a loop's own code, with `x` for each round of its body. -/
public theorem LoopArgs.loopCost_le (hA : A.Within T stack anc) (σ : LoopArgs R W Q n R' W' Q') (c : Sz R W n)
    (h : (σ.setup c).peak ≤ T) (x : ℕ) :
    (σ.slots E (c.e.erase E)).loopCost E (A.upTo (σ.setup c).peak) ((σ.setup c).addend, (σ.round c).addend) n x ≤
      (σ.setup c).work.steps T + n * ((σ.round c).work.steps T + x) :=
  Slots.loopCost_le _ (steady_slots · _) (hA.upTo_le h) (σ.size_slots (m := ⟨_, _, _, _⟩) c.e.size_erase) ..

/-! ## Values -/

namespace Exp

/-- A bound on the length of the code that stores the value at a place of `a` nodes. -/
@[expose, simp] public def storeSize (a : ℕ) : {k : Kind} → Exp R W k → ℕ
  | _, word e => 2 * (a + e.demand.size) + 1
  | _, idx i .. => 2 * (a + i.e.ops) + 1
  | _, nat z => 2 * (a + z.e.ops) + 1
  | _, zero _ z => 4 * (a + z.e.ops + 2) + 1

/-- The operations of the rounds that fill a buffer. -/
@[expose, simp] public def fill (a : ℕ) : {k : Kind} → Exp R W k → (ν : Numbers α R W := by exact .self) → α
  | _, zero _ z, ν => ν.size z * num (4 * (a + z.e.ops + 2) + 2)
  | _, word _, _ | _, idx .., _ | _, nat _, _ => num 0

/-- The code that stores the value at a place that asks for `a`. -/
@[expose, simp] public def storing (e : Exp R W k) (a : Demand α) (ν : Numbers α R W := by exact .self) : Demand α :=
  ⟨e.storeSize a.size, a.copyFree && (e.demand ν).copyFree, max a.peak (e.demand ν).peak,
    a.addend + (e.demand ν).addend⟩

/-- A bound on the length of the code that sets aside a variable's storage. -/
@[expose, simp] public def allocSize : {k : Kind} → Exp R W k → ℕ
  | _, zero _ z => 2 * (z.e.ops + 2)
  | _, word _ | _, idx .. | _, nat _ => 0

/-- The code that declares a variable. -/
@[expose, simp] public def declaring (e : Exp R W k) (ν : Numbers α R W := by exact .self) : Demand α :=
  { e.demand ν with size := e.allocSize + e.storeSize 3 }

/-- The operations that declare a variable. -/
@[expose, simp] public def declareWork (e : Exp R W k) : Work ℕ := e.declaring.work + .copyFree (e.fill 3)

public theorem storeCost_le (e : Exp R W k) (hT : T' ≤ T) (E' : Env) (fresh : Bool) {a : Access} {m : ℕ}
    (ha : a.size ≤ m) (off : c → a.off = .lit 0) (N : ℕ) : e.storeCost E E' fresh a T' N ≤
      (Work.block (e.storeSize m) (c && e.demand.copyFree) N + .copyFree (e.fill m)).steps T := by
  have small {x : Arith} {n} (h : x.size ≤ n) :=
    (a.small_store (td := E'.nd) (ta := E'.na) fresh x).mono (m := 2 * (m + n) + 1) (by omega)
  have copying {x : Arith} {n} (h : x.size ≤ n) := Block.cost_le_copying _ hT (small h).length N
  cases e with
  | word e =>
    exact ((small e.size_erase).mono le_rfl fun h =>
      (Bool.and_eq_true_iff.1 h).imp off fun h => ⟨WExp.copyFree_erase h, e.isWord_erase⟩).cost_le hT N
  | idx i => exact (Bool.and_false c).symm ▸ copying i.e.size_erase
  | nat z => exact (Bool.and_false c).symm ▸ copying z.e.size_erase
  | zero s z =>
    simp only [storeCost, plan, storeSize, fill, demand, Bool.and_false, Work.steps_add]
    cases a.loc
    case mem =>
      have := z.e.size_erase (E := E)
      refine (Slots.loopCost_le (c := true) _ (fun _ => List.forall_mem_singleton.2 trivial) hT
        (m := m + z.e.ops + 2) (by simp [Slots.size, Slots.all, fillSlots, Slot.size, size]; omega) ..).trans ?_
      refine Nat.add_le_add_left ?_ _
      simp only [Work.steps_nat, Work.block_ops, Work.block_copies, Work.copyFree_ops, Work.copyFree_copies,
        addendOps_one, copyRate, Bool.cond_true, Magnitude.num_nat, Nat.mul_assoc s.size, Nat.zero_mul, Nat.zero_add]
      exact Nat.mul_le_mul_left _ (by omega)
    all_goals
      refine le_add_right (Block.cost_le_copying _ hT ((small (x := .lit 0) (n := 1) le_rfl).length.trans ?_) N)
      omega

public theorem declareCost_le (e : Exp R W k) (hA : A.Within T (e.stack + stack) anc) (h : e.demand.peak ≤ T)
    (wr : Bool) : e.declareCost E A wr ≤ e.declareWork.steps T := by
  have hT := hA.push.upTo_le h
  have store := e.storeCost_le (E := E) (c := true) (m := 3) hT (e.alloc E).2 true (a := ⟨e.loc E wr, .lit 0⟩) le_rfl
    (fun _ => rfl) e.demand.addend
  cases e
  case zero z =>
    have alloc := Block.cost_le_copying ((zero _ z).alloc E).1 hT ((Access.small_bind ..).length.trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right z.e.size_erase _))) (zero _ z).demand.addend
    refine (Nat.add_le_add alloc store).trans_eq ?_
    simp [Work.steps_nat, demand]; ring
  all_goals exact (Nat.zero_add _).trans_le (by simpa using store)

end Exp

end Crypto.Lang
