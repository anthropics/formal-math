/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.LenExpr
import CryptoMeta.IndexBound

/-! # Values, registers and bounds of arithmetic expressions -/

namespace Crypto.Asm

open Prog (Store)

variable {T T' N N' td ta td' ta' v v' : ℕ} {c : Bool} {C D : Store} {e x y : Arith}

namespace Arith

public theorem eval_congr (h : e.Below td ta) (hC : Agree (temps td ta) C D) : e.eval D = e.eval C := by
  induction e with
  | reg r => exact congrArg _ (hC.regs r h.not_ge)
  | areg r => exact hC.aregs r h.not_ge
  | ld a ih => simp only [eval, ih h, hC.mem _ id]
  | _ => simp_all [eval, Below]

public theorem Bounded.congr (hb : e.Bounded T C) (h : e.Below td ta) (hC : Agree (temps td ta) C D) :
    e.Bounded T D := by
  induction e with
  | areg r => simpa only [Bounded, hC.aregs r h.not_ge] using hb
  | add | mul => simp_all [Bounded, Below, eval_congr h.1 hC, eval_congr h.2 hC]
  | nextPow2 x => simp_all [Bounded, Below, eval_congr (e := x) h hC]
  | _ => simp_all [Bounded, Below]

public theorem Below.mono (h : e.Below td ta) (hd : td ≤ td') (ha : ta ≤ ta') : e.Below td' ta' := by
  induction e <;> simp_all [Below] <;> index_bound

public theorem Bounded.mono (h : e.Bounded T C) (hT : T ≤ T') : e.Bounded T' C := by
  induction e <;> simp_all [Bounded, Cheap] <;> index_bound

public theorem Bounded.cheap (h : e.Bounded T C) : Cheap T (e.eval C) := by
  induction e with
  | lit | areg => exact h
  | reg | ld | op => exact .inr (BitVec.isLt _)
  | add | mul => exact h.2.2
  | sub _ _ ih => exact (ih h.1).of_le (Nat.sub_le ..)
  | low => exact .inr (Nat.mod_lt _ (by decide))
  | div _ _ ih => exact (ih h.1).of_le (Nat.div_le_self ..)
  | log2 _ ih => exact (ih h).of_le (Nat.log2_le_self _)
  | nextPow2 => exact h.2

public theorem eval_lt_of_isWord (h : e.isWord) : e.eval C < 2 ^ wordBits := by
  cases e with
  | lit => exact of_decide_eq_true h
  | reg | ld | op => exact BitVec.isLt _
  | low => exact Nat.mod_lt _ (by decide)
  | _ => cases h

@[simp] public theorem eval_ofAOp (b : AOp) : (ofAOp b).eval C = b.eval C.aregs := by cases b <;> rfl

@[simp] public theorem eval_mkAdd : (x.mkAdd y).eval C = x.eval C + y.eval C := by
  unfold mkAdd; split <;> simp [eval, Nat.add_assoc]

@[simp] public theorem eval_mkMul : (x.mkMul y).eval C = x.eval C * y.eval C := by
  unfold mkMul; split <;> simp [eval]

@[simp] public theorem eval_mkSub : (x.mkSub y).eval C = x.eval C - y.eval C := by
  unfold mkSub; split <;> simp [eval]

@[simp] public theorem eval_mkDiv (k : ℕ) : (x.mkDiv k).eval C = x.eval C / k := by
  unfold mkDiv; split; · rfl
  split; swap; · rfl
  next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp [eval, Op.eval, Nat.mod_eq_of_lt h.2, Nat.mod_eq_of_lt (eval_lt_of_isWord h.1)]

/-! ## Operands of address arithmetic -/

theorem addend_congr (h : e.Below td ta) (hC : Agree (temps td ta) C D) (c : Bool) :
    e.addend D c = e.addend C c := by
  have := eval_congr h hC
  induction e generalizing c with
  | lit | reg | areg => simp only [addend, this]
  | ld x ih | low x ih | div x _ ih | log2 x ih | nextPow2 x ih =>
    simp only [addend, this, eval_congr (e := x) h hC, ih h]
  | op _ _ _ ih ih' | add _ _ ih ih' | mul _ _ ih ih' | sub _ _ ih ih' =>
    simp only [addend, this, eval_congr h.1 hC, eval_congr h.2 hC, ih h.1, ih' h.2]

public theorem addend_le_true (e : Arith) (c : Bool) : e.addend C c ≤ e.addend C true := by
  cases c; swap; · rfl
  induction e <;> simp only [addend, Bool.cond_true, Bool.cond_false] <;> index_bound

theorem addend_false_le (e : Arith) (c : Bool) : e.addend C false ≤ e.addend C c := by
  cases c; exacts [le_rfl, e.addend_le_true _]

public theorem eval_le_addend (e : Arith) : e.eval C ≤ e.addend C true := by
  induction e with
  | div x k => have := (x.eval C).div_le_self k; simp only [addend, eval]; index_bound
  | log2 _ ih => exact (Nat.log2_le_self _).trans ih
  | lit | reg | areg => rfl
  | _ => simp only [addend, eval, Bool.cond_true]; index_bound

/-! ## Expressions that can be evaluated -/

/-- The values handled are cheap at `T` and the operands of address arithmetic are at most `N`. -/
public structure CheapAt (e : Arith) (T N : ℕ) (c : Bool) (C : Store) : Prop where
  bounded : e.Bounded T C
  addend : e.addend C c ≤ N

public theorem CheapAt.congr (hb : e.CheapAt T N c C) (h : e.Below td ta) (hC : Agree (temps td ta) C D) :
    e.CheapAt T N c D :=
  ⟨hb.1.congr h hC, addend_congr h hC c ▸ hb.2⟩

public theorem CheapAt.of_true (hb : e.CheapAt T N true C) : e.CheapAt T N c C :=
  ⟨hb.1, (e.addend_le_true c).trans hb.2⟩

public theorem CheapAt.weaken (hb : e.CheapAt T N c C) : e.CheapAt T N false C :=
  ⟨hb.1, (e.addend_false_le c).trans hb.2⟩

/-- It reads registers below `td`, `ta`, stays within `T`, `N` and has the value `v`; `c`: the value is itself an
operand of address arithmetic. -/
public structure Evaluates (e : Arith) (td ta T N : ℕ) (c : Bool) (C : Store) (v : ℕ) : Prop
    extends e.CheapAt T N c C where
  below : e.Below td ta
  eval : e.eval C = v

namespace Evaluates

section
variable (h : Evaluates e td ta T N c C v)
include h

public theorem mono (hd : td ≤ td' := by rfl) (ha : ta ≤ ta' := by rfl) (hT : T ≤ T' := by rfl)
    (hN : N ≤ N' := by rfl) : Evaluates e td' ta' T' N' c C v :=
  ⟨⟨h.bounded.mono hT, h.addend.trans hN⟩, h.below.mono hd ha, h.eval⟩

public theorem congr (hD : Agree (temps td ta) C D) : Evaluates e td ta T N c D v :=
  ⟨h.toCheapAt.congr h.below hD, h.below, (eval_congr h.below hD).trans h.eval⟩

public theorem cast (hv : v = v') : Evaluates e td ta T N c C v' := hv ▸ h

public theorem weaken : Evaluates e td ta T N false C v := ⟨h.toCheapAt.weaken, h.below, h.eval⟩

public theorem cheap : Cheap T v := h.eval ▸ h.bounded.cheap

end

public theorem of_true (h : Evaluates e td ta T N true C v) : Evaluates e td ta T N c C v :=
  ⟨h.toCheapAt.of_true, h.below, h.eval⟩

public theorem le (h : Evaluates e td ta T N true C v) : v ≤ N := h.eval ▸ e.eval_le_addend.trans h.addend

theorem cond_le (h : c → v ≤ N) : (bif c then v else 0) ≤ N := by cases c; exacts [Nat.zero_le _, h rfl]

public theorem lit (h : Cheap T v) (hN : c → v ≤ N := by exact nofun) : Evaluates (lit v) td ta T N c C v :=
  ⟨⟨h, cond_le hN⟩, trivial, rfl⟩

public theorem zero : Evaluates (.lit 0) td ta T N c C 0 := lit (.inl (Nat.zero_le _)) fun _ => Nat.zero_le _

public theorem reg {r : ℕ} (h : r < td) (hN : c → (C.regs r).toNat ≤ N := by exact nofun) :
    Evaluates (reg r) td ta T N c C (C.regs r).toNat :=
  ⟨⟨trivial, cond_le hN⟩, h, rfl⟩

public theorem areg {r : ℕ} (h : r < ta) (cheap : Cheap T (C.aregs r)) (hN : c → C.aregs r ≤ N := by exact nofun) :
    Evaluates (areg r) td ta T N c C (C.aregs r) :=
  ⟨⟨cheap, cond_le hN⟩, h, rfl⟩

public theorem ld (h : Evaluates e td ta T N false C v) (hN : c → (C.mem v).toNat ≤ N := by exact nofun) :
    Evaluates (ld e) td ta T N c C (C.mem v).toNat := by
  obtain rfl := h.eval
  exact ⟨⟨h.bounded, max_le (cond_le hN) h.addend⟩, h.below, rfl⟩

/-! The constructors that fold literals. -/

public theorem add (h : Evaluates x td ta T N c C v) (h' : Evaluates y td ta T N' true C v')
    (cheap : Cheap T (v + v')) : Evaluates (x.mkAdd y) td ta T (N + N') c C (v + v') := by
  obtain ⟨⟨bx, ax⟩, rx, rfl⟩ := h
  obtain ⟨⟨by', ay⟩, ry, rfl⟩ := h'
  refine ⟨⟨?_, le_trans ?_ (Nat.add_le_add ax ay)⟩, ?_, eval_mkAdd⟩ <;> clear ax ay <;> unfold mkAdd
  · split <;> simp_all [Bounded, Cheap, Arith.eval, Nat.add_assoc]; index_bound
  · have := y.addend_le_true (C := C) c
    split <;> cases c <;> simp only [Arith.addend, Arith.eval, Bool.cond_true, Bool.cond_false] at * <;> index_bound
  · split <;> simp_all [Below]

public theorem mul (h : Evaluates x td ta T N true C v) (h' : Evaluates y td ta T N true C v')
    (cheap : Cheap T (v * v')) (hN : v * v' ≤ N) : Evaluates (x.mkMul y) td ta T N c C (v * v') := by
  obtain ⟨⟨bx, ax⟩, rx, rfl⟩ := h
  obtain ⟨⟨by', ay⟩, ry, rfl⟩ := h'
  refine of_true ⟨⟨?_, ?_⟩, ?_, eval_mkMul⟩ <;> unfold mkMul <;> split <;>
    simp_all [Bounded, Below, Arith.eval, Arith.addend]

public theorem sub (h : Evaluates x td ta T N c C v) (h' : Evaluates y td ta T N true C v') :
    Evaluates (x.mkSub y) td ta T N c C (v - v') := by
  obtain ⟨⟨bx, ax⟩, rx, rfl⟩ := h
  obtain ⟨⟨by', ay⟩, ry, rfl⟩ := h'
  refine ⟨⟨?_, ?_⟩, ?_, eval_mkSub⟩ <;> unfold mkSub <;> split
  exacts [bx.of_le (Nat.sub_le ..), bx, ⟨bx, by'⟩, cond_le fun e => by subst e; exact (Nat.sub_le ..).trans ax, ax,
    max_le ax ay, trivial, rx, ⟨rx, ry⟩]

public theorem op (f : Op) (h : Evaluates x td ta T N false C v) (h' : Evaluates y td ta T N false C v')
    (hN : c → (f.eval (.ofNat _ v) (.ofNat _ v')).toNat ≤ N := by exact nofun) :
    Evaluates (mkOp f x y) td ta T N c C (f.eval (.ofNat _ v) (.ofNat _ v')).toNat := by
  obtain rfl := h.eval
  obtain rfl := h'.eval
  unfold mkOp; split
  exacts [lit (.inr (BitVec.isLt _)) hN,
    ⟨⟨⟨h.bounded, h'.bounded⟩, max_le (cond_le hN) (max_le h.addend h'.addend)⟩, ⟨h.below, h'.below⟩, rfl⟩]

public theorem low (h : Evaluates e td ta T N false C v) (hN : c → v % 2 ^ wordBits ≤ N := by exact nofun) :
    Evaluates e.mkLow td ta T N c C (v % 2 ^ wordBits) := by
  obtain rfl := h.eval
  unfold mkLow; split
  · next word =>
    rw [Nat.mod_eq_of_lt (eval_lt_of_isWord word)] at hN ⊢
    refine ⟨⟨h.bounded, ?_⟩, h.below, rfl⟩
    have := h.addend; have := cond_le hN
    cases e <;> first | contradiction | (simp only [Arith.addend, Bool.cond_false] at *; index_bound)
  · exact ⟨⟨h.bounded, max_le (cond_le hN) h.addend⟩, h.below, rfl⟩

public theorem div {k : ℕ} (h : Evaluates e td ta T N true C v) (cheap : Cheap T k) (hN : k ≤ N) :
    Evaluates (e.mkDiv k) td ta T N c C (v / k) := by
  have le := (v.div_le_self k).trans h.le
  have val : (e.mkDiv k).eval C = v / k := h.eval ▸ eval_mkDiv k
  revert val; unfold mkDiv; split
  · rintro -
    obtain rfl := h.eval
    exact lit (h.cheap.of_le (Nat.div_le_self ..)) fun _ => le
  split <;> intro val
  exacts [⟨⟨⟨h.bounded, cheap⟩, max_le (cond_le fun _ => val ▸ le) (max_le h.weaken.addend (Nat.zero_le _))⟩,
    ⟨h.below, trivial⟩, val⟩, ⟨⟨⟨h.bounded, cheap⟩, max_le hN h.addend⟩, h.below, val⟩]

public theorem log2 (h : Evaluates e td ta T N true C v) : Evaluates e.mkLog2 td ta T N c C v.log2 := by
  obtain rfl := h.eval
  unfold mkLog2; split
  exacts [lit (h.cheap.of_le (Nat.log2_le_self _)) fun _ => (Nat.log2_le_self _).trans h.le,
    ⟨⟨h.bounded, h.addend⟩, h.below, rfl⟩]

public theorem nextPow2 (h : Evaluates e td ta T N true C v) (cheap : Cheap T (Crypto.nextPow2 v))
    (hN : Crypto.nextPow2 v ≤ N) : Evaluates e.mkNextPow2 td ta T N c C (Crypto.nextPow2 v) := by
  obtain rfl := h.eval
  unfold mkNextPow2; split
  exacts [lit cheap fun _ => hN, ⟨⟨⟨h.bounded, cheap⟩, max_le hN h.addend⟩, h.below, rfl⟩]

end Evaluates

end Arith

end Crypto.Asm

/-! ## Length expressions -/

namespace Crypto.LenExpr

open Asm
open Prog (Store)

variable {n N T td ta : ℕ} {C : Store} {x : Arith}

/-- The level is looked at only if it is among the values handled. -/
public theorem evaluates_arith (e : LenExpr) (hx : n ≤ T → x.Evaluates td ta T N true C n) (hN : n ≤ N)
    (hT : e.reach n ≤ T) {c : Bool} : (e.arith x).Evaluates td ta T (e.peak N) c C (e.eval n) := by
  have val (e : LenExpr) : e.eval n ≤ e.peak N := (e.eval_le_peak n).trans (e.peak_mono hN)
  refine .of_true ?_
  induction e <;> simp only [reach, max_le_iff] at hT
  case const => exact .lit (.inl hT) fun _ => le_rfl
  case var => exact hx hT
  case add ha hb => exact (ha hT.2.1).add (hb hT.2.2) (.inl hT.1)
  case mul a b ha hb =>
    exact ((ha hT.2.1).mono (hN := by simp [peak])).mul ((hb hT.2.2).mono (hN := by simp [peak])) (.inl hT.1)
      (val (mul a b))
  case sub ha hb => exact ((ha hT.1).mono (hN := le_max_left ..)).sub ((hb hT.2).mono (hN := le_max_right ..))
  case div ha => exact ((ha hT.1).mono (hN := le_max_left ..)).div (.inl hT.2) (le_max_right ..)
  case log2 ha => exact (ha hT).log2
  case nextPow2 a ha => exact ((ha hT.2).mono (hN := by simp [peak]; omega)).nextPow2 (.inl hT.1) (val (nextPow2 a))
  case pow a k ha =>
    induction k with
    | zero => exact .lit (.inr (by decide)) fun _ => le_max_left ..
    | succ k ih =>
      have grows (m : ℕ) : max m 1 ^ k ≤ max m 1 ^ (k + 1) := Nat.pow_le_pow_right (le_max_right _ 1) k.le_succ
      exact ((ih ⟨(grows _).trans hT.1, hT.2⟩).mono (hN := max_le_max_right _ (grows _))).mul
        ((ha hT.2).mono (hN := le_max_right ..)) (.inl ((Nat.pow_le_pow_left (le_max_left ..) (k + 1)).trans hT.1))
        (val (pow a (k + 1)))

/-- The level is in address register 1. -/
public theorem evaluates_level (e : LenExpr) (hn : C.aregs 1 = n) (ht : 1 < ta) (hT : e.reach n ≤ T) {c : Bool} :
    (e.arith (.areg 1)).Evaluates td ta T (e.peak n) c C (e.eval n) :=
  e.evaluates_arith (fun h => hn ▸ .areg ht (.inl (hn ▸ h)) fun _ => le_rfl) le_rfl hT

end Crypto.LenExpr
