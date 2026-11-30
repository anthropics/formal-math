/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Digits
public import Crypto.Circuit.Words
import Crypto.Util.ByRecursor

/-! # Word expressions as circuits

Operations with a literal or classical operand and complements get cheaper circuits than the general ones. -/

namespace Crypto.Lang

variable {R : Ctx} {Q : List Shape}

namespace QNat

variable (a b : QNat R Q)

/-- An operation on two numbers. -/
@[expose] public def op : Bitwise → QNat R Q
  | .and => a.and b
  | .or => a.or b
  | .xor => a.xor b

/-- A classical word, as a literal if it is one. -/
@[expose] public def ofWord : WExp R [] → QNat R Q
  | .get (.word c) => lit c
  | e => cl e

/-- And with a classical word, or with its complement. -/
@[expose] public def mask (neg : Bool) : WExp R [] → QNat R Q
  | .get (.word c) => a.andLit (if neg then ~~~c else c)
  | e => a.andWord (if neg then .op .xor e (.lit (.allOnes _)) else e)

/-- An operation with a classical operand. -/
@[expose] public def opWord (e : WExp R []) : Bitwise → QNat R Q
  | .and => a.mask false e
  | .or => (a.mask true e).xor (ofWord e)
  | .xor => a.xor (ofWord e)

variable {a b} {r : R.Val} {q : Basis Q} {x y : Word}

theorem val_op (hx : a.val r q = x.toNat) (hy : b.val r q = y.toNat) (f : Bitwise) :
    (a.op b f).val r q = (f.op.eval x y).toNat := by
  cases f <;> simp [op, Op.eval, *]

theorem val_ofWord (e : WExp R []) : (ofWord e).val r q = (e.eval r .nil).toNat := by
  unfold ofWord; split; exacts [val_lit .., rfl]

theorem val_mask (neg : Bool) (e : WExp R []) :
    (a.mask neg e).val r q = a.val r q &&& (if neg then ~~~e.eval r .nil else e.eval r .nil).toNat := by
  unfold mask; split <;> cases neg <;> simp [Op.eval, -BitVec.toNat_not]

theorem val_opWord (hx : a.val r q = x.toNat) (e : WExp R []) (f : Bitwise) :
    (a.opWord e f).val r q = (f.op.eval x (e.eval r .nil)).toNat := by
  have or_eq (y : Word) : x ||| y = (x &&& ~~~y) ^^^ y := by
    ext j; simp only [BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
    cases x[j] <;> cases y[j] <;> rfl
  cases f <;> simp [opWord, Op.eval, val_mask, val_ofWord, or_eq, hx, -BitVec.toNat_not]

end QNat

namespace QExp

by_recursor
/-- The classical expression that it is, if any. -/
@[expose] public def cl? : QExp R Q → Option (WExp R [])
  | cl e => some e
  | _ => none

/-- It is the literal with all bits set. -/
@[expose] public def isOnes : QExp R Q → Bool
  | cl (.get (.word c)) => c = .allOnes _
  | _ => false

by_recursor
/-- The value as a computed number, and its complement if it is written as one. -/
@[expose] public def nums : QExp R Q → QNat R Q × Option (QNat R Q)
  | cl e => (.ofWord e, none)
  | wire p => (.wire p, none)
  | op f x y => (match x.cl?, y.cl? with
    | _, some e => x.nums.1.opWord e f
    | some e, none => y.nums.1.opWord e f
    | none, none => match f, x.nums.2, y.nums.2 with
      | .and, some u, _ => u.andNot y.nums.1
      | .and, none, some u => u.andNot x.nums.1
      | f, _, _ => x.nums.1.op y.nums.1 f, if f = .xor ∧ y.isOnes then some x.nums.1 else none)

variable (e : QExp R Q)

/-- The value as a computed number. -/
public abbrev num : QNat R Q := e.nums.1

theorem val_nums (r : R.Val) (q : Basis Q) :
    e.nums.1.val r q = (e.eval r q).toNat ∧ ∀ u ∈ e.nums.2, u.val r q = (~~~e.eval r q).toNat := by
  have cl {x : QExp R Q} {e} (h : x.cl? = some e) : x.eval r q = e.eval r .nil := by
    cases x <;> cases h; rfl
  have not (x y : Word) : y.toNat ^^^ ((~~~x).toNat &&& y.toNat) = (x &&& y).toNat := by
    rw [← BitVec.toNat_and, ← BitVec.toNat_xor]; congr 1; ext j; simp; cases x[j] <;> simp
  induction e with
  | cl e => exact ⟨QNat.val_ofWord e, nofun⟩
  | wire p => exact ⟨rfl, nofun⟩
  | op f x y ih ih' =>
    rw [nums, eval]
    refine ⟨?_, fun u hu => ?_⟩
    · dsimp only; split
      · rw [cl ‹y.cl? = _›]; exact QNat.val_opWord ih.1 ..
      · rw [cl ‹x.cl? = _›]; exact (QNat.val_opWord ih'.1 ..).trans (congrArg _ (f.eval_comm ..))
      · split
        · rename_i h; rw [QNat.val_andNot, ih.2 _ h, ih'.1, not]; rfl
        · rename_i h; rw [QNat.val_andNot, ih'.2 _ h, ih.1, not, BitVec.and_comm]; rfl
        · exact QNat.val_op ih.1 ih'.1 _
    · obtain ⟨⟨rfl, h⟩, rfl⟩ : (f = .xor ∧ y.isOnes) ∧ x.nums.1 = u := by simpa using hu
      unfold isOnes at h; split at h <;> simp_all [Op.eval]

/-- The value. -/
@[expose] public def value : Fn R Q .qword fun r q => ofBV _ (e.eval r q) :=
  (e.num.fn 0 _).cast fun r q => funext fun _ => by simp [(e.val_nums r q).1, BitVec.testBit_toNat]

/-- Whether the value is not zero. -/
@[expose] public def test : Fn R Q .one fun r q => decide (e.eval r q ≠ 0) :=
  e.num.nonzero.cast fun r q => by simp [(e.val_nums r q).1, ← BitVec.toNat_inj]

end QExp

end Crypto.Lang
