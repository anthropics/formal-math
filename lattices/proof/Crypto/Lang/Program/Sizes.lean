/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Program.Reduction
public import Crypto.Asm.Within
import Crypto.Asm.Small

/-! # The text that computes the sizes

A power `a ^ k` in a layout is written out as `k` products. `LenExpr.weight` bounds this text by a formula, so that a
constant that pays for the text of a host is computed without writing the text out. -/

public section

namespace Crypto.Asm

open Code

variable {Ω Ξ : Type}

/-! ## Routines -/

/-- What a literal address adds to the overhead, at most. -/
private def AOp.price : AOp → ℕ
  | .reg _ => 0
  | .lit v => if v < maxWord then 4 else 8 + v

private theorem AOp.price_lit {v T : ℕ} (h : v ≤ T) : price (.lit v) ≤ 8 + T := by
  simp only [price]
  split <;> omega

private theorem AOp.length_pool (b : AOp) : 2 * b.pool.length ≤ b.price := by
  rcases b with _ | v
  · exact le_rfl
  have one : (AOp.pool (.lit v)).addr.toList.Subperm [v] :=
    (NatSet.nodup_toList _).subperm fun u hu => by simpa using NatSet.mem_single.1 hu
  have address (f : ℕ → ℕ) : ((AOp.pool (.lit v)).addr.toList.map f).sum ≤ f v := by
    obtain ⟨l, perm, sub⟩ := one
    simpa [(perm.map f).sum_eq] using (sub.map f).sum_le_sum fun _ _ => Nat.zero_le _
  replace address := address fun v => 1 + v / maxWord
  have words (l : List ℕ) (hl : v ∈ l ∧ (¬v < maxWord → v % maxWord ∈ l ∧ maxWord ∈ l)) :
      (AOp.pool (.lit v)).words.toList.length ≤ l.length :=
    NatSet.length_toList_le fun u hu => by
      simp only [NatSet.mem_toList, Pool.mem_words_iff, AOp.pool, NatSet.mem_single, NatSet.notMem_empty] at hu
      grind
  simp only [Pool.length, price]
  split_ifs with short
  · have := words [v] (by simp [short])
    rw [Nat.div_eq_of_lt short] at address
    simp only [List.length_singleton] at this
    omega
  · have := words [v, v % maxWord, maxWord] (by simp)
    simp only [List.length_cons, List.length_nil, maxWord] at *
    omega

private theorem DOp.length_pool (x : DOp) : x.pool.length ≤ 1 := by
  rcases x with _ | w
  · exact Nat.zero_le _
  · exact NatSet.length_toList_le (l := [w.toNat]) fun u hu => by simpa [Pool.mem_words_iff, DOp.pool] using hu

/-- The overhead, at most, counted instruction by instruction. -/
private def Code.price : {r : Role} → Code Ω Ξ r → ℕ
  | _, .skip => 0
  | _, .atom (.aget _ b) | _, .atom (.acopy _ b) | _, .atom (.ld _ b) | _, .atom (.st b _) => 3 + b.price
  | _, .atom (.ald _ b c) => 1 + b.price + c.price
  | _, .atom _ => 5
  | _, .seq c d => c.price + d.price
  | _, .loop (.eq a b) c .always => 2 + a.price + b.price + c.price
  | _, .loop (.zero _) c .always => 2 + c.price
  | _, c => c.length + 2 * c.pool.length

private theorem Code.overhead_le_price {r : Role} (c : Code Ω Ξ r) : c.length + 2 * c.pool.length ≤ c.price := by
  have union := Pool.length_union_le
  have empty : (∅ : Pool).length = 0 := rfl
  fun_induction price c
  case case7 u _ _ _ _ _ =>
    cases u <;> simp only [length, pool, Atom.pool] <;> grind [DOp.length_pool]
  case case11 => exact le_rfl
  all_goals simp only [length, pool, Atom.pool, Test.pool, Test.size] at *
  all_goals grind [AOp.length_pool, DOp.length_pool]

/-- The addresses that a routine is given. -/
private def Macro.given : Macro → ℕ
  | .atom u => (Code.atom (Ω := Empty) (Ξ := Empty) u).price
  | .addA _ b .. | .subA _ b .. | .log2A _ b .. | .nextPow2A _ b .. => b.price
  | .mulAddD .. => 0
  | .mulAddA _ b c .. => b.price + c.price
  | .divA _ b k .. => b.price + 2 * k

private theorem Macro.overhead_le (m : Macro) : m.body.overhead ≤ 700 + 3 * m.given := by
  have words (u : DOp → Atom) (hu : ∀ x, (Code.atom (Ω := Empty) (Ξ := Empty) (u x)).price = 5) (n) :
      (inWords u n).price = 5 * (n / maxWord + 1) := by
    unfold inWords
    induction n / maxWord <;> simp [Nat.repeat, price, *]
    omega
  have register (r) : AOp.price (.reg r) = 0 := rfl
  have zero : AOp.price (.lit 0) = 4 := rfl
  refine (overhead_le_price _).trans ?_
  cases m
  case divA a b k td ta =>
    have less (r n) (hn : n ≤ k * stride k) :
        (orInWords (.asub r) (sub r (.lit n) td (ta + 2)) (.lit n)).price ≤ 51 + 2 * k := by
      have small : n ≤ maxWord ∨ n ≤ k := by
        have := Nat.mul_div_le (2 ^ 64 - 1) k
        simp only [stride, mul_max, maxWord] at hn ⊢
        omega
      rw [orInWords]
      split
      · rw [words _ fun _ => rfl]
        simp only [maxWord] at *
        omega
      · have := AOp.price_lit (show n ≤ k by simp only [maxWord, shortLit] at *; omega)
        simp only [sub, timesHigh, addBase, price, register]
        omega
    have ahead := less (ta + 1) _ (Nat.sub_le _ 1)
    have both := And.intro (less (ta + 1) _ le_rfl) (less ta _ le_rfl)
    simp only [body, div, price, given, register, zero]
    split <;> simp only [price, register] <;> omega
  case addA a b _ _ | subA a b _ _ =>
    cases b <;> simp only [body, orInWords] <;> (try split)
    all_goals first
      | (rw [words _ fun _ => rfl, maxWord]; simp only [shortLit] at *; omega)
      | (simp only [add, sub, timesHigh, addBase, price, given, register]; omega)
  all_goals simp [body, timesHigh, addBase, mulAddWords, mulAdd, addShifted, log2, nextPow2, topWord, logWord, price,
    given, register, zero]
  all_goals omega

/-! ## Straight-line code -/

/-- No routine of the block is given an address above `T`. -/
private structure Block.Low (b : Block) (T : ℕ) : Prop where
  all : ∀ m ∈ b, Macro.given m ≤ 16 + 3 * T

private theorem Block.Low.nil {T : ℕ} : Low [] T := ⟨fun _ h => absurd h List.not_mem_nil⟩

private theorem Block.Low.append {b c : Block} {T : ℕ} (hb : b.Low T) (hc : c.Low T) : (b ++ c).Low T :=
  ⟨List.forall_mem_append.2 ⟨hb.all, hc.all⟩⟩

private theorem Block.Low.overhead_le {b : Block} {T : ℕ} (h : b.Low T) (c : Code Ω Ξ) :
    (b.andThen c).overhead ≤ b.length * (748 + 9 * T) + c.overhead := by
  induction b with
  | nil => simp [andThen]
  | cons m b ih =>
    have first : (m.code (Ω := Ω) (Ξ := Ξ)).overhead ≤ _ := (overhead_mapNames ..).trans_le m.overhead_le
    have low := h.all m (.head _)
    have rest := ih ⟨fun m hm => h.all m (.tail _ hm)⟩
    refine (overhead_seq_le m.code (Block.andThen b c)).trans ?_
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem Block.le_overhead (b : Block) (c : Code Ω Ξ) : c.overhead ≤ (b.andThen c).overhead := by
  induction b with
  | nil => rfl
  | cons m b ih =>
    refine ih.trans ?_
    exact Nat.add_le_add (Nat.le_add_left ..) (Nat.mul_le_mul_left 2 (Pool.length_mono Pool.subset_union_right))

namespace Arith

/-- The number of operations and the sum of the literals. -/
private def weight : Arith → ℕ
  | lit n => n + 1
  | reg _ | areg _ => 1
  | ld x | low x | log2 x | nextPow2 x => x.weight + 1
  | div x k => x.weight + k + 1
  | op _ x y | add x y | mul x y | sub x y => x.weight + y.weight + 1

private theorem size_le_weight (e : Arith) : e.size ≤ e.weight := by
  induction e <;> simp only [size, weight] <;> omega

private theorem weight_mkAdd (x y : Arith) : (x.mkAdd y).weight ≤ x.weight + y.weight + 1 := by
  unfold mkAdd
  grind [weight]

private theorem mkAdd_ne_lit {x y : Arith} (h : (∀ v, x ≠ lit v) ∨ ∀ v, y ≠ lit v) (v) : x.mkAdd y ≠ lit v := by
  unfold mkAdd
  grind

variable {T : ℕ} {g : Gen} {e : Arith}

/-- The three ways to compute an expression. -/
private def Gen.Low (g : Gen) (T : ℕ) : Prop :=
  ∀ a td ta, (g.toD a td ta).Low T ∧ (g.toA a td ta).Low T ∧ (g.addTo a td ta).Low T

private theorem Gen.Low.opnd (h : g.Low T) (td ta) : (g.opnd td ta e).1.Low T := by
  unfold Gen.opnd wordOperand
  split
  exacts [.nil, .nil, (h ..).1]

private theorem Gen.Low.addr (h : g.Low T) (he : e.weight ≤ T) (td ta) :
    (g.addr td ta e).1.Low T ∧ (g.addr td ta e).2.price ≤ 8 + T := by
  unfold Gen.addr
  split
  · exact ⟨.nil, AOp.price_lit (Nat.le_of_succ_le he)⟩
  · exact ⟨.nil, Nat.zero_le _⟩
  · exact ⟨(h ..).2.1, Nat.zero_le _⟩

private theorem low_gen (he : e.weight ≤ T) : e.gen.Low T := by
  have one {m : Macro} (h : m.given ≤ 16 + 3 * T) : Block.Low [m] T := ⟨List.forall_mem_singleton.2 h⟩
  have plain {m : Macro} (h : m.given ≤ 5 := by exact Nat.le_of_ble_eq_true rfl) : Block.Low [m] T := one (by omega)
  have word {e toD} (h : ∀ d td ta, Block.Low (toD d td ta) T) : (Gen.ofWord e toD).Low T := fun a td ta =>
    have operand := Gen.Low.opnd (g := ⟨toD, toD, toD⟩) (e := e) (fun _ _ _ => ⟨h .., h .., h ..⟩) td ta
    ⟨h .., .append operand plain, .append operand plain⟩
  have address {toA} (h : ∀ a td ta, Block.Low (toA a td ta) T) : (Gen.ofAddr toA).Low T := fun a td ta =>
    ⟨.append (h ..) plain, h .., .append (h ..) plain⟩
  have routine {x : Arith} {m} (h : x.gen.Low T) (hx : x.weight ≤ T)
      (hm : ∀ a b td ta, Macro.given (m a b td ta) ≤ b.price + 2 * T) : (x.gen.ofMacro x m).Low T :=
    address fun a td ta => .append (h.addr hx ..).1 (one ((hm ..).trans (by have := (h.addr hx td ta).2; omega)))
  have binop {f x y gx gy} (hx : Gen.Low gx T) (hy : Gen.Low gy T) (d td ta) : (binop f x y gx gy d td ta).Low T :=
    .append (.append (hx.opnd ..) (hy.opnd ..)) plain
  induction e <;> simp only [weight] at he
  case lit n =>
    have price := AOp.price_lit (Nat.le_of_succ_le he)
    unfold gen
    split
    · exact word fun _ _ _ => plain
    · exact fun _ _ _ => ⟨plain, one ((Nat.add_le_add_left price 3).trans (by omega)), one (price.trans (by omega))⟩
  case reg => exact word fun _ _ _ => by split; exacts [.nil, plain]
  case areg => exact fun _ _ _ => ⟨plain, plain, plain⟩
  case ld x ih =>
    refine word fun d td ta => ?_
    have ⟨first, price⟩ := (ih (by omega)).addr (e := x) (by omega) td ta
    exact .append first (one ((Nat.add_le_add_left price 3).trans (by omega)))
  case op hx hy => exact word (binop (hx (by omega)) (hy (by omega)))
  case low ih => exact word fun _ _ _ => (ih (by omega) ..).1
  case add hx hy =>
    replace hx := hx (by omega)
    replace hy := hy (by omega)
    refine fun a td ta => ⟨binop hx hy .., ?_, .append (hx ..).2.2 (hy ..).2.2⟩
    simp only [gen]
    split
    exacts [.append (hy ..).2.1 (hx ..).2.2, .append (hx ..).2.1 (hy ..).2.2]
  case mul x y hx hy =>
    have product (a td ta) : (mulAdd x y x.gen y.gen a td ta).Low T := by
      have ⟨left, hb⟩ := (hx (by omega)).addr (e := x) (by omega) td ta
      have ⟨right, hc⟩ := (hy (by omega)).addr (e := y) (by omega) td (ta + 1)
      unfold mulAdd
      split
      · exact .append (.append ((hx (by omega)).opnd ..) ((hy (by omega)).opnd ..)) plain
      · exact .append (.append left right) (one ((Nat.add_le_add hb hc).trans (by omega)))
    exact fun a td ta => ⟨binop (hx (by omega)) (hy (by omega)) .., .append (b := [_]) plain (product ..), product ..⟩
  case sub x y hx hy =>
    refine address fun a td ta => .append (hx (by omega) ..).2.1 ?_
    have ⟨first, price⟩ := (hy (by omega)).addr (e := y) (by omega) td ta
    unfold Gen.subFrom
    split
    exacts [.append ((hy (by omega)).opnd ..) plain, .append first (one (price.trans (by omega)))]
  case div x k ih =>
    rw [gen]
    split
    · exact address fun _ _ _ => plain
    · exact routine (ih (by omega)) (by omega) fun _ _ _ _ =>
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 (by omega)) _
  case log2 ih | nextPow2 ih => exact routine (ih (by omega)) (by omega) fun _ _ _ _ => Nat.le_add_right ..

end Arith

end Crypto.Asm

/-! ## Length expressions -/

namespace Crypto.LenExpr

open Asm Arith

/-- The value is computed from the level; else it stands in the text as a literal. -/
@[expose] def reads : LenExpr → Bool
  | const _ | pow _ 0 => false
  | var => true
  | add a b | mul a b | sub a b => a.reads || b.reads
  | div a _ | pow a (_ + 1) | log2 a | nextPow2 a => a.reads

/-- The literal, if it is one. -/
@[expose] def literal (e : LenExpr) : Option ℕ := if e.reads then none else some (e.eval 0)

theorem literal_const (k : ℕ) : (const k).literal = some k := rfl

theorem literal_add (a b : LenExpr) : (add a b).literal = Option.map₂ (· + ·) a.literal b.literal := by
  cases ha : a.reads <;> cases hb : b.reads <;> simp [literal, reads, eval, ha, hb]

theorem literal_mul (a b : LenExpr) : (mul a b).literal = Option.map₂ (· * ·) a.literal b.literal := by
  cases ha : a.reads <;> cases hb : b.reads <;> simp [literal, reads, eval, ha, hb]

/-- The number of operations with the powers written out, and the sum of the literals, at most. -/
@[expose] def weight : LenExpr → ℕ
  | const k => k + 1
  | var => 1
  | add a b | sub a b => a.weight + b.weight + 1
  | mul a b => if a.reads || b.reads then a.weight + b.weight + 1 else a.weight * b.weight
  | div a k => a.weight + k + 2
  | pow a k => if a.reads then k * (a.weight + 1) + 2 else a.weight ^ k + 1
  | log2 a => a.weight + 1
  | nextPow2 a => 2 * a.weight + 1

private theorem arith_spec (e : LenExpr) (r : ℕ) : (e.arith (.areg r)).weight ≤ e.weight ∧
    if e.reads then ∀ v, e.arith (.areg r) ≠ .lit v else e.arith (.areg r) = .lit (e.eval 0) := by
  have product {x y : Arith} (h : (∀ v, x ≠ .lit v) ∨ ∀ v, y ≠ .lit v) :
      (x.mkMul y).weight ≤ x.weight + y.weight + 1 ∧ ∀ v, x.mkMul y ≠ .lit v := by
    unfold mkMul
    grind [Arith.weight]
  induction e <;> simp only [arith, weight, eval]
  case const | var => simp [reads, Arith.weight]
  case pow a k ih =>
    split_ifs at ih with read
    · induction k with
      | zero => simp [reads, read, Arith.weight]
      | succ k ihk =>
        have ⟨le, ne⟩ := product (x := (pow a k).arith (.areg r)) (.inr ih.2)
        simp only [read, ↓reduceIte, reads, Nat.succ_mul] at ihk ⊢
        exact ⟨le.trans (by have := ihk.1; have := ih.1; simp only [arith]; omega), ne⟩
    · have value : (pow a k).arith (.areg r) = .lit (a.eval 0 ^ k) := by
        induction k with
        | zero => rfl
        | succ k ihk => exact (congrArg₂ mkMul ihk ih.2).trans (congrArg lit (Nat.pow_succ ..).symm)
      have closed : (pow a k).reads = false := by cases k <;> simp [reads, read]
      have base : a.eval 0 ≤ a.weight := Nat.le_of_succ_le (ih.2 ▸ ih.1 :)
      rw [arith] at value
      simpa [read, closed, value, Arith.weight] using Nat.pow_le_pow_left base k
  case mul a b ha hb =>
    by_cases read : a.reads || b.reads
    · have := product (x := a.arith (.areg r)) (y := b.arith (.areg r)) (by grind)
      grind [reads]
    · have ⟨left, right⟩ : a.arith (.areg r) = .lit (a.eval 0) ∧ b.arith (.areg r) = .lit (b.eval 0) := by grind
      have := Nat.mul_le_mul ha.1 hb.1
      simp only [left, right, Arith.weight, reads, read, mkMul] at *
      exact ⟨by simp; nlinarith, trivial⟩
  case add a b ha hb => grind [weight_mkAdd, mkAdd_ne_lit, mkAdd, reads]
  case sub a b ha hb => unfold mkSub; grind [reads, Arith.weight]
  case div a k ha =>
    have := (a.eval 0).div_le_self k
    unfold mkDiv
    grind [reads, Arith.weight]
  case log2 a ha => unfold mkLog2; grind [reads, Arith.weight, Nat.log2_le_self]
  case nextPow2 a ha =>
    have : Crypto.nextPow2 (a.eval 0) ≤ 2 * a.eval 0 + 2 := (nextPow2 (const (a.eval 0))).eval_le_peak 0
    unfold mkNextPow2
    grind [reads, Arith.weight]

end Crypto.LenExpr

/-! ## Layouts -/

namespace Crypto.Lang

open Asm

variable {n n' t T : ℕ} {b : Bool} {k k' : Kind} {Γ Γ' R R' W W' : Ctx} {a : AOp} {room room' : ℕ∞}

/-- Whether the variable lives in memory, its size if that is a literal, and whether it lies beyond the others. -/
@[expose] def Home.sort (h : Home n b k) : (Bool × Option ℕ) × Bool := ((h.formula.1, h.formula.2.literal), h.far)

/-- The weight of the formulas. -/
@[expose] def Homes.weight : {Γ : Ctx} → Homes n b Γ → ℕ
  | _, .nil => 0
  | _, .cons h σ => h.formula.2.weight + 1 + weight σ

private theorem operand_le {e : Arith} (he : e.weight ≤ T) : (operand 0 t e).1.Low T ∧
    (operand 0 t e).1.length ≤ 2 * T ∧ (Arith.ofAOp (operand 0 t e).2).weight ≤ T := by
  unfold operand
  split
  · exact ⟨.nil, Nat.zero_le _, he⟩
  · exact ⟨(Arith.low_gen he ..).2.1,
      (e.small_gen.toA ..).length.trans (Nat.mul_le_mul_left 2 (e.size_le_weight.trans he)),
      le_trans (by cases e <;> simp [Arith.ofAOp, Arith.weight]) he⟩

private theorem Homes.load_le (σ : Homes n b Γ) (hT : (Arith.ofAOp a).weight + σ.weight ≤ T) :
    (σ.load a t).1.Low T ∧ (σ.load a t).1.length ≤ σ.weight * (2 * T) ∧
      (Arith.ofAOp (σ.load a t).2.2).weight ≤ (Arith.ofAOp a).weight + σ.weight := by
  induction σ generalizing a t with
  | nil => exact ⟨.nil, Nat.zero_le _, le_rfl⟩
  | cons h σ ih =>
    rw [weight] at hT
    have first : (h.load a t).1.Low T ∧ (h.load a t).1.length ≤ 2 * T ∧
        (Arith.ofAOp (h.load a t).2.2).weight ≤ (Arith.ofAOp a).weight + (h.formula.2.weight + 1) := by
      have size := (h.formula.2.arith_spec 1).1
      cases h with
      | len e _ => exact have h := operand_le (size.trans (by omega)); ⟨h.1, h.2.1, Nat.le_add_right ..⟩
      | counter =>
        exact ⟨⟨List.forall_mem_singleton.2 (le_add_right (by decide : 5 ≤ 16))⟩, by change 1 ≤ _; omega,
          Nat.le_add_right ..⟩
      | mem e _ | beyond e =>
        have sum : ((Arith.ofAOp a).mkAdd (e.arith (.areg 1))).weight ≤ (Arith.ofAOp a).weight + (e.weight + 1) :=
          (Arith.weight_mkAdd ..).trans (Nat.add_le_add_right (Nat.add_le_add_left size _) 1)
        exact have h := operand_le (sum.trans (le_of_add_le_left ((Nat.add_assoc ..).trans_le hT)))
          ⟨h.1, h.2.1, (operand_le sum).2.2⟩
    have rest := ih (a := (h.load a t).2.2) (t := t + 1) (by omega)
    refine ⟨first.1.append rest.1, ?_, ?_⟩
    · simp only [load, List.length_append, weight, Nat.add_mul]
      omega
    · rw [load]
      cases h.far
      exacts [rest.2.2.trans (by rw [weight]; omega), Nat.le_add_right ..]

private theorem Home.load_sort (h : Home n b k) (h' : Home n' b k') (same : h.sort = h'.sort) (a t) :
    (h.load a t).2 = (h'.load a t).2 := by
  have register {e : Arith} (he : ∀ v, e ≠ .lit v) : (operand 0 t e).2 = .reg t := by
    unfold operand
    grind
  have size := And.intro (h.formula.2.arith_spec 1).2 (h'.formula.2.arith_spec 1).2
  simp only [sort, LenExpr.literal, Prod.mk.injEq] at same
  split_ifs at size same with read read' <;> cases h <;> cases h' <;> simp only [formula, far] at * <;>
    simp_all only [load, Option.some.injEq, reduceCtorEq, false_and, and_false]
  · rw [register size.1, register size.2]
  all_goals rw [register (Arith.mkAdd_ne_lit (.inr size.1)), register (Arith.mkAdd_ne_lit (.inr size.2))]

private theorem Homes.load_sort (σ : Homes n b Γ) (σ' : Homes n' b Γ')
    (same : σ.toList Home.sort = σ'.toList Home.sort) :
    Γ.length = Γ'.length ∧ ∀ a t, (σ.load a t).2 = (σ'.load a t).2 := by
  induction σ generalizing Γ' with
  | nil => cases σ' <;> first | exact ⟨rfl, fun _ _ => rfl⟩ | cases same
  | cons v σ ih =>
    cases σ' with
    | nil => cases same
    | cons v' σ' =>
      obtain ⟨one, rest⟩ := List.cons.inj same
      exact ⟨congrArg (· + 1) (ih σ' rest).1, fun a t => by
        simp only [load, v.load_sort v' one, (ih σ' rest).2, (Prod.mk.inj one).2]⟩

namespace Layout

/-- What the places of the variables depend on. -/
@[expose] def sorts (L : Layout n R W room) : List ((Bool × Option ℕ) × Bool) × List ((Bool × Option ℕ) × Bool) :=
  (L.r.toList Home.sort, L.w.toList Home.sort)

/-- The weight of the formulas. -/
@[expose] def weight (L : Layout n R W room) : ℕ := L.r.weight + L.w.weight + 1

theorem env_congr {L : Layout n R W room} {L' : Layout n' R' W' room'} (same : L.sorts = L'.sorts) (o : ℕ)
    {Q Q' : List Shape}
    (wires : Q.length = Q'.length) : L.env o Q = L'.env o Q' := by
  obtain ⟨sizes, read⟩ := Homes.load_sort L.r L'.r (congrArg Prod.fst same)
  obtain ⟨areas, written⟩ := Homes.load_sort L.w L'.w (congrArg Prod.snd same)
  simp only [env, sizes, read, areas, written, List.map_const', wires]

/-- The code that computes the sizes, before the code `c`. -/
theorem overhead_block {Ω Ξ : Type} (L : Layout n R W room) (hT : L.weight ≤ T) (c : Code Ω Ξ) :
    ((L.block 0).andThen c).overhead + (L.block 0).length ≤ 2 ^ 11 * T ^ 3 + c.overhead := by
  rw [weight] at hT
  have read := L.r.load_le (a := .lit 0) (t := 5) (T := T) (by change 1 + _ ≤ _; omega)
  have written := L.w.load_le (t := 5 + R.length) (T := T) ((Nat.add_le_add_right read.2.2 _).trans
    (by change 1 + _ + _ ≤ _; omega))
  have short : (L.block 0).length ≤ T * (2 * T) := by
    rw [block, List.length_append]
    exact (Nat.add_le_add read.2.1 written.2.1).trans (Nat.add_mul .. ▸ Nat.mul_le_mul_right _ (by omega))
  have text := ((read.1.append written.1).overhead_le c).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ short) _)
  have cube : T * T ≤ T * T * T := Nat.le_mul_of_pos_right _ (by omega)
  rw [show T ^ 3 = T * T * T by ring]
  change ((L.block 0).andThen c).overhead ≤ _ at text
  nlinarith

end Layout

/-- Two reductions that differ only in the formulas for the sizes; the fourth power is that of the named constants. -/
theorem Reduction.overhead_le_of_sorts {Ω Ξ Ω' Ξ' : Type} [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ']
    {ar ar' : Arity Ω' Ξ'} {Θ Θ' : QSig Ω Ξ} {ℓ m m' ℓ' k k' : ℕ} {s s' : List ℕ} {Q Q' : List Shape}
    {X : Reduction ar Θ n ℓ m m' s Q} {X' : Reduction ar' Θ' n' ℓ' k k' s' Q'} (hT : X.layout.weight ≤ T)
    (layout : X.layout.sorts = X'.layout.sorts) (pre : X.pre.code = X'.pre.code) (post : X.post.code = X'.post.code)
    (site : ∀ E k lv, X.host.site E k lv = X'.host.site E k lv)
    (places : X.host.input.ix = X'.host.input.ix ∧ ∀ E, X.result.ret E = X'.result.ret E := by
      exact ⟨rfl, fun _ => rfl⟩)
    (told : ∀ E, X.level.op E = X'.level.op E ∧ X.width.op E = X'.width.op E := by exact fun _ => ⟨rfl, rfl⟩)
    (lengths : s.length = s'.length ∧ Q.length = Q'.length := by exact ⟨rfl, rfl⟩) :
    X.overhead + (X.layout.block 0).length ≤ 2 ^ 11 * T ^ 4 + X'.overhead := by
  have same := Layout.env_congr layout 0 lengths.2
  have env := env_congr lengths.1 same
  rw [overhead, overhead, overheadAt, overheadAt, plug_body, plug_body, site_congr site told lengths.1 same,
    base_congr env places.1]
  simp only [around, Layout.wrap, env, same, pre, post, places]
  exact (X.layout.overhead_block hT _).trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (le_of_add_le_right hT) (by decide))) (Asm.Block.le_overhead ..))

end Crypto.Lang
