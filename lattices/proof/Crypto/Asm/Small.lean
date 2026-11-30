/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Guard
public import Crypto.Asm.LenExpr
public import Crypto.Asm.Work

/-! # The code of arithmetic: its length, and whether it copies an address

Only a copy of an address takes a step for each of its words; other code has a cost that no address bound enters. -/

namespace Crypto.Asm

variable {T T' N n m td ta d a : ℕ} {x y : Arith} {c : Bool} {p p' : Prop}

/-- It copies no address. -/
@[expose] public def Macro.copyFree : Macro → Bool
  | atom (.acopy ..) | atom (.ald ..) => false
  | _ => true

theorem Macro.cost_le (m : Macro) (h : c → m.copyFree) (hT : T' ≤ T) :
    m.cost T' N ≤ copyRate c * copyCost T + addendOps N * 30 := by
  have add b : addSteps (min T' N) b ≤ (1 + N / 2 ^ 64) * 30 := by
    cases b <;> simp only [addSteps, maxWord] <;> (try split) <;> omega
  have copy (copies : ¬m.copyFree) : Prog.awt T' ≤ copyRate c * copyCost T := by
    cases c
    exacts [(awt_le_copyCost hT).trans_eq (Nat.one_mul _).symm, (copies (h rfl)).elim]
  rw [addendOps_def]
  unfold cost
  split
  · have := copy nofun; omega
  · have := copy nofun; omega
  all_goals first | exact le_add_left (add _) | omega

/-- At most `n` steps, none of which copies an address if `p` holds. -/
public structure Block.Small (b : Block) (n : ℕ) (p : Prop) : Prop where
  length : b.length ≤ n
  copyFree : p → ∀ u ∈ b, u.copyFree

namespace Block.Small

variable {b b' : Block} {u : Macro}

public theorem nil : Small [] n p := ⟨Nat.zero_le _, fun _ _ => nofun⟩

public theorem mono (h : b.Small n p) (hn : n ≤ m) (hp : p' → p := by exact id) : b.Small m p' :=
  ⟨h.length.trans hn, h.copyFree ∘ hp⟩

public theorem append (h : b.Small n p) (h' : b'.Small m p) : (b ++ b').Small (n + m) p :=
  ⟨List.length_append ▸ Nat.add_le_add h.length h'.length,
    fun e => List.forall_mem_append.2 ⟨h.copyFree e, h'.copyFree e⟩⟩

public theorem both (h : b.Small n p) (h' : b'.Small m p') : (b ++ b').Small (n + m) (p ∧ p') :=
  (h.mono le_rfl And.left).append (h'.mono le_rfl And.right)

public theorem one (hu : p → u.copyFree := by exact fun _ => rfl) : Small [u] 1 p :=
  ⟨le_rfl, fun e => List.forall_mem_singleton.2 (hu e)⟩

public theorem snoc (h : b.Small n p) (hu : p → u.copyFree := by exact fun _ => rfl) : (b ++ [u]).Small (n + 1) p :=
  h.append (one hu)

public theorem cost_le (h : b.Small n c) (hT : T' ≤ T) (N : ℕ) : b.cost T' N ≤ (Work.block n c N).steps T := by
  rw [Work.steps_nat, Work.block_ops, Work.block_copies, Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_add]
  refine le_trans ?_ (Nat.mul_le_mul_right _ h.length)
  replace h := h.copyFree
  induction b with
  | nil => exact Nat.zero_le _
  | cons u b ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (u.cost_le (h · u (.head _)) hT) (ih fun e u hu => h e u (.tail _ hu))

end Block.Small

/-- The steps of any block. -/
public theorem Block.cost_le_copying (b : Block) (hT : T' ≤ T) (hn : b.length ≤ n) (N : ℕ) :
    b.cost T' N ≤ (Work.block n false N).steps T :=
  Small.cost_le (c := false) ⟨hn, nofun⟩ hT N

public theorem Block.cost_le (b : Block) (hT : T' ≤ T) (hn : b.length ≤ n) (N : ℕ) :
    b.cost T' N ≤ n * addendOps N * opCost T :=
  (b.cost_le_copying hT hn N).trans (Work.steps_le _)

namespace Arith

/-- The number of nodes. -/
@[expose] public def size : Arith → ℕ
  | lit _ | reg _ | areg _ => 1
  | ld a | low a | div a _ | log2 a | nextPow2 a => a.size + 1
  | op _ x y | add x y | mul x y | sub x y => x.size + y.size + 1

public theorem size_mkAdd : (x.mkAdd y).size ≤ x.size + y.size + 1 := by
  unfold mkAdd; split <;> simp only [size] <;> omega
public theorem size_mkMul : (x.mkMul y).size ≤ x.size + y.size + 1 := by
  unfold mkMul; split <;> simp only [size] <;> omega
public theorem size_mkSub : (x.mkSub y).size ≤ x.size + y.size + 1 := by
  unfold mkSub; split <;> simp only [size] <;> omega
public theorem size_mkOp (f : Op) : (mkOp f x y).size ≤ x.size + y.size + 1 := by
  unfold mkOp; split <;> simp only [size] <;> omega
public theorem size_mkLow : x.mkLow.size ≤ x.size + 1 := by unfold mkLow; split <;> simp [size]
public theorem size_mkDiv (k : ℕ) : (x.mkDiv k).size ≤ x.size + 2 := by
  unfold mkDiv; split <;> (try split) <;> simp [size]
public theorem size_mkLog2 : x.mkLog2.size ≤ x.size + 1 := by unfold mkLog2; split <;> simp [size]
public theorem size_mkNextPow2 : x.mkNextPow2.size ≤ x.size + 1 := by unfold mkNextPow2; split <;> simp [size]
public theorem size_ofAOp (b : AOp) : (ofAOp b).size = 1 := by cases b <;> rfl

/-- Its low word is computed without a copy; if `whole`, its value is an operand so computed. -/
@[expose] public def CopyFree : Arith → (whole : Bool) → Prop
  | lit _, _ | reg _, _ | areg _, _ => True
  | ld a, _ => ∃ b, a = ofAOp b
  | op _ x y, _ => x.CopyFree false ∧ y.CopyFree false
  | low x, _ => x.CopyFree false
  | mul x y, c => x.CopyFree c ∧ y.CopyFree c
  | add x y, c => c = false ∧ x.CopyFree false ∧ y.CopyFree false
  | sub .., _ | div .., _ | log2 _, _ | nextPow2 _, _ => False

public theorem CopyFree.weaken (h : x.CopyFree c) : x.CopyFree false := by induction x <;> simp_all [CopyFree]

public theorem copyFree_ofAOp (b : AOp) : (ofAOp b).CopyFree c := by cases b <;> trivial

public theorem CopyFree.mkAdd (hx : x.CopyFree false) (hy : y.CopyFree false) : (x.mkAdd y).CopyFree false := by
  unfold Arith.mkAdd; split <;> simp_all [CopyFree]

public theorem CopyFree.mkMul (hx : x.CopyFree c) (hy : y.CopyFree c) : (x.mkMul y).CopyFree c := by
  unfold Arith.mkMul; split <;> simp_all [CopyFree]

public theorem CopyFree.mkOp (f : Op) (hx : x.CopyFree false) (hy : y.CopyFree false) : (mkOp f x y).CopyFree c := by
  unfold Arith.mkOp; split <;> simp_all [CopyFree]

public theorem CopyFree.mkLow (h : x.CopyFree false) : x.mkLow.CopyFree c := by
  unfold Arith.mkLow; split
  · cases x <;> simp_all [CopyFree, isWord]
  · exact h

/-- No piece of the code of `e` is longer than `n`, and it is free of copies where `e` is. -/
public structure Gen.Small (g : Gen) (e : Arith) (n : ℕ) : Prop where
  toD : ∀ d td ta, (g.toD d td ta).Small n (e.CopyFree false)
  toA : ∀ a td ta, (g.toA a td ta).Small n (e.CopyFree false ∧ e.isWord)
  addr : ∀ td ta, (g.addr td ta e).1.Small n (e.CopyFree true)
  addTo : ∀ a td ta, (g.addTo a td ta).Small n (e.CopyFree true)

namespace Gen

variable {g : Gen}

theorem small_opnd {f : ℕ → ℕ → ℕ → Block} (h : ∀ d td ta, (f d td ta).Small n p) (td ta x) :
    (wordOperand f td ta x).1.Small n p := by
  unfold wordOperand; split <;> first | exact .nil | exact h ..

theorem small_addr (h : ∀ a td ta, (g.toA a td ta).Small n p) (td ta x) : (g.addr td ta x).1.Small n p := by
  unfold addr; split <;> first | exact .nil | exact h ..

public theorem Small.opnd (h : g.Small x n) (td ta) : (g.opnd td ta x).1.Small n (x.CopyFree false) :=
  small_opnd h.toD ..

public theorem Small.subFrom (h : g.Small x n) (a td ta) : (g.subFrom x a td ta).Small (n + 1) (x.CopyFree true) := by
  unfold Gen.subFrom; split
  exacts [((h.opnd ..).mono le_rfl CopyFree.weaken).snoc, (h.addr ..).snoc]

theorem small_ofWord {toD : ℕ → ℕ → ℕ → Block} (h : ∀ d td ta, (toD d td ta).Small n (x.CopyFree false)) :
    (ofWord x toD).Small x (n + 1) :=
  have opnd := small_opnd h
  have toA (a td ta) : ((ofWord x toD).toA a td ta).Small (n + 1) (x.CopyFree false) := (opnd ..).snoc
  ⟨fun _ _ _ => (h ..).mono n.le_succ, fun _ _ _ => (toA ..).mono le_rfl And.left,
    fun _ _ => (small_addr toA ..).mono le_rfl CopyFree.weaken, fun _ _ _ => (opnd ..).snoc.mono le_rfl CopyFree.weaken⟩

theorem small_ofAddr {toA : ℕ → ℕ → ℕ → Block} (h : ∀ a td ta, (toA a td ta).Small n False)
    (never : ∀ c, ¬x.CopyFree c := by exact fun _ => id) : (ofAddr toA).Small x (n + 1) :=
  ⟨fun _ _ _ => (h ..).snoc.mono le_rfl (never _), fun _ _ _ => (h ..).mono n.le_succ (never _ ·.1),
    fun _ _ => (small_addr (g := ofAddr toA) h ..).mono n.le_succ (never _),
    fun _ _ _ => (h ..).snoc.mono le_rfl (never _)⟩

theorem Small.ofMacro (h : g.Small x n) (m) (never : ∀ c, ¬y.CopyFree c := by exact fun _ => id) :
    (g.ofMacro x m).Small y (n + 2) :=
  small_ofAddr (fun _ _ _ => ((h.addr ..).mono le_rfl False.elim).snoc nofun) never

end Gen

public theorem small_gen (e : Arith) : e.gen.Small e (2 * e.size) := by
  have binop {f x y gx gy m n} (hx : Gen.Small gx x m) (hy : Gen.Small gy y n) (d td ta) :
      (binop f x y gx gy d td ta).Small (m + n + 1) (x.CopyFree false ∧ y.CopyFree false) :=
    ((hx.opnd ..).both (hy.opnd ..)).snoc
  have mulAdd {x y gx gy m n} (hx : Gen.Small gx x m) (hy : Gen.Small gy y n) (a td ta) :
      (mulAdd x y gx gy a td ta).Small (m + n + 1) (x.CopyFree true ∧ y.CopyFree true) := by
    unfold Arith.mulAdd; split
    exacts [((hx.opnd ..).both (hy.opnd ..)).snoc.mono le_rfl (.imp .weaken .weaken),
      ((hx.addr ..).both (hy.addr ..)).snoc]
  have one {u : Macro} {p : Prop} (h : p → u.copyFree := by exact fun _ => rfl) : Block.Small [u] 2 p :=
    .mono (.one h) one_le_two
  induction e with
  | lit =>
    unfold gen; split
    · exact Gen.small_ofWord (n := 1) fun _ _ _ => .one
    · exact ⟨fun _ _ _ => one, fun _ _ _ => one fun e => absurd (of_decide_eq_true e.2) ‹_›, fun _ _ => .nil,
        fun _ _ _ => one⟩
  | reg => exact Gen.small_ofWord (n := 1) fun _ _ _ => by split; exacts [.nil, .one]
  | areg => exact ⟨fun _ _ _ => one, fun _ _ _ => one (nomatch ·.2), fun _ _ => .nil, fun _ _ _ => one⟩
  | ld a ih =>
    exact Gen.small_ofWord (n := 2 * a.size + 1) fun _ _ _ =>
      ((ih.addr ..).mono le_rfl fun ⟨b, e⟩ => e ▸ copyFree_ofAOp b).snoc
  | op f x y hx hy =>
    exact Gen.small_ofWord (n := 2 * (x.size + y.size) + 1) fun _ _ _ => (binop hx hy ..).mono (by omega)
  | low x ih => exact Gen.small_ofWord (n := 2 * x.size + 1) fun _ _ _ => (ih.toD ..).mono (Nat.le_succ _)
  | add x y hx hy =>
    have toA (a td ta) : ((add x y).gen.toA a td ta).Small (2 * (add x y).size) False := by
      simp only [gen, size]; split
      · exact ((hy.toA ..).both (hx.addTo ..)).mono (by omega) nofun
      · exact ((hx.toA ..).both (hy.addTo ..)).mono (by omega) nofun
    exact ⟨fun _ _ _ => (binop hx hy ..).mono (by rw [size]; omega) And.right,
      fun _ _ _ => (toA ..).mono le_rfl (nomatch ·.2), fun _ _ => (Gen.small_addr toA ..).mono le_rfl (nomatch ·.1),
      fun _ _ _ => ((hx.addTo ..).both (hy.addTo ..)).mono (by rw [size]; omega) (nomatch ·.1)⟩
  | mul x y hx hy =>
    have toA (a td ta) : ((mul x y).gen.toA a td ta).Small (2 * (mul x y).size) (x.CopyFree true ∧ y.CopyFree true) :=
      (Block.Small.append .one (mulAdd hx hy ..)).mono (by rw [size]; omega)
    exact ⟨fun _ _ _ => (binop hx hy ..).mono (by rw [size]; omega), fun _ _ _ => (toA ..).mono le_rfl (nomatch ·.2),
      fun _ _ => Gen.small_addr toA .., fun _ _ _ => (mulAdd hx hy ..).mono (by rw [size]; omega)⟩
  | sub x y hx hy =>
    exact Gen.small_ofAddr (n := 2 * (x.size + y.size) + 1) fun _ _ _ =>
      ((hx.toA ..).both (hy.subFrom ..)).mono (by omega) nofun
  | div x k ih =>
    rw [gen]; split
    exacts [Gen.small_ofAddr (n := 2 * x.size + 1) fun _ _ _ => .mono .one (by omega), ih.ofMacro _]
  | log2 _ ih | nextPow2 _ ih => exact ih.ofMacro _

public theorem small_assignA : (x.assignA a td ta).Small (2 * x.size + 1) (x.CopyFree false ∧ x.isWord) := by
  have general : Block.Small (if x.isWord then x.toA a td ta
      else (x.addr td ta).1 ++ [.atom (.acopy a (x.addr td ta).2)]) (2 * x.size + 1) (x.CopyFree false ∧ x.isWord) := by
    split
    · exact (x.small_gen.toA ..).mono (Nat.le_succ _)
    · exact ((x.small_gen.addr ..).mono le_rfl (absurd ·.2 ‹_›)).snoc (absurd ·.2 ‹_›)
  unfold assignA; dsimp only; generalize ite (x.isWord = true) _ _ = b at general
  split
  · rename_i y; split; exacts [(y.small_gen.addTo ..).mono (by rw [size]; omega) (nomatch ·.2), general]
  · rename_i y; split; exacts [(y.small_gen.subFrom ..).mono (by rw [size]; omega) (nomatch ·.2), general]
  · exact general

end Arith

public theorem Guard.small_zero : (zero td ta x).pre.Small (2 * x.size) (x.CopyFree false) := by
  unfold zero; split <;> first | exact .nil | exact x.small_gen.toD ..

public theorem Guard.small_eq :
    (eq td ta x y).pre.Small (2 * (x.size + y.size + 1)) (x.CopyFree true ∧ y.CopyFree true) := by
  unfold eq; split
  · split
    · exact small_zero.mono (by omega) (·.1.weaken)
    · exact small_zero.mono (Nat.mul_le_mul_left 2 (Arith.size_mkOp _)) fun h => h.1.weaken.mkOp _ h.2.weaken
  · exact ((x.small_gen.addr ..).both (y.small_gen.addr ..)).mono (by omega)

public theorem Guard.small_lt : (lt td ta x y).pre.Small (2 * (x.size + y.size + 3)) False := by
  have := Arith.size_mkOp (x := x) (y := y) .ult; have := Arith.size_mkSub (x := y) (y := x)
  unfold lt; split
  · exact small_zero.mono (by omega) nofun
  · exact small_eq.mono (by rw [Arith.size]; omega) nofun

end Crypto.Asm
