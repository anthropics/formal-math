/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Stacks.Record
public import QL.Host.Stacks.Table
import Crypto.Machine.Paths
import QL.Run.Long.Stack.Contents
import Crypto.Machine.Footprint

/-! # The host: it lays out the stacks, runs the small machine as a guest and carries out its orders -/

public section

open scoped ENNReal

namespace QL.Tape

open QL.BinaryTree Crypto Crypto.Comp Crypto.Asm

namespace Cmd

/-- The query goes to the area, the length of the answer to the counter. -/
@[expose] def pose : Cmd := packAll 0 ⨟ count ⨟ clear ⨟ packAll 0

/-- The answer to a call is read. -/
@[expose] def resume : Cmd := unpackAll 0 false ⨟ clear ⨟ set 0

/-- The action, up to a call to the outside; then `x` is the symbol that comes back. -/
@[expose] def act : Act → Cmd
  | .stay => set 0
  | .push j a => fill j 1 a ⨟ set 0
  | .pop j => pop j
  | .ext _ => pose
  | .stamp => count ⨟ packAll 0 ⨟ call ⨟ clear ⨟ set 0
  | .halt => packAll 0

/-- The second parameter and the input go to the stack `0`. -/
@[expose] def start : Cmd :=
  fill 0 1 none ⨟ param true ⨟ whileCount (tick ⨟ fill 0 1 (some false)) ⨟ param false ⨟ rewind ⨟ unpackAll 0 true

end Cmd

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ}

/-- The calls of kind `true` are said to take the time `g`. -/
@[expose] def Outside.rated (X : Outside Θ) (g : List Bool → ℕ → ℕ) : Outside Θ :=
  { X with time := fun b q n => bif b then g q n else X.time b q n }

theorem Outside.rated_self (X : Outside Θ) : X.rated (X.time true) = X :=
  congrArg (fun time => { X with time }) (funext fun b => by cases b <;> rfl)

namespace Dims

variable (d : Dims)

/-- The stacks are `σ`, and nothing is left to read. -/
@[expose] def Holds (σ : St) (s : State) : Prop := s.st = σ ∧ s.inp = []

/-- The output `o` has been taken from the stack `0` and lies in the area; the stacks are `σ`. -/
structure Halted (o : List Bool) (σ : St) (s : State) : Prop where
  holds : Holds σ s
  out : s.out = pack o
  room : (σ 0).length + (o.length + 1) ≤ s.cap

/-- After an action: the symbol that comes back is in `x`, or the output has been written. -/
@[expose] def Done : (St × Sym) ⊕ List Bool × St → State → Prop
  | .inl p, s => Holds p.1 s ∧ s.out = [] ∧ s.x = symW p.2
  | .inr p, s => Halted p.1 p.2 s

/-- The query `q` lies in the area, and there is room for an answer of `n` words on the stacks `σ`. -/
structure Posed (σ : St) (q : List Bool) (n : ℕ) (s : State) : Prop where
  holds : Holds σ s
  out : s.out = pack q
  cnt : s.cnt = n
  short : q.length ≤ s.cap
  room : (σ 0).length + (64 * n + 1) ≤ s.cap

/-- The bounds suit the input and an outside that needs the space `Sx`. -/
structure Suits (Sx : ℕ) : Prop where
  high : 64 ≤ d.Y
  input : 64 * d.input.length + d.L + 2 ≤ d.Y
  space : Sx ≤ d.S

variable {d} {g : Code Ω Ξ} {s : State} {σ : St} {j Sx : ℕ} {rc : Code Ω Ξ} {f : Word → Comp Θ Unit}

/-- A guest that takes the space `Sx` has room. -/
private theorem Suits.hosted (fit : d.Suits Sx) {ℓ n : ℕ} (room : ℓ ≤ d.Y ∧ n ≤ d.Y) :
    Sx + (d.zone.low ℓ n).hi + 20 * Prog.wt (d.zone.low ℓ n).far ≤ (d.zone.low ℓ n).hosted :=
  Nat.add_le_add_right (Nat.add_le_add fit.space (by simp only [top]; omega)) _

namespace Tr

section Act

variable (h : Holds σ s) (out : s.out = [])
include h out

private theorem pose {τ : St} {b n q} (e : σ = τ.put 0 (Raw.laid (b, n, q))) :
    d.Tp g Θ .pose s (402 * (n + (pack q).length + 2)) (Posed τ q n) := by
  subst e
  have words : (pack q).length = (q.length + 63) / 64 := length_pack q
  have room : (pack (.replicate (64 * n) false)).length = n := by
    rw [length_pack, List.length_replicate]; omega
  refine known fun height cap => ?_
  have high : 64 * n + (q.length + ((τ 0).length + 2)) ≤ s.cap := by
    simpa [h.1, Raw.laid, Nat.add_assoc] using height 0 d.w.zero_le
  have laid : s.st = (τ.put 0 (q.map some ++ [none])).put 0 ((List.replicate (64 * n) false).map some ++ [none]) := by
    simp [h.1, Raw.laid]
  refine seq (packAll d.w.zero_le laid h.2 (by simp [out]) fun _ _ _ =>
    seq (k₁ := n + 1) (.le (count (seq (k₁ := n + 1) (.le (clear ?_) ?_))) ?_))
  rotate_left
  iterate 2 simp [out, room]
  exact le (packAll d.w.zero_le rfl rfl (by simp) fun _ _ _ =>
    ⟨⟨rfl, rfl⟩, rfl, by simp [out, room], by simp; omega, by simp; omega⟩)

private theorem stamp {τ : St} {q : List Bool} (hr : Looks rc f) (e : σ = τ.put 0 (q.map some ++ [none])) :
    d.Tr (sweepC rc) (.act .stamp) s (each f (pack q)) (2000 * (1 + q.length)) fun _ =>
      Done (.inl (τ, none)) := by
  subst e
  have words : (pack q).length = (q.length + 63) / 64 := length_pack q
  refine known fun height cap => ?_
  have high : q.length + ((τ 0).length + 1) ≤ s.cap := by simpa [h.1, Nat.add_assoc] using height 0 d.w.zero_le
  refine seq (k₁ := 1) (.le (count (use (R := fun s' => Holds τ s' ∧ s'.out = pack q ∧ s'.cnt = 0)
    (packAll d.w.zero_le h.1 h.2 (by simp [out]) fun _ _ _ => ⟨⟨rfl, h.2⟩, by simp [out], by simp [out]⟩) ?_))
    (by simp [out]))
  rintro s' ⟨holds, packed, zero⟩
  have ans : (d.zone.low s'.out.length s'.cnt).Answers (sweepC rc) s'.out s'.cnt
      (each f (pack q)) (7 * (pack q).length + 4) := by
    rw [packed, zero]; exact answers_sweepC hr
  refine last (k₁ := 20 * ((pack q).length + 1)) (.le (call (Q := fun _ s'' => s''.st = s'.st ∧ s''.out = pack q) ans
    (by rw [packed, zero]; omega) fun _ _ => ⟨rfl, packed⟩) (by rw [packed, zero]; omega)) fun _ _ held => ?_
  exact seq (k₁ := (pack q).length + 1) (.le (clear (le (set ⟨⟨held.1.trans holds.1, rfl⟩, rfl, rfl⟩)))
    (by rw [held.2]))

end Act

/-- An action other than a call. -/
private theorem act {ω} {V : FnT (effSig Θ) ω} {O : FnT outerSig ω} {a : Act} (hr : Looks rc f)
    (keeps : ∀ ws Y μ, val V (each f ws) Y μ ≤ O (.inr ws) Y μ) (ok : a.Ok σ d.w d.Y) (now : ∀ b, a ≠ .ext b) :
    ∃ t : Comp Θ _, (∀ G μ, val V t G μ ≤ a.value O σ G μ) ∧ ∀ s, Holds σ s → s.out = [] →
      d.Tr (sweepC rc) (.act a) s t (2000 * a.cost σ) fun r s' => Done r s' ∧ s'.out.length ≤ a.cost σ := by
  have pos : 1 ≤ a.cost σ := a.cost_pos σ
  have short {p s'} (done : Done (.inl p) s') : Done (.inl p) s' ∧ s'.out.length ≤ a.cost σ :=
    ⟨done, by simp [done.2.1]⟩
  cases a with
  | stay => exact ⟨.done _, fun _ _ => le_rfl, fun _ h out => ret (le (set (short ⟨h, out, rfl⟩)))⟩
  | push j a =>
    exact ⟨.done _, fun _ _ => le_rfl, fun _ h out => ret (seq (fill ok.1 (m := 0)
      (.fresh (by simpa [h.1] using Nat.cast_lt.1 ok.2) out h.2) fun _ _ _ =>
        le (set (short ⟨⟨by simp [h.1], h.2⟩, out, rfl⟩))))⟩
  | pop j =>
    exact ⟨.done _, fun _ _ => le_rfl, fun _ h out =>
      ret (le (pop ok (short ⟨⟨by rw [h.1], h.2⟩, out, by rw [h.1]⟩)))⟩
  | ext b => exact absurd rfl (now b)
  | stamp =>
    obtain ⟨τ, q, rfl⟩ := ok
    rw [Act.cost_stamp] at short ⊢
    exact ⟨(each f (pack q)).map fun _ => .inl (τ, none), fun _ _ => by rw [Act.value_stamp, val_map]; exact keeps ..,
      fun _ h out => .map ((stamp h out hr rfl).mono fun _ _ => short)⟩
  | halt =>
    obtain ⟨τ, o, rfl⟩ := ok
    have words : (pack o).length = (o.length + 63) / 64 := length_pack o
    rw [Act.cost_halt]
    refine ⟨.done (.inr (o, τ)), fun _ _ => (congrFun (Act.value_halt ..) _).ge, fun s h out =>
      known fun height _ => ret ?_⟩
    have high : o.length + ((τ 0).length + 1) ≤ s.cap := by simpa [h.1, Nat.add_assoc] using height 0 d.w.zero_le
    exact le (packAll d.w.zero_le h.1 h.2 (by simp [out]) fun _ _ _ =>
      ⟨⟨⟨rfl, h.2⟩, by simp [out], by dsimp only; omega⟩, by simp [out]; omega⟩)

/-- The answer goes to the stack for calls. -/
private theorem resume {q n ws} (whole : ws.length = n) (h : Posed σ q n s) :
    d.Tp g Θ .resume { s with inp := ws, low := false } (401 * (n + 1) + (pack q).length + 3)
      (Done (.inl (σ.put 0 (laid (unpack ws) ++ [none]), none))) := by
  refine seq (unpackAll (n := n) d.w.zero_le h.cnt whole rfl (.inl (by simpa [h.holds.1] using h.room))
    fun _ _ _ => ?_)
  exact seq (k₁ := (pack q).length + n + 1) (.le (clear (le (set ⟨⟨by simp [h.holds.1], rfl⟩, rfl, rfl⟩)))
    (by simp [h.out, whole]))

variable (fit : d.Suits Sx)
include fit

/-- The second parameter is written in unary. -/
private theorem unary (e : s.st = St.empty.put 0 [none]) (cnt : s.cnt = d.L) (out : s.out = []) (inp : s.inp = []) :
    d.Tp g Θ (.whileCount (.seq .tick (.fill 0 1 (some false)))) s (d.L * 4 + 1) fun s' =>
      s'.out = [] ∧ s'.st = St.empty.put 0 (.replicate d.L (some false) ++ [none]) := by
  have high : 64 * d.input.length + d.L + 2 ≤ d.Y := fit.input
  let I n (s : State) := n ≤ d.L ∧ s.cnt = n ∧ s.out = [] ∧ s.inp = [] ∧
    s.st = St.empty.put 0 (.replicate (d.L - n) (some false) ++ [none])
  refine mono (whileCount (k := 3) I (fun _ _ h => h.2.1) ?_ ⟨le_rfl, cnt, out, inp, by simp [e]⟩)
    fun _ _ ⟨_, _, out, _, st⟩ => ⟨out, st⟩
  intro n s ⟨le, cnt, out, inp, st⟩
  refine seq (tick (fill d.w.zero_le (m := 0) (.fresh (by simp [st]; omega) out inp) fun _ _ _ => ?_))
  refine ⟨by omega, by simp [cnt], out, inp, ?_⟩
  simp [st, show d.L - n = d.L - (n + 1) + 1 by omega, List.replicate_succ]

private theorem start (e : s.st = .empty) (out : s.out = []) (inp : s.inp = []) :
    d.Tp g Θ .start s (500 * (1 + 64 * d.input.length + d.L)) fun s' =>
      Holds (firstSt d.input d.L) s' ∧ s'.out = [] := by
  have input : 64 * d.input.length + d.L + 2 ≤ d.Y := fit.input
  refine seq (fill d.w.zero_le (m := 0) (.fresh (by simp [e]; omega) out inp) fun _ _ _ =>
    seq (k₁ := d.L + 1) (param ?_))
  refine use (unary fit (by simp [e]) rfl out inp) fun s' ⟨out, st⟩ =>
    seq (k₁ := d.input.length + 1) (param (seq (rewind ?_)))
  exact le (unpackAll (n := d.input.length) d.w.zero_le rfl rfl rfl (.inr ⟨by simp [st]; omega, out, .inr rfl⟩)
    fun _ _ _ => ⟨⟨by simp [st, firstSt], rfl⟩, out⟩)

end Tr

end Dims

/-! ## The host as a program of the machine -/

open Asm.Code
open Prog (Store awt wt)

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ}

/-- The first `k` stacks begin after the input. -/
@[expose] def headsC : ℕ → Code Ω Ξ
  | 0 => skip
  | k + 1 => point (20 + k) 1 ;; headsC k

/-- The pointers are set and the input is laid on the stacks. -/
@[expose] def startC (w : ℕ) : Code Ω Ξ :=
  point 5 1 ;; point 4 1 ;; headsC (w + 1) ;; Cmd.start.code w skip

/-- The action; `xc` answers calls, and `rc` records a word. -/
@[expose] def actC (w : ℕ) (xc : Ext Ω Ξ) (rc : Code Ω Ξ) : Act → Code Ω Ξ
  | .ext b => (Cmd.pose.code w skip) ;; sinkCall ;; xc b ;; raiseC ;; Cmd.resume.code w skip
  | a => (Cmd.act a).code w (sweepC rc)

/-- The word `x` is offered at the address zero; the data register 2 keeps what lay there. -/
@[expose] def offerC : Code Ω Ξ := atom (.ld 2 (.reg 11)) ;; atom (.st (.reg 11) (.reg 0)) ;; point 0 11

/-- The address zero gets its word back. -/
abbrev restoreC : Code Ω Ξ := atom (.st (.reg 11) (.reg 2))

/-- Every name of the small machine is an order; queries are empty and answers are words. -/
abbrev ordering (w : ℕ) : Wiring Ω (Order w) (Order w) := { wid _ := (11, 10), names := .inr }

/-- The heap with which the small machine begins to run the code `c`; equal parts of the code are one cell. -/
@[expose] def boot (c : BinaryTree) : Packed :=
  .run (TreeEx.cons (.quote (extC ⫶ .nil)) .self).ops (Machine.share c, (Machine.share c).length)

theorem boot_spec (c : BinaryTree) :
    (boot c).Fits (boot c).1.length ∧ (boot c).val = (extC ⫶ .nil) ⫶ c ⫶ .nil := by
  have fits : Packed.Fits _ (Machine.share c, (Machine.share c).length) := ⟨(Machine.share_spec c).1, le_rfl, le_rfl⟩
  exact ⟨(fits.run _).tight, (fits.val_run _).trans (by simp [TreeEx.eval, Packed.val, (Machine.share_spec c).2])⟩

/-- The orders are carried out; the small machine gets no input and leaves no result. -/
abbrev obeying (w : ℕ) (xc : Ext Ω Ξ) (rc : Code Ω Ξ) : Site Ω Ξ (Order w) Empty :=
  { (ordering w).site fun a => (restoreC ;; actC w xc rc a.1) ;; offerC with
    frame := ⟨.reg 11, .reg 11, .lit 0, .reg 11⟩ }

/-- The small machine runs the code `c` up to the output. -/
@[expose] def runC (w : ℕ) (c : BinaryTree) (xc : Ext Ω Ξ) (rc : Code Ω Ξ) : Code Ω Ξ :=
  (offerC ;; atom (.aset 10 (.lit 64))) ;; (obeying w xc rc).run (Pointer.program (table w) (boot c)) (.reg 11) ;;
    restoreC ;; actC w xc rc .halt

/-- The output is sunk to the address zero. -/
abbrev finishC : Code Ω Ξ := sinkC 6 ;; point 0 11

/-- The program. -/
@[expose, irreducible] def hostProgram (w : ℕ) (c : BinaryTree) (xc : Ext Ω Ξ) (rc : Code Ω Ξ) : Prog Ω Ξ :=
  (startC w ;; runC w c xc rc ;; finishC).assemble

theorem avoids_idle {w : ℕ} (c : Cmd) (q n) : (c.code w (skip : Code Ω Ξ)).Avoids q n :=
  Cmd.avoids_code (by trivial) c

theorem avoids_startC (w : ℕ) (q n) : (startC w : Code Ω Ξ).Avoids q n := by
  have heads (k) : (headsC k : Code Ω Ξ).Avoids q n := by induction k <;> simp [headsC, *]
  simp [startC, heads, avoids_idle]

theorem avoids_runC {w c} {xc : Ext Ω Ξ} {rc : Code Ω Ξ} {q n} (hx : ∀ b, (xc b).Avoids q n) (hr : rc.Avoids q n) :
    (runC w c xc rc).Avoids q n := by
  have act (a) : (actC w xc rc a).Avoids q n := by
    cases a <;> simp [actC, hx, avoids_idle, Cmd.avoids_code (avoids_sweepC hr)]
  exact ⟨by simp [offerC], ⟨fun _ => ⟨rfl, Pointer.classical_program⟩, fun a => by simp [Wiring.site, offerC, act],
    nofun⟩, trivial, act _⟩

theorem withheld_hostProgram {o w c} {xc : Ext Ω Ξ} {rc} (hx : ∀ b, (xc b).Avoids False (· = o))
    (hr : rc.Avoids False (· = o)) : Withheld o (hostProgram w c xc rc) := by
  unfold hostProgram
  exact .assemble ⟨avoids_startC .., avoids_runC hx hr, by simp⟩

theorem classical_hostProgram {w c} {xc : Ext Ω Ξ} {rc : Code Ω Ξ} (hx : ∀ b, (xc b).Classical) (hr : rc.Classical) :
    (hostProgram w c xc rc).Classical := by
  unfold hostProgram
  exact Code.Classical.assemble ⟨avoids_startC .., avoids_runC hx hr, by simp⟩

/-- The length of the program without the code for calls to the outside. -/
@[expose] def bodyConst (w : ℕ) (c : BinaryTree) : ℕ :=
  2 ^ 20 * (w + 1) ^ 2 +
    (400 * (Pointer.weight (table w) + (boot c).1.length + 10) + 80 * (Pointer.letters (boot c)).length)

theorem le_bodyConst {w c} : 20 * (w + 1) ≤ bodyConst w c :=
  le_add_right (Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) _))

section Text

variable {w : ℕ} {c : BinaryTree} {xc : Ext Ω Ξ} {rc : Code Ω Ξ}

theorem tame_idle (c : Cmd) : Tame (21 + w) (c.code w skip : Code Ω Ξ) := Cmd.tame .skip c

theorem tame_startC : Tame (21 + w) (startC w : Code Ω Ξ) := by
  have heads (k) (hk : k ≤ w + 1) : Tame (21 + w) (headsC k : Code Ω Ξ) := by
    induction k with
    | zero => exact .skip
    | succ k ih => exact (Tame.point (by omega)).seq (ih (by omega))
  exact (Tame.point (by omega)).seq ((Tame.point (by omega)).seq ((heads _ le_rfl).seq (tame_idle _)))

theorem tame_short {c : Code Ω Ξ} (h : Tame.check 20 c := by rfl) : Tame (21 + w) c :=
  (Tame.of_check h).mono (by omega)

private theorem tame_resume : Tame (21 + w) (raiseC ;; Cmd.resume.code w skip : Code Ω Ξ) :=
  .seq tame_short (tame_idle _)

private theorem tame_actC (h : ∀ b, Tame 20 (xc b)) (hr : Tame 20 rc) (a) : Tame (21 + w) (actC w xc rc a) := by
  cases a
  case ext b => exact (tame_idle _).seq (.seq tame_short (((h b).mono (by omega)).seq tame_resume))
  all_goals exact Cmd.tame (tame_sweepC hr) _

private theorem tame_obeyC (h : ∀ b, Tame 20 (xc b)) (hr : Tame 20 rc) (a) :
    Tame (21 + w) (restoreC ;; actC w xc rc a) := .seq tame_short (tame_actC h hr a)

theorem tame_runC (h : ∀ b, Tame 20 (xc b)) (hr : Tame 20 rc) : Tame (21 + w) (runC w c xc rc) :=
  .seq tame_short ((Wiring.tame_site fun _ => (tame_obeyC h hr _).seq tame_short).seq (tame_obeyC h hr _))

theorem length_startC : (startC w : Code Ω Ξ).length ≤ 5000 * (w + 1) := by
  have heads (k) : (headsC k : Code Ω Ξ).length = k := by
    induction k <;> simp [headsC, Code.length, Nat.add_comm, *]
  have start := Cmd.length_code (Ω := Ω) (Ξ := Ξ) (w := w) (g := skip) .start
  generalize size : Cmd.start.size .. = s at start
  simp only [Cmd.start, Cmd.fill, Cmd.pushBit, Cmd.unpackAll, Cmd.size, Cmd.size_times] at size
  simp only [startC, Code.length, heads]
  omega

/-- Each of the two calls stands once in the text. -/
private theorem length_actC (short : rc.length ≤ 1) (a) : (actC w xc rc a).length ≤ 12000 * (w + 1) +
    ((if a = .ext false then (xc false).length else 0) + if a = .ext true then (xc true).length else 0) := by
  have sweep : (sweepC rc).length ≤ 20 := by simp [sweepC, inc, dec, point, Code.length, Test.size]; omega
  have pose := Cmd.length_code (Ω := Ω) (Ξ := Ξ) (w := w) (g := skip) .pose
  have resume := Cmd.length_code (Ω := Ω) (Ξ := Ξ) (w := w) (g := skip) .resume
  have act := Cmd.length_code (w := w) (g := sweepC rc) (.act a)
  rcases a with _ | _ | _ | (_ | _) | _ | _ <;>
    simp [actC, Code.length, Cmd.act, Cmd.pose, Cmd.resume, Cmd.fill, Cmd.pushBit, Cmd.packAll, Cmd.packBit,
      Cmd.unpackAll, Cmd.size] at pose resume act ⊢ <;> omega

theorem length_runC (short : rc.length ≤ 1) : (runC w c xc rc).length + 20000 * (w + 1) ≤
    bodyConst w c + ((xc false).length + (xc true).length) := by
  have names : Fintype.card (Order w) ≤ 4 * w + 7 := card_order
  have once (b n) : ∑ a : Order w, (if a.1 = .ext b then n else 0) ≤ n := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    refine (Nat.mul_le_mul_right _ (Finset.card_le_one.2 fun a ha b hb => ?_)).trans_eq (one_mul n)
    exact Subtype.ext ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
  have orders : ∑ a : Order w, (actC w xc rc a.1).length ≤
      (4 * w + 7) * (12000 * (w + 1)) + ((xc false).length + (xc true).length) := by
    grw [Finset.sum_le_sum fun a _ => length_actC short a.1, Finset.sum_add_distrib, Finset.sum_add_distrib, once, once,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, names]
  have halt := length_actC (w := w) (xc := xc) short .halt
  have guest := Pointer.length_program (table := table w) (z := boot c)
  simp only [runC, Wiring.site, offerC, Code.length, bodyConst, Sum.elim_inr, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_empty, Finset.card_univ, smul_eq_mul, Finset.univ_eq_empty, reduceCtorEq, ite_false] at halt ⊢
  nlinarith [Nat.zero_le w]

theorem length_hostProgram (h : ∀ b, Tame 20 (xc b)) (hr : Tame 20 rc) (short : rc.length ≤ 1) :
    (hostProgram w c xc rc).length + 600 ≤ bodyConst w c + ((xc false).length + (xc true).length) := by
  have text := (tame_startC.seq ((tame_runC (w := w) (c := c) h hr).seq
    (tame_short (c := finishC)))).length_assemble_le
  have start := length_startC (Ω := Ω) (Ξ := Ξ) (w := w)
  have run := length_runC (w := w) (c := c) (xc := xc) short
  rw [hostProgram]
  refine le_trans (Nat.add_le_add_right text _) ?_
  simp only [Code.length, length_sinkC]
  linarith

end Text

namespace Dims

variable (d : Dims)

/-- A bound for the addresses that occur in a round. -/
@[expose] def far : ℕ := d.top + 2 ^ 64 * (d.N * d.unit)

/-- The space for the address registers. -/
@[expose] def pointers : ℕ := (d.w + 30) * wt d.far

/-- The space. -/
@[expose] def room : ℕ := d.S + 11 * d.top + 4 * d.pointers

/-- The first store. -/
abbrev first : Store := .start [d.input.length, d.told] d.whole

/-- The stacks may be `y` rows higher, and each further row allows `k` more commands in a round. -/
@[expose, reducible] def tall (k y : ℕ) : Dims := { d with Y := d.Y + y, N := d.N + k * y }

/-- The store differs from the first one in few places. -/
@[expose] def Tight (D : Store) : Prop := Near (regsBelow (21 + d.w)) (Set.Ico 0 d.top) d.first d.top D

/-- The store holds the stacks `σ`. -/
@[expose] def Stores (σ : St) (C : Store) : Prop := ∃ s, d.Rep s C ∧ s.out = [] ∧ Holds σ s

variable {d} {xc : Ext Ω Ξ} {rc : Code Ω Ξ} {Sx N : ℕ}

private theorem params_le : ∀ v ∈ [d.input.length, d.told], v ≤ d.top := by
  have input : d.input.length + d.Y ≤ d.row d.Y := le_row _
  simp [top]; omega

private theorem wt_top_le : wt d.top ≤ wt d.far := Prog.wt_mono (Nat.le_add_right ..)

private theorem wt_le_pointers {k : ℕ} (hk : k ≤ d.w + 30) : k * wt d.far ≤ d.pointers := Nat.mul_le_mul_right _ hk

private theorem seventy_le : d.w + 70 ≤ d.top := by unfold top; omega

theorem Stores.height {σ D} (h : d.Stores σ D) : (σ 0).length ≤ d.Y :=
  have ⟨_, r, _, holds⟩ := h
  holds.1 ▸ (r.height 0 d.w.zero_le).trans r.cap

private theorem fp_first : d.first.fp ≤ 2 * wt d.far :=
  (Store.fp_start_le params_le d.whole).trans (Nat.mul_le_mul_left 2 wt_top_le)

private theorem spaceBound_le {G : Finset (ℕ ⊕ ℕ)} (hG : G ⊆ regsBelow (21 + d.w)) {A : ℕ} (hA : A ≤ d.far) :
    spaceBound G A (.Ico 0 d.top) ≤ 4 * d.top + (21 + d.w) * wt d.far := by
  have pointers := Nat.mul_le_mul_left (21 + d.w) (Prog.wt_mono hA)
  have cells := spaceBound_le_of_subset hG A (.Ico 0 d.top)
  have := d.seventy_le
  rw [Nat.card_Ico] at cells
  omega

private theorem Tight.fp_le {D : Store} (h : d.Tight D) : D.fp ≤ 1 + 4 * d.top + d.pointers := by
  have first := fp_first (d := d)
  have cells := spaceBound_le (d := d) le_rfl (Nat.le_add_right ..)
  have all := wt_le_pointers (d := d) (k := 3 + (21 + d.w)) (by omega)
  refine (Near.fp_le_of_finite (A := .Ico 0 d.top) (by rw [Finset.coe_Ico]; exact h)).trans ?_
  rw [Nat.add_mul] at all
  omega

/-- A store of the host with a guest fits into the space. -/
theorem Tight.room {D : Store} (h : d.Tight D) :
    D.fp + (4 * d.top + (21 + d.w) * wt d.far) + d.zone.hosted ≤ d.room := by
  have before := h.fp_le
  have guests : d.zone.hosted ≤ d.S + d.top + 20 * wt d.far := Nat.add_le_add_left (Nat.mul_le_mul_left _ wt_top_le) _
  have both := wt_le_pointers (d := d) (k := 21 + d.w) (by omega)
  have more := wt_le_pointers (d := d) (k := 21) (by omega)
  have pos := Prog.one_le_wt d.far
  unfold Dims.room; omega

variable (d) in
/-- What the stores of the host keep, in the space `M`. -/
@[expose] def invariant (p : Pool) (M : ℕ∞) : Invariant :=
  ⟨p, M, fun D => p.Loaded D ∧ d.Tight D ∧ d.room + d.E ≤ M, fun _ h => h.1, fun _ h =>
    (Nat.cast_le.2 (le_of_add_le_left (le_of_add_le_left (Tight.room h.2.1)))).trans (le_of_add_le_left h.2.2)⟩

theorem admits {p M} : (d.invariant p M).Admits (21 + d.w) d.zone (d.N * d.unit) :=
  ⟨fun _ h a => Nat.cast_le.1 (h.2.1.bound a), fun _ _ h near bnd loaded =>
    ⟨loaded, near_after h.2.1 subset_rfl near near.mem bnd, h.2.2⟩, fun _ h => (Nat.cast_le.2
      ((Nat.add_le_add_right (Nat.add_le_add_left (spaceBound_le subset_rfl le_rfl) _) _).trans
        (Tight.room h.2.1))).trans (le_of_add_le_left h.2.2)⟩

/-! ### Stacks that grow -/

section
variable {k y y' : ℕ} {g M M' : ℕ∞} {p : Pool} {s : State} {C D : Store}

theorem Suits.tall (h : d.Suits Sx) (k y : ℕ) : (d.tall k y).Suits Sx :=
  ⟨le_add_right h.high, le_add_right h.input, h.space⟩

theorem Rep.taller (h : (d.tall k y).Rep s C) (le : y ≤ y') : (d.tall k y').Rep s C :=
  { h with
    cap := h.cap.trans (Nat.add_le_add_left le _)
    column j hj := .of_row (d := d.tall k y) rfl (h.column j hj)
    short := h.short.trans (by dsimp only; omega)
    place := by have := h.place; split <;> simp_all; omega }

theorem Stores.taller {σ} (h : (d.tall k y).Stores σ C) (le : y ≤ y') : (d.tall k y').Stores σ C :=
  h.imp fun _ h => ⟨h.1.taller le, h.2⟩

private theorem Tight.taller (h : (d.tall k y).Tight D) (le : y ≤ y') : (d.tall k y').Tight D :=
  have higher : (d.tall k y).top ≤ (d.tall k y').top := by unfold top row; dsimp only; gcongr
  { h.mono (Nat.cast_le.2 higher) with mem v out := h.mem v fun hv => out ⟨hv.1, hv.2.trans_le higher⟩ }

theorem exists_tall {n : ℕ} (h : n ≤ d.Y + g) : ∃ y : ℕ, y ≤ g ∧ n ≤ d.Y + y :=
  ⟨n - d.Y, by simpa using tsub_le_iff_left.2 h, by omega⟩

variable (d k g) in
/-- The space `M` suffices if the stacks are up to `g` rows higher. -/
@[expose] def Roomy (M : ℕ∞) : Prop := ∀ y : ℕ, y ≤ g → (d.tall k y).room + d.E ≤ M

theorem roomy_zero (h : d.room + d.E ≤ M) : d.Roomy k 0 M := fun _ hy => Nat.cast_eq_zero.1 (le_zero_iff.1 hy) ▸ h

variable (d k g) in
/-- What the stores of the host keep if the stacks may be up to `g` rows higher. -/
@[expose] def growing (p : Pool) (M : ℕ∞) : Invariant :=
  ⟨p, M, fun D => d.Roomy k g M ∧ ∃ y : ℕ, y ≤ g ∧ ((d.tall k y).invariant p M).Holds D, fun _ ⟨_, _, _, h⟩ => h.1,
    fun D ⟨_, _, _, h⟩ => Invariant.fits _ D h⟩

/-- Words are written below `2 Y`. -/
theorem growing_write (room : d.Roomy k g M') (h : (d.growing k g p M).Holds D) {a ws} (low : a + ws.length ≤ 2 * d.Y) :
    (d.growing k g p M').Holds (D.write a ws) :=
  have ⟨_, y, le, loaded, tight, _⟩ := h
  ⟨room, y, le, loaded.write, tight.write fun i hi => ⟨Nat.zero_le _, by unfold top; dsimp only; omega⟩, room y le⟩

/-- The height is chosen for a part of the run. -/
theorem climb {ω : Type} {V : FnT (effSig Θ) ω} {τ B μ post} {c : Code Ω Ξ} (low : y ≤ g)
    (h : ∀ y' : ℕ, y ≤ y' → y' ≤ g → c.Value ((d.tall k y').invariant p M) V τ 0 C post μ B) :
    c.Value (d.growing k g p M) V τ 0 C post μ B := by
  refine .of_stronger fun D ⟨room, y', le, loaded, tight, _⟩ => ?_
  have fits : (max y y' : ℕ) ≤ g := Nat.mono_cast.map_max.trans_le (max_le low le)
  exact ⟨_, fun _ hE => ⟨room, _, fits, hE⟩, ⟨loaded, tight.taller (le_max_right ..), room _ fits⟩,
    h _ (le_max_left ..) fits⟩

end

/-- The program: at most 65 literals are loaded, then the code is run. -/
theorem goes_assemble {ω : Type} {V : FnT (effSig Θ) ω} {τ B : ℝ≥0∞} {μ : ω} {post k g M} {c : Code Ω Ξ}
    (hV : V.Good ⊤) (tame : Tame (21 + d.w) c) (hN : 7 ≤ d.N) (room : d.Roomy k g M)
    (value : c.Value (d.growing k g c.pool M) V τ 0 d.first post μ B) (same : ∀ E μ, post E μ ≤ post (decode E) μ) :
    Goes V τ post M 0 c.assemble d.first μ (τ * (65 : ℕ) + B) := by
  have load := tame.pool_length_le
  have ten := ten_le (d := d)
  have bound := Prog.aregs_start_le (params_le (d := d)) d.whole
  refine (value.assemble_within hV (T := d.top) (decode_start (by simp) _) rfl
    (fun a => Nat.cast_le.2 (bound a)) (fun E near => le_trans ?_ (le_of_add_le_left (room 0 zero_le)))
    (fun E shown near loaded => ⟨room, 0, zero_le, loaded, near_after (.refl fun a => Nat.cast_le.2 (bound a))
      tame.written near (fun v _ => near.mem v id) (shown ▸ bound), room 0 zero_le⟩)
    fun E μ _ => same E μ).mono (by gcongr)
  have reach : d.top + 2 ^ 64 * c.pool.length ≤ d.far :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (by nlinarith)) _
  have cells := spaceBound_le tame.written reach
  have space := Near.fp_le (A := .Ico 0 d.top) (T := d.top + 2 ^ 64 * c.pool.length)
    { near with mem v _ := near.mem v id } fun a _ => mod_cast near.bound a
  have : (Store.start _ _).fp ≤ _ := fp_first (d := d)
  have := wt_le_pointers (d := d) (k := 2 + (21 + d.w)) (by omega)
  exact Nat.cast_le.2 (show _ ≤ d.room by unfold Dims.room; rw [Nat.add_mul] at this; omega)

private theorem heads {C : Store} {k n : ℕ} (le : C.aregs 1 ≤ n) : d.zone.Exec Θ (headsC k) C (k * (n + 1)) fun D =>
    D.mem = C.mem ∧ D.regs = C.regs ∧ ∀ a, D.aregs a = if 20 ≤ a ∧ a < 20 + k then C.aregs 1 else C.aregs a := by
  induction k generalizing C with
  | zero => exact .skip ⟨rfl, rfl, fun a => (ite_eq_right (by omega)).symm⟩
  | succ k ih =>
    rw [Nat.succ_mul]
    refine .seq (k₁ := n + 1) (.point le ((ih (by simpa [show 1 ≠ 20 + k by omega] using le)).mono
      fun _ D ⟨mem, regs, aregs⟩ => ⟨mem, regs, fun a => ?_⟩))
    simp only [aregs, Store.setAddr_aregs, Function.update_apply]
    split_ifs <;> first | rfl | omega

/-! ### The word that is offered to the small machine -/

variable (d) in
/-- The stacks are `σ`, and the word `x` is offered. -/
structure Offers (σ : St) (x : Word) (D : Store) : Prop where
  stores : d.Stores σ (D.write 0 [D.regs 2])
  result : D.result 64 = x

theorem Offers.taller {k y y' σ x D} (h : (d.tall k y).Offers σ x D) (le : y ≤ y') : (d.tall k y').Offers σ x D :=
  ⟨h.stores.taller le, h.result⟩

private theorem run_offerC {σ s C} (r : d.Rep s C) (out : s.out = []) (holds : Holds σ s) :
    d.zone.Exec Θ offerC C 3 (d.Offers σ s.x) := by
  have := d.seventy_le
  refine .seq (.ld (.seq (.st zero_le (show C.aregs 11 < d.top by rw [r.zero]; omega) (.point (n := 0) r.zero.le
    ⟨⟨s, r.same (funext fun v => ?_) (fun i hi => by simp [hi.ne]) fun a ha => by simp [ha.1], out, holds⟩, ?_⟩))))
  · simp only [Store.setAddr_mem, Store.setReg_mem, Store.setReg_aregs, Store.setAddr_regs, Store.setReg_regs, r.zero,
      writeAt_single_ite]
    split <;> simp [*]
  · simpa [Store.result, r.zero, r.x, writeAt_single_ite] using readBits_word (writeAt C.mem 0 [s.x]) 0

/-- Answers are words. -/
private theorem Stores.run_enter {σ C} (h : d.Stores σ C) :
    d.zone.Exec Θ (offerC ;; atom (.aset 10 (.lit 64))) C 5 fun D =>
      (∃ x, d.Offers σ x D) ∧ D.aregs 11 = 0 ∧ D.aregs 10 = 64 := by
  obtain ⟨s, r, out, holds⟩ := h
  have := d.seventy_le
  refine .seq (k₁ := 3) ((run_offerC r out holds).mono ?_ le_rfl)
  rintro _ D ⟨⟨s', r', rest⟩, result⟩
  exact .le (.aset (show 64 ≤ d.top by omega)
    ⟨⟨_, ⟨s', r'.same rfl (fun _ _ => rfl) fun a ha => by simp [ha], rest⟩, result⟩, r'.zero, rfl⟩)

private theorem Offers.run_restoreC {σ x D} (h : d.Offers σ x D) : d.zone.Exec Θ restoreC D 1 (d.Stores σ) := by
  have ⟨_, r, _⟩ := h.stores
  have zero : D.aregs 11 = 0 := r.zero
  have := d.seventy_le
  exact .st zero_le (show D.aregs 11 < d.top by omega) (zero ▸ h.stores)

variable (fit : d.Suits Sx)
include fit

theorem run_startC (told : d.told = d.L) (reads : Lies (Prog.memOf d.whole) 0 d.input) :
    d.zone.Exec Θ (startC d.w) d.first (501 * (1 + 64 * d.input.length + d.L) * d.unit)
      (d.Stores (firstSt d.input d.L)) := by
  let n := d.input.length
  generalize hk : 501 * (1 + 64 * d.input.length + d.L) = k
  have time : n + 1 + (n + 1) + (d.w + 1) * (n + 1) + 500 * (1 + 64 * n + d.L) * d.unit ≤ k * d.unit := by
    rw [← hk, unit]; nlinarith [Nat.zero_le (d.w * n), Nat.zero_le (d.w * d.L)]
  refine .seq (k₁ := n + 1) (.point le_rfl (.seq (k₁ := n + 1) (.point le_rfl (.seq (k₁ := (d.w + 1) * (n + 1))
    ((heads (n := n) le_rfl).mono fun _ C ⟨mem, regs, aregs⟩ => ?_)))))
  have rep : d.Rep ⟨.empty, 0, C.regs 0, C.regs 1, [], 0, [], false⟩ C :=
    ⟨aregs 1, (aregs 2).trans told, aregs 11, aregs 8, mem ▸ (reads :), rfl, rfl,
      d.Y.zero_le, aregs 5,
      fun _ _ => le_rfl, fun j _ => (aregs _).trans (ite_eq_left (by omega)), fun _ _ => trivial, aregs 6, aregs 4,
      .nil, Nat.zero_le _, aregs 7, .nil, Nat.zero_le _⟩
  exact (Tr.start fit rfl rfl rfl C rep).mono (fun _ _ ⟨s, r, holds, out⟩ =>
    ⟨s, r, out, holds⟩) (by simp only [n] at time ⊢; omega)

variable {ω : Type} {V : FnT (effSig Θ) ω} {τ : ℝ≥0∞} {μ : ω} {post : Store → ω → ℝ≥0∞} {D : Store} {p e}
  {O : FnT outerSig ω} (hx : Serves xc rc V τ O Sx d.E N) (hV : V.Good ⊤)
  {σ : St} {a : Act} {G : (St × Sym) ⊕ List Bool × St → ω → ℝ≥0∞}
include hx hV

/-- The call is answered, and the answer is read. -/
private theorem value_answer {b q n m s C} (hm : m = (pack q).length + n + 1) (hN : 30 * N + 405 * m + 23 ≤ d.N)
    (h : ∀ r s E μ, d.Rep s E → Done r s → s.out = [] → post E μ ≤ G r μ) (r : d.Rep s C) (posed : Posed σ q n s) :
    (sinkCall ;; xc b ;; raiseC ;; Cmd.resume.code d.w skip).Value (d.invariant p e) V τ 0 C post μ
      (τ * ((407 * m + 24) * d.unit : ℕ) + O (.inl (b, n, q))
        (fun ws μ => ⨅ _ : ws.length = n, G (.inl (σ.put 0 (laid (unpack ws) ++ [none]), none)) μ) μ) := by
  have room : (pack q).length ≤ d.Y ∧ n ≤ d.Y := by
    have := r.cap
    have := posed.short
    have := posed.room
    rw [length_pack]
    omega
  have bits : 64 * ((pack q).length + 1) ≤ d.top := by
    have := r.cap
    have := posed.short
    have := r.area_le
    have := fit.high
    rw [length_pack]
    omega
  have answer := hx.gives (d.zone.low (pack q).length n) b q n bits (fit.hosted room)
  have ten := ten_le (d := d)
  have long : 10 * d.N ≤ d.N * d.unit := by nlinarith
  obtain ⟨holds, out, rfl, short, free⟩ := id posed
  rw [← out] at answer room hm
  let told (ws : List Word) (μ) := ⨅ _ : ws.length = s.cnt, G (.inl (σ.put 0 (laid (unpack ws) ++ [none]), none)) μ
  let Y (ws : List Word) (μ) := τ * ((402 * m + 23) * d.unit : ℕ) + told ws μ
  have failed ws (ne : ws.length ≠ s.cnt) : Y ws = ⊤ := funext fun μ => by simp [Y, told, ne]
  refine .le (Zone.Exec.value_seq (k := 10 * m) ((r.sinkCall room).mono (fun _ D ⟨down, asked⟩ μ => .seq_least
    (answer D _ _ _ Y μ asked (by omega) (admits.inside le_rfl asked.far (by omega))
      (fun _ h => (add_le_add_left (Nat.cast_le.2 ((Nat.add_le_add_right le_self_add _).trans h.2.1.room)) _).trans
        h.2.2) failed fun ws E μ wrote above => Value.least_le ?_)) (by omega)) hV admits tame_short (by omega)) ?_
  · have time : (401 * (s.cnt + 1) + (pack q).length + 3) * d.unit + (8 * m + 1) ≤ (402 * m + 23) * d.unit := by
      rw [← out]; nlinarith
    exact Zone.Exec.value (y := told ws) (.seq (k₁ := 8 * m + 1)
      ((r.raise (by omega) down wrote above).mono fun _ _ r₂ =>
      (Tr.resume wrote.length posed _ r₂).mono fun _ _ ⟨s₃, r₃, done⟩ μ =>
        (h _ _ _ μ r₃ done done.2.1).trans (le_iInf fun _ => le_rfl))) hV admits tame_resume
      (Nat.mul_le_mul_right _ (by omega))
  · have total : 10 * m + 30 * m + (402 * m + 23) * d.unit ≤ (407 * m + 24) * d.unit := by nlinarith
    beta_reduce
    grw [hx.good.le_apply (.inl (b, s.cnt, q)) Y told (τ * ((402 * m + 23) * d.unit : ℕ)) (fun _ _ _ => le_rfl) μ,
      ← total]
    exact le_of_eq (by rw [hm]; push_cast; ring)

/-- An action. -/
private theorem value_actC (stores : d.Stores σ D) (ok : a.Ok σ d.w d.Y) (hN : 4000 * a.cost σ + 30 * N ≤ d.N)
    (h : ∀ r s E μ, d.Rep s E → Done r s → s.out.length ≤ a.cost σ → post E μ ≤ G r μ) :
    (actC d.w xc rc a).Value (d.invariant p e) V τ 0 D post μ
      (τ * (4000 * a.cost σ * d.unit : ℕ) + a.value O σ G μ) := by
  obtain ⟨s, r, out, holds⟩ := stores
  obtain ⟨f, hr, keeps⟩ := hx.looks
  by_cases now : ∃ b, a = .ext b
  · obtain ⟨b, rfl⟩ := now
    obtain ⟨σ', n, q, rfl⟩ := ok
    have words : (pack q).length = (q.length + 63) / 64 := length_pack q
    rw [Act.value_ext]
    rw [Act.cost_ext] at *
    have answer s C μ := value_answer (p := p) (e := e) (b := b) (q := q) (n := n) (s := s) (C := C) (μ := μ) (σ := σ')
      fit hx hV rfl (by omega) fun r s E μ rep done out => h r s E μ rep done (by simp [out])
    refine .le (Zone.Exec.value_seq ((Tr.pose holds out rfl D r).mono
      (fun _ C ⟨s, r, posed⟩ μ => answer s C μ r posed) le_rfl) hV admits (tame_idle _)
      (Nat.mul_le_mul_right _ (by omega))) ?_
    rw [← add_assoc, ← mul_add, ← Nat.cast_add, ← Nat.add_mul]
    exact add_le_add_left (mul_le_mul_right (Nat.cast_le.2 (Nat.mul_le_mul_right _ (by omega))) _) _
  · obtain ⟨t, worth, act⟩ := Tr.act (d := d) hr keeps ok (not_exists.1 now)
    have same : actC d.w xc rc a = (Cmd.act a).code d.w (sweepC rc) := by
      cases a <;> first | rfl | exact absurd ⟨_, rfl⟩ now
    exact same ▸ (Zone.Run.value ((act s holds out D r).mono (fun p C ⟨s, r, done, short⟩ μ => h p s _ μ r done short)
      (Nat.mul_le_mul_right _ (by omega))) hV admits (Cmd.tame (tame_sweepC hr.tame) _)
      (Nat.mul_le_mul_right _ (le_of_add_le_left hN))).le (add_le_add_right (worth ..) _)

end Dims

/-! ## The run of the small machine -/

/-- The cells of the small machine, with the room to load the code. -/
abbrev cells (c : BinaryTree) (cap : ℕ) : ℕ := cap + ((boot c).1.length + 1) ^ 2

/-- The steps for a round of cost one, if the small machine runs `c` on at most `cap` cells. -/
@[expose] def roundCost (w : ℕ) (c : BinaryTree) (cap : ℕ) : ℕ :=
  Pointer.rate (table w) (cells c cap) * (((boot c).1.length + 1) ^ 2 + 1) + 6000 * (10 * (w + 1))

/-- The space of the small machine and of its frame. -/
@[expose] def guestSpace (w : ℕ) (c : BinaryTree) (cap : ℕ) : ℕ :=
  Pointer.space (table w) (cells c cap) + 20 * (w + 1)

private theorem write_nil (D : Store) (a : ℕ) : D.write a [] = D := by simp [Store.write]

theorem le_roundCost {w c cap} : 6000 * (10 * (w + 1)) ≤ roundCost w c cap := le_add_self

theorem _root_.QL.PBd.roundCost {Γ : Ctx} {cap : Γ.ι → ℕ} (h : PBd Γ cap) (w c) :
    PBd Γ fun i => roundCost w c (cap i) :=
  ((Pointer.pbd_rate (h.add (.const _))).mul (.const _)).add (.const _)

theorem _root_.QL.PBd.guestSpace {Γ : Ctx} {cap : Γ.ι → ℕ} (h : PBd Γ cap) (w c) :
    PBd Γ fun i => guestSpace w c (cap i) := (Pointer.pbd_space (h.add (.const _))).add (.const _)

private theorem cost_le {a : Act} {σ w Y} (ok : a.Ok σ w Y) : a.cost σ ≤ 1 + (σ 0).length := by
  cases a with
  | ext =>
    obtain ⟨τ, m, q, rfl⟩ := ok
    rw [Act.cost_ext]
    simp [Raw.laid]
    omega
  | stamp | halt =>
    obtain ⟨τ, l, rfl⟩ := ok
    simp [Act.cost]
  | _ => simp only [Act.cost]; omega

private theorem frameWords_le {w : ℕ} :
    Prog.frameWords (Pointer.asks (Order w)).inW (Pointer.asks (Order w)).outW 0 0 0 ≤ 8 * w + 17 := by
  have := card_order (w := w)
  simp [Prog.frameWords, Prog.wt_eq_one]
  omega

section
variable {d : Dims} {xc : Ext Ω Ξ} {rc : Code Ω Ξ} {Sx N r y : ℕ} {ω : Type} {V : FnT (effSig Θ) ω} {τ B : ℝ≥0∞}
  {O : FnT outerSig ω} {g M M' : ℕ∞} {σ : St} {μ : ω} {p : Pool} {C : Store} {post : Store → ω → ℝ≥0∞}
  (fit : d.Suits Sx) (hx : Serves xc rc V τ O Sx d.E N) (hV : V.Good ⊤) (large : 5000 ≤ r)
  (hN : r * (1 + d.Y) + 30 * N ≤ d.N) (low : y ≤ g)
include fit hx hV large hN low

/-- An order is carried out on stacks that may grow by `g` rows. -/
private theorem value_obeyC {a : Act} {x G} (offers : (d.tall r y).Offers σ x C) (ok : a.Ok σ d.w (d.Y + g))
    (h : ∀ (y : ℕ) res s E μ, y ≤ g → (d.tall r y).Rep s E → Dims.Done res s → s.out.length ≤ a.cost σ →
      post E μ ≤ G res μ) : (restoreC ;; actC d.w xc rc a).Value (d.growing r g p M) V τ 0 C post μ
      (τ * (5000 * d.unit * a.cost σ : ℕ) + a.value O σ G μ) := by
  obtain ⟨y₂, low', ok⟩ : ∃ y₂ : ℕ, y₂ ≤ g ∧ ∀ y, y₂ ≤ y → a.Ok σ d.w (d.Y + y : ℕ) := by
    cases a
    case push j _ =>
      obtain ⟨y₂, le, room⟩ := Dims.exists_tall (n := (σ j).length + 1) (Order.add_one_le_of_lt ok.2)
      exact ⟨y₂, le, fun _ _ => ⟨ok.1, Nat.cast_lt.2 (by omega)⟩⟩
    all_goals exact ⟨0, zero_le, fun _ _ => ok⟩
  refine Dims.climb (Nat.mono_cast.map_max.trans_le (max_le low low')) fun y le low => ?_
  replace offers := offers.taller (le_of_max_le_left le)
  replace ok := ok y (le_of_max_le_right le)
  have pos := a.cost_pos σ
  have ten := d.ten_le
  have cost : a.cost σ ≤ 1 + (d.Y + y) := (cost_le ok).trans (by gcongr; exact offers.stores.height)
  have few : 4000 * a.cost σ + 30 * N ≤ d.N + r * y := by
    have := Nat.mul_le_mul large cost
    simp only [mul_add] at this hN
    omega
  refine .le (Zone.Exec.value_seq (offers.run_restoreC.mono (fun _ _ stores μ => Dims.value_actC (fit.tall r y) hx hV
    stores ok few fun res s E μ => h y res s E μ low) le_rfl) hV Dims.admits tame_short
    (le_trans (by omega) (Nat.mul_le_mul few ten))) ?_
  rw [← add_assoc, ← mul_add, ← Nat.cast_add]
  exact add_le_add_left (mul_le_mul_right (Nat.cast_le.2 (show 1 + 4000 * a.cost σ * d.unit ≤ _ by nlinarith)) τ) _

/-- The rounds, from a store that holds the stacks, which may grow by `g` rows; the last round leaves `e` steps for each
word of the output. -/
theorem value_runC {c F} {cap e ρ : ℕ} (hρ : roundCost d.w c cap + 2 * e ≤ ρ) (room : d.Roomy r g M')
    (space : guestSpace d.w c cap + M' ≤ M) (stores : (d.tall r y).Stores σ C)
    (halted : ∀ (y : ℕ) o σ s E μ, y ≤ g → (d.tall r y).Rep s E → Dims.Halted o σ s →
      post E μ ≤ τ * (e * ((pack o).length + 1) : ℕ) + F (o, σ) μ)
    (hB : ∀ n, rounds O (τ * ρ) d.w cap (d.Y + g) F n (extC ⫶ nil) (c ⫶ nil) σ μ ≤ B) :
    (runC d.w c xc rc).Value (d.growing r g p M) V τ 0 C post μ B := by
  have ten := d.ten_le
  have wider : d.Roomy r g M := fun y low => (room y low).trans (le_add_self.trans space)
  have few (y) : 5 ≤ (d.tall r y).N * (d.tall r y).unit :=
    le_trans (by nlinarith) (Nat.mul_le_mul (le_add_right (le_of_add_le_left hN)) ten)
  let t := Pointer.rate (table d.w) (cells c cap)
  let u := 5000 * d.unit + 2 * e + 4
  let tie (ν : St × ω) (D : Store) (μ : ω) := ν.2 = μ ∧ ∃ y : ℕ, y ≤ g ∧ ∃ x, (d.tall r y).Offers ν.1 x D
  let ends := Act.halt.worth d.w O (τ * u) (d.Y + g) (Sum.elim ⊤ F)
  let most := ⨆ n, Pointer.turns (table d.w) (ordered d.w O (τ * u) (d.Y + g)) (τ * t) cap ends n (boot c).val (σ, μ)
  have guest := Pointer.goes_program (W := Watch.idle.foreign) (τ := τ) (B := most) (boot_spec c).1 le_rfl
    (good_ordered hx.good) rows_table le_rfl le_rfl fun n _ => le_iSup_of_le n le_rfl
  have paid {a : Act} {σ G G' μ} {k : ℕ} (le : ∀ res μ, G res μ ≤ τ * k + G' res μ)
      (hk : k ≤ (2 * e + 4) * a.cost σ) : τ * (5000 * d.unit * a.cost σ : ℕ) + a.value O σ G μ ≤
        τ * u * a.cost σ + a.value O σ G' μ := by
    grw [Act.value_le hx.good le, ← add_assoc, ← mul_add, ← Nat.cast_add, mul_assoc τ, ← Nat.cast_mul]
    exact add_le_add_left (mul_le_mul_right (Nat.cast_le.2 (by simp only [u]; nlinarith)) τ) _
  refine .seq_least (Dims.climb low fun y le low => (Zone.Exec.value (y := fun μ' => ⨅ _ : μ' = μ,
    τ * Prog.entryCost (Pointer.asks (Order d.w)).inW (Pointer.asks (Order d.w)).outW 0 0 0 0 0 +
      (0 + (τ + (τ * t * ((boot c).1.length + 1) ^ 2 + most)))) ((stores.taller le).run_enter.mono
      (fun _ D ⟨⟨x, offers⟩, zero, wide⟩ μ' => le_iInf ?_) le_rfl) hV Dims.admits tame_short (few y)).le ?_)
  · rintro rfl
    refine Value.least_le (.seq_least (Value.host (Z' := d.growing r g p M') (S := tie) (φ := 0) (ν := (σ, μ'))
      (ℓ := 0) (n := 0) (lv := 0) (X := fun _ => ends) hV ⟨⟨zero, zero, zero, rfl, zero⟩, ?_⟩ rfl ?_
      (fun D holds => Dims.growing_write (ws := []) (a := 0) room holds (Nat.zero_le _))
      (fun _ _ _ D q holds => Dims.growing_write room holds (by simp))
      (fun D ws len holds => Dims.growing_write wider holds (by omega)) le_rfl
      ⟨rfl, y, low, x, offers⟩ ?_ nofun
      (Goes.of_le (good_byCalls (good_ordered hx.good)) guest (fun _ _ => le_rfl) le_rfl) ?_))
    · simp only [guestSig, Arity.qsig, Wiring.site, QSig.mk.injEq]
      exact ⟨funext fun _ => zero, funext fun _ => wide, funext nofun, funext nofun⟩
    · refine le_trans ?_ space
      rw [add_right_comm, ← Nat.cast_add]
      exact add_le_add_left (Nat.cast_le.2 (Nat.add_le_add_left (by have := frameWords_le (w := d.w); omega) _)) _
    · rintro a _ ⟨⟩ q ⟨σ, _⟩ D μ Y ⟨rfl, y, low, x, offers⟩
      refine ⟨_, .of_iInf fun ok : a.1.Ok σ d.w (d.Y + g) => .seq_least (value_obeyC fit hx hV large hN low
        (G := fun res μ => τ * (4 : ℕ) + Sum.elim (fun p μ => Y (symW p.2) (p.1, μ)) ⊤ res μ)
        (by rwa [List.eq_nil_of_length_eq_zero (l := toWords q) (by simp [words_eq]), write_nil]) ok ?_), ?_⟩
      · rintro y (⟨σ', x⟩ | _) s E μ low rep done -
        swap
        · exact le_top.trans_eq (add_top _).symm
        refine Value.least_le (Dims.climb low fun y le low => (Zone.Exec.value (y := fun μ => τ + Y (symW x) (σ', μ))
          ((Dims.run_offerC (rep.taller le) done.2.1 done.1).mono (fun _ D offers μ => ?_) le_rfl) hV Dims.admits
          tame_short ((by decide : 3 ≤ 5).trans (few y))).le (le_of_eq (by simp only [Sum.elim_inl]; push_cast; ring)))
        refine add_le_add_right (iInf₂_le_of_le (σ', μ) ⟨rfl, y, low, _, offers⟩ ?_) τ
        rw [Pi.zero_apply, zero_add, offers.result, done.2.2]
      · rw [Pi.zero_apply, zero_add]
        exact add_le_add_right (iInf_mono fun _ => paid (fun _ _ => le_rfl) (by nlinarith [a.1.cost_pos σ])) _
    · rintro ⟨σ, μ⟩ D _ _ ⟨rfl, y, low, x, offers⟩
      rw [show readWords _ _ 0 = [] from rfl, write_nil]
      refine le_add_left (le_iInf fun ok => Value.least_le (.le (value_obeyC fit hx hV large hN low
        (G := fun res μ => τ * (2 * e * Act.halt.cost σ : ℕ) + Sum.elim ⊤ F res μ) offers ok ?_)
        (paid (fun _ _ => le_rfl) (Nat.mul_le_mul_right _ le_self_add))))
      rintro y (_ | ⟨o, σ'⟩) s E μ low rep done short
      · exact le_top.trans_eq (add_top _).symm
      · rw [done.out] at short
        exact (halted y o σ' s E μ low rep done).trans (add_le_add_left
          (mul_le_mul_right (Nat.cast_le.2 (by nlinarith [Act.halt.cost_pos σ])) τ) _)
  · have entry : 5 + Prog.entryCost (Pointer.asks (Order d.w)).inW (Pointer.asks (Order d.w)).outW 0 0 0 0 0 + 1 +
        t * ((boot c).1.length + 1) ^ 2 + (t + u) ≤ ρ := by
      have := frameWords_le (w := d.w)
      simp only [Prog.entryCost, Prog.wt_eq_one (a := 0) (by decide), u, roundCost, Dims.unit] at *
      nlinarith
    rw [iInf_pos rfl, zero_add, ← add_assoc, ← add_assoc, ← add_assoc, ENNReal.add_iSup]
    refine iSup_le fun n => (boot_spec c).2 ▸ (turns_le_rounds hx.good ?_ n).trans (hB _)
    grw [← entry]
    exact le_of_eq (by push_cast; ring)

end

end QL.Tape
