/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Recorder
public import QLStatement.Base.Machine.Run
public import QLStatement.Base.Model.Oracle
public import QLStatement.Base.Tie.Text.Basic

/-! TRUSTED. A program executes a text: what a run of the machine shows, and «each branch that occurs shows an execution
of the text». The values of the printed lines are shown through the recorder (`Voices`). -/

public section

namespace QL

open Crypto Prog

variable {Ω α β : Type} {ar : Arity Ω Empty}

/-! ## Events of a run -/

/-- What is done to the qubits, by their positions in the bank. -/
inductive QAct : Type
  | gate (g : Gate) (qs : Fin g.numQubits → ℕ)
  | read (q : ℕ) (b : Bool)
  /-- `k` new qubits on top of `top` qubits -/
  | fresh (top k : ℕ)
  /-- the top `k` qubits are discarded -/
  | free (k : ℕ)

/-- An exchange with an oracle, a word sent to the recorder, an act on qubits. -/
inductive Event (ar : Arity Ω Empty) : Type
  | call (e : Exchange ar.inLen ar.outLen)
  | note (x : Word)
  | act (a : QAct)

/-- An exchange as an event. -/
@[expose] def Event.ofExchange : Exchange (recording ar).inLen (recording ar).outLen → Event ar
  | ⟨none, x, _⟩ => .note x
  | ⟨some o, q, a⟩ => .call ⟨o, q, a⟩

/-- What the step from `c` to `c'` does to the qubits. -/
@[expose] def stepActs {χ : Type} (c c' : Cfg Ω Empty χ) : List QAct :=
  match c.a.prog.at? c.a.pc with
  | some (.qgate g rs) =>
    ((qubits c.a.win c.a.w c.bank.W g.numQubits fun j => c.C.aregs (rs j)).map fun q => .gate g (q.1 ·)).toList
  | some (.measure d r) =>
    ((qubits c.a.win c.a.w c.bank.W 1 fun _ => c.C.aregs r).map fun q => .read (q.1 0) (c'.C.regs d = 1)).toList
  | _ => if c.bank.W < c'.bank.W then [.fresh c.bank.W (c'.bank.W - c.bank.W)]
    else if c'.bank.W < c.bank.W then [.free (c.bank.W - c'.bank.W)] else []

/-- The branches after `fuel` transitions (`Prog.exec`), each with its events, the first one first. -/
@[expose] noncomputable def traces [DecidableEq Ω] (O : Oracle (recording ar)) :
    (fuel : ℕ) → Cfg (Adjoin Ω) Empty (Transcript (recording ar)) →
      List (Cfg (Adjoin Ω) Empty (Transcript (recording ar)) × List (Event ar))
  | 0, c => [(c, [])]
  | fuel + 1, c => (step _ O nofun c).flatMap fun r => (traces O fuel r.1).map fun r' =>
      (r'.1, (r.1.side.take (r.1.side.length - c.side.length)).map .ofExchange ++ (stepActs c r.1).map .act ++ r'.2)

/-! ## A program executes a text -/

/-- An event with all the ways in which the run may go on from it, the event included. -/
abbrev Sight (ar : Arity Ω Empty) : Type := Event ar × Set (List (Event ar))

/-- The events `es` of one of the runs `T`. -/
@[expose] def annotate (T : Set (List (Event ar))) (es : List (Event ar)) : List (Sight ar) :=
  es.mapIdx fun i e => (e, {r | es.take i ++ r ∈ T})

/-- Qubits are taken or given back, as a program does when it enters or leaves a subprogram. -/
@[expose] def Idle (l : List (Sight ar)) : Prop := ∀ e ∈ l, ∃ top k, e.1 = .act (.fresh top k) ∨ e.1 = .act (.free k)

section
variable (ar) [DecidableEq Ω] (fair : Exchange ar.inLen ar.outLen → Prop) (ps : List ℕ) (input : List Word)

/-- Some branch of `P'` that halts and has positive weight shows the events `es`, all its exchanges are `fair`, and
`r` is its output. -/
@[expose]
def Occurs (P' : Prog (Adjoin Ω) Empty) (O : Oracle ar) {m : ℕ} (r : BitVec m) (es : List (Event ar)) : Prop :=
  ∃ fuel c, (c, es) ∈ traces (O.adjoin fun _ _ => 0) fuel
      (P'.atStart ps input) ∧
    c.Final ∧ c.bank.qs.trace ≠ 0 ∧ (∀ e, .call e ∈ es → fair e) ∧ r = readBits c.C.mem (c.C.aregs 0) m

/-- Told `ps` and given `input`: every branch that occurs of `P`, with calls of the recorder put in (`Voices`), shows a
complete execution in `B`, then idle events only, and its `m` bits of output spell the output of this execution. Nothing
is said of runs that do not halt, nor of what is computed between two events, nor of whether a recorded value is the one
that is used later. -/
@[expose] def Executes (P : Prog Ω Empty) (B : Behavior (Sight ar) α) {m : ℕ} (spells : BitVec m → α → Prop) : Prop :=
  ∃ P', Voices P' P ∧ ∀ O (r : BitVec m) es, Occurs ar fair ps input P' O r es →
    ∃ l last a, annotate {es' | ∃ r' : BitVec m, Occurs ar fair ps input P' O r' es'} es = l ++ last ∧ Idle last ∧
      B l (some a) ∧ spells r a

end

/-- The word is zero («failure»), or it spells the output. -/
@[expose]
def orFailure {m : ℕ} (spells : BitVec m → α → Prop) (r : BitVec m) (o : Option α) : Prop := o.elim (r = 0) (spells r)

/-! ## How calls are seen -/

/-- A call that is seen whole or not at all: `R a l` if it shows the events `l` and returns `a`. -/
@[expose] def Behavior.once {E : Type} (R : α → List E → Prop) : Behavior E α :=
  fun l o => l = [] ∧ o = none ∨ ∃ a, R a l ∧ ∀ b ∈ o, b = a

/-- The same after idle events. -/
@[expose] def Behavior.framed (B : Behavior (Sight ar) α) : Behavior (Sight ar) α :=
  fun l o => ∃ first l', l = first ++ l' ∧ Idle first ∧ B l' o

namespace Display

/-- Calls as `B` says; of a value, the words that hold it are sent to the recorder. Idle events may precede either. -/
@[expose] def onMachine {S : Interface} (B : ∀ q, Behavior (Sight ar) (S.Answer q)) : Display S (Sight ar) :=
  ⟨fun q => (B q).framed, fun v => .framed (.once fun _ l => l.map (·.1) = (wordsOf v).map .note)⟩

/-- No calls. -/
@[expose] def plain : Display noInterface (Sight ar) := onMachine fun q : Empty => q.elim

/-- `n` bits are the lowest bits of `n` words that the coin returns. -/
@[expose] def coin : Display coinSig (Sight ar.withCoin) := onMachine fun n l o =>
  ∃ xs : List Word, l.map (·.1) = xs.map (fun x => .call ⟨none, (0 : BitVec 0), x⟩) ∧ xs.length ≤ n ∧
    ∀ a ∈ o, xs.map (·.getLsbD 0) = .ofFn a

/-- The query `x` is written in a word for the oracle; `read x a y` if the answer `a` is taken for `y`. -/
@[expose] def oracle {I : Type} {O : I → Type} [Enc I] {W : ℕ} (read : ∀ x, BitVec W → O x → Prop) :
    Display ⟨I, O⟩ (Sight (oracleAndCoin W)) := onMachine fun x => .once fun y l =>
  ∃ q a, Common.IsQuery q x ∧ read x a y ∧ l.map (·.1) = [.call ⟨some none, q, a⟩]

end Display

/-! ## The formats of programs -/

section
variable [Enc α] [Enc β]

/-- In the format of `FPBy`, `Maps`: `V`, given `x`, executes `t`. That it is classical is said by the bound for the
time. -/
@[expose] def MapsBy (V : Prog Empty Empty) (C : ℕ) (x : α) (t : Alg noInterface β) : Prop :=
  ∀ κ input, Gives κ input x → Executes .empty ⊤ [κ] input V (t.Shown .plain) (m := (64 * κ) ^ C) Says

/-- `V` computes `f i` from `x i` in polynomial time, and executes `t i`. -/
@[expose] def FPByText (V : Prog Empty Empty) (C : ℕ) {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]
    (x : ∀ i, α i) (t : ∀ i, Alg noInterface (β i)) (f : ∀ i, β i) : Prop :=
  FPBy V C x f ∧ ∀ i, MapsBy V C (x i) (t i)

/-- In the format of `TimeWithOracles`: given `x`, `P` behaves as `B`. That it is classical is said by the bound for the
time. -/
@[expose] def BehavesOn [DecidableEq Ω] (fair : Exchange ar.inLen ar.outLen → Prop) (P : Prog Ω Empty) (x : α)
    (B : Behavior (Sight ar) β) (told : List ℕ := [(wordsOf x).length]) : Prop :=
  ∃ m, Executes ar fair told (wordsOf x) P B (m := m) Says

/-- In the format of `TimeWithOracles`: given `x`, the program `P`, which has no oracle, executes `t`. -/
@[expose] def RunsText (P : Prog Empty Empty) (x : α) (t : Alg noInterface β) : Prop :=
  BehavesOn ⊤ P x (t.Shown (.plain (ar := .empty)))

namespace Common

variable {I : Type} {O : I → Type}

/-- One oracle, which may give no answer. -/
@[expose, reducible] def askSig (I : Type) (O : I → Type) : Interface := .fn I fun x => Option (O x)

/-- The answers of an oracle that solves every instance of `A`. -/
@[expose] def Search.ans (A : Search I O) :
    AllowedAnswers (askSig I O) := fun x o => A.IsInstance x → ∃ y ∈ o, A.IsSolution x y

/-- Coins and one oracle. -/
abbrev Ask (I : Type) (O : I → Type) : Interface := coinSig ⊞ askSig I O

/-- `n` fair bits. -/
@[expose] def toss (n : ℕ) : Alg (Ask I O) (Fin n → Bool) := .ask (S := Ask I O) (.inl n)

/-- A query. -/
@[expose] def query (x : I) : Alg (Ask I O) (Option (O x)) := .ask (S := Ask I O) (.inr x)

variable [Enc I] [∀ x, Enc (O x)]

/-- The coin and the oracle. When `x` is asked, the words have room for every object of size at most `bd x` (size `n`
takes `2 n - 1` bits); the answer is `none` if the word holds no such object. -/
@[expose] def askDisplay (bd : I → ℕ) (W : ℕ) : Display (Ask I O) (Sight (oracleAndCoin W)) :=
  Display.coin.add (.oracle fun x a o => 2 * bd x ≤ W ∧ ∀ y, o = some y ↔ Holds a y ∧ (enc y).size ≤ bd x)

/-- Told `u` and given `x`, `P` behaves as `B` as long as the exchanges are `fair`. -/
@[expose] def PolyOracleProgram.Behaves (P : PolyOracleProgram) (u : ℕ) (x : α)
    (fair : ∀ W, Exchange (oracleAndCoin W).inLen (oracleAndCoin W).outLen → Prop)
    (B : ∀ W, Behavior (Sight (oracleAndCoin W)) (Option β)) : Prop :=
  ∀ κ input, Gives κ input x → QL.Executes (oracleAndCoin (P.width κ u)) (fair _) [κ, u] input P.prog (B _)
    (m := P.width κ u) (orFailure Says)

/-- Told `u` and given `x`, whatever the oracle answers, `P` executes `t`. -/
@[expose] def PolyOracleProgram.Executes (P : PolyOracleProgram) (u : ℕ) (x : α) (bd : I → ℕ)
    (t : Alg (Ask I O) (Option β)) : Prop :=
  P.Behaves u x (fun _ => ⊤) fun W => t.Shown (askDisplay bd W)

/-- The word that the oracle returns to a query `x` holds an answer that a law in `L x` allows, as far as it fits. -/
@[expose] def OracleClass.Fair (L : OracleClass I O) (W : ℕ) :
    Exchange (oracleAndCoin W).inLen (oracleAndCoin W).outLen → Prop
  | ⟨some none, q, a⟩ => ∀ x, IsQuery (W := W) q x → ∃ μ ∈ L x, ∃ o ∈ μ.support,
      ∀ y, Holds (m := W) a y ↔ o = some y ∧ (bitsOf y).length ≤ W
  | _ => True

/-- Oracles of `L` exist. Told `u` and given `x`, `P` executes `t` as long as the oracle answers as `L` allows. -/
@[expose]
def PolyOracleProgram.ExecutesOn (P : PolyOracleProgram) (u : ℕ) (x : α) (bd : I → ℕ) (L : OracleClass I O)
    (t : Alg (Ask I O) (Option β)) : Prop :=
  L.Total ∧ P.Behaves u x L.Fair fun W => t.Shown (askDisplay bd W)

/-- Instances of `B` have solutions. Told `u` and given `x`, `P` executes the deterministic text `t` as long as the
oracle answers instances by solutions; each answer is the object that the word holds. -/
@[expose] def PolyOracleProgram.ExecutesWith (P : PolyOracleProgram) (u : ℕ) (x : α) (B : Search I O)
    (t : Alg ⟨I, O⟩ β) : Prop :=
  B.Total ∧ ∀ κ input,
    Gives κ input x → QL.Executes (oracleAndCoin (P.width κ u)) ((B.spec 1).Fair _) [κ, u] input P.prog
    (t.Shown (.oracle fun _ a y => Holds a y)) (m := P.width κ u) Says

/-- Told `u` and given `x`, the quantum program `P` behaves as `B`. -/
@[expose] def PolyQuantumProgram.Behaves (P : PolyQuantumProgram) (u : ℕ) (x : α)
    (B : Behavior (Sight .empty) (Option β)) : Prop :=
  ∀ κ input, Gives κ input x → QL.Executes .empty ⊤ [κ, u] input P.prog B (m := P.width κ u) (orFailure Says)

end Common

end

end QL
