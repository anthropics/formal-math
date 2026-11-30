/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Guest.Replay
public import QLStatement.Base.Tie.Run.Trace
public import QLStatement.Base.Tie.Text.Loops

/-! TRUSTED. A program of the machine is run inside an algorithm and «stopped when it exceeds the bound for its running
time». -/

public section

namespace QL

open Crypto Prog

namespace Machine

/-- The instruction `a := a and a` stands for a call of the recorder. -/
@[expose] def voiced {Ω Ξ : Type} : Atom → Instr (Adjoin Ω) Ξ
  | .op f d a b => if f = .and ∧ a = d ∧ b = d then .call (.name none) d else .atom (.op f d a b)
  | u => .atom u

mutual
/-- The calls of the recorder are put back: `Voices (louder P) P`, and the other programs that voice `P` differ from
`louder P` in the spelling of `d := d or d` only. -/
@[expose] def louder : {Ω Ξ : Type} → Prog Ω Ξ → Prog (Adjoin Ω) Ξ
  | _, _, .nil => .nil
  | _, _, .cons (.call (.name o) a) P => .cons (.call (.name (some o)) a) (louder P)
  | _, _, .cons (.call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) wid emb A h hq fr) a) P =>
      .cons (.call (.text wid emb A (fun o => louderBound some (h o)) (fun o => louderBound id (hq o)) fr) a) (louder P)
  | _, _, .cons (.atom u) P => .cons (voiced u) (louder P)
  | _, _, .cons (.aje a b t) P => .cons (.aje a b t) (louder P)
  | _, _, .cons (.qgate g rs) P => .cons (.qgate g rs) (louder P)
  | _, _, .cons (.measure d a) P => .cons (.measure d a) (louder P)
  | _, _, .cons (.qcall o a) P => .cons (.qcall o a) (louder P)
  | _, _, .cons (.jmp t) P => .cons (.jmp t) (louder P)
  | _, _, .cons (.jz c t) P => .cons (.jz c t) (louder P)
/-- The same in a handler; a name `o` that is handed on is now called `n o`. -/
@[expose] def louderBound : {Ω Ξ : Type} → {N N' : Type} → (N → N') → Binding Ω Ξ N → Binding (Adjoin Ω) Ξ N'
  | _, _, _, _, _, .code P => .code (louder P)
  | _, _, _, _, n, .same o => .same (n o)
end

/-- The register that the next instruction names first, if it is a store instruction: the data register or address
register with this number is assigned, or the cell at this address. For other instructions, `0`. -/
@[expose] def assignee {Ω Ξ : Type} (a : Act Ω Ξ) : ℕ :=
  match a.prog.at? a.pc with
  | some (.atom u) => match u with
    | .const r _ | .op _ r .. | .aget r _ | .ld r _ | .st r _ => r
    | .aset r _ | .aadd r _ | .asub r _ | .acopy r _ | .ald r .. => r
  | _ => 0

/-- The position, the data register and the address register with the number `r`, and the cell at this address. -/
@[expose] def glance {Ω Ξ χ : Type} (c : Control Ω Ξ χ) (r : ℕ) : List ℕ :=
  [c.a.pc, (c.C.regs r).toNat, c.C.aregs r, (c.C.mem (c.C.aregs r)).toNat]

end Machine

section
variable {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {S : Interface}
  (h : ∀ o, BitVec (ar.inLen o) → ℕ → Alg S (Option (BitVec (ar.outLen o) × ℕ))) (m : ℕ)

/-- The transition of a classical program from `c`, if `O` answers: the state, with the exchange made, and the steps.
(Of a program that measures, the first branch.) -/
@[expose] noncomputable def transition (O : Oracle ar) (c : Cfg Ω Empty (Transcript ar)) :
    Cfg Ω Empty (Transcript ar) × ℕ := ((step ar O nofun { c with side := [] }).headD (c, {})).map id (·.own)

/-- At most `fuel` transitions from `c` of a program that records; `left` steps may still be taken. `h` answers the
calls: it is given the steps that are left and returns the number of steps that it has taken with the answer. The run is
stopped («failure») where it would take more steps, and if `h` gives up; else the output comes with the steps that are
left. A word for the recorder is recorded; this counts as one step, as the instruction does that stands for it in the
silent program. After every other transition that is no call of an oracle, the steps that are left, the position and,
for a store instruction, what was assigned are recorded. -/
@[expose] noncomputable def Alg.carryOn :
    (fuel left : ℕ) → Cfg (Adjoin Ω) Empty (Transcript (recording ar)) → Alg S (Option (BitVec m × ℕ))
  | 0, _, _ => pure none
  | fuel + 1, left, c =>
    let (c', k) := transition (ar := recording ar) 0 c
    if c.Final then pure (some (readBits c.C.mem (c.C.aregs 0) m, left)) else
    match c'.side with
    | [] => if left < k then pure none else
      (note (enc (left - k, Machine.glance c'.toControl (Machine.assignee c.a)))).bind fun _ =>
        carryOn fuel (left - k) c'
    | ⟨none, x, _⟩ :: _ => if left < 1 then pure none
      else (note (enc x.toNat)).bind fun _ => carryOn fuel (left - 1) c'
    | ⟨some o, q, _⟩ :: _ => if left < k then pure none else (h o q (left - k)).andThen fun a =>
      if left - k < a.2 then pure none else
        carryOn fuel (left - k - a.2) (transition (ar := recording ar) (Function.update 0 (some o) fun _ _ => a.1) c).1

/-- The program `P` (meant for a classical one), told `ps` and given `input`, is stopped when it and the answers to its
calls exceed `N` steps in total, or when `h` gives up; its text and `ps` are counted as in `Prog.run`, and `m` bits of
its output are read. -/
@[expose] noncomputable def Alg.forTotal (P : Prog Ω Empty) (ps : List ℕ) (input : List Word) (N : ℕ) :
    Alg S (Option (BitVec m × ℕ)) :=
  if N < P.length + (ps.map wt).sum then pure none else carryOn h m (N + 1) (N - (P.length + (ps.map wt).sum))
    ((Machine.louder P).atStart ps input)

variable (h : ∀ o, BitVec (ar.inLen o) → Alg S (Option (BitVec (ar.outLen o))))

/-- The time of an answer is not counted. -/
@[expose] def Alg.untimed (o) (q : BitVec (ar.inLen o)) (_ : ℕ) : Alg S (Option (BitVec (ar.outLen o) × ℕ)) :=
  (h o q).andThen fun a => pure (some (a, 0))

/-- The program `P`, told `ps` and given `input`, is run for at most `T` steps of its own. -/
@[expose] noncomputable def Alg.forSteps (m : ℕ) (P : Prog Ω Empty) (ps : List ℕ) (input : List Word) (T : ℕ) :
    Alg S (Option (BitVec m)) :=
  (forTotal (untimed h) m P ps input T).andThen fun r => pure (some r.1)

end

namespace Common

variable {I α : Type} (O : I → Type) (γ : Type) [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc γ]

open Classical in
/-- A word of the coin is 64 tosses. The query that a word holds is put to the oracle, and the answer is written; no
answer is given to a word that holds no query. -/
@[expose] noncomputable def passOn {W : ℕ} :
    ∀ o, BitVec ((oracleAndCoin W).inLen o) → Alg (Ask I O) (Option (BitVec ((oracleAndCoin W).outLen o)))
  | none, _ => (toss 64).bind fun ω => .pure (some (.ofFnLE ω))
  | some none, q => if h : ∃ x, IsQuery (W := W) q x then
      (query h.choose).bind fun o => .pure (some (writeAns W o)) else .pure none

open Classical in
/-- The classical program `P`, told `u` and given `x`, stopped («failure») when it exceeds the bound for its steps or
sends a word that holds no query; an output that spells no object is a failure too. -/
@[expose] noncomputable def PolyOracleProgram.clocked (P : PolyOracleProgram) (u : ℕ) (x : α) :
    Alg (Ask I O) (Option γ) :=
  (Alg.forSteps (ar := oracleAndCoin (P.wide u x)) (passOn O) (P.wide u x) P.prog [(wordsOf x).length, u] (wordsOf x)
    (P.time (wordsOf x).length u)).andThen fun r => .pure (if h : ∃ y, Says r y then some h.choose else none)

end Common

end QL
