/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Interpreter.Loops

/-! # The interpreter's commands

An instruction is a request to the bank (`operands`) and an effect on the classical state (`effect`). -/

namespace Crypto.Complexity.Interpreter

open Commands Flat Requests

variable {X : Type}

/-! ## Blocks -/

/-- `cnt` entries written to `t` from `dst` on; `get` puts into `val` the value for the place `src`, which moves
along. -/
@[expose] public def fill (get : NumOp Reg Tab (Flags X)) (t : Tab) : Command X :=
  times .cnt (.act get ;; .act (.put t .dst .val) ;; inc .src ;; inc .dst)

/-- `cnt` entries from `src` in `t` to `dst` in `t'`. -/
public abbrev copyWords (t t' : Tab) : Command X := fill (.get .val t .src) t'

/-- `cnt` bits likewise: whole words, then the low bits of one more. The scratch is cleared. -/
@[expose] public def copyBits (t t' : Tab) : Command X :=
  peel .cnt 6 ;; .act (.load fun v => { v with y := v.x }) ;; copyWords t t' ;;
    .ite (·.y = 0) .skip (.act (.get .val t .src) ;; peel .val 64 ;;
      .act (.load fun v => { v with x := .ofNat _ (v.x.toNat % 2 ^ v.y.toNat) }) ;; ofWord .val ;;
      .act (.put t' .dst .val)) ;; tidy

/-- The `cnt` words of `t` below `src`, highest first, become lower digits of `a` in base `2 ^ 64`. -/
@[expose] public def loadWords (t : Tab) : Command X :=
  times .cnt (dec .src ;; .act (.get .val t .src) ;; scale .a 64 ;; .act (.add .a .val))

/-! ## Instructions -/

/-- The frame at depth `d` notes the window of the caller. -/
@[expose] public def noteCaller (d : ℕ) : Command X :=
  .act (.copyTab (.caller d) .win) ;; .act (.copy (.callerW d) .width)

/-- The frame of a coherent call: no result, no new qubit. -/
@[expose] public def noteLending (d : ℕ) : Command X :=
  .act (.zero (.result d)) ;; .act (.zero (.bits d)) ;; .act (.zero (.qubits d)) ;; noteCaller d

/-- The number of fresh qubits of a guest. -/
@[expose] public def fresh (r : Reg) (u : ℕ) (rk : Option ℕ) : Command X := rk.elim (.act (.zero r)) (fetch r (.areg u))

/-- The link of guest `ν`, from the registers of its host `u`. -/
@[expose] public def noteLink (u ν : ℕ) (fr : Callee.Frame) (r : ℕ) : Command X :=
  fetch (.buf ν) (.areg u) r ;; fetch .a (.areg u) fr.ℓ ;; .act (.add (.buf ν) .a) ;;
    fetch .a (.areg u) fr.n ;; .act (.add (.buf ν) .a) ;; .act (.zero .a) ;; .act (.zero .key) ;;
    .act (.copyTab (.saved ν) (.areg u)) ;; .act (.copyTab (.host ν) .win) ;; .act (.copy (.hostW ν) .width)

/-- The bank grows by `width` positions, which become the window. The scratch is cleared. -/
@[expose] public def openWin : Command X :=
  (.act (.clear .win) ;; .act (.zero .dst) ;; .act (.copy .cnt .width) ;; .act (.copy .src .bank)) ;;
    fill (.copy .val .src) .win ;; .act (.copy .bank .src) ;; tidy

/-- The window becomes its block of `cnt` positions from `src`, then the host's window (`dst` starts at 0). The scratch
is cleared. -/
@[expose] public def lend (ν : ℕ) : Command X :=
  copyWords .win .new ;; (.act (.zero .src) ;; .act (.copy .cnt (.hostW ν))) ;; copyWords (.host ν) .new ;;
    .act (.copyTab .win .new) ;; .act (.copy .width .dst) ;; tidy

/-- Tell the program the outcome of the test. -/
public abbrev tell : Command X := .act (.load fun v => { v with taken := v.flag })

/-- What an instruction does to the classical state, given the reply. The scratch holds 0 before, and is cleared at the
end. -/
@[expose] public def effect : Instruction → Command X
  | .atom u (.const d w) => const .a w.toNat ;; assign (.dreg u) d .a ;; tidy
  | .atom u (.op f d a b) => fetch .a (.dreg u) a ;; peel .a 64 ;; .act (.load fun v => { v with y := v.x }) ;;
      fetch .a (.dreg u) b ;; peel .a 64 ;; .act (.load fun v => { v with x := f.eval v.y v.x }) ;; ofWord .a ;;
      assign (.dreg u) d .a ;; tidy
  | .atom u (.aset a d) => fetch .a (.dreg u) d ;; assign (.areg u) a .a ;; tidy
  | .atom u (.aget d a) => fetch .a (.areg u) a ;; peel .a 64 ;; ofWord .a ;; assign (.dreg u) d .a ;; tidy
  | .atom u (.aadd a d) => fetch .a (.areg u) a ;; fetch .b (.dreg u) d ;; .act (.add .a .b) ;;
      assign (.areg u) a .a ;; tidy
  | .atom u (.asub a d) => fetch .a (.areg u) a ;; fetch .b (.dreg u) d ;; .act (.sub .a .b) ;;
      assign (.areg u) a .a ;; tidy
  | .atom u (.acopy a b) => fetch .a (.areg u) b ;; assign (.areg u) a .a ;; tidy
  | .atom u (.ald a p l) => (fetch .src (.areg u) p ;; fetch .cnt (.areg u) l ;; .act (.add .src .cnt)) ;;
      loadWords (.mem u) ;; assign (.areg u) a .a ;; tidy
  | .atom u (.ld d a) => fetch .a (.areg u) a ;; .act (.get .b (.mem u) .a) ;; assign (.dreg u) d .b ;; tidy
  | .atom u (.st a d) => fetch .a (.areg u) a ;; fetch .b (.dreg u) d ;; .act (.put (.mem u) .a .b) ;; tidy
  | .aje u a b => fetch .a (.areg u) a ;; fetch .b (.areg u) b ;; equal .a .b ;; tell ;; tidy
  | .jz u c => fetch .a (.dreg u) c ;; isZero .a ;; tell ;; tidy
  | .jmp | .qgate .. => tidy
  | .measure u d _ => .act (.shift .a (·.reply)) ;; assign (.dreg u) d .a ;; tidy
  | .call g u ν d i o r => (fetch .src (.areg g) r ;; fetch (.result d) (.saved ν) i ;; peel (.result d) 6 ;;
      .ite (·.x = 0) .skip (inc (.result d)) ;; .act (.add (.result d) .src) ;; fetch (.bits d) (.saved ν) o ;;
      .act (.zero (.qubits d)) ;; noteCaller d ;; .act (.copyTab .win (.host ν)) ;; .act (.copy .width (.hostW ν)) ;;
      .act (.copy .dst (.buf ν)) ;; fetch .cnt (.saved ν) i) ;; copyBits (.mem g) (.mem u)
  -- the block must end inside the window and have a length `cnt` other than 0, which `dst` holds
  | .qcall g ν d i o r => (fetch .src (.areg g) r ;; fetch .cnt (.saved ν) i ;; fetch .a (.saved ν) o ;;
      .act (.add .cnt .a) ;; .act (.copy .a .src) ;; .act (.add .a .cnt) ;; atMost .a .width ;;
      .act (.eq .cnt .dst fun v β => { v with flag := v.flag && !β }) ;; tell) ;;
      .ite (·.flag) (noteLending d ;; lend ν) tidy
  | .enter u ν d fr r => (noteLink u ν fr r ;; noteCaller d ;; fresh .width u fr.k ;;
      .act (.copy (.qubits d) .width) ;; fetch (.bits d) (.areg u) fr.n ;; scale (.bits d) 6 ;;
      .act (.clear (.mem ν)) ;; .act (.clear (.areg ν)) ;; .act (.clear (.dreg ν)) ;;
      fetch .a (.areg u) fr.lv ;; assign (.areg ν) 1 .a ;; fetch .src (.areg u) r ;; fetch .cnt (.areg u) fr.ℓ ;;
      .act (.copy (.result d) .src) ;; .act (.add (.result d) .cnt)) ;; copyWords (.mem u) (.mem ν) ;; openWin
  | .ret u g d => (.act (.copyTab .win (.caller d)) ;; .act (.copy .width (.callerW d)) ;;
      .act (.sub .bank (.qubits d)) ;; fetch .src (.areg u) 0 ;; .act (.copy .dst (.result d)) ;;
      .act (.copy .cnt (.bits d))) ;; copyBits (.mem u) (.mem g)

/-- Make request `ρ`. -/
public abbrev request (ρ : Request (Fin 3)) : Command X := .act (.load fun v => { v with req := ρ })

/-- Withdraw the request if the test came out true. -/
public abbrev withdraw : Command X := .act (.load fun v => { v with req := if v.flag then .none else v.req })

/-- Operand `j`: own qubit `a` as a position of the bank, other than the earlier operands. -/
@[expose] public def operand (u a : ℕ) (j : Fin 3) : Command X :=
  fetch .a (.areg u) a ;; atMost .width .a ;; withdraw ;; .act (.get (.opd j) .win .a) ;;
    .seqs (((List.finRange 3).filter (· < j)).map fun i => equal (.opd i) (.opd j) ;; withdraw)

/-- Request `ρ`, on the own qubits named in the address registers `rs`. -/
@[expose] public def requestOn (ρ : Request (Fin 3)) (u : ℕ) {k : ℕ} (hk : k ≤ 3) (rs : Fin k → ℕ) : Command X :=
  request ρ ;; .seqs (List.ofFn fun j => operand u (rs j) (j.castLE hk))

/-- What an instruction requests of the bank: the request in `req`, its operands in binary in `opd`. -/
@[expose] public def operands : Instruction → Command X
  | .qgate u g rs => requestOn (.gate g (·.castLE g.numQubits_le)) u g.numQubits_le rs
  | .measure u _ a => requestOn (.meas 0) u (k := 1) (by decide) fun _ => a
  | .enter u _ _ fr _ => request (.resize 0) ;; fresh (.opd 0) u fr.k ;; .act (.add (.opd 0) .bank)
  | .ret _ _ d => request (.resize 0) ;; .act (.copy (.opd 0) .bank) ;; .act (.sub (.opd 0) (.qubits d))
  | _ => .skip

/-- The operands in unary on the counters. -/
@[expose] public def count : Command X := .seqs ((List.finRange 3).map fun j => times (.opd j) (.act (.tick j))) ;; tidy

/-- Ask the bank, then clear request and counters. -/
@[expose] public def ask : Command X :=
  .act (.ask (·.req) fun v m => { pc := v.pc, reply := m }) ;; .seqs ((List.finRange 3).map fun j => .act (.reset j))

open Classical in
/-- The command `code ι` for the instruction `ι` at the present place. -/
@[expose] public noncomputable def dispatch (F : Program) (code : Instruction → Command F.Place) : Command F.Place :=
  .cases (·.pc) (fun x => (F.instr x).elim .skip code) Finset.univ.toList

/-- The command for the instruction at the present place is found. -/
public theorem grows_dispatch {F : Program} {code ι k m} {a b : State F.Place} {x} (hi : F.instr x = some ι)
    (pc : a.v.pc = x) (h : Grows numSize k (code ι) a b m) : Grows numSize k (dispatch F code) a b m := by
  classical exact .cases (by simp) (by simpa only [pc, hi] using! h)

/-- One step of the flat machine: the request, the reply, the effect, the next place. -/
@[expose] public noncomputable def step (F : Program) : Command F.Place :=
  dispatch F operands ;; count ;; ask ;; dispatch F effect ;; .act (.load fun v => { pc := F.next v.pc v.taken })

/-! ## Input and output, bit by bit -/

/-- Bit `cnt` of store 0 from `src` on: its word to `x`, the address to `a`, the place to `y`. -/
@[expose] public def locate : Command X :=
  .act (.copy .a .cnt) ;; peel .a 6 ;; .act (.load fun v => { v with y := v.x }) ;; .act (.add .a .src) ;;
    .act (.get .val (.mem 0) .a) ;; peel .val 64

/-- Read a bit to `reply`; `flag` says whether there was one. -/
public abbrev readBit : Command X := .act (.read fun v o => { v with flag := o.isSome, reply := o.getD false })

/-- The bit in `reply` becomes bit `cnt` of the memory of store 0. -/
@[expose] public def absorb : Command X :=
  locate ;; .act (.load fun v => { v with x := if v.reply then v.x ||| .twoPow _ v.y.toNat else v.x }) ;; ofWord .val ;;
    .act (.put (.mem 0) .a .val) ;; inc .cnt

/-- The input into the memory of store 0, its length into address register 1. -/
@[expose] public def input : Command X :=
  readBit ;; .loop (·.flag) (absorb ;; readBit) ;; assign (.areg 0) 1 .cnt ;; tidy

/-- Write the bit before `cnt`, and test whether it was the first. -/
@[expose] public def emit : Command X :=
  dec .cnt ;; locate ;; .act (.write fun v => v.x.getLsbD v.y.toNat) ;; isZero .cnt

/-- As many bits as address register 2 says, from the address in register 0, last bit first. -/
@[expose] public def output : Command X :=
  (fetch .src (.areg 0) 0 ;; fetch .cnt (.areg 0) 2 ;; isZero .cnt) ;; .loop (!·.flag) emit

/-! ## The interpreter -/

/-- The interpreter of `F`: input, steps until the program halts, output. -/
@[expose] public noncomputable def main (F : Program) : Command F.Place :=
  input ;; .loop (fun v => (F.instr v.pc).isSome) (step F) ;; output

end Crypto.Complexity.Interpreter
