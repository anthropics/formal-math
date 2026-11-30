/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Problem

/-! # The recorder of a program

To show the values of the printed lines, a program calls one more oracle, the recorder, which takes a word and answers
nothing; the program of which a theorem speaks is the same with these calls replaced by an instruction without
effect. -/

@[expose] public section

namespace QL

open Crypto Prog

variable {Ω : Type}

/-- The oracles and the recorder, which takes a word. -/
abbrev recording {Ξ : Type} (ar : Arity Ω Ξ) : Arity (Adjoin Ω) Ξ := ar.adjoin ⟨64, 0, 1⟩

/-- The instruction `d := d and d` is written `d := d or d`. -/
def respell : Atom → Atom
  | .op f d a b => .op (if f = .and ∧ a = d ∧ b = d then .or else f) d a b
  | u => u

/-- The name of the host that is handed on to the guest, if there is one. -/
def handedOn {Ω Ξ N : Type} : Binding Ω Ξ N → Option N
  | .code _ => none
  | .same o => some o

mutual
/-- The calls of `o` become calls of `f o`, or `a := a and a` for the number `a` of their register; there is no other
such instruction, so that the new program tells where its own calls were dropped. A text that is called has names of
its own and stays as it is, except that a dropped name which is handed on to it is dropped there too (an idle
instruction takes the place of the binding); the handlers of its calls are renamed. -/
def renameCalls : {Ω Ξ : Type} → {Ω' : Type} → (Ω → Option Ω') → Prog Ω Ξ → Prog Ω' Ξ
  | _, _, _, _, .nil => .nil
  | _, _, _, f, .cons (.call (.name o) a) P =>
      .cons ((f o).elim (.atom (.op .and a a a)) fun o' => .call (.name o') a) (renameCalls f P)
  | _, _, _, f, .cons (.call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) wid emb A h hq fr) a) P =>
      let kept o := (handedOn (h o)).all fun o' => (f o').isSome
      .cons (.call (.text wid emb (if ∀ o, kept o then A else renameCalls (fun o => if kept o then some o else none) A)
        (fun o => renameBound f (fun o' => (f o').elim (.code (.cons (.jmp 1) .nil)) .same) (h o))
        (fun o => renameBound f .same (hq o)) fr) a) (renameCalls f P)
  | _, _, _, f, .cons (.atom u) P => .cons (.atom (respell u)) (renameCalls f P)
  | _, _, _, f, .cons (.aje a b t) P => .cons (.aje a b t) (renameCalls f P)
  | _, _, _, f, .cons (.qgate g rs) P => .cons (.qgate g rs) (renameCalls f P)
  | _, _, _, f, .cons (.measure d a) P => .cons (.measure d a) (renameCalls f P)
  | _, _, _, f, .cons (.qcall o a) P => .cons (.qcall o a) (renameCalls f P)
  | _, _, _, f, .cons (.jmp t) P => .cons (.jmp t) (renameCalls f P)
  | _, _, _, f, .cons (.jz c t) P => .cons (.jz c t) (renameCalls f P)
/-- The calls of a handler are renamed; a name `o` that is handed on is replaced by `τ o`. -/
def renameBound :
    {Ω Ξ : Type} → {Ω' N N' : Type} → (Ω → Option Ω') → (N → Binding Ω' Ξ N') → Binding Ω Ξ N → Binding Ω' Ξ N'
  | _, _, _, _, _, f, _, .code P => .code (renameCalls f P)
  | _, _, _, _, _, _, τ, .same o => τ o
end

/-- The program without the calls of the recorder. -/
abbrev silence {Ξ : Type} (P : Prog (Adjoin Ω) Ξ) : Prog Ω Ξ := renameCalls id P

mutual
/-- The name `o` is handed on to no subprogram. -/
def Withholds {Ξ : Type} (o : Ω) : Prog Ω Ξ → Prop
  | .nil => True
  | .cons (.call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) _ _ _ h hq _) _) P =>
      (∀ o', handedOn (h o') ≠ some o ∧ WithholdsBound o (h o')) ∧ (∀ o', WithholdsBound o (hq o')) ∧ Withholds o P
  | .cons _ P => Withholds o P
/-- A handler that is a program hands `o` on to no subprogram; that a handler is not `o` itself is asked in
`Withholds`. -/
def WithholdsBound {Ξ N : Type} (o : Ω) : Binding Ω Ξ N → Prop
  | .code P => Withholds o P
  | .same _ => True
end

/-- `P` is `P'` without the calls of the recorder, which only `P'` itself calls; so `P` tells where the calls are. -/
def Voices {Ξ : Type} (P' : Prog (Adjoin Ω) Ξ) (P : Prog Ω Ξ) : Prop := silence P' = P ∧ Withholds none P'

end QL
