/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Problem

/-! A reduction as data, `HostProgram`: the guest, or a host program whose call sites run the guest or further hosts
in new frames. `plug A` is the program that it denotes for the guest `A`. -/

namespace Crypto

/-! ## Substituting callees for names: site markers become hosted texts, host names stay names -/

mutual
/-- The callee with `σ o` for name `o`; a hosted text keeps its guest, its bindings substituted. -/
@[expose] public def Callee.plugNames {Ω Ω' Ξ : Type} (σ : Ω → Callee Ω' Ξ) : Callee Ω Ξ → Callee Ω' Ξ
  | .name o => σ o
  | .text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) wid emb A h hq fr =>
      .text wid emb A (fun o => (h o).plugNames σ fun o' => match σ o' with | .name o'' => .same o'' | _ => .code .nil)
        (fun o => (hq o).plugNames σ .same) fr
/-- The binding, its code substituted along `σ`, `τ o` for `same o` (site marker: empty code). -/
@[expose] public def Binding.plugNames {Ω Ω' Ξ N N' : Type} (σ : Ω → Callee Ω' Ξ) (τ : N → Binding Ω' Ξ N') :
    Binding Ω Ξ N → Binding Ω' Ξ N'
  | .code P => .code (P.plugNames σ)
  | .same o => τ o
/-- The instruction with its callee substituted along `σ`; every other instruction as it is. -/
@[expose] public def Instr.plugNames {Ω Ω' Ξ : Type} (σ : Ω → Callee Ω' Ξ) : Instr Ω Ξ → Instr Ω' Ξ
  | .atom a => .atom a
  | .aje a b t => .aje a b t
  | .call c a => .call (c.plugNames σ) a
  | .qgate g rs => .qgate g rs
  | .measure d a => .measure d a
  | .qcall ξ a => .qcall ξ a
  | .jmp t => .jmp t
  | .jz c t => .jz c t
/-- The program calling `σ o` where it called `o`, in bound code too (what `plug` uses). -/
@[expose] public def Prog.plugNames {Ω Ω' Ξ : Type} (σ : Ω → Callee Ω' Ξ) : Prog Ω Ξ → Prog Ω' Ξ
  | .nil => .nil
  | .cons i P => .cons (i.plugNames σ) (P.plugNames σ)
end

/-! ## A host's site `j` runs `inner j` in a new frame: width registers `wid j`, embedding `emb j`, closed bindings
`h j`, `hq j`, frame registers `frame j`; one `host`'s guests share one name type -/

/-- A reduction as data: the guest itself, or a host program whose sites run guests or sub-hosts. -/
public inductive HostProgram (Ωg Ξg : Type) : (Ω Ξ : Type) → Type 1 where
  /-- the guest itself, run as the whole text -/
  | guest : HostProgram Ωg Ξg Ωg Ξg
  /-- a host program with `sites` call sites (finite guest name types); site `j` frames `inner j` -/
  | host {Ωm Ξm Ω Ξ : Type} [fΩ : Fintype Ωm] [fΞ : Fintype Ξm] [dΩ : DecidableEq Ωm] [dΞ : DecidableEq Ξm] (sites : ℕ)
      (wid : Fin sites → Ωm → ℕ × ℕ) (emb : Fin sites → Ξm → Ωm) (h : Fin sites → Ωm → Binding Ω Ξ Ω)
      (hq : Fin sites → Ξm → Binding Ω Ξ Ξ)
      (frame : Fin sites → Callee.Frame) (body : Prog (Ω ⊕ Fin sites) Ξ)
      (inner : Fin sites → HostProgram Ωg Ξg Ωm Ξm) : HostProgram Ωg Ξg Ω Ξ

/-! Site markers occur in `body` and in the bindings of closed texts nested in it (`same` of one: empty code),
never in a site's own bindings `h j`, `hq j`, which are typed over `Ω`. -/

/-- `A` plugged in: `A`, or the body calling `(inner j).plug A` at marker `j` and `o` at `.inl o` -/
@[expose] public def HostProgram.plug {Ωg Ξg : Type} : {Ω Ξ : Type} → HostProgram Ωg Ξg Ω Ξ → Prog Ωg Ξg → Prog Ω Ξ
  | _, _, .guest, A => A
  | _, _, .host (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) _ wid emb h hq frame body inner, A =>
      body.plugNames <| Sum.elim .name fun j => .text (wid j) (emb j) ((inner j).plug A) (h j) (hq j) (frame j)

/-! A guest runs forward only and its measurements cannot be replayed: no quantum rewinding -/

end Crypto
