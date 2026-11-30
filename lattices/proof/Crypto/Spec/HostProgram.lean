/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.HostProgram

/-! # Composition of host programs -/

namespace Crypto

section
variable {Ω Ω' Ξ : Type} {φ : Ω → Ω'} {τ : Ω' → Callee Ω Ξ}

mutual
public theorem Callee.plugNames_plugNames (h : ∀ o, τ (φ o) = .name o) :
    (c : Callee Ω Ξ) → (c.plugNames fun o => .name (φ o)).plugNames τ = c
  | .name o => h o
  | .text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) wid emb A g gq _ => by
    simp only [Callee.plugNames]
    congr 1 <;> funext o
    exacts [Binding.plugNames_plugNames h (fun o => by simp only [Binding.plugNames, h]) (g o),
      Binding.plugNames_plugNames h (fun o => by simp only [Binding.plugNames]) (gq o)]
public theorem Binding.plugNames_plugNames (h : ∀ o, τ (φ o) = .name o) {N N' : Type} {f : N → Binding Ω' Ξ N'}
    {g : N' → Binding Ω Ξ N} (e : ∀ o, (f o).plugNames τ g = .same o) :
    (b : Binding Ω Ξ N) → (b.plugNames (fun o => .name (φ o)) f).plugNames τ g = b
  | .code P => by rw [Binding.plugNames, Binding.plugNames, Prog.plugNames_plugNames h P]
  | .same o => by rw [Binding.plugNames, e]
public theorem Instr.plugNames_plugNames (h : ∀ o, τ (φ o) = .name o) :
    (i : Instr Ω Ξ) → (i.plugNames fun o => .name (φ o)).plugNames τ = i
  | .atom _ | .aje .. | .qgate .. | .measure .. | .qcall .. | .jmp _ | .jz .. => rfl
  | .call c a => congrArg (Instr.call · a) (Callee.plugNames_plugNames h c)
public theorem Prog.plugNames_plugNames (h : ∀ o, τ (φ o) = .name o) :
    (P : Prog Ω Ξ) → (P.plugNames fun o => .name (φ o)).plugNames τ = P
  | .nil => rfl
  | .cons i P => by rw [Prog.plugNames, Prog.plugNames, Instr.plugNames_plugNames h i, Prog.plugNames_plugNames h P]
end

end

namespace HostProgram

variable {Ωg Ξg : Type}

/-- The host program that runs `inner` wherever `outer` runs the guest. -/
@[expose] public def comp {Ωm Ξm : Type} :
    {Ω Ξ : Type} → HostProgram Ωm Ξm Ω Ξ → HostProgram Ωg Ξg Ωm Ξm → HostProgram Ωg Ξg Ω Ξ
  | _, _, .guest, inner => inner
  | _, _, .host (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) sites wid emb h hq frame body sub, inner =>
    .host sites wid emb h hq frame body fun j => (sub j).comp inner

public theorem plug_comp {Ωm Ξm : Type} :
    {Ω Ξ : Type} → (outer : HostProgram Ωm Ξm Ω Ξ) → (inner : HostProgram Ωg Ξg Ωm Ξm) → (A : Prog Ωg Ξg) →
      (outer.comp inner).plug A = outer.plug (inner.plug A)
  | _, _, .guest, _, _ => rfl
  | _, _, .host (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) sites wid emb h hq frame body sub, inner, A => by
    simp only [comp, HostProgram.plug]
    congr 1; funext o; rcases o with o | j
    · rfl
    · simp only [Sum.elim_inr, plug_comp (sub j) inner A]

end HostProgram

end Crypto
