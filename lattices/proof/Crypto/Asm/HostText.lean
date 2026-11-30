/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Assemble
public import Crypto.Asm.Subst
public import Crypto.Machine.MapNames
public import CryptoDefs.HostProgram

/-! # The text of renamed code and of a host with one call site -/

namespace Crypto.Asm

variable {Ω Ω' Ξ Ξ' Ωg Ξg : Type} [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] (s : Site Ω Ξ Ω' Ξ')
  (body : Code (Ω ⊕ Fin 1) Ξ) (A : Prog Ω' Ξ')

/-- The host program whose body runs `inner` at its marker. -/
@[expose] public def Code.hostText (inner : HostProgram Ωg Ξg Ω' Ξ' := by exact .guest) : HostProgram Ωg Ξg Ω Ξ :=
  .host 1 (fun _ o => ((s.wid o).1.lower, (s.wid o).2.lower)) (fun _ => s.emb)
    (fun _ o => (s.h o).emit) (fun _ o => (s.hq o).emit) (fun _ => s.frame.lower)
    (body.assembleWith (body.plug s .nil).pool) fun _ => inner

/-- What the names of a body call: the host's oracles, and `A` at the marker. -/
public abbrev Site.callee : Ω ⊕ Fin 1 → Callee Ω Ξ :=
  Sum.elim .name fun _ => .text (fun o => ((s.wid o).1.lower, (s.wid o).2.lower)) s.emb A
    (fun o => (s.h o).emit) (fun o => (s.hq o).emit) s.frame.lower

omit [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] in
@[simp] public theorem Code.pool_mapNames (f : Ω → Ω') (g : Ξ → Ξ') {r} (c : Code Ω Ξ r) :
    (c.mapNames f g).pool = c.pool := by
  induction c <;> simp_all [mapNames, subst, pool]

@[simp] public theorem Code.size_plug : (body.plug s A).size = body.size := by
  unfold plug
  induction body using stmt_induction with
  | call o => cases o <;> rfl
  | _ => simp [subst, size, *]

/-- The pool does not depend on the hosted program. -/
public theorem Code.pool_plug {r} (body : Code (Ω ⊕ Fin 1) Ξ r) (A : Prog Ω' Ξ') :
    (body.plug s A).pool = (body.plug s .nil).pool := by
  unfold plug
  induction body with
  | call o | same o => cases o <;> rfl
  | _ => simp [subst, pool, *]

omit [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] in
/-- Renaming commutes with emitting. -/
public theorem Code.emit_mapNames (f : Ω → Ω') (g : Ξ → Ξ') (c : Code Ω Ξ) (pc : ℕ) (rest : Prog Ω Ξ) :
    (c.mapNames f g).emit pc (rest.mapNames f g) = (c.emit pc rest).mapNames f g := by
  have test (t : Test) (n : ℕ) (P : Prog Ω Ξ) : (t.emit n P).mapNames f g = t.emit n (P.mapNames f g) := by
    cases t <;> rfl
  have size (c : Code Ω Ξ) := size_mapNames f g c
  unfold mapNames at *
  induction c using stmt_induction generalizing pc rest
  case host h hq _ _ ih ihq =>
    simp only [subst, emit, Prog.mapNames, Instr.mapNames, Callee.mapNames]
    congr 3 <;> funext o
    · cases e : h o; exacts [congrArg Binding.code (ih o _ e 0 .nil), rfl]
    · cases e : hq o; exacts [congrArg Binding.code (ihq o _ e 0 .nil), rfl]
  case ite ih ih' => simp only [emit, subst, test, size, ← ih' _ _, Prog.mapNames, Instr.mapNames, ih]
  case loop ih => simp only [emit, subst, test, size, ← ih _ _]
  all_goals simp [emit, subst, Prog.mapNames, Instr.mapNames, Callee.mapNames, *]

/-- Plugging commutes with emitting. -/
public theorem Code.plugNames_emit (pc : ℕ) (rest : Prog (Ω ⊕ Fin 1) Ξ) :
    (body.emit pc rest).plugNames (s.callee A) = (body.plug s A).emit pc (rest.plugNames (s.callee A)) := by
  have test (t : Test) (n : ℕ) (P) : (t.emit n P).plugNames (s.callee A) = t.emit n (P.plugNames (s.callee A)) := by
    cases t <;> rfl
  have size (c) := size_plug s c A
  unfold plug at *
  induction body using stmt_induction generalizing pc rest with
  | call o => cases o <;> rfl
  | host _ _ _ h hq _ _ ih ihq =>
    simp only [emit, subst, Prog.plugNames, Instr.plugNames, Callee.plugNames]
    congr 3 <;> funext o
    · cases e : h o with
      | code => exact congrArg Binding.code (ih o _ e 0 .nil)
      | same o' => cases o' <;> rfl
    · cases e : hq o
      exacts [congrArg Binding.code (ihq o _ e 0 .nil), rfl]
  | _ => simp [emit, subst, Prog.plugNames, Instr.plugNames, *]

public theorem Code.plugNames_assembleWith (p : Pool) :
    (body.assembleWith p).plugNames (s.callee A) = (body.plug s A).assembleWith p := by
  rw [assembleWith, assembleWith]
  induction p.load with
  | nil => exact plugNames_emit ..
  | cons u l ih => exact congrArg (Prog.cons _) ih

public theorem Code.plug_hostText (inner : HostProgram Ωg Ξg Ω' Ξ') (A : Prog Ωg Ξg) :
    (body.hostText s inner).plug A = (body.plug s (inner.plug A)).assemble := by
  rw [assemble, pool_plug]
  exact plugNames_assembleWith ..

end Crypto.Asm
