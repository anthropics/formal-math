/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Trace
public import Crypto.Machine.Classical
import Crypto.Words.Memory

/-! # Texts whose calls are renamed or dropped -/

public section

namespace QL.Machine

open Crypto Prog

variable {Ω Ξ Ω' Ω₁ : Type}

/-- What is done to the names of a world: nothing, or they are renamed and dropped along `f`. -/
inductive Dub : Type → Type → Type 1
  | same {Ω : Type} : Dub Ω Ω
  | along {Ω Ω' : Type} (f : Ω → Option Ω') : Dub Ω Ω'

/-- The new name, if the name is kept. -/
@[expose] def Dub.name : Dub Ω Ω' → Ω → Option Ω'
  | .same => some
  | .along f => f

/-- The new text. -/
@[expose] def Dub.prog : Dub Ω Ω' → Prog Ω Ξ → Prog Ω' Ξ
  | .same => id
  | .along f => renameCalls f

/-- The new spelling of a store instruction. -/
@[expose] def Dub.atom : Dub Ω Ω' → Atom → Atom
  | .same => id
  | .along _ => respell

variable (f : Ω → Option Ω')

/-- The new binding; `τ o` stands for `same o`. -/
@[expose] def Dub.bound {N N' : Type} (d : Dub Ω Ω') (τ : N → Binding Ω' Ξ N') : Binding Ω Ξ N → Binding Ω' Ξ N'
  | .code P => .code (d.prog P)
  | .same o => τ o

/-- What stands for `same o`. -/
@[expose] def Dub.handed (d : Dub Ω Ω') (o : Ω) : Binding Ω' Ξ Ω' := (d.name o).elim (.code (.cons (.jmp 1) .nil)) .same

open Classical in
/-- In a guest, the names are dropped that are handed on to a name that is dropped. -/
@[expose] noncomputable def Dub.down (d : Dub Ω Ω') (h : Ω₁ → Binding Ω Ξ Ω) : Dub Ω₁ Ω₁ :=
  if ∀ o, (handedOn (h o)).all fun o' => (d.name o').isSome then .same
  else .along fun o => if (handedOn (h o)).all fun o' => (d.name o').isSome then some o else none

private theorem Dub.name_down (d : Dub Ω Ω') (h : Ω₁ → Binding Ω Ξ Ω) (o : Ω₁) :
    (d.down h).name o = if (handedOn (h o)).all fun o' => (d.name o').isSome then some o else none := by
  unfold down
  split
  · exact (ite_eq_left (by apply_assumption)).symm
  · rfl

theorem Dub.of_down_none {d : Dub Ω Ω'} {h : Ω₁ → Binding Ω Ξ Ω} {o} (e : (d.down h).name o = none) :
    ∃ o₁, h o = .same o₁ ∧ d.name o₁ = none := by
  cases e' : h o <;> simp_all [name_down, handedOn]

theorem Dub.of_down_some {d : Dub Ω Ω'} {h : Ω₁ → Binding Ω Ξ Ω} {o o'} (e : (d.down h).name o = some o') :
    o = o' ∧ ∀ o₁, h o = .same o₁ → ∃ o₂, d.name o₁ = some o₂ := by
  obtain ⟨kept, same⟩ := Option.ite_none_right_eq_some.1 ((d.name_down ..).symm.trans e)
  exact ⟨Option.some.inj same, fun _ e => Option.isSome_iff_exists.1 (by simpa [e, handedOn] using kept)⟩

/-- One instruction. -/
@[expose] noncomputable def Dub.instr (d : Dub Ω Ω') : Instr Ω Ξ → Instr Ω' Ξ
  | .call (.name o) a => (d.name o).elim (.atom (.op .and a a a)) fun o' => .call (.name o') a
  | .call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) wid emb A h hq fr) a =>
      .call (.text wid emb ((d.down h).prog A) (fun o => d.bound d.handed (h o)) (fun o => d.bound .same (hq o)) fr) a
  | .atom u => .atom (d.atom u)
  | .aje a b t => .aje a b t
  | .qgate g rs => .qgate g rs
  | .measure r a => .measure r a
  | .qcall o a => .qcall o a
  | .jmp t => .jmp t
  | .jz c t => .jz c t

private theorem Dub.bound_along {N N' : Type} (τ : N → Binding Ω' Ξ N') (b : Binding Ω Ξ N) :
    (along f).bound τ b = renameBound f τ b := by
  cases b <;> simp only [bound, prog, renameBound]

private theorem Dub.bound_same {N : Type} {τ : N → Binding Ω Ξ N} (e : ∀ o, τ o = .same o) (b : Binding Ω Ξ N) :
    same.bound τ b = b := by
  cases b <;> simp only [bound, prog, id, e]

private theorem prog_cons (d : Dub Ω Ω') (i : Instr Ω Ξ) (P : Prog Ω Ξ) :
    d.prog (.cons i P) = .cons (d.instr i) (d.prog P) := by
  cases d <;> rcases i with _ | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ <;>
    simp only [Dub.prog, Dub.name, Dub.atom, renameCalls, Dub.instr, id, Option.elim]
  · simp [Dub.down, Dub.name, Dub.bound_same (τ := (Dub.same (Ω := Ω)).handed) fun _ => rfl,
      Dub.bound_same fun _ => rfl]
  · unfold Dub.down
    split <;> simp only [Dub.name, *, ite_eq_left, ite_eq_right, not_false_eq_true, implies_true, id,
      Dub.bound_along] <;> rfl

theorem at?_prog (d : Dub Ω Ω') : (P : Prog Ω Ξ) → (pc : ℕ) → (d.prog P).at? pc = (P.at? pc).map d.instr
  | .nil, _ => by cases d <;> simp only [Dub.prog, renameCalls] <;> rfl
  | .cons .., 0 => by rw [prog_cons]; rfl
  | .cons _ P, pc + 1 => by rw [prog_cons]; exact at?_prog d P pc

theorem at?_renameCalls (P : Prog Ω Ξ) (pc : ℕ) :
    (renameCalls f P).at? pc = (P.at? pc).map (Dub.along f).instr := at?_prog (.along f) P pc

theorem size_renameCalls : (P : Prog Ω Ξ) → (renameCalls f P).size = P.size
  | .nil => by simp only [renameCalls]; rfl
  | .cons i P => (congrArg size (prog_cons (.along f) i P)).trans (congrArg (· + 1) (size_renameCalls P))

mutual
theorem length_renameCalls : {Ω Ξ Ω' : Type} → (f : Ω → Option Ω') → (P : Prog Ω Ξ) →
    (renameCalls f P).length = P.length
  | _, _, _, _, .nil => by simp only [renameCalls, length]
  | _, Ξ, Ω', f, .cons (.call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) _ _ A h hq _) _) P => by
    have one (o) : bindingLength ((f o).elim (.code (.cons (.jmp 1) .nil)) .same : Binding Ω' Ξ Ω') = 1 := by
      cases f o <;> simp [length]
    simp only [renameCalls, length, apply_ite length, length_renameCalls _ A, ite_self, length_renameCalls f P,
      fun o => length_renameBound f one (h o), fun o => length_renameBound f bindingLength_same (hq o)]
  | _, _, _, f, .cons (.call (.name o) _) P => by
    cases e : f o <;> simp only [renameCalls, e, Option.elim, length, length_renameCalls f P]
  | _, _, _, f, .cons (.atom _) P | _, _, _, f, .cons (.aje ..) P | _, _, _, f, .cons (.qgate ..) P
  | _, _, _, f, .cons (.measure ..) P | _, _, _, f, .cons (.qcall ..) P | _, _, _, f, .cons (.jmp _) P
  | _, _, _, f, .cons (.jz ..) P => by simp only [renameCalls, length, length_renameCalls f P]
theorem length_renameBound : {Ω Ξ Ω' N N' : Type} → (f : Ω → Option Ω') → {τ : N → Binding Ω' Ξ N'} →
    (∀ o, bindingLength (τ o) = 1) → (b : Binding Ω Ξ N) → bindingLength (renameBound f τ b) = bindingLength b
  | _, _, _, _, _, f, _, _, .code P => by simp only [renameBound, bindingLength_code, length_renameCalls f P]
  | _, _, _, _, _, _, _, one, .same o => by simp only [renameBound, bindingLength_same, one]
end

theorem length_silence {P : Prog (Adjoin Ω) Ξ} : (silence P).length = P.length := length_renameCalls id P

mutual
theorem _root_.QL.classical_renameCalls : {Ω Ξ Ω' : Type} → (f : Ω → Option Ω') → (P : Prog Ω Ξ) →
    (renameCalls f P).classical = P.classical
  | _, _, _, _, .nil => by simp only [renameCalls, Prog.classical]
  | _, _, _, f, .cons (.call (.name o) a) P => by
    rw [renameCalls]; cases f o <;> exact classical_renameCalls f P
  | _, Ξ, Ω', f, .cons (.call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) _ _ A h _ _) _) P => by
    have idle (o) : Prog.bindingClassical ((f o).elim (.code (.cons (.jmp 1) .nil)) .same : Binding Ω' Ξ Ω') := by
      cases f o <;> rfl
    simp only [renameCalls, Prog.classical, apply_ite Prog.classical, classical_renameCalls _ A, ite_self,
      classical_renameCalls f P, fun o => classical_renameBound f idle (h o)]
  | _, _, _, f, .cons (.atom _) P | _, _, _, f, .cons (.aje ..) P | _, _, _, f, .cons (.jmp _) P
  | _, _, _, f, .cons (.jz ..) P => by simp only [renameCalls, Prog.classical, classical_renameCalls f P]
  | _, _, _, _, .cons (.qgate ..) _ | _, _, _, _, .cons (.measure ..) _ | _, _, _, _, .cons (.qcall ..) _ => by
    simp only [renameCalls, Prog.classical]
theorem _root_.QL.classical_renameBound : {Ω Ξ Ω' N N' : Type} → (f : Ω → Option Ω') → {τ : N → Binding Ω' Ξ N'} →
    (∀ o, Prog.bindingClassical (τ o)) → (b : Binding Ω Ξ N) →
    Prog.bindingClassical (renameBound f τ b) = Prog.bindingClassical b
  | _, _, _, _, _, f, _, _, .code P => by simp only [renameBound, Prog.bindingClassical, classical_renameCalls f P]
  | _, _, _, _, _, _, _, idle, .same o => by simp only [renameBound, Prog.bindingClassical, idle]
end

theorem _root_.QL.classical_silence {P : Prog (Adjoin Ω) Ξ} : (silence P).Classical ↔ P.Classical := by
  rw [Prog.Classical, classical_renameCalls]

theorem act_and_self (C : Store) (r : ℕ) : (Atom.op .and r r r).act C = C := by
  simp [Atom.act, Op.eval, writeAt_single_eq_self]

theorem respell_spec (C : Store) (u : Atom) : (respell u).act C = u.act C ∧ (respell u).cost C = u.cost C := by
  cases u <;> refine ⟨?_, rfl⟩ <;> try rfl
  simp only [respell]
  split
  · obtain ⟨rfl, rfl, rfl⟩ := ‹_ ∧ _›
    simp [Atom.act, Op.eval]
  · rfl

theorem Dub.atom_spec (d : Dub Ω Ω') (C : Store) (u : Atom) :
    (d.atom u).act C = u.act C ∧ (d.atom u).cost C = u.cost C := by
  cases d
  exacts [⟨rfl, rfl⟩, respell_spec C u]

end QL.Machine
