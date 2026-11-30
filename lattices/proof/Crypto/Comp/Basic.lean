/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Sig
public import CryptoDefs.Foundations
public import Crypto.Comp.Tree

/-! # Computations

A computation is an interaction tree over the effects of the machine: oracle calls, classical and coherent, and
operations on qubits. A computation on `w` qubits names them `0, …, w - 1`; those it allocates follow, the latest on
top. -/

namespace Crypto

/-- The widths of an arity; a coherent name is as wide as the name it embeds to. -/
public abbrev Arity.qsig {Ω Ξ : Type} (ar : Arity Ω Ξ) : QSig Ω Ξ :=
  ⟨ar.inLen, ar.outLen, fun o => ar.inLen (ar.emb o), fun o => ar.outLen (ar.emb o)⟩

/-- The interface without names. -/
public abbrev noOracle : QSig Empty Empty := Arity.empty.qsig

universe u

/-- The effects over classical names `Ω` and coherent names `Ξ`. -/
public inductive Eff (Ω Ξ : Type) : Type where
  /-- a classical oracle call -/
  | call (o : Ω)
  /-- a coherent oracle call, on the positions of its block `x ‖ y` -/
  | qcall (o : Ξ)
  /-- a coherent call on an ill-formed block: charged, without effect -/
  | idle (o : Ξ)
  /-- a gate on the given positions -/
  | gate (g : Gate)
  /-- the measurement of a position -/
  | measure
  /-- so many fresh qubits in state zero, on top -/
  | alloc
  /-- so many qubits on top are discarded -/
  | free
  /-- no answer: the path has no result (out of fuel) -/
  | abort

/-- The effect is an operation on qubits. -/
@[expose] public def Eff.OnQubits {Ω Ξ : Type} : Eff Ω Ξ → Prop
  | .gate _ | .measure | .alloc | .free => True
  | .call _ | .qcall _ | .idle _ | .abort => False

/-- The queries and answers of the effects. -/
@[expose, reducible] public def QSig.effects {Ω Ξ : Type} (Θ : QSig Ω Ξ) : ITree.Sig where
  Ω := Eff Ω Ξ
  In | .call o => BitVec (Θ.inW o) | .qcall o => Fin (Θ.block o) → ℕ | .gate g => Fin g.numQubits → ℕ
     | .measure | .alloc | .free => ℕ | .idle _ | .abort => Unit
  Out | .call o => BitVec (Θ.outW o) | .measure => Bool | .abort => Empty | _ => Unit

/-- Computations over the oracles `Θ`. -/
public abbrev Comp {Ω Ξ : Type} (Θ : QSig Ω Ξ) (α : Type u) : Type u := ITree Θ.effects α

/-- The events along a path of a computation. -/
public abbrev Comp.Trace {Ω Ξ : Type} (Θ : QSig Ω Ξ) : Type := List (ITree.Event Θ.effects)

public instance {Ω Ξ : Type} (Θ : QSig Ω Ξ) (e : Eff Ω Ξ) : Finite (Θ.effects.Out e) := by
  cases e <;> infer_instance

namespace Comp

open ITree

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {α : Type u}

/-- One effect, returning its answer. -/
public abbrev perform (e : Eff Ω Ξ) (q : Θ.effects.In e) : Comp Θ (Θ.effects.Out e) := .ask e q .done

/-- The computation without a result. -/
public abbrev abort : Comp Θ α := .ask .abort () nofun

/-- Allocate `n` qubits; no effect at all for none. -/
@[expose] public def alloc (n : ℕ) : Comp Θ Unit := if n = 0 then .done () else perform .alloc n

/-- Discard the top `n` qubits; no effect at all for none. -/
@[expose] public def free (n : ℕ) : Comp Θ Unit := if n = 0 then .done () else perform .free n

/-- `t` on `k` fresh qubits. -/
public abbrev withQubits (k : ℕ) (t : Comp Θ α) : Comp Θ α :=
  (alloc k).bind fun _ => t.bind fun a => (free k).bind fun _ => .done a

@[simp] public theorem alloc_zero : (alloc 0 : Comp Θ Unit) = .done () := rfl

@[simp] public theorem free_zero : (free 0 : Comp Θ Unit) = .done () := rfl

@[simp] public theorem ask_abort (q : Unit) (k : Empty → Comp Θ α) : ITree.ask (S := Θ.effects) .abort q k = abort :=
  congrArg _ (funext nofun)

@[simp] public theorem not_all_abort {q k} (Φ : Trace Θ → α → Prop) : ¬All (.ask .abort q k : Comp Θ α) Φ :=
  fun h => h.nonempty.elim nofun

@[simp] public theorem not_path_abort {q k} {es : Trace Θ} {a : α} : ¬Path (.ask .abort q k : Comp Θ α) es a :=
  fun p => (path_ask.1 p).elim nofun

/-- Closes the condition of `all_ask` that an effect has an answer. -/
@[simp] public theorem nonempty_of_instance {A : Type} [h : Nonempty A] : Nonempty A ↔ True := iff_true_intro h

public theorem _root_.Crypto.ITree.Rel.withQubits {α β : Type} {R : α → β → Prop} {s : Comp Θ α} {t : Comp Θ β}
    (h : Rel R s t) (k : ℕ) : Rel R (withQubits k s) (withQubits k t) :=
  (Rel.refl (R := Eq) (fun _ => rfl) _).bind fun _ _ _ => h.bind fun _ _ r =>
    (Rel.refl (R := Eq) (fun _ => rfl) _).bind fun _ _ _ => .done r

public theorem total_alloc (n : ℕ) : (alloc n : Comp Θ Unit).Total := by unfold alloc; split <;> simp

public theorem total_free (n : ℕ) : (free n : Comp Θ Unit).Total := by unfold free; split <;> simp

/-- The paths of `t` whose result passes the test. -/
public theorem path_guard {β : Type} {γ : Type*} {t : Comp Θ γ} {c : γ → Prop} [DecidablePred c] {g : γ → β}
    {es y} : (t.bind fun r => if c r then .done (g r) else abort).Path es y ↔ ∃ r, t.Path es r ∧ c r ∧ y = g r := by
  refine ⟨fun p => ?_, ?_⟩
  · obtain ⟨_, r, _, p₁, p₂, rfl⟩ := path_bind.1 p
    split at p₂
    · cases p₂; exact ⟨r, (List.append_nil _).symm ▸ p₁, ‹_›, rfl⟩
    · exact (not_path_abort p₂).elim
  · rintro ⟨r, p, hc, rfl⟩
    exact path_bind.2 ⟨es, r, [], p, (ite_eq_left hc).symm ▸ .done _, (List.append_nil _).symm⟩

end Comp

end Crypto
