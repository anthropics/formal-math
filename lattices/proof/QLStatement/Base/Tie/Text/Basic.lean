/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.Enc
public import QLStatement.Base.Data.Problem
public import PaperDetails.Common.Alg.Basic
public import PaperDetails.Common.Behavior

/-! TRUSTED; no machine here. Beyond `PaperDetails/Common/Alg/Basic`: coins, calls that are answered by texts, and the
events that an execution of a text shows. -/

public section

namespace QL

/-! ## Texts -/

/-- Random bits: the query `n` is answered by `n` bits. -/
@[expose, reducible] def coinSig : Interface := ⟨ℕ, fun n => Fin n → Bool⟩

/-- The number of random bits is given in unary. -/
@[instance_reducible] instance : InterfaceCode coinSig :=
  ⟨fun n => enc (UnaryNumber.mk n), fun n => inferInstanceAs (Enc (Fin n → Bool))⟩

/-- Runs of a given circuit on a classical input. -/
@[expose, reducible] def runsSig : Interface := ⟨List Bool, fun _ => List Bool⟩

namespace Alg

variable {S S' : Interface} {α β σ : Type}

/-- A computation without calls, as a part of a text with the oracles `S`. -/
@[expose] def compute (t : Alg noInterface α) : Alg S α := t.subst fun q : Empty => q.elim

instance : MonadLift (Alg S) (Alg (S ⊞ S')) := ⟨inl⟩

/-- The calls to `S'` are answered by the algorithms `h`, a call counting as one step; those to `S` stay. -/
@[expose] def answer (h : ∀ q : S'.Query, Alg S (S'.Answer q)) (t : Alg (S ⊞ S') α) : Alg S α :=
  t.subst (S := S ⊞ S') fun | .inl q => ask q | .inr q => tick.bind fun _ => h q

/-- Repeat `t` until it returns `some a`. -/
@[expose] def retry (t : Alg S (Option α)) : Alg S α :=
  loop (fun _ : Unit => t.bind fun o => pure (o.elim (.inl ()) .inr)) ()

end Alg

/-! ## What an execution shows -/

variable {S S' : Interface} {E α σ : Type}

/-- How calls and records are seen. -/
structure Display (S : Interface) (E : Type) : Type where
  call : ∀ q, Behavior E (S.Answer q)
  note : BinaryTree → Behavior E Unit

/-- The executions of a text. -/
@[expose] def Alg.Shown (D : Display S E) : {α : Type} → Alg S α → Behavior E α
  | _, pure a, es, o => es = [] ∧ ∀ b ∈ o, b = a
  | _, ask q, es, o => D.call q es o
  | _, bind t k, es, o => t.Shown D es none ∧ o = none ∨
      ∃ es₁ a es₂, t.Shown D es₁ (some a) ∧ (k a).Shown D es₂ o ∧ es = es₁ ++ es₂
  | _, loop b s, es, o => Behavior.Rounds (fun s => (b s).Shown D) s es o
  | _, note v, es, o => D.note v es o

namespace Display

variable (D : Display S E)

/-- The calls of both displays. -/
@[expose] def add (D' : Display S' E) : Display (S ⊞ S') E := ⟨Sum.rec D.call D'.call, D.note⟩

/-- Other calls, which behave as `B` says. -/
@[expose] def withCalls (B : ∀ q : S'.Query, Behavior E (S'.Answer q)) : Display S' E := ⟨B, D.note⟩

end Display

end QL
