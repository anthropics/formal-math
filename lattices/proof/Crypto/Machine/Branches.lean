/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Eval
public import Crypto.Comp.Scope
public import Crypto.Quantum.Bank.Operations

/-! # A computation run against the oracles of the machine, on a density operator -/

namespace Crypto

open Crypto.Comp

variable {Ω Ξ : Type} {α β : Type*} {ar : Arity Ω Ξ}

/-- The results against `O` and `R`, each with the bank and the transcript. -/
@[expose] public noncomputable def Comp.branches (O : Oracle ar) (R : QOracle ar) :
    Comp ar.qsig α → QBank → Transcript ar → List (α × QBank × Transcript ar)
  | .done a, K, x => [(a, K, x)]
  | .ask (.call o) q k, K, x => branches O R (k (O o x q)) K (⟨o, q, O o x q⟩ :: x)
  | .ask (.qcall o) q k, K, x => branches O R (k ()) (K.oracle (R o) (blockPos q)) x
  | .ask (.idle _) _ k, K, x => branches O R (k ()) K x
  | .ask (.gate g) q k, K, x => branches O R (k ()) (K.applyGate g q) x
  | .ask .measure q k, K, x => (K.measure q).flatMap fun r => branches O R (k r.1) r.2 x
  | .ask .alloc n k, K, x => branches O R (k ()) (K.extend n) x
  | .ask .free n k, K, x => branches O R (k ()) (K.free n) x
  | .ask .abort _ _, _, _ => []

variable {O : Oracle ar} {R : QOracle ar}

public theorem Comp.branches_bind (t : Comp ar.qsig α) (f : α → Comp ar.qsig β) (K : QBank) (x : Transcript ar) :
    branches O R (t.bind f) K x = (branches O R t K x).flatMap fun r => branches O R (f r.1) r.2.1 r.2.2 := by
  induction t generalizing K x with
  | done => simp [branches]
  | ask e q k ih => cases e <;> simp [branches, ih, List.flatMap_assoc]

/-- The exchanges along a path, the first one first. -/
@[expose] public def Comp.Trace.exchanges (es : Trace ar.qsig) : Transcript ar :=
  es.filterMap fun | ⟨.call o, q, a⟩ => some ⟨o, q, a⟩ | _ => none

@[simp] public theorem Comp.Trace.exchanges_append (es es' : Trace ar.qsig) :
    exchanges (es ++ es') = exchanges es ++ exchanges es' := List.filterMap_append

/-- A branch is a path, whose exchanges it adds to the transcript. -/
public theorem Comp.path_of_mem_branches {t : Comp ar.qsig α} {K : QBank} {x : Transcript ar} {b}
    (hb : b ∈ branches O R t K x) : ∃ es, t.Path es b.1 ∧ b.2.2 = (Trace.exchanges es).reverse ++ x := by
  induction t generalizing K x with
  | done => cases List.mem_singleton.1 hb; exact ⟨_, .done _, rfl⟩
  | ask e q k ih =>
    cases e <;> simp only [branches, List.mem_flatMap, List.not_mem_nil] at hb
    case measure => exact have ⟨_, _, hb⟩ := hb; have ⟨_, path, side⟩ := ih _ hb; ⟨_, .ask _ path, side⟩
    all_goals exact have ⟨_, path, side⟩ := ih _ hb; ⟨_, .ask _ path, by simp [side, Trace.exchanges]⟩

/-- The transcript only grows. -/
public theorem Comp.suffix_of_mem_branches {t : Comp ar.qsig α} {K : QBank} {x : Transcript ar} {b}
    (hb : b ∈ branches O R t K x) : x <:+ b.2.2 :=
  have ⟨_, _, side⟩ := path_of_mem_branches hb
  ⟨_, side.symm⟩

public theorem Comp.branches_map (t : Comp ar.qsig α) (f : α → β) (K : QBank) (x : Transcript ar) :
    branches O R (t.map f) K x = (branches O R t K x).map fun r => (f r.1, r.2) := by
  induction t generalizing K x with
  | done => simp [branches]
  | ask e q k ih => cases e <;> simp [branches, ih, List.map_flatMap]

/-- Against an oracle that ignores the transcript, the first branch is the result of `eval`. -/
public theorem Comp.head?_branches {F : (o : Ω) → BitVec (ar.inLen o) → BitVec (ar.outLen o)}
    (hO : ∀ o t q, O o t q = F o q) {t : Comp ar.qsig α} (ht : Classical t) (K : QBank)
    (x : Transcript ar) : (branches O R t K x).head?.map (·.1) = eval F t := by
  induction t generalizing x with
  | done => rfl
  | ask e q k ih => cases e <;> simp_all [Classical, branches, eval]

end Crypto
