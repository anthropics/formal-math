/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Alg.Loops
public import PaperDetails.P01.Coordinates
public import Mathlib.Data.List.Sigma

/-! Paper 1: the algorithms of Corollary 9.11, as texts: an algorithm `t` with a filtration oracle, its queries being
answered by the algorithm `stop` of Corollary 9.9, which returns certificates in `π`; the verification. -/

@[expose] public section

namespace QL

open Alg

variable {S : Interface} {α : Type} {π : FiltQuery → Type}

/-- The algorithm of Corollary 9.9 returns a chain and a certificate, or «failure». -/
@[reducible] def ModuleLattices.certSig : Interface := ⟨FiltQuery, fun x => Option (filtSig.Answer x × List Bool)⟩

variable (π) in
/-- A query with its answer and a certificate. -/
abbrev Recorded : Type := Σ x : FiltQuery, filtSig.Answer x × π x

section
variable [∀ x, Enc (π x)] (stop : ∀ x : FiltQuery, Alg S (Option (filtSig.Answer x × π x)))

/-- A query is answered by at most `N` executions of `stop`; the answer and its certificate are recorded. -/
noncomputable def queryHost (N : ℕ) : Host filtSig S (List (Recorded π)) := fun x l =>
  (Alg.step [9, 11, 1] x).bind fun _ => (tries N (stop x)).bind fun o => (Alg.step [9, 11, 2] o).bind fun o =>
    .pure (o.map fun r => (r.1, ⟨x, r⟩ :: l))

/-- The quantum algorithm of Corollary 9.11: each of the at most `q₀` queries of `t` is answered by `stop`, executed at
most `⌈lg (2 q₀)⌉` times. It returns the output with the answers and their certificates, or «failure». -/
noncomputable def queried (q₀ : ℕ) (t : Alg filtSig α) : Alg S (Option (α × List (Recorded π))) :=
  t.hosted (queryHost stop (Nat.clog 2 (2 * q₀))) []

/-- The same, the answers and certificates being written as one string. -/
noncomputable def reported (q₀ : ℕ) (t : Alg filtSig α) : Alg S (Option (α × List Bool)) :=
  (queried stop q₀ t).bind fun o => .pure (o.map fun y => (y.1, (enc y.2).prefixCode))

end

open Classical in
/-- A query is answered from the record, in one step. -/
noncomputable def replayHost : Host filtSig S (List (Recorded π)) := fun x l =>
  tick.bind fun _ => .pure ((l.dlookup x).map fun r => (r.1, l))

open Classical in
/-- Corollary 9.11 (b): the classical verification of an output `y.1` from the answers and certificates `y.2`:
executions of Verify, then an execution of `t`. -/
noncomputable def check (verify : Recorded π → Alg S Bool) (t : Alg filtSig α) (y : α × List (Recorded π)) :
    Alg S Bool :=
  (mapA y.2 verify).bind fun verdicts => (Alg.step [9, 11, 3] verdicts).bind fun verdicts => if verdicts.all id then
    (t.hosted replayHost y.2).bind fun o => .pure (decide (o.map Prod.fst = some y.1)) else .pure false

end QL
