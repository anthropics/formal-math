/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Loops
public import Mathlib.Data.List.Sigma

/-! TRUSTED; no machine here. A memory that lasts from call to call: a text recalls and stores values by calls of a
further kind, which a host answers from a table. -/

public section

namespace QL

open Alg

section
variable (K : Type) (V : K → Type)

/-- Recall the value that is stored for a key. -/
@[expose, reducible] def getSig : Interface := ⟨K, fun k => Option (V k)⟩

/-- Store a value for a key. -/
@[expose, reducible] def putSig : Interface := ⟨Σ k, V k, fun _ => Unit⟩

/-- The memory. -/
abbrev memSig : Interface := getSig K V ⊞ putSig K V

end

variable {K : Type} {V : K → Type} {S : Interface} {α : Type}

/-- The value that is stored for `k`; if there is none, `t` is executed and its output is stored. -/
@[expose] def memoized (k : K) (t : Alg S (V k)) : Alg (S ⊞ memSig K V) (V k) :=
  (ask (S := S ⊞ memSig K V) (.inr (.inl k))).bind fun o : Option (V k) => o.casesOn
    (t.inl.bind fun v => (ask (S := S ⊞ memSig K V) (.inr (.inr ⟨k, v⟩))).bind fun _ => .pure v) .pure

open Classical in
/-- The host that passes on the calls to `S` and keeps the table. -/
@[expose] noncomputable def memHost : Host (S ⊞ memSig K V) S (List (Σ k, V k))
  | .inl q, s => (ask q).bind fun a => .pure (some (a, s))
  | .inr (.inl k), s => tick.bind fun _ => .pure (some (s.dlookup k, s))
  | .inr (.inr e), s => tick.bind fun _ => .pure (some ((), e :: s))

/-- The text `t` with a memory that is empty at the start, stopped after `T` calls, those to the memory included. -/
@[expose] noncomputable def remembering (t : Alg (S ⊞ memSig K V) α) (T : ℕ) : Alg S (Option α) :=
  ((t.budget T).hosted memHost []).bind fun o => .pure (o.bind Prod.fst)

end QL
