/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Syntax.Shape
public import CryptoDefs.Foundations
public import CryptoMeta.IndexBound

/-! # Notation for the expressions of `proc`

Indexing and views of vectors, word operations without an infix, and the tactic for bounds on indices. -/

namespace Crypto.Lang

variable {α : Type} {n : ℕ}

/-! ## Indexing and views -/

/-- `f[i]` for a vector given as a function. -/
@[reducible, expose] public def getElemFun : GetElem (Fin n → α) ℕ α fun _ i => i < n := ⟨fun f i h => f ⟨i, h⟩⟩

attribute [scoped instance] getElemFun

@[simp] public theorem getElem_fun (f : Fin n → α) (i : ℕ) (h : i < n) : f[i] = f ⟨i, h⟩ := rfl

public theorem words_spec (n : ℕ) : n ≤ 64 * words n ∧ 64 * words n ≤ n + 63 := by unfold words wordBits; omega

attribute [index_bound] words_spec Shape.size

scoped macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| index_bound)

/-- `p[o ..+ l]`: the `l` entries of `p` from `o` on. -/
scoped macro:max p:term noWs "[" o:term " ..+ " l:term "]" : term => `(slice $o $l (by index_bound) $p)

/-- A vector as `a` blocks of `b` entries. -/
@[expose] public def chunk (a b : ℕ) (x : Fin n → α) (h : n = a * b := by index_bound) : Fin a → Fin b → α :=
  fun i j => x ((finProdFinEquiv (i, j)).cast h.symm)

/-- A vector as its first `a` and its last `b` entries. -/
@[expose] public def split (a b : ℕ) (x : Fin n → α) (h : n = a + b := by index_bound) : (Fin a → α) × (Fin b → α) :=
  (fun i => x ((i.castAdd b).cast h.symm), fun i => x ((i.natAdd a).cast h.symm))

/-- The same cells at another shape. -/
public abbrev view {s t : Shape} (e : s.Iso t) (x : s.Val α) : t.Val α := e.hom x

/-- A natural that fits a word and is computed on words. -/
public abbrev small (x : ℕ) (_ : x < 2 ^ 64 := by index_bound) : ℕ := x

/-! ## Word operations -/

/-- 1 if `x < y`, else 0. -/
public abbrev ult : Word → Word → Word := Op.ult.eval

/-- 1 if `x = y`, else 0. -/
public abbrev weq : Word → Word → Word := Op.eq.eval

end Crypto.Lang
