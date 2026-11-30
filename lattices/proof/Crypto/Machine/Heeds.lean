/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Branches
public import Crypto.Comp.Cases

/-! # Paths that follow an oracle; what determines the path of a classical computation -/

public section

namespace Crypto.Comp

open ITree

variable {Ω α : Type} {ar : Arity Ω Empty}

/-- After the exchanges `x`, the answers along the path are those of `O`. -/
@[expose] def Heeds (O : Oracle ar) : Transcript ar → Trace ar.qsig → Prop
  | _, [] => True
  | x, ⟨.call o, q, a⟩ :: p => a = O o x q ∧ Heeds O (⟨o, q, a⟩ :: x) p
  | x, _ :: p => Heeds O x p

theorem heeds_append {O : Oracle ar} {x} {p p' : Trace ar.qsig} :
    Heeds O x (p ++ p') ↔ Heeds O x p ∧ Heeds O ((Trace.exchanges p).reverse ++ x) p' := by
  induction p generalizing x with
  | nil => simp [Heeds, Trace.exchanges]
  | cons e p ih => obtain ⟨e, q, a⟩ := e; cases e <;> simp [Heeds, Trace.exchanges, ih, and_assoc]

/-- A classical computation has one path for each oracle. -/
theorem eq_of_heeds {O : Oracle ar} {t : Comp ar.qsig α} (classical : t.Classical) {x p p' a a'} (path : t.Path p a)
    (path' : t.Path p' a') (h : Heeds O x p) (h' : Heeds O x p') : p = p' := by
  induction t, classical, p, path using Classical.path_induction generalizing p' x with
  | done => cases path'; rfl
  | call _ _ _ _ _ _ _ ih =>
    obtain ⟨_, _, rfl, rest⟩ := path_ask.1 path'
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, h'⟩ := h'
    rw [ih rest h h']

end Crypto.Comp
