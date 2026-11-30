/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Embedding
public import QL.Machine.Runs.Calm
import Crypto.Machine.Paths
public import QLMeta.Share

/-! # What is watched besides steps and space -/

public section

namespace QL.Tape

open Crypto Crypto.Comp ITree
open Prog (Control Embedding)

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {n w : ℕ} {c : Control Ω Ξ Unit}

/-- During the first `horizon` transitions, and until an address of the program exceeds `top`, the program and its
handlers load no address above `own`, and its guests none above `ceiling`. -/
class Watch : Type where
  own : ℕ∞
  ceiling : ℕ∞
  top : ℕ∞
  horizon : ℕ∞

/-- Loads are not watched, and values hold at all times. -/
@[reducible] instance (priority := low) Watch.idle : Watch := ⟨⊤, ⊤, ⊤, ⊤⟩

/-- What is watched in the run of a guest. -/
abbrev Watch.foreign (W : Watch) : Watch := ⟨W.ceiling, W.ceiling, ⊤, W.horizon⟩

theorem Watch.not_idle_le {A : ℕ} : ¬(⊤ : ℕ∞) ≤ A := (ENat.natCast_lt_top A).not_ge

section
variable [W : Watch]

/-- The run is still watched. -/
@[expose] def Watched (c : Control Ω Ξ Unit) : Prop := ∀ j, (c.stores.getD 0 {}).aregs j ≤ W.top

/-- The next instruction may be carried out. -/
@[expose] def Allowed (c : Control Ω Ξ Unit) : Prop :=
  ∀ A : ℕ, (if c.a.store = 0 then W.own else W.ceiling) ≤ A → c.Loads A

variable (Θ w) in
/-- So may those of the next `n` transitions, as long as the run is watched. -/
@[expose] def Sparing : (n : ℕ) → Control Ω Ξ Unit → Prop
  | 0, _ => True
  | n + 1, c => Watched c → Allowed c ∧ (c.next Θ w).All fun _ r => Sparing n r.1

variable {W}

theorem allowed_of_ne {i} (hi : c.a.prog.at? c.a.pc = some i) (ne : ∀ a p l, i ≠ .atom (.ald a p l) := by exact nofun) :
    Allowed c := fun _ _ _ hu a p l e => (ne a p l (e ▸ Option.some.inj (hi.symm.trans hu))).elim

theorem allowed_of_none (hi : c.a.prog.at? c.a.pc = none) : Allowed c := fun _ _ _ hu => nomatch hi.symm.trans hu

/-- A guest is watched as such. -/
theorem Allowed.embed {Ω' Ξ' : Type} (h : Allowed (W := W.foreign) c) {E : Embedding Ω' Ξ' Ω Ξ} (newer : E.older ≠ []) :
    Allowed (E.control c) := fun A le u hu => by
  have other : E.number c.a.store ≠ 0 := by cases c.a.store <;> simp [Embedding.number, newer]
  exact E.control_C c ▸ h A ((ite_self _).trans_le ((ite_eq_right other).ge.trans le)) u hu

/-- An invariant under which the instructions are allowed. -/
theorem sparing_of_invariant {I : Control Ω Ξ Unit → Prop} (ok : ∀ c, I c → Allowed c)
    (kept : ∀ c, I c → (c.next Θ w).All fun _ r => I r.1) (start : I c) : Sparing Θ w n c := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih => exact fun _ => ⟨ok c start, (kept c start).mono fun _ _ => ih⟩

end

theorem watched_idle : Watched c := fun _ => le_top

theorem allowed_idle : Allowed c := fun _ le => (Watch.not_idle_le ((ite_self _).ge.trans le)).elim

theorem sparing_idle : Sparing Θ w n c :=
  sparing_of_invariant (I := ⊤) (fun _ _ => allowed_idle) (fun c _ => c.total_next) trivial

end QL.Tape
