/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Recorded.Mute
public import QL.Machine.Events.Traces

/-! # Computations with a bounded number of calls and no other effects -/

public section

namespace QL.Machine

open Crypto Crypto.Comp ITree

variable {Ω α : Type} {Θ : QSig Ω Empty} {ar : Arity Ω Empty}

/-- A computation with at most `n` calls on each path and no other effects; it may break off. -/
inductive Brief : ℕ → Comp Θ α → Prop
  | done {n a} : Brief n (.done a)
  | abort {n} : Brief n abort
  | call {n o q k} : (∀ a, Brief n (k a)) → Brief (n + 1) (.ask (.call o) q k)

theorem Brief.mono {n n'} {t : Comp Θ α} (h : Brief n t) (le : n ≤ n') : Brief n' t := by
  induction h generalizing n' with
  | done => exact .done
  | abort => exact .abort
  | call _ ih =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt le)
    exact .call fun a => ih a (Nat.le_of_succ_le_succ le)

theorem Brief.mute {n} {t : Comp (Rec ar) α} (h : Brief n t) : Brief n (mute t) := by
  induction h with
  | done => exact .done
  | abort => exact mute_abort.symm ▸ Brief.abort
  | @call _ o _ _ _ ih =>
    cases o
    exacts [(ih _).mono (Nat.le_succ _), .call ih]

theorem Brief.classical {n} {t : Comp Θ α} (h : Brief n t) : t.Classical := by
  induction h with
  | done | abort => trivial
  | call _ ih => exact ih

end QL.Machine
