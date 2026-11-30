/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Compose

/-! # Guests that ask nothing, or whose calls all go to the outside -/

namespace Crypto.Comp

open ITree

variable {Ω Ξ α : Type} {Θ : QSig Ω Ξ}

/-- `t` on `k` fresh qubits, above the `w` qubits of its host. -/
public abbrev fresh (k w : ℕ) (t : Comp Θ α) : Comp Θ α := withQubits k (rename (· + w) t)

@[simp] public theorem fresh_zero (t : Comp Θ α) : fresh 0 0 t = t := by
  rw [fresh, show rename (· + 0) t = t from rename_id t]
  simp [withQubits, alloc, free]

/-- No name among the names of `Θ`. -/
public abbrev noNames (Θ : QSig Ω Ξ) : noOracle.Hom Θ := ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩

/-- A computation without calls, among any names. -/
@[expose] public def nameless (Θ : QSig Ω Ξ) : Comp noOracle α → Comp Θ α := mapNames (noNames Θ)

@[simp] public theorem nameless_done (a : α) : nameless Θ (.done a) = .done a := rfl

@[simp] public theorem nameless_self (t : Comp noOracle α) : nameless noOracle t = t := by
  induction t with
  | done => rfl
  | ask e q k ih =>
    cases e
    case call o | qcall o | idle o => exact o.elim
    case abort => exact (ask_abort ..).symm
    all_goals exact congrArg (ask _ _) (funext ih)

/-- Every call is forwarded, by a handler on `w` qubits. -/
@[expose, simps] public def fwd (Θ : QSig Ω Ξ) (w : ℕ := 0) : Handler Θ Θ Unit where
  own := w
  call o q _ := (perform (.call o) q).map (·, ())
  qcall o _ := perform (.qcall o) Fin.val
  idle o _ := perform (.idle o) ()

public theorem simulate_fwd_above (w top : ℕ) (t : Comp Θ α) :
    simulate (fwd Θ w) top t () = (rename (· + w) t).map (·, ()) := by
  induction t generalizing top with
  | done => rfl
  | ask e q k ih => cases e <;> simp [simulate, ih, renameQuery, blockWindow, placement, Nat.lt_add_right]

public theorem simulate_fwd (top : ℕ) (t : Comp Θ α) : simulate (fwd Θ) top t () = t.map (·, ()) :=
  (simulate_fwd_above 0 top t).trans (congrArg _ (rename_id t))

end Crypto.Comp
