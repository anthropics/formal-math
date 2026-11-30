/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Forget
public import QLStatement.Base.Machine.Run
public import Crypto.Machine.Runs
public import Crypto.Machine.MapNames
import Crypto.Words.Memory
import Crypto.Machine.Paths
public import Mathlib.Data.Rat.Cast.OfScientific

/-! # Instructions that load no large address -/

public section

namespace Crypto.Prog

variable {Ω Ξ : Type} {A : ℕ}

/-- The instruction loads no address above `A`. -/
@[expose] def Atom.Loads (A : ℕ) (u : Atom) (C : Store) : Prop :=
  ∀ a p l, u = .ald a p l → wordsNum (readWords C.mem (C.aregs p) (C.aregs l)) ≤ A

/-- The next instruction loads no address above `A`. -/
@[expose] def Control.Loads (A : ℕ) (c : Control Ω Ξ Unit) : Prop :=
  ∀ u, c.a.prog.at? c.a.pc = some (.atom u) → u.Loads A c.C

end Crypto.Prog
