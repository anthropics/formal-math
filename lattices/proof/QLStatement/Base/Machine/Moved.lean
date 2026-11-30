/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Bits
public import QLStatement.Base.Registers.Hiding
public import PaperDefs.Common.Circuits

/-! TRUSTED. Embeddings of registers side by side. -/

public section

namespace QL

/-- Two embeddings of registers, side by side. -/
@[expose] def sideBySide {a b a' b' : ℕ} (e : Fin a ↪ Fin a') (f : Fin b ↪ Fin b') : Fin (a + b) ↪ Fin (a' + b') :=
  finSumFinEquiv.symm.toEmbedding.trans ((e.sumMap f).trans finSumFinEquiv.toEmbedding)

end QL
