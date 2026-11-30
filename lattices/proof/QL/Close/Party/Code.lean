/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Party.Bridge
import QL.Close.Short.FP
import QL.Close.Short.ToPoly

/-! # From `Eff` to named programs; from named programs to `Poly` -/

public section

namespace QL

open Cryptography

/-- The data from which a program is made. -/
abbrev Cryptography.Src : Type := Machine.Source × ℕ × ℕ

/-- The program. -/
@[expose] def Cryptography.Src.code (s : Src) : Code := ⟨s.1.plain, s.2.1, s.2.2⟩

variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]
  {x : ∀ i, α i} {f : ∀ i, β i} {K : ∀ i, PMF (β i)} {P : Code}

theorem Eff.exists_code (h : Eff (.given x) exact K) : ∃ᵈ s : Src, s.code.Samples x K :=
  have ⟨s, C, c, h⟩ := h.exists_ppt
  ⟨(s, C, c), by unfold Code.Samples Src.code; dsimp only; with_reducible exact h⟩

namespace Cryptography.Code

theorem Computes.poly [ProgramTable.Tabled nofun P.prog] (h : P.Computes x f) : Poly (.given x) f := FPBy.poly h

end Cryptography.Code

end QL
