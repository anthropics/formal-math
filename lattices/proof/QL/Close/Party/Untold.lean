/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Party.Oracle
public import QL.Close.Words.Untold

/-! # A program for an efficient text that computes the number `u` in its bounds -/

public section

namespace QL.Cryptography

open Common

theorem PerformsText.after {α γ I : Type} {O : I → Type} [Enc α] [Enc γ] [Enc I] [∀ x, Enc (O x)]
    {P : PolyOracleProgram} {g : Ticker} {u : ℕ} {x : α} {bd : I → ℕ} {ε : ℝ} {t : Text (askSig I O) (Option γ)}
    (h : PerformsText P u x bd ε t) (finds : g.Finds u x) : PerformsText (P.after g) u x bd ε t where
  runs 𝒪 ok Q asked calls Φ hΦ := (h.runs 𝒪 ok Q asked calls Φ hΦ).after finds
  sure L _ ok Q asked calls Φ hΦ := (h.sure L ok Q asked calls Φ hΦ).after finds
  spends L p Q paid := h.coined.elim fun _ a => (h.spends L p Q paid).after finds a.2.halts
  coined := h.coined.imp fun _ a => ⟨a.1, a.2.after finds⟩

end QL.Cryptography
