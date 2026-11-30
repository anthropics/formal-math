/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Host.Device.Views
import QL.Host.Device.Formats
public import QL.Text.Alg.Records.Events
public import QLStatement.Base.Tie.Run.Trace
import QL.Text.Alg.Records.Shown

/-! # What a program shows: answers that are read whole -/

public section

namespace QL

open Machine

/-- The calls are carried out by texts. -/
theorem Display.Closed.carried {S S' : Interface} {E : Type} {D : Display S' E} (hD : D.Closed)
    (u : ∀ q : S.Query, Alg S' (S.Answer q)) : (D.withCalls fun q => (u q).Shown D).Closed :=
  ⟨fun q => hD.shown (u q), hD.note, hD.records⟩

theorem Common.closed_askDisplay {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] (bd : I → ℕ) (W : ℕ) :
    (Common.askDisplay (O := O) bd W).Closed :=
  have coin := closed_coin (ar := Crypto.Arity.empty.adjoin ⟨W, W, 1⟩)
  ⟨fun | .inl n => coin.call n | .inr _ => closed_framed (closed_once _), coin.note, coin.records⟩

end QL
