/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Socket
public import QLStatement.Base.Tie.Party.Unfold
public import QLStatement.P02.Text.One

/-! TRUSTED; no machine here. An algorithm as a circuit: its deterministic parts are reversible circuits, its calls are
answered by circuits, and measurements are omitted. -/

public section

namespace QL.Alg

variable {S : Interface} {W : Type} {r₀ : ℕ} (R : ∀ q, Caller W r₀ (S.Answer q))

/-- The circuit follows the algorithm part by part, and carries out each part once; `R q` answers the call `q`. -/
inductive Reversed : {α : Type} → Alg S α → {r : ℕ} → Caller W r α → Prop
  /-- a part without calls writes its records into fresh qubits -/
  | compute {α : Type} {t : Alg noInterface α} {u} : t.Unfolds ⊤ u →
      Reversed t.compute ((Caller.of (.pure u.value)).shown fun _ => enc (u.upTo []).1)
  | ask (q) : Reversed (ask q) (R q)
  /-- the output of the first part controls the second -/
  | bind {α β : Type} {t : Alg S α} {k : α → Alg S β} {r r'} {C : Caller W r α} {L : α → Caller W r' β} :
      Reversed t C → (∀ a, t.Out ⊤ a → Reversed (k a) (L a)) → Reversed (t.bind k) (C.bind L)
  /-- the output of a round controls the next -/
  | forEach {β σ : Type} {l : List β} {s : σ} {f : β → σ → Alg S σ} {n r} {L : ℕ → σ → Caller W r σ} : l.length = n →
      (∀ i (h : i < l.length) y, (forEach (l.take i) s f).Out ⊤ y → Reversed (f l[i] y) (L i y)) →
      Reversed (forEach l s f) (Caller.iter (S := fun _ => σ) (.of (.pure s)) L n)

end QL.Alg
