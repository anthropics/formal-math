/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Party.Marks
public import QLStatement.Base.Tie.Text.Basic

/-! TRUSTED; no machine here. An algorithm that always terminates, as a party that records its steps. -/

public section

namespace QL.Alg

open Cryptography

variable {S : Interface} {α : Type}

/-- As long as the answers lie in `ans`, the party `u` makes the calls and the records of `t`; the loops are
unrolled. -/
inductive Unfolds (ans : AllowedAnswers S) : {α : Type} → Alg S α → Text S α → Prop
  | pure {α : Type} (a : α) : Unfolds ans (pure a) (.ret a)
  | ask (q) : Unfolds ans (ask q) (.put q)
  | note (v) : Unfolds ans (note v) (.query (S := S ⊞ markSig) (.inr v))
  | bind {α β : Type} {t : Alg S α} {k : α → Alg S β} {u v} : Unfolds ans t u →
      (∀ a, t.Out ans a → Unfolds ans (k a) (v a)) → Unfolds ans (t.bind k) (u.bind v)
  | loop {σ α : Type} {b : σ → Alg S (σ ⊕ α)} {s u} : Unfolds ans ((b s).bind (Sum.elim (loop b) .pure)) u →
      Unfolds ans (loop b s) u

/-- The algorithm `t` as a party. It means something only if `t.Unfolds ans u` for some `u` (`t` terminates whatever the
answers in `ans` are), and only as long as the answers lie in `ans`. Otherwise it is one unspecified party,
the same for all such `t`. -/
@[expose] noncomputable def unfold [Nonempty α] (ans : AllowedAnswers S) (t : Alg S α) : Text S α :=
  @Classical.epsilon _ ⟨.ret (Classical.arbitrary α)⟩ (t.Unfolds ans)

end QL.Alg
