/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Credit.Work

/-! # Calls with long queries and answers -/

public section

namespace QL

namespace Alg

variable {S : Interface} {α β : Type}

/-- A call with a long query and a long answer; `n` and `m a` pay for writing and reading them. -/
@[expose] def callBig {Q : Type} {A : Q → Type} (n : ℕ) (q : Q) (m : A q → ℕ) : Alg (S ⊞ bigSig Q A) (A q) :=
  after n ((ask (S := S ⊞ bigSig Q A) (.inr q)).bind fun a : A q => charge (m a) a)

/-- `recurse` for long calls. -/
abbrev unroll {Q : Type} {A : Q → Type} (body : ∀ q, Alg (S ⊞ bigSig Q A) (A q)) : ℕ → ∀ q, Alg S (A q) :=
  recurse (bigSig Q A) body

variable [InterfaceCode S] [SigBig S] {K L : ℕ} {M M' : ℕ∞}

/-- The query is short, and its long part fits into the memory `M`. -/
@[expose]
def QueryFits (K : ℕ) (M : ℕ∞) (q : S.Query) : Prop :=
  (InterfaceCode.q q).size ≤ K ∧ ((SigBig.q q).length : ℕ∞) ≤ K * (M + 1)

theorem QueryFits.mono {q : S.Query} (h : QueryFits K M q) (e : K ≤ L) : QueryFits L M q :=
  ⟨h.1.trans e, h.2.trans (scale_mono e _)⟩

theorem QueryFits.memory {q : S.Query} (h : QueryFits K M q) (e : M ≤ L * (M' + 1)) : QueryFits (K * (L + 1)) M' q :=
  ⟨h.1.trans (Nat.le_mul_of_pos_right _ L.succ_pos), h.2.trans (scale_scale e)⟩

end Alg

end QL
