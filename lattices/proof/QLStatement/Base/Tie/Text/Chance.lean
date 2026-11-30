/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Laws
public import PaperDetails.Common.Alg.Chance
public import PaperDetails.Common.Laws

/-! TRUSTED; no machine here. Beyond `PaperDetails/Common/Alg/Chance`: fair bits beside other oracles, the law of the
output of a text. -/

public section

namespace QL

variable {S S' : Interface} {α : Type}

/-- Fair bits, and the laws `K` for the other calls. -/
@[expose] noncomputable def besideBits (K : ∀ q, PMF (S.Answer q)) : ∀ q, PMF ((coinSig ⊞ S).Answer q) :=
  Sum.rec fairBits K

namespace Alg

/-- With the oracle `O`, the output of `t` has the law `μ`; so `t` terminates with probability one. -/
@[expose] protected def Distributed (O : S.Oracle) (t : Alg S α) (μ : PMF α) : Prop := ∀ a, t.chance O {a} = μ.real a

end Alg

end QL
