/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Sig
public import Crypto.Machine.Cost
public import Crypto.Machine.Store
public import Crypto.Machine.Text
public import Crypto.Words.Weight
public import Crypto.Util.Omega

/-! # What calls cost -/

namespace Crypto

/-- A hosted text's arity: the given widths, no price (the host's code pays), depth 0. -/
public abbrev Callee.textArity {Ω' Ξ' : Type} (emb : Ξ' → Ω') (inW outW : Ω' → ℕ) : Arity Ω' Ξ' :=
  { inLen := inW, outLen := outW, price := fun _ => 0, emb, qprice := fun _ => 0, qdepth := fun _ => 0 }

/-- The steps of a call, its price aside: query words, answer words, and one. -/
@[expose] public def QSig.callSteps {Ω Ξ : Type} (Θ : QSig Ω Ξ) : Prices Ω Ξ
  | .inl o => words (Θ.inW o) + words (Θ.outW o) + 1
  | .inr o => words (Θ.a o) + words (Θ.b o) + 1

namespace Prog

public theorem frameWords_le {Ω' : Type} [Fintype Ω'] {inW outW : Ω' → ℕ} {v ℓ n W : ℕ} (hv : wt v ≤ W) (hℓ : wt ℓ ≤ W)
    (hn : wt n ≤ W) (names : ∀ o, wt (inW o) ≤ W ∧ wt (outW o) ≤ W) :
    frameWords inW outW v ℓ n ≤ (2 * Fintype.card Ω' + 3) * W := by
  have sum : ∑ o, (wt (inW o) + wt (outW o)) ≤ Fintype.card Ω' * (W + W) :=
    Finset.sum_le_card_nsmul _ _ _ fun o _ => Nat.add_le_add (names o).1 (names o).2
  rw [frameWords, Nat.add_mul, Nat.mul_comm 2, Nat.mul_assoc, Nat.two_mul]
  omega

/-- The cost of the call of a text whose guest costs `g` and whose handlers cost `h` in all; it has its buffer at `v`,
`ℓ` input and `n` result words, `k` qubits and the parameter `lv`. -/
@[expose] public def hostCost {Ω' Ξ' : Type} [Fintype Ω'] (Θ' : QSig Ω' Ξ') (v ℓ n k lv : ℕ) (g h : Cost) :
    Cost where
  steps := entryCost Θ'.inW Θ'.outW v ℓ n k lv + g.steps + h.steps + 1
  space := g.space + h.space + k + (1 + frameWords Θ'.inW Θ'.outW v ℓ n) + 1

section
variable {Ω' Ξ' : Type} [Fintype Ω'] {Θ' : QSig Ω' Ξ'} {v ℓ n k lv : ℕ} {g h : Cost}

public theorem hostCost_steps : (hostCost Θ' v ℓ n k lv g h).steps =
    g.steps + h.steps + ℓ + n + frameWords Θ'.inW Θ'.outW v ℓ n + k + wt lv + 2 := by
  simp only [hostCost, entryCost]; omega

public theorem hostCost_space :
    (hostCost Θ' v ℓ n k lv g h).space = g.space + h.space + k + frameWords Θ'.inW Θ'.outW v ℓ n + 2 := by
  simp only [hostCost]; omega

end

end Prog

end Crypto
