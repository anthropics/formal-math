/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Gauss.Instance
public import QLStatement.Base.Tie.Text.Basic

/-! TRUSTED. No machine here. Algorithms with a sampling oracle (paper 1, Definitions 9.5, 9.7), as texts see it. -/

public section

namespace QL

/-- The sampling oracle: an answer `y ∈ L^∨` is given by the integers `y(e_i)`. -/
@[expose, reducible] def sampSig : Interface := ⟨SamplingInstance, fun I => Fin I.D → ℤ⟩

/-- The oracles of an algorithm with a sampling oracle: that oracle, and random bits. -/
abbrev SamplingAndCoins : Interface := sampSig ⊞ coinSig

/-- A call to the sampling oracle. -/
@[expose] def sample (I : SamplingInstance) : Alg SamplingAndCoins (Fin I.D → ℤ) :=
  .ask (S := SamplingAndCoins) (.inl I)

/-- `n` random bits. -/
@[expose] def coins (n : ℕ) : Alg SamplingAndCoins (Fin n → Bool) := .ask (S := SamplingAndCoins) (.inr n)

instance : Enc SamplingInstance := ⟨fun I => enc (I.b, I.S, I.c, I.eighth)⟩

@[instance_reducible] instance : InterfaceCode SamplingAndCoins := @instInterfaceCodeAdd sampSig coinSig _ _

end QL
