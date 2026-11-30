/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Five.Integers
public import QLStatement.P01.Text.Five.Second
public import QLStatement.P01.Text.One.Lists

/-! TRUSTED; no machine here. Paper 1: the circuits of Section 38. -/

public section

namespace QL.Sharp

open Matrix Pair Ball Decoder Sampler
open scoped Pointwise

/-- The rank modulo `2`. -/
@[expose]
noncomputable def rankTwo {ι κ : Type} [Fintype κ] (G : Matrix ι κ ℤ) : ℕ := (G.map (Int.cast : ℤ → ZMod 2)).rank

/-- The input of Theorem 37.14 for the pair `J ⊆ J♯` and `Ω = ∅`; the full-rank set is taken for both `(v_i)` and
`(v'_i)`, and `R^(1/2)` for `R₁`. -/
@[expose] noncomputable def unitsQuery {r : ℕ} (R : ℚ) (G W : Matrix (Fin r) (Fin r) ℤ) : GenQuery r (Fin r) where
  D := r ^ 2
  D₂ := r ^ 2
  μ := []
  R₁sq := R
  Rsq := R ^ 2
  S := ratM G
  L := dualLat G
  N := ℤ^r
  Ω := []
  chain := [(2 : ℤ) • nn (dualLat G) ℤ^r]
  v := dualRows G W
  v' := dualRows G W
  b := dualRows G 1
  b' := (1 : Matrix (Fin r) (Fin r) ℚ)

/-- A bound for the number of bits of this input. -/
@[expose] def unitsBits (r β : ℕ) : ℕ := 2 ^ 6 * ((r + 1) ^ 4 * (β + 1))

/-- `k' = min(k + 1, m + 1)` -/
@[expose] def kNext (k m : ℕ) : ℕ := min (k + 1) (m + 1)

/-- `R = max(R₁², 1/τ)` -/
@[expose] def radius (τ Rsq : ℚ) : ℚ := max Rsq (1 / τ)

/-- `k - 1` is the rank of the Gram matrix modulo `2`. -/
@[expose] noncomputable def kForm {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) : ℕ := rankTwo G + 1

variable [Means] [Sines] [∀ r ν, (smithTask r ν).Method] [Four.Sixteenth]

/-- The decomposition circuit over the circuit of Theorem 37.14, for a pair `J ⊆ J♯` in coordinates for a basis of
`J`. -/
@[expose] noncomputable def unitsTrial {r : ℕ} (β k : ℕ) (q : GenQuery r (Fin r)) :
    Trial (List (Submodule ℤ (Fin r → ℤ))) :=
  ((q.decompositionTrial β k).map fun l => (spans l).map toInt).keeping

/-- The input of this circuit is computed once, for `K` executions. -/
@[expose] noncomputable def unitsRuns {r : ℕ} (R : ℚ) (β k K : ℕ) (G W : Matrix (Fin r) (Fin r) ℤ) :
    Trial (List (Submodule ℤ (Fin r → ℤ))) :=
  let q := unitsQuery R G W
  .knowing q.given fun x => executions K (unitsTrial β k (x.query q.par))

section
variable {m : ℕ} (β k : ℕ) (ε τ Rsq : ℚ) (G W : Matrix (Fin m) (Fin m) ℤ) (t : Fin m → ℚ)

/-- Proposition 38.1 (a): the circuit of Proposition 27.1 with the decomposition circuits for `J_j ⊆ J_j♯`. -/
@[expose] noncomputable def listDecoder : Trial (List (Fin m → ℚ)) :=
  listTrial G W t (unitsRuns (radius τ Rsq) (unitsBits (m + 1) (instBits m β)) (kNext k m)) ε τ Rsq

/-- Proposition 38.1 (b): the circuit of Corollary 27.2 with the circuit of part (a). -/
@[expose] noncomputable def oneDecoder : Trial (List (Fin m → ℚ)) :=
  oneTrial G t (oneWidth m ε Rsq) (listDecoder (oneBits m β) k (ε / (2 * m + 1)) (1 / (10 * m)) Rsq G W)

/-- The decoder in the proof of Proposition 38.2 (a): the circuit of Proposition 38.1 (a) with `τ = 1/2` and
`R₁ = 12 m`; it returns an element `z` of the output with `b(z, z) < 1/4`, or "none". -/
@[expose] noncomputable def decoder : Trial (Option (Fin m → ℚ)) :=
  (listDecoder β k ε (1 / 2) ((12 * m) ^ 2) G W t).compute (firstError G)

/-- The circuit `𝒞₀` of the proof of Theorem 38.3 (b), for `0 ≤ τ ≤ 1/2`. -/
@[expose] noncomputable def ballDecoder : Trial (List (Fin m → ℚ)) :=
  if 1 / (10 * m) ≤ τ then listDecoder β k ε τ Rsq G W t else (oneDecoder β k ε Rsq G W t).compute (retain G (1 - τ))

end

/-- The circuit `𝒞` of the proof of Proposition 7.3, with the new decoder. -/
@[expose] noncomputable def drawDecoding (k : ℕ) (q : Draw) (β : ℕ) : (q.step β).OnCosets :=
  (q.step β).onCosets (decoder (closeBits (decBits q.m β q.ε)) k (q.ε ^ 2 / 2 ^ 4) q.G q.X)

/-- The circuit `𝒞` of Theorem 38.3 (c); `𝒞₀` is taken for `ε²/2⁸`. -/
@[expose] noncomputable def wideDecoding {m : ℕ} (k : ℕ) (τ Rsq : ℚ) (β : ℕ) (ε : ℚ) (y : WideInput m) :
    (wideSize m β ε).OnCosets :=
  let ε₀ := ε ^ 2 / 2 ^ 8
  (y.draw (1 - τ) ε β).decoding
    (ballDecoder ((wideSize m β ε).decBits β + leafCount (UnaryNumber.mk k, ε₀, τ, Rsq)) k ε₀ τ Rsq y.G y.X)

end QL.Sharp
