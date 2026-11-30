/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Data.Integral
public import QLStatement.P01.Text.One.Circuits

/-! TRUSTED; no machine here. Part 1 of paper 1: how outputs are written, the hypotheses of Proposition 7.3, and the
circuits on their inputs. -/

public section

namespace QL.IntLat

open Crypto Matrix Real

/-- The point `t - z`. -/
@[expose] def pointOf {m : ℕ} (t : Fin m → ℚ) (o : Option (Fin m → ℚ)) : Option (Fin m → ℤ) :=
  o.map fun z i => ⌊t i - z i⌋

/-- The hypotheses of Proposition 7.3, the last one being (7.1); `A = H⁻¹ G` for the Gram matrix `H` of `⟨·,·⟩`
(`Sampler.isQuot_iff`). -/
structure IsDraw (q : Sampler.Draw) : Prop where
  form : Matrix.PosDef q.G
  short : IsShortDual q.G q.X ((12 * q.m) ^ 2)
  posDef : q.H.PosDef
  width_pos : 0 < q.sSq
  pos : 0 < q.ε
  le : q.ε ≤ 1 / 2
  width : let A : Matrix _ _ ℝ := (q.H⁻¹ * q.G.map (↑) : Matrix _ _ ℚ).map (↑)
    √A.trace + √(4 * log (8 / q.ε) * sSup (spectrum ℝ A)) ≤ √(2 * π) * √q.sSq

/-- The probability of `S` under `D_{Λ*,s,c}`: the `y ∈ Λ*` with `⟨y, e_i⟩ = n_i` has
`⟨y - c, y - c⟩ = (n - c)ᵀ H⁻¹ (n - c)` (`drawProb_eq`). -/
@[expose] noncomputable def drawProb (q : Sampler.Draw) (S : Set (Fin q.m → ℤ)) : ℝ :=
  gaussianShare (fun n => ((ratV n - q.c) ⬝ᵥ q.H⁻¹ *ᵥ (ratV n - q.c) / q.sSq : ℚ)) S

/-! ## Circuits with an input -/

/-- The inputs of Theorem 5.2: a Gram matrix and a full-rank set, of at most `β` bits. -/
structure UnitsData (r β : ℕ) (R : ℚ) : Type where
  G : Matrix (Fin r) (Fin r) ℤ
  W : Matrix (Fin r) (Fin r) ℤ
  bits : leafCount (G, W) ≤ β
  form : Matrix.PosDef G
  short : IsShortDual G W R

instance {r β : ℕ} {R : ℚ} : Enc (UnitsData r β R) := ⟨fun x => enc (x.G, x.W)⟩

/-- The inputs of Propositions 6.3 and 27.1: a Gram matrix, a full-rank set with `‖χ_i‖² ≤ R` and a target, of at most
`β` bits. Unless it is named, `R` is the bound of Proposition 6.3. -/
structure DecoderData (m β : ℕ) (R : ℚ := (12 * m) ^ 2) : Type where
  G : Matrix (Fin m) (Fin m) ℤ
  W : Matrix (Fin m) (Fin m) ℤ
  t : Fin m → ℚ
  bits : leafCount (G, W, t) ≤ β
  form : Matrix.PosDef G
  short : IsShortDual G W R

instance {m β : ℕ} {R : ℚ} : Enc (DecoderData m β R) := ⟨fun x => enc (x.G, x.W, x.t)⟩

/-- The circuit `R` for the parameters `r`, `β` (both in unary) and `p`, whose inputs form the type `X`, on the input
that is written as `v`. -/
@[expose]
def onInput {α X V Y : Type} [Enc α] [Enc X] [Enc V] (r β : ℕ) (p : α) (R : X → Trial Y) (v : V) : Set (InputTrial Y) :=
  {F | ∃ x, enc x = enc v ∧ F = .of (UnaryNumber.mk r, UnaryNumber.mk β, p) R x}

open Sieve (amplifyTrial UnitsQuery)

variable [Means] [Elimination]

/-- The circuit of Corollary 5.3 on the input of the query `q`; its parameter `β` is the bit length of `q`. -/
@[expose] def amplifying (q : UnitsQuery) : Set (InputTrial (List (Submodule ℤ (Fin q.r → ℤ)))) :=
  onInput q.r (leafCount q) (q.R, q.ε)
    (fun x : UnitsData q.r (leafCount q) q.R => amplifyTrial (leafCount q) q.R q.ε x.G x.W) (q.G, q.W)

/-- The circuit of Proposition 6.3 on the input `G`, `(χ_i)`, `t`; its parameter `β` is the bit length of these data
plus that of `ε` plus `m`, so that `β ≥ m` bounds both lengths. It ends by computing `w t o` from its output `o`. -/
@[expose] def decoding {m : ℕ} (G X : Matrix (Fin m) (Fin m) ℤ) (t : Fin m → ℚ) (ε : ℚ) {Y : Type} [Enc Y]
    (w : (Fin m → ℚ) → Option (Fin m → ℚ) → Y) : Set (InputTrial Y) :=
  let β := leafCount (G, X, t) + leafCount ε + m
  onInput m β ε (fun x : DecoderData m β => (Decoder.decoderTrial β ε x.G x.W x.t).compute (w x.t)) (G, X, t)

/-- The circuit of Proposition 7.3 on the input `q`; its parameter `β` is the bit length of `q`. -/
@[expose] def _root_.QL.Sampler.Draw.runs (q : Sampler.Draw) : Set (InputTrial (Fin q.m → ℤ)) :=
  Sampler.samplersOn () IsDraw Sampler.Draw.decoding q

end QL.IntLat
