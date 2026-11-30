/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.Approx

/-! # Paper 1, Part 3: the algorithms RankTwo_N (Construction 23.4)

Every reduced basis and every encoding of `Res Π` is allowed. -/

@[expose] public section

namespace QL.P01

open Crypto Matrix Real NumberField Module Procedure

variable {N N' : ℕ} {E E' : Type} [Field E] [NumberField E] [Field E'] [NumberField E'] [Algebra E' E]
  (θ : Basis (Fin N) ℚ E) (θ' : Basis (Fin N') ℚ E')

/-- Construction 23.4 for `N = 1`, where `tr` identifies the field with `ℚ`; the rows of `b` are the basis. In step 3
ties are rounded up, where the paper allows both. -/
noncomputable def rankTwoBase (q : PlaneQuery N) : Procedure (PlaneAnswer N) := do
  let P ← any (IsPlaneQuery θ q)
  let gram (b : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℚ :=
    b.map (↑) * q.1.2.map (fun a => tr (θ.equivFun.symm a)) * bᵀ.map (↑)
  let b ← any fun b => IsUnit b.det ∧ 2 * |gram b 0 1| ≤ gram b 0 0 ∧ gram b 0 0 ≤ gram b 1 1
  if gram b 0 0 < q.2⁻¹ then .inr <$> writeSubmodule θ q.1 P (P.saturatedCut (.span E {fun i => (b 0 i : E)}))
  else do
    let 𝔥 : Matrix _ _ ℤ ← any fun 𝔥 => b * 𝔥 * bᵀ = (gram b).map fun a => round (4 * q.2 * a)
    return .inl (𝔥.map fun z => θ.equivFun z)

open Classical in
/-- Construction 23.4 for `N ≥ 2`, with oracles over `𝓞_(N/2)` and the numbers `n` of Approx. The lattice `U = Res Π`
has the encoding `x` in the coordinates of the basis `β` of `E²` over `E'`. -/
noncomputable def rankTwoStep (θ₁ : E) (𝒪 : Oracles N') (n : ApproxNumbers 4) (q : PlaneQuery N) :
    Procedure (PlaneAnswer N) := do
  let P ← any (IsPlaneQuery θ q)
  let (β, x, U) ← any fun ((β, x, U) : Basis (Fin 4) E' (Fin 2 → E) × _ × _) => IsEncodingOf θ' x U ∧
    (∀ y, β.equivFun y ∈ U.carrierModule ↔ y ∈ P.carrierModule) ∧
    x.2.map θ'.equivFun.symm = resGram β (q.1.2.map θ.equivFun.symm)
  let o ← approx θ' x U 𝒪 1 n
  let Y₁ := ((o.chain.map (submoduleOfRows θ' x U)).find? (· ≠ ⊥)).getD ⊤
  if Y₁ ≠ ⊤ ∧ log q.2 / 2 < U.metric.submoduleSlope Y₁.1 then
    .inr <$> writeSubmodule θ q.1 P (P.saturatedCut (lineSpace β θ₁ Y₁.span))
  else pure (.inl ((liftForm β θ₁ (o.form.map θ'.equivFun.symm)).map θ.equivFun))

/-- The fields `E_N`, `N = 2^k`, each in the next, with `θ_j` of `E_N` equal to `θ_(2j)` of `E_(2N)`. -/
structure CosineTower : Type 1 where
  /-- the fields -/
  E : ℕ → Type
  [field : ∀ k, Field (E k)]
  [numberField : ∀ k, NumberField (E k)]
  [algebra : ∀ k, Algebra (E k) (E (k + 1))]
  /-- the bases -/
  θ : ∀ k, Basis (Fin (2 ^ k)) ℚ (E k)
  cosine : ∀ k, IsCosineBasis (θ k)
  double : ∀ k i i', i'.1 = 2 * i.1 → algebraMap _ _ (θ k i) = θ (k + 1) i'

attribute [instance] CosineTower.field CosineTower.numberField CosineTower.algebra

/-- Construction 23.4: the algorithms RankTwo_N, which call the sampling oracle; Approx over `𝓞_N`, `N = 2^k`, has the
numbers `n k`. -/
noncomputable def rankTwo (𝒯 : CosineTower) (n : ℕ → ApproxNumbers 4) :
    ∀ k, PlaneQuery (2 ^ k) → Procedure (PlaneAnswer (2 ^ k))
  | 0 => rankTwoBase (𝒯.θ 0)
  | k + 1 => rankTwoStep (𝒯.θ (k + 1)) (𝒯.θ k) (𝒯.θ (k + 1) ⟨1, Nat.one_lt_two_pow k.succ_ne_zero⟩)
      ⟨fun I => call I, rankTwo 𝒯 n k⟩ (n k)

end QL.P01
