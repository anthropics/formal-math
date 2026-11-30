/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Five.Four
public import QLStatement.P01.Text.Five.Group

/-! TRUSTED; no machine here. Paper 1: the circuit of Theorem 37.14 and the decomposition circuit over it. -/

public section

namespace QL.Pair.GenQuery

open Matrix Adjoint

variable {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι] [Means] [Sines]
  [∀ r ν, (smithTask r ν).Method] [Four.Sixteenth] (β k : ℕ) (q : GenQuery r ι)

/-- The second circuit in the proof of Theorem 37.14: part 1 computes a basis `x₁, …, x'₁, …` as in Definition
37.1, with `μ_b = 2 k r`, from the group `𝔠̃` and a Smith normal form, and applies the circuit of Theorem 37.13. -/
@[expose] noncomputable def secondTrial : Trial (List (Matrix ι ι ℚ)) :=
  let c := q.D - 2 * k * r
  let n := kap q.Rsq * (c + 2 * k * r) - (c + 2 * k * r)
  q.withBases fun q b 𝔯 => .knowing (hermiteBasis (Four.ctilde 𝔯)) fun 𝔠 =>
    .knowing (smithOf (c + 2 * k * r) 𝔯 (spannedBy 𝔠)) fun s => .knowing (basisFrom 𝔯 s) fun x =>
    (Four.stabilizer (Four.Sixteenth.gate (Four.gateBits c (2 * k * r) (dd r q.Rsq) (kap q.Rsq)))
      (strings (kap q.Rsq) x (fun _ => 2) n)
      (fun a : Fin (c + 2 * k * r) → ℕ => coordBits (kap q.Rsq) (fun _ => 2) n fun t => a t) (dd r q.Rsq) (kap q.Rsq)
      (q.action β b x (fun _ => 2) n) (q.prep β b.1)).bind (q.readOut b.2 x fun _ => 2)

/-- The circuit of Theorem 37.14. The choice depends only on the parameters. -/
@[expose] noncomputable def generators₂Trial : Trial (List (Matrix ι ι ℚ)) :=
  if Four.UseSecond k r q.D q.Rsq then secondTrial β k q else generatorsTrial β q

/-- Construction 36.4 with `𝒢` the circuit of Theorem 37.14, which returns at most `μ_Σ` matrices. -/
@[expose] noncomputable def decompositionTrial : Trial (List (List (ι → ℚ))) :=
  splittingTrial (muSum q.D q.μ q.Rsq) q.L (q.generators₂Trial β k)

end QL.Pair.GenQuery
