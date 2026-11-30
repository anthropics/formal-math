/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Three.Descent

/-! TRUSTED. No machine here. The objects of paper 1, Definition 22.7. -/

public section

namespace QL.Descent

open Matrix NumberField RankTwo

namespace Pair

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (d : Pair k ι)

/-- `K = q + χ²/𝗄²`. -/
@[expose] noncomputable def K : Matrix ι ι (EN k) := d.q + ((1 / d.kk ^ 2 : ℚ) : EN k) • sqf d.χ

/-- `Φ'(u, u)`. -/
@[expose] noncomputable def uu : EN k := axisVal d.Φ' d.χ

/-- `𝔤_ξ = 𝔤_{r, t(ξ)}`. -/
@[expose] noncomputable def g (ξ : ι → EN k) : Matrix (Fin 2) (Fin 2) (EN k) := gram d.r (d.t ξ)

/-- Definition 22.7: `(Σ, q, χ, 𝗄, r, Φ')` have the printed properties. Of `M` only the module `Σ` is read. -/
structure Valid (M : HermitianLattice (EN k) ι) : Prop where
  q_symm : d.q.IsSymm
  q_val : M.HasIntegralValues d.q
  χ_mem : d.χ ∈ dualModule M.carrierModule
  χ_ne : d.χ ≠ 0
  one_le_kk : 1 ≤ d.kk
  K_pos : TotPos d.K
  r_pow : IsPow2 d.r
  two_le_r : 2 ≤ d.r
  Φ'_pos : TotPos d.Φ'
  trace_le : ∑ v : Place (EN k), ((d.Φ'.map v)⁻¹ * d.K.map v).trace ≤ 1 / 2 ^ 7
  uu_le : ∀ v : Place (EN k), v d.uu ≤ 2 ^ 7 * 2 ^ k

end Pair

end QL.Descent
