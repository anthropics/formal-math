/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.App.PartialSums
public import QL.Data.Real.Basic
import QL.Data.Ring.Sum

/-! # Polynomial time: rounded roots, logarithms and real numbers; partial sums of series -/

public section

namespace QL

variable {Γ : Ctx} {n : Γ.ι → ℕ} {q : Γ.ι → ℚ}

@[poly] theorem poly_ceilSqrt (hq : Poly Γ q) : Poly Γ fun i => ceilSqrt (q i) := by poly [ceilSqrt]

@[poly] theorem Poly.sqrtUp (hq : Poly Γ q) : Poly Γ fun i => sqrtUp (q i) := by poly [QL.sqrtUp]

@[poly] theorem polyU_sqrtUp (hn : PolyU Γ n) : PolyU Γ fun i => sqrtUp (n i) :=
  .of_bd hn.toPoly.rat_natCast.sqrtUp ((hn.bd.add (.const 1)).of_le fun _ => sqrtUp_le_iff.2 ⟨by omega,
    by norm_cast; nlinarith⟩)

@[poly] theorem polyU_ceilLog (hq : Poly Γ q) : PolyU Γ fun i => ceilLog (q i) := by poly [ceilLog_eq]

@[poly] theorem polyU_bitLen (hn : Poly Γ n) : PolyU Γ fun i => Crypto.bitLen (n i) := by poly [Crypto.bitLen]

@[poly] theorem poly_toPlaces (hn : PolyU Γ n) (hq : Poly Γ q) : Poly Γ fun i => toPlaces (n i) (q i) := by
  poly [toPlaces]

private derive_poly lnSeries

derive_poly expSeries

@[poly] theorem poly_lnWithin {a : Γ.ι → ℕ} {u : Γ.ι → ℚ} (ha : PolyU Γ a) (hu : Poly Γ u) :
    Poly Γ fun i => lnWithin (a i) (u i) := by
  have exponent : Poly Γ fun i => Int.clog 2 (u i) := by poly
  have terms : PolyU Γ fun i => a i + 1 + ((Int.clog 2 (u i)).natAbs + 1).size := ha.un_succ.un_add (by poly)
  have scaled : Poly Γ fun i => u i / 2 ^ Int.clog 2 (u i) := by poly
  have round {x : Γ.ι → ℚ} (hx : Poly Γ x) : Poly Γ fun i => toPlaces (a i + 1) (x i) := by poly [toPlaces]
  poly [lnWithin]

end QL
