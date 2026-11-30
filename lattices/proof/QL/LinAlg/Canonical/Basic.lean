/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Canonical.Coordinates
public import QL.LinAlg.Hermite.Basic
import QL.LinAlg.Span.Basic
import QL.LinAlg.Span.Lists

/-! # The canonical basis of a finitely generated subgroup of `ℤ^r` or of a rational space with coordinates

In the second case it is the HNF basis of the subgroup times the least denominator, divided by this denominator. -/

public section

namespace QL

open Module Submodule

section
variable {V : Type} [AddCommGroup V] [Module ℚ V] [QCoord V] {X : Submodule ℤ V}

theorem isBasis_zBasis (hX : X.FG) : IsBasis (zBasis X) X ℚ := by
  refine isBasis_rat_iff.2 ⟨(hnfBasis_spec (finrank_zInt hX)).1.linearIndependent.map' (zDiv V _)
    (LinearMap.ker_eq_bot.2 (zDiv_injective (zDen_pos hX))), ?_⟩
  conv_rhs => rw [← map_zInt_zDen hX, ← (hnfBasis_spec (finrank_zInt hX)).2]
  exact (map_span_range ..).symm

theorem mul_qcoord_zBasis (hX : X.FG) (i j) :
    zDen X * qcoord (zBasis X i) j = hnfBasis (finrank ℤ X) (zInt (zDen X) X) i j :=
  congrFun (smul_qcoord_zDiv (zDen_pos hX) _) j

/-- The canonical basis from any Hermite normal form of the numerators. -/
theorem ofFn_zBasis (hX : X.FG) {r : ℕ} {T : Matrix (Fin r) (Fin (QCoord.dim V)) ℤ} (hT : IsHNF T)
    (rows : rowSpan T = zInt (zDen X) X) : List.ofFn (zBasis X) = List.ofFn fun i => zDiv V (zDen X) (T i) := by
  obtain rfl : r = finrank ℤ X := hT.finrank_rowSpan.symm.trans (rows ▸ finrank_zInt hX)
  unfold zBasis
  rw [← rows, hT.hnfBasis_rowSpan]

/-- A basis whose coordinates are in Hermite normal form is the canonical basis. -/
theorem ofFn_zBasis_of_isHNFWith {g : Fin (QCoord.dim V) → V}
    (h : IsHNFWith (Matrix.of fun i => qcoord (g i)) id) :
    List.ofFn (zBasis (span ℤ (Set.range g))) = List.ofFn g := by
  have fg := fg_span (R := ℤ) (Set.finite_range g)
  have mem i : g i ∈ span ℤ (Set.range g) := subset_span ⟨i, rfl⟩
  let d := zDen (span ℤ (Set.range g))
  let T := Matrix.of fun i => zNum d (g i)
  have pos : (0 : ℚ) < d := mod_cast zDen_pos fg
  have entries : ratM T = (d : ℚ) • Matrix.of fun i => qcoord (g i) := Matrix.ext fun i => cast_zNum fg (mem i)
  have hermite : IsHNF T :=
    ((IsHNFWith.map_iff Int.cast_strictMono Int.cast_zero).1 (entries ▸ (IsHNFWith.smul_iff pos).2 h)).isHNF
  exact (ofFn_zBasis fg hermite (zInt_span g rfl).symm).trans (congrArg _ (funext fun i => zDiv_zNum fg (mem i)))

end

/-- The family `zgen X` is a basis of `X`, for every finitely generated subgroup `X`. -/
class LawfulZGen (M : Type) [AddCommGroup M] [ZGen M] : Prop where
  isBasis_zgen {X : Submodule ℤ M} : X.FG → IsBasis (zgen X) X ℤ

export LawfulZGen (isBasis_zgen)

instance {r : ℕ} : LawfulZGen (Fin r → ℤ) where
  isBasis_zgen _ := ⟨(hnfBasis_spec rfl).1.linearIndependent, (hnfBasis_spec rfl).2⟩

instance {V : Type} [AddCommGroup V] [Module ℚ V] [QCoord V] : LawfulZGen V where
  isBasis_zgen h := isBasis_rat_iff.1 (isBasis_zBasis h)

theorem zgen_int {r : ℕ} (X : Submodule ℤ (Fin r → ℤ)) : zgen X = hnfBasis _ X := rfl

theorem zgen_rat {V : Type} [AddCommGroup V] [Module ℚ V] [QCoord V] (X : Submodule ℤ V) : zgen X = zBasis X := rfl

variable {M M' : Type} [AddCommGroup M] [AddCommGroup M'] [ZGen M] {X : Submodule ℤ M} {D : ℕ} {t : Fin D}

theorem rankBasis_of_lt (h : t < finrank ℤ X) : rankBasis D X t = zgen X ⟨t, h⟩ := by simp [rankBasis, padRows, h]

theorem rankBasis_of_le (h : finrank ℤ X ≤ t) : rankBasis D X t = 0 := padRows_of_le (List.length_ofFn.trans_le h)

theorem rankBasis_eq (X : Submodule ℤ M) : rankBasis (finrank ℤ X) X = zgen X := padRows_ofFn _

variable [LawfulZGen M] (hX : X.FG)
include hX

theorem map_eq_span_zgen (f : M →ₗ[ℤ] M') : X.map f = span ℤ (Set.range fun j => f (zgen X j)) :=
  (congrArg (map f) (isBasis_zgen hX).spannedLattice_eq).symm.trans (map_span_range ..)

theorem span_ofFn_zgen : span ℤ {x | x ∈ List.ofFn (zgen X)} = X :=
  List.setOfPred_mem_ofFn _ ▸ (isBasis_zgen hX).spannedLattice_eq

theorem span_rankBasis (hD : finrank ℤ X ≤ D) : span ℤ (Set.range (rankBasis D X)) = X :=
  (span_padRows (List.length_ofFn.trans_le hD)).trans (span_ofFn_zgen hX)

theorem rankBasis_mem (t) : rankBasis D X t ∈ X :=
  (lt_or_ge t.1 (finrank ℤ X)).elim (rankBasis_of_lt · ▸ (isBasis_zgen hX).mem _) (rankBasis_of_le · ▸ zero_mem X)

theorem linearIndependent_rankBasis (hD : finrank ℤ X = D) : LinearIndependent ℤ (rankBasis D X) := by
  subst hD
  exact rankBasis_eq X ▸ (isBasis_zgen hX).indep

end QL
