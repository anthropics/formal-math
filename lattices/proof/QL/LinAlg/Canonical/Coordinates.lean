/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tasks.Linear
public import QL.LinAlg.Integer.Vectors
public import Mathlib.LinearAlgebra.Matrix.Integer
import QL.Comb.Digits
import QL.LinAlg.Matrix.Denominator
import QL.LinAlg.Span.Basic
import QL.Num.Rat.Denominator

/-! # Subgroups of a rational space with coordinates: denominators and numerators -/

public section

namespace QL

open Module Submodule

variable {V : Type} [AddCommGroup V] [Module ℚ V] [QCoord V] {X : Submodule ℤ V} {x : V} {d : ℕ}

/-- The coordinates of a tuple of vectors are those of its entries, one entry after the other. -/
theorem qcoord_pi {J : Type} [Enumeration J] (x : J → V) (a : Fin (Enumeration.card J)) (b : Fin (QCoord.dim V)) :
    qcoord x (finProdFinEquiv (a, b)) = qcoord (x (Enumeration.equiv J a)) b :=
  congrArg₂ (fun a b => qcoord (x (Enumeration.equiv J a)) b) (Fin.divNat_finProdFinEquiv a b)
    (Fin.modNat_finProdFinEquiv a b)

theorem finrank_le_qdim (X : Submodule ℤ V) : finrank ℤ X ≤ QCoord.dim V := by
  refine finrank_le_of_rank_le (rank_le fun s hs => ?_)
  have indep := (LinearIndependent.iff_fractionRing ℤ ℚ).1 (hs.map' X.subtype X.ker_subtype)
  simpa using (indep.map' (qcoord (V := V)).toLinearMap (LinearEquiv.ker _)).fintype_card_le_finrank

theorem zDiv_apply (d : ℕ) (z) : zDiv V d z = qcoord.symm ((d : ℚ)⁻¹ • ratV z) := rfl

theorem smul_qcoord_zDiv (hd : 0 < d) (z) : (d : ℚ) • qcoord (zDiv V d z) = ratV z := by simp [zDiv_apply, hd.ne']

theorem zDiv_injective (hd : 0 < d) : Function.Injective (zDiv V d) := fun a b h =>
  ratV_injective (by rw [← smul_qcoord_zDiv hd, h, smul_qcoord_zDiv hd])

/-- The coordinates of `d x`, if they are integers. -/
@[expose] noncomputable def zNum (d : ℕ) (x : V) : Fin (QCoord.dim V) → ℤ := fun j => (d * qcoord x j).num

theorem ratV_zNum (h : (d : ℚ) • qcoord x ∈ integerVectors _) : ratV (zNum d x) = (d : ℚ) • qcoord x :=
  funext fun j => (h j).elim fun z hz => (congrArg (fun q : ℚ => (q.num : ℚ)) hz).trans (by simp [hz])

theorem zDiv_zNum_of_mem (hd : 0 < d) (h : (d : ℚ) • qcoord x ∈ integerVectors _) : zDiv V d (zNum d x) = x :=
  qcoord.injective (smul_right_injective _ (Nat.cast_ne_zero.2 hd.ne') ((smul_qcoord_zDiv hd _).trans (ratV_zNum h)))

theorem map_zInt (hd : 0 < d) (h : ∀ x ∈ X, (d : ℚ) • qcoord x ∈ integerVectors _) : (zInt d X).map (zDiv V d) = X :=
  map_comap_eq_self fun x hx => ⟨_, zDiv_zNum_of_mem hd (h x hx)⟩

/-- A denominator of generators is one of the group. -/
theorem smul_qcoord_mem_of_span {s : Set V} (h : ∀ x ∈ s, (d : ℚ) • qcoord x ∈ integerVectors _) :
    ∀ x ∈ span ℤ s, (d : ℚ) • qcoord x ∈ integerVectors _ :=
  (span_le (p := (integerVectors _).comap (((d : ℚ) • qcoord.toLinearMap).restrictScalars ℤ))).2 h

/-! ## The least denominator -/

theorem zDen_spec (hX : X.FG) : 0 < zDen X ∧ ∀ x ∈ X, (zDen X : ℚ) • qcoord x ∈ integerVectors _ := by
  obtain ⟨s, rfl⟩ := hX
  obtain ⟨d, z, pos, hz⟩ := Rat.exists_clear_den fun p : s × _ => qcoord (p.1 : V) p.2
  exact Nat.sInf_mem (s := {d | 0 < d ∧ _}) ⟨d, pos, smul_qcoord_mem_of_span fun x hx j => ⟨_, (hz (⟨x, hx⟩, j)).symm⟩⟩

section
variable (hX : X.FG)
include hX

theorem zDen_pos : 0 < zDen X := (zDen_spec hX).1

theorem zDen_dvd (h : ∀ x ∈ X, (d : ℚ) • qcoord x ∈ integerVectors _) : zDen X ∣ d := by
  have gcd_pos := Nat.gcd_pos_of_pos_left d (zDen_pos hX)
  refine Nat.gcd_eq_left_iff_dvd.1
    ((Nat.gcd_le_left d (zDen_pos hX)).antisymm (Nat.sInf_le ⟨gcd_pos, fun x hx j => ?_⟩))
  exact Rat.exists_int_mul_iff.2
    (Nat.dvd_gcd (Rat.exists_int_mul_iff.1 ((zDen_spec hX).2 x hx j)) (Rat.exists_int_mul_iff.1 (h x hx j)))

theorem den_qcoord_le (hx : x ∈ X) (j) : (qcoord x j).den ≤ zDen X :=
  ((zDen_spec hX).2 x hx j).elim fun _ => Rat.den_le_of_mul_eq (zDen_pos hX)

theorem cast_zNum (hx : x ∈ X) (j) : (zNum (zDen X) x j : ℚ) = zDen X * qcoord x j :=
  congrFun (ratV_zNum ((zDen_spec hX).2 x hx)) j

theorem zDiv_zNum (hx : x ∈ X) : zDiv V (zDen X) (zNum (zDen X) x) = x :=
  zDiv_zNum_of_mem (zDen_pos hX) ((zDen_spec hX).2 x hx)

theorem abs_zNum_le (hx : x ∈ X) {a b : ℕ} (den : zDen X ≤ 2 ^ a) {j} (h : |qcoord x j| ≤ 2 ^ b) :
    |zNum (zDen X) x j| ≤ 2 ^ (a + b) := by
  rw [← Int.cast_le (R := ℚ)]
  push_cast
  rw [cast_zNum hX hx, abs_mul, Nat.abs_cast, pow_add]
  exact mul_le_mul (mod_cast den) h (abs_nonneg _) (by positivity)

theorem map_zInt_zDen : (zInt (zDen X) X).map (zDiv V (zDen X)) = X :=
  map_zInt (zDen_pos hX) (zDen_spec hX).2

theorem finrank_zInt : finrank ℤ (zInt (zDen X) X) = finrank ℤ X :=
  ((equivMapOfInjective _ (zDiv_injective (zDen_pos hX)) _).trans
    (.ofEq _ _ (map_zInt_zDen hX))).finrank_eq

end

variable {κ : Type} [Fintype κ] (g : κ → V)

/-- The least denominator of a span is the denominator of the matrix of the coordinates. -/
theorem zDen_span : zDen (span ℤ (Set.range g)) = (Matrix.of fun k => qcoord (g k)).den := by
  have hX := fg_span (R := ℤ) (Set.finite_range g)
  exact (zDen_dvd hX (smul_qcoord_mem_of_span
    (Set.forall_mem_range.2 ((Matrix.den_dvd_iff_int _).1 dvd_rfl)))).antisymm
    ((Matrix.den_dvd_iff_int _).2 fun k => (zDen_spec hX).2 _ (subset_span ⟨k, rfl⟩))

theorem zInt_span (hd : d = zDen (span ℤ (Set.range g))) :
    zInt d (span ℤ (Set.range g)) = span ℤ (Set.range fun k => zNum d (g k)) := by
  have hX := fg_span (R := ℤ) (Set.finite_range g)
  rw [zInt, ← comap_map_eq_of_injective (zDiv_injective (V := V) (hd ▸ zDen_pos hX)) (span ℤ _), map_span_range]
  subst hd
  exact congrArg (fun g => comap _ (span ℤ (Set.range g))) (funext fun k => (zDiv_zNum hX (subset_span ⟨k, rfl⟩)).symm)

theorem relations_rat (hd : d = zDen (span ℤ (Set.range g))) : relations g = relations fun k => zNum d (g k) := by
  have hX := fg_span (R := ℤ) (Set.finite_range g)
  ext z
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ← map_eq_zero_iff _ (zDiv_injective (V := V) (hd ▸ zDen_pos hX)),
    map_latticePoint]
  simp only [hd, fun k => zDiv_zNum hX (subset_span (Set.mem_range_self k))]

end QL
