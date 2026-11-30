/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Field.Order.Table

/-! # CM-orders inside their `ℚ`-algebras (LS19, Sections 1, 3 and 9)

The ring `K` is `A_ℚ`, and `order K` is `A`. Fractional ideals are `A`-submodules of `K`. An invertible `A`-lattice is
held as `L_(I,w)` (LS19, Theorem 10.3). -/

public section

namespace QL.LS

open Module
open scoped Pointwise

variable (K : Type) [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K]

/-- `A` has exactly two idempotents. -/
@[expose] def Connected : Prop := Nontrivial K ∧ ∀ e ∈ order K, e * e = e → e = 0 ∨ e = 1

instance : IsReduced K := CMOrder.reduced

instance : IsReduced (order K) := isReduced_of_injective (order K).subtype Subtype.val_injective

instance : Module.Finite ℚ K := .of_basis (basisQ K)

/-- The given basis of `A`. -/
@[expose] noncomputable def basisZ : Basis (Fin (rank K)) ℤ (order K) :=
  ((basisQ K).restrictScalars ℤ).map
    (AddEquiv.addSubgroupCongr (H := (Submodule.span ℤ (Set.range (basisQ K))).toAddSubgroup)
      (K := (order K).toAddSubgroup) (AddSubgroup.ext fun x => (CMOrder.mem_order x).symm)).toIntLinearEquiv

instance : Module.Free ℤ (order K) := .of_basis (basisZ K)

instance : Module.Finite ℤ (order K) := .of_basis (basisZ K)

instance : StarRing (order K) where
  star x := ⟨star x.1, CMOrder.star_mem _ x.2⟩
  star_involutive x := Subtype.ext (star_star x.1)
  star_mul x y := Subtype.ext (star_mul x.1 y.1)
  star_add x y := Subtype.ext (star_add x.1 y.1)

/-- The involution of `A`. -/
@[expose] def bar : order K ≃+* order K := starRingAut

variable {K}

@[simp] theorem basisQ_apply (i) : basisQ K i = basisZ K i := ((basisQ K).restrictScalars_apply ℤ i).symm

omit [StarRing K] [CMOrder K] in
theorem isUnit_natCast {d : ℕ} (pos : 0 < d) : IsUnit (d : K) := by
  simpa using (IsUnit.mk0 (d : ℚ) (mod_cast pos.ne')).map (algebraMap ℚ K)

/-- Every element of `K` has a denominator. -/
theorem exists_den (x : K) : ∃ d : ℕ, 0 < d ∧ d * x ∈ order K := by
  refine ⟨∏ i, ((basisQ K).repr x i).den, Finset.prod_pos fun i _ => Rat.den_pos _, ?_⟩
  rw [CMOrder.mem_order, Basis.mem_span_iff_repr_mem]
  intro i
  obtain ⟨z, hz⟩ := Rat.exists_int_mul_iff.2
    (Finset.dvd_prod_of_mem (fun i => ((basisQ K).repr x i).den) (Finset.mem_univ i))
  exact ⟨z, by rw [← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul, hz, eq_intCast]⟩

@[simp, norm_cast] theorem coe_star (a : order K) : ((star a : order K) : K) = star (a : K) := rfl

@[simp] theorem bar_apply (a : order K) : bar K a = star a := rfl

@[simp] theorem mem_conjugate {I : Submodule (order K) K} {x : K} : x ∈ conjugate I ↔ star x ∈ I := by
  refine ⟨fun hx => ?_, fun hx => Submodule.subset_span ⟨_, hx, star_star x⟩⟩
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; simpa using hy
  | zero => simp
  | add x y _ _ hx hy => simpa using I.add_mem hx hy
  | smul a x _ hx => simpa [Subring.smul_def, mul_comm] using I.smul_mem (star a) hx

omit [StarRing K] [Algebra ℚ K] [CMOrder K] in
theorem TotallyPositive.mul {v w : K} (hv : TotallyPositive v) (hw : TotallyPositive w) : TotallyPositive (v * w) := by
  intro ψ
  obtain ⟨s, s_pos, hs⟩ := hv ψ
  obtain ⟨t, t_pos, ht⟩ := hw ψ
  exact ⟨s * t, mul_pos s_pos t_pos, by simp [hs, ht]⟩

theorem mem_one_iff {x : K} : x ∈ (1 : Submodule (order K) K) ↔ x ∈ order K :=
  Submodule.mem_one.trans ⟨fun ⟨a, e⟩ => e ▸ a.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

theorem conjugate_one : conjugate (1 : Submodule (order K) K) = 1 := Submodule.ext fun x => by
  rw [mem_conjugate, mem_one_iff, mem_one_iff]
  exact ⟨fun h => star_star x ▸ CMOrder.star_mem _ h, CMOrder.star_mem x⟩

@[simp] theorem conjugate_conjugate (I : Submodule (order K) K) : conjugate (conjugate I) = I := by
  ext x
  simp

theorem conjugate_mul (I J : Submodule (order K) K) : conjugate (I * J) = conjugate I * conjugate J := by
  have le (I J : Submodule (order K) K) : conjugate I * conjugate J ≤ conjugate (I * J) :=
    Submodule.mul_le.2 fun x hx y hy => by
      simpa [mul_comm] using Submodule.mul_mem_mul (mem_conjugate.1 hx) (mem_conjugate.1 hy)
  refine le_antisymm (fun x hx => ?_) (le I J)
  simpa using le (conjugate I) (conjugate J) (x := star x) (by simpa using hx)

namespace IdealLattice

variable {L M : IdealLattice K}

@[ext] theorem ext (ideal : L.ideal = M.ideal) (weight : L.weight = M.weight) : L = M := Prod.ext ideal weight

@[simp] theorem ideal_one : (1 : IdealLattice K).ideal = 1 := rfl

@[simp] theorem weight_one : (1 : IdealLattice K).weight = 1 := rfl

@[simp] theorem ideal_mul : (L * M).ideal = L.ideal * M.ideal := rfl

@[simp] theorem weight_mul : (L * M).weight = L.weight * M.weight := rfl

@[simp] theorem ideal_pow (k : ℕ) : (L ^ k).ideal = L.ideal ^ k := rfl

@[simp] theorem weight_pow (k : ℕ) : (L ^ k).weight = L.weight ^ k := rfl

@[simp] theorem ideal_scale (u : K) : (L.scale u).ideal = u • L.ideal := rfl

@[simp] theorem weight_scale (u : K) : (L.scale u).weight = u * star u * L.weight := rfl

/-- The standard lattice `A` is invertible. -/
theorem Invertible.one : (1 : IdealLattice K).Invertible where
  fg := by
    rw [ideal_one, Submodule.one_eq_span]
    exact Submodule.fg_span_singleton 1
  pos ψ := ⟨1, one_pos, by simp⟩
  mul_conjugate := by rw [ideal_one, conjugate_one, mul_one, Submodule.one_eq_span, weight_one]

/-- `L_(I,w) ⊗ L_(J,v) = L_(IJ,wv)` is invertible (LS19, Lemma 10.2 (iii) and Proposition 12.1). -/
theorem Invertible.mul (hL : L.Invertible) (hM : M.Invertible) : (L * M).Invertible where
  fg := hL.fg.mul hM.fg
  pos := hL.pos.mul hM.pos
  mul_conjugate := by
    rw [ideal_mul, conjugate_mul, mul_mul_mul_comm, hL.mul_conjugate, hM.mul_conjugate, Submodule.span_mul_span,
      Set.singleton_mul_singleton, weight_mul]

theorem Invertible.pow (hL : L.Invertible) (k : ℕ) : (L ^ k).Invertible := by
  induction k with
  | zero => exact pow_zero L ▸ .one
  | succ k ih => exact pow_succ L k ▸ ih.mul hL

/-- The coset `c + 𝔞 L` contains a short vector. -/
@[expose] def ShortMod (L : IdealLattice K) (𝔞 : Ideal (order K)) (c : K) : Prop := ∃ x, L.Short x ∧ x - c ∈ 𝔞 • L.ideal

end IdealLattice

end QL.LS
