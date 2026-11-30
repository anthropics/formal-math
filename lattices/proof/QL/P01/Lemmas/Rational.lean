/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Lattice.Hermitian.Rational
public import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import QL.Lattice.Euclid.Sub.Submodular
public import QL.Lattice.Hermitian.Degree.Laws
public import QLStatement.Base.Lattice.Hull
public import QL.Lattice.Filtration.Degree
import QL.Lattice.Filtration.Profile
public import QL.Lattice.Slope.Hull
public import PaperDefs.Common.Lattices

/-! # Claims in the running text of Section 10: the case `𝓞 = ℤ`, and rings of integers as Euclidean lattices -/

public section

namespace QL

open NumberField Module Matrix
open scoped ComplexOrder

section Euclid

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- `[A ∩ C : A ∩ B] [A + C : A + B] = [C : B]` for `B ⊆ C`. -/
private theorem relIndex_inf_mul_relIndex_sup {G : Type} [AddCommGroup G] (A : AddSubgroup G) {B C : AddSubgroup G}
    (hle : B ≤ C) : (A ⊓ B).relIndex (A ⊓ C) * (A ⊔ B).relIndex (A ⊔ C) = B.relIndex C := by
  have lower : (A ⊓ B).relIndex (A ⊓ C) = B.relIndex (B ⊔ A ⊓ C) := by
    rw [AddSubgroup.relIndex_sup_left, ← AddSubgroup.inf_relIndex_right B, inf_left_comm, inf_eq_left.2 hle]
  have upper : (A ⊔ B).relIndex (A ⊔ C) = (B ⊔ A ⊓ C).relIndex C := by
    have sup_eq : A ⊔ C = C ⊔ (B ⊔ A) := by rw [← sup_assoc, sup_eq_left.2 hle, sup_comm]
    rw [sup_eq, sup_comm A B, AddSubgroup.relIndex_sup_right, ← sup_inf_assoc_of_le _ hle,
      AddSubgroup.inf_relIndex_right]
  rw [lower, upper, AddSubgroup.relIndex_mul_relIndex _ _ _ le_sup_left (sup_le hle inf_le_right)]

open Euclid in
/-- The two sides of the inequality change by the same index when `W'` is enlarged within its span. -/
private theorem covol_le_of_sp_eq {X W W' S : Submodule ℤ F} (h : IsDiscreteLattice X) (hW : W ≤ X) (hS : S ≤ X)
    (hle : W' ≤ S) (hs : linearSpan W' = linearSpan S)
    (H : covolume (W ⊓ S) * covolume (W ⊔ S) ≤ covolume W * covolume S) :
    covolume (W ⊓ W') * covolume (W ⊔ W') ≤ covolume W * covolume W' := by
  have by_index {A B : Submodule ℤ F} (hB : B ≤ X) (hA : A ≤ B) (same : linearSpan A = linearSpan B) :
      covolume A = A.toAddSubgroup.relIndex B.toAddSubgroup * covolume B :=
    (h.mono hB).covol_eq_relIndex_mul hA
      (by rw [(h.mono hB).rk_eq_finrank_linearSpan, (h.mono (hA.trans hB)).rk_eq_finrank_linearSpan, same])
  have inf_eq := by_index (inf_le_left.trans hW) (inf_le_inf_left W hle)
    (by rw [h.linearSpan_inf hW hS, h.linearSpan_inf hW (hle.trans hS), hs])
  have sup_eq := by_index (sup_le hW hS) (sup_le_sup_left hle W) (by rw [linearSpan_sup, linearSpan_sup, hs])
  have indices : (W ⊓ W').toAddSubgroup.relIndex (W ⊓ S).toAddSubgroup *
      (W ⊔ W').toAddSubgroup.relIndex (W ⊔ S).toAddSubgroup = W'.toAddSubgroup.relIndex S.toAddSubgroup := by
    have inf_coe (A B : Submodule ℤ F) : (A ⊓ B).toAddSubgroup = A.toAddSubgroup ⊓ B.toAddSubgroup := rfl
    simp only [Submodule.sup_toAddSubgroup, inf_coe]
    exact relIndex_inf_mul_relIndex_sup W.toAddSubgroup (B := W'.toAddSubgroup) (C := S.toAddSubgroup) hle
  rw [inf_eq, sup_eq, by_index hS hle hs, mul_mul_mul_comm, ← Nat.cast_mul, indices, mul_left_comm (covolume W)]
  exact mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _)

/-- PAPER. P01 Section 10, first display: `covol (W ∩ W') covol (W + W') ≤ covol W covol W'` for all sublattices. -/
theorem Euclid.IsDiscreteLattice.covol_inf_mul_covol_sup_le_of_le {X W W' : Submodule ℤ F}
    (h : Euclid.IsDiscreteLattice X) (hW : W ≤ X) (hW' : W' ≤ X) :
    Euclid.covolume (W ⊓ W') * Euclid.covolume (W ⊔ W') ≤ Euclid.covolume W * Euclid.covolume W' := by
  have s := (satOf X W).2
  have s' := (satOf X W').2
  refine covol_le_of_sp_eq h hW s'.le (le_satOf hW') (linearSpan_satOf hW').symm ?_
  rw [inf_comm, sup_comm, mul_comm (covolume W)]
  exact covol_le_of_sp_eq h s'.le s.le (le_satOf hW) (linearSpan_satOf hW).symm (h.covol_inf_mul_covol_sup_le s'.le s)

end Euclid

namespace HermitianLattice

open Set

variable {E 𝕜 ι : Type} [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] [Fintype ι] (M : HermitianLattice E ι 𝕜)

theorem upperVertices_plot : upperVertices M.plot = upperVertices (range M.degree.pointR) := rfl

end HermitianLattice

namespace Euclid

open Set

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {X W W' : Submodule ℤ F}

/-- PAPER. P01 Section 10, after the first display: if two primitive sublattices `W ≠ W'` have the same vertex as their
point, the point of `W ∩ W'` or that of `W + W'` lies above the boundary, for the hull of any set `P`. -/
theorem IsDiscreteLattice.notMem_underHull (h : IsDiscreteLattice X) (P : Set (ℝ × ℝ)) (hW : IsSaturated W X)
    (hW' : IsSaturated W' X) (ne : W ≠ W') (vertex : plotPoint W ∈ upperVertices P)
    (same : plotPoint W' = plotPoint W) :
    plotPoint (W ⊓ W') ∉ underHull P ∨ plotPoint (W ⊔ W') ∉ underHull P := by
  obtain ⟨same_rk : (latticeRank W' : ℝ) = latticeRank W, same_deg⟩ := Prod.mk.inj same
  have rank_modular : (latticeRank (W ⊔ W') : ℝ) + latticeRank (W ⊓ W') = latticeRank W + latticeRank W' :=
    mod_cast h.rk_sup_add_rk_inf hW.le hW'.le
  have display : Real.log (covolume (W ⊓ W')) + Real.log (covolume (W ⊔ W')) ≤
      Real.log (covolume W) + Real.log (covolume W') := by
    have pos {Y} (hY : Y ≤ X) := (h.mono hY).covol_pos
    have inf_pos := pos (inf_le_left.trans hW.le : W ⊓ W' ≤ X)
    have sup_pos := pos (sup_le hW.le hW'.le)
    rw [← Real.log_mul inf_pos.ne' sup_pos.ne', ← Real.log_mul (pos hW.le).ne' (pos hW'.le).ne']
    exact Real.log_le_log (mul_pos inf_pos sup_pos) (h.covol_inf_mul_covol_sup_le_of_le hW.le hW'.le)
  by_contra! under
  obtain ⟨inf_under, y, on_hull, sup_under⟩ := under
  have vertex_is_midpoint : plotPoint W ∈ openSegment ℝ (plotPoint (W ⊓ W'))
      ((latticeRank (W ⊔ W') : ℝ), Real.log (covolume (W ⊓ W')) - 2 * Real.log (covolume W)) :=
    ⟨1 / 2, 1 / 2, one_half_pos, one_half_pos, add_halves 1, Prod.ext (by simp [plotPoint]; linarith)
      (by simp [plotPoint]; linarith)⟩
  have end_under : ((latticeRank (W ⊔ W') : ℝ), Real.log (covolume (W ⊓ W')) - 2 * Real.log (covolume W)) ∈
      underHull P :=
    ⟨y, on_hull, le_trans (by simp only [plotPoint]; linarith) sup_under⟩
  have end_eq_vertex := vertex.2 inf_under end_under vertex_is_midpoint
  have inf_rk : latticeRank (W ⊓ W') = latticeRank W := Nat.cast_injective (R := ℝ) (Prod.mk.inj end_eq_vertex).1
  have le : (⟨W, hW⟩ : Sat X) ≤ ⟨W', hW'⟩ := inf_eq_left.1 (Sat.eq_of_rk_le h inf_le_left inf_rk.ge)
  exact ne (congrArg Subtype.val (Sat.eq_of_rk_le h le (Nat.cast_injective (R := ℝ) same_rk).le))

private theorem IsDiscreteLattice.range_subset_plot (h : IsDiscreteLattice X) : range (degree h).pointR ⊆ plot X := by
  rintro _ ⟨W, rfl⟩
  exact ⟨W.1, W.2.le, rfl⟩

private theorem IsDiscreteLattice.plot_below (h : IsDiscreteLattice X) :
    ∀ p ∈ plot X, p.1 ∈ Icc (0 : ℝ) ((degree h).rk ⊤) ∧ p.2 ≤ (degree h).polygonR p.1 := by
  rintro _ ⟨W, hW, rfl⟩
  exact ⟨h.rk_mem_Icc hW, h.deg_le_polygonR hW⟩

/-- The points of all sublattices have the boundary of the points of the saturated ones. -/
theorem IsDiscreteLattice.upperVertices_plot (h : IsDiscreteLattice X) :
    upperVertices (plot X) = upperVertices (range (degree h).pointR) :=
  (degree h).upperVertices_eq h.range_subset_plot h.plot_below

/-- PAPER. P01 Section 10, first paragraph: the upper boundary is the canonical polygon; `polygon X` is taken with the
opposite sign. -/
theorem IsDiscreteLattice.upperBoundary_plot (h : IsDiscreteLattice X) {x : ℝ} (hx : x ∈ Icc 0 (latticeRank X : ℝ)) :
    upperBoundary (plot X) x = -polygon X x := by
  rw [h.polygon_eq hx, neg_neg]
  exact (degree h).upperBoundary_eq h.range_subset_plot h.plot_below hx

/-- PAPER. P01 Section 10, first paragraph: every vertex of the boundary is the point of exactly one primitive
sublattice. -/
theorem IsDiscreteLattice.existsUnique_plotPoint_eq (h : IsDiscreteLattice X) {p : ℝ × ℝ}
    (vertex : p ∈ upperVertices (plot X)) :
    ∃! W, IsSaturated W X ∧ plotPoint W = p := by
  obtain ⟨W, -, rfl⟩ := (h.upperVertices_plot.trans (degree h).upperVertices_range).subset vertex
  have under {Y} (hY : Y ≤ X) : plotPoint Y ∈ underHull (plot X) := ⟨_, subset_convexHull _ _ ⟨Y, hY, rfl⟩, le_rfl⟩
  refine ⟨W.1, ⟨W.2, rfl⟩, fun W' ⟨hW', same⟩ => by_contra fun ne => ?_⟩
  exact (h.notMem_underHull _ W.2 hW' (Ne.symm ne) vertex same).elim (· (under (inf_le_left.trans W.2.le)))
    (· (under (sup_le W.2.le hW'.le)))

/-- PAPER. P01 Section 10, first paragraph: the primitive sublattices whose points are the vertices form a chain. -/
theorem IsDiscreteLattice.le_total_of_vertices (h : IsDiscreteLattice X) (hW : IsSaturated W X) (hW' : IsSaturated W' X)
    (vertex : plotPoint W ∈ upperVertices (plot X)) (vertex' : plotPoint W' ∈ upperVertices (plot X)) :
    W ≤ W' ∨ W' ≤ W :=
  have term {Y : Sat X} (hY : plotPoint Y.1 ∈ upperVertices (plot X)) : (degree h).IsTerm Y :=
    (degree h).isTerm_iff_mem_upperVertices.2 (h.upperVertices_plot.subset hY)
  (term (Y := ⟨W, hW⟩) vertex).le_total (term (Y := ⟨W', hW'⟩) vertex')

end Euclid

namespace HermitianLattice

variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι]

/-- For `𝓞 = ℤ` the saturated submodules, with their ranks and degrees, are those of the Euclidean lattice. -/
theorem exists_iso_euclid {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {M : HermitianLattice ℚ ι} {φ : (ι → ℚ) →+ F} (r : M.metric.Realizes φ)
    (h : Euclid.IsDiscreteLattice (imageZ φ M.carrierModule)) :
    ∃ e : Degree.Iso M.degree (Euclid.degree h), ∀ W, (e W).1 = imageZ φ W.1 := by
  refine ⟨⟨.ofMapLEIff (fun W => ⟨_, (isSat_imageZ_iff r).2 W.2⟩) fun _ _ => r.imageZ_le_iff, ?_, fun W => ?_,
    fun W => ?_⟩, fun _ => rfl⟩
  · rw [Set.Icc_bot_top, Set.range_eq_univ]
    exact fun V => (V.2.exists_sat r).imp fun _ => Sat.ext
  · rw [Degree.rk_bot]
    exact r.rk_rat
  · rw [Degree.deg_bot, add_zero]
    exact r.deg_rat (M.fg_of_le W.2.le)

variable (E) in
/-- The ring `𝓞` with the metric whose Euclidean norm is the norm induced by the canonical embedding. -/
@[expose] noncomputable def canonical : HermitianLattice E Unit ℂ :=
  free (Metric.std.smul (fun _ => finrank ℚ E) fun _ => degree_pos)

private theorem inner_canonical (x y : E) :
    (canonical E).metric.inner (fun _ => x) (fun _ => y) = ∑ σ : E →+* ℂ, (star (σ y) * σ x).re := by
  rw [Metric.inner, mean]
  simp [canonical, free, ofIdeals, Metric.bilinearAt, Metric.form_eq, Metric.smul, Metric.std, smul_mulVec,
    ← Finset.mul_sum, degree_pos.ne']

theorem norm_canonical (x : E) : (canonical E).metric.norm (fun _ => x) ^ 2 = ∑ σ : E →+* ℂ, ‖σ x‖ ^ 2 := by
  rw [← Metric.norm_emb, ← real_inner_self_eq_norm_sq, Metric.inner_emb, inner_canonical]
  simp only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Multiplication by `a` on the Euclidean space; it is an isometry if `|a|_v = 1` for all `v`. -/
private theorem exists_mul (h : Metric E ι ℂ) {a : E} (ha : ∀ v : Place E ℂ, ‖v a‖ = 1) :
    ∃ f : EuclideanSpace ℂ (Place E ℂ × ι) →ₗ[ℝ] EuclideanSpace ℂ (Place E ℂ × ι),
      (∀ y, ‖f y‖ = ‖y‖) ∧ ∀ x, f (h.emb x) = h.emb (a • x) :=
  ⟨⟨⟨fun y => .toLp 2 fun p => p.1 a * y p, fun _ _ => by ext; simp [mul_add]⟩,
    fun _ _ => by ext; simp [mul_left_comm]⟩,
    fun y => by simp [EuclideanSpace.norm_eq, ha], fun x => by
      ext; simp [Metric.emb, Metric.embR, map_smulₛₗ, mulVec_smul, mul_left_comm]⟩

/-- Multiplication by a root of unity is an isometry of the Euclidean lattice onto itself. -/
private theorem exists_isometry_smul (M : HermitianLattice E ι ℂ) {n : ℕ} [NeZero n] {ζ : E}
    (hζ : IsPrimitiveRoot ζ n) :
    ∃ f : EuclideanSpace ℂ (Place E ℂ × ι) →ₗ[ℝ] EuclideanSpace ℂ (Place E ℂ × ι),
      (∀ y, ‖f y‖ = ‖y‖) ∧ (∀ x, f (M.metric.emb x) = M.metric.emb (ζ • x)) ∧ linearImage f M.euclid =
        M.euclid := by
  have norm_one (v : Place E ℂ) : ‖v ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne n)).1 <| by
    rw [← norm_pow, ← map_pow, hζ.pow_eq_one, map_one, norm_one]
  obtain ⟨f, isometry, f_emb⟩ := exists_mul M.metric norm_one
  have smul_mem {a : E} (ha : IsIntegral ℤ a) {x} (hx : x ∈ M.carrierModule) : a • x ∈ M.carrierModule :=
    M.carrierModule.smul_mem (⟨a, ha⟩ : 𝓞 E) hx
  refine ⟨f, isometry, f_emb, le_antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, smul_mem (hζ.isIntegral (NeZero.pos n)) hx, (f_emb x).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    have preimage : f (M.metric.emb (ζ⁻¹ • x)) = M.metric.emb x := by
      rw [f_emb, smul_inv_smul₀ (hζ.ne_zero (NeZero.ne n))]
    exact ⟨_, ⟨_, smul_mem (hζ.inv.isIntegral (NeZero.pos n)) hx, rfl⟩, preimage⟩

/-- A real subspace that multiplication by a generator `ζ` of `E` preserves is preserved by all of `E`. -/
private theorem emb_smul_mem (h : Metric E ι ℂ) {ζ : E} (hζ : Algebra.adjoin ℚ {ζ} = ⊤)
    {U : Submodule ℝ (EuclideanSpace ℂ (Place E ℂ × ι))} (hU : ∀ x, h.emb x ∈ U → h.emb (ζ • x) ∈ U) (a : E)
    (x : ι → E) (hx : h.emb x ∈ U) : h.emb (a • x) ∈ U := by
  induction hζ.ge (trivial : a ∈ ⊤) using Algebra.adjoin_induction generalizing x with
  | mem a ha => exact ha ▸ hU x hx
  | algebraMap q =>
    rw [algebraMap_smul, map_smul, ← Rat.cast_smul_eq_qsmul ℝ]
    exact U.smul_mem _ hx
  | add a b _ _ ha hb =>
    rw [add_smul, map_add]
    exact add_mem (ha x hx) (hb x hx)
  | mul a b _ _ ha hb =>
    rw [mul_smul]
    exact ha _ (hb x hx)

/-- After the proof of Theorem 10.1, Grayson's remark: the ring of integers of a cyclotomic field is a semistable
Euclidean lattice, as the isometry `ζ` preserves the first term of the canonical filtration. -/
theorem semistable_cyclotomic (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ E] :
    Euclid.Semistable (canonical E).euclid := by
  set M := canonical E
  have hζ := IsCyclotomicExtension.zeta_spec n ℚ E
  obtain ⟨f, isometry, f_emb, onto⟩ := M.exists_isometry_smul hζ
  have h := M.metric.realizes_emb.isLat M.finitelyGenerated
  have one_mem : M.metric.emb 1 ∈ M.euclid := M.metric.realizes_emb.apply_mem_imageZ.2
    (mem_free.2 fun _ => isIntegral_one)
  have ne_bot : M.euclid ≠ ⊥ := fun e => one_ne_zero (M.metric.emb_injective ((e.le one_mem).trans (map_zero _).symm))
  have destab := Euclid.isDestabilizing_term_one h ne_bot
  have invariant := Euclid.linearImage_term_eq h f onto (fun y _ => isometry y) 1
  obtain ⟨W, hW⟩ : ∃ W : Sat M.euclid, Euclid.term h 1 = W.1 := ⟨_, rfl⟩
  rw [hW] at destab invariant
  have stable (x) (hx : M.metric.emb x ∈ linearSpan W.1) :
      M.metric.emb (IsCyclotomicExtension.zeta n ℚ E • x) ∈ linearSpan W.1 := by
    rw [← f_emb, ← invariant, linearSpan_linearImage]
    exact ⟨_, hx, rfl⟩
  obtain ⟨_, hw, w_ne⟩ := W.1.ne_bot_iff.1 destab.1.2.1
  obtain ⟨w, -, rfl⟩ := W.2.le hw
  have entry_ne : w () ≠ 0 := fun e => w_ne (by rw [show w = 0 from funext fun _ => e, map_zero])
  have span_top (x : Unit → E) : M.metric.emb x ∈ linearSpan W.1 := by
    rw [show x = (x () / w ()) • w from funext fun _ => (div_mul_cancel₀ _ entry_ne).symm]
    exact emb_smul_mem M.metric (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ) stable _ w
      (Submodule.subset_span hw)
  have term_eq : W.1 = M.euclid := le_antisymm W.2.le fun _ ⟨x, hx, e⟩ => W.2.mem _ ⟨x, hx, e⟩ (e ▸ span_top x)
  rw [term_eq] at destab
  exact Euclid.isDestabilizing_self_iff.1 destab

private theorem star_sqrt {z : ℂ} (h : z ^ 2 = -5) : star z = -z ∧ ‖z‖ ^ 2 = 5 := by
  have real_part : z.re * z.re - z.im * z.im = -5 := by simpa [sq] using congrArg Complex.re h
  have imaginary_part : z.re * z.im + z.im * z.re = 0 := by simpa [sq] using congrArg Complex.im h
  have re_zero : z.re = 0 := by
    by_contra re_ne
    rw [mul_left_cancel₀ re_ne (by linarith : z.re * z.im = z.re * 0)] at real_part
    nlinarith
  refine ⟨Complex.ext (by simp [re_zero]) (by simp), ?_⟩
  rw [← norm_pow, h]
  simp

/-- If the trace `2 a` and the norm `a² + 5 b²` of `a + b √-5` are integers, then so are `a` and `b`. -/
private theorem exists_int {a b : ℚ} {m t : ℤ} (hm : m = 2 * a) (ht : t = a ^ 2 + 5 * b ^ 2) :
    ∃ a' b' : ℤ, a' = a ∧ b' = b := by
  have square : ((5 * (4 * t - m ^ 2) : ℤ) : ℚ) = (10 * b) ^ 2 := by
    push_cast
    rw [hm, ht]
    ring
  obtain ⟨k, hk⟩ := isIntegral_rat.1 (.of_pow two_pos (isIntegral_rat.2 ⟨_, square⟩))
  have k_sq : k ^ 2 = 5 * (4 * t - m ^ 2) := Int.cast_injective (α := ℚ) (by rw [square, ← hk, Int.cast_pow])
  obtain ⟨l, rfl⟩ := Int.Prime.dvd_pow' Nat.prime_five (Dvd.intro _ k_sq.symm)
  obtain ⟨m, rfl | rfl⟩ := m.even_or_odd' <;> obtain ⟨l, rfl | rfl⟩ := l.even_or_odd'
  · exact ⟨m, l, by push_cast at hm; linarith, by push_cast at hk; linarith⟩
  all_goals
    ring_nf at k_sq
    omega

private theorem isIntegral_iff_sqrt (hN : finrank ℚ E = 2) {ω : E} (hω : ω ^ 2 = -5) (x : E) :
    IsIntegral ℤ x ↔ ∃ a b : ℤ, x = a + b * ω := by
  have root_integral : IsIntegral ℤ ω := .of_pow two_pos (hω ▸ (isIntegral_natCast 5).neg)
  refine ⟨fun hx => ?_, fun ⟨a, b, e⟩ => e ▸ (isIntegral_intCast a).add ((isIntegral_intCast b).mul root_integral)⟩
  have indep : LinearIndependent ℚ ![(1 : E), ω] := (LinearIndependent.pair_iff' one_ne_zero).2 fun q e => by
    rw [← e, ← Algebra.algebraMap_eq_smul_one, eq_ratCast] at hω
    have rat_sq : q ^ 2 = -5 := Rat.cast_injective (α := E) (by simpa using hω)
    nlinarith
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1
    ((indep.span_eq_top_of_card_eq_finrank' (by simp [hN])).ge (trivial : x ∈ ⊤))
  obtain rfl : (c 0 : E) + c 1 * ω = x := by simpa [Rat.smul_def] using hc
  obtain ⟨σ⟩ : Nonempty (E →+* ℂ) := inferInstance
  have conj_root : starRingEnd ℂ (σ ω) = -σ ω := (star_sqrt (by simp [← map_pow, hω, map_ofNat])).1
  have conj_integral : IsIntegral ℤ ((c 0 : E) - c 1 * ω) := by
    rw [← isIntegral_algHom_iff σ.toIntAlgHom σ.injective]
    convert hx.map ((starRingEnd ℂ).comp σ).toIntAlgHom using 1
    simp [sub_eq_add_neg, conj_root]
  have integer {q : ℚ} (h : IsIntegral ℤ (q : E)) : ∃ m : ℤ, m = q :=
    isIntegral_rat.1 ((isIntegral_algebraMap_iff (B := E)).1 h)
  have trace : ((2 * c 0 : ℚ) : E) = c 0 + c 1 * ω + (c 0 - c 1 * ω) := by push_cast; ring
  have norm : ((c 0 ^ 2 + 5 * c 1 ^ 2 : ℚ) : E) = (c 0 + c 1 * ω) * (c 0 - c 1 * ω) := by
    push_cast
    linear_combination (c 1 : E) ^ 2 * hω
  obtain ⟨m, hm⟩ := integer (trace ▸ hx.add conj_integral)
  obtain ⟨t, ht⟩ := integer (norm ▸ hx.mul conj_integral)
  obtain ⟨a, b, ha, hb⟩ := exists_int hm ht
  exact ⟨a, b, by simp [← ha, ← hb]⟩

open Euclid in
/-- The canonical filtration of a lattice with an orthogonal basis `x, y`, `‖x‖ < ‖y‖`. -/
private theorem filtration_pair {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {X : Submodule ℤ F} (h : IsDiscreteLattice X) {x y : F} (hX : ∀ z, z ∈ X ↔ ∃ a b : ℤ, z = (a : ℝ) • x + (b : ℝ) • y)
    (h0 : x ≠ 0) (hi : inner ℝ x y = 0) (hn : ‖x‖ < ‖y‖) :
    IsCanonical X (fun i => if i = 0 then ⊥ else if i = 1 then ℤ ∙ x else X) 2 := by
  have hy : y ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hn)
  have span_eq : linearSpan (ℤ ∙ x) = ℝ ∙ x := Submodule.span_span_of_tower ..
  have orth : y ∈ (linearSpan (ℤ ∙ x))ᗮ := span_eq ▸ Submodule.mem_orthogonal_singleton_iff_inner_right.2 hi
  have project (a b : ℤ) : (linearSpan (ℤ ∙ x))ᗮ.starProjection ((a : ℝ) • x + (b : ℝ) • y) = b • y := by
    have kills := Submodule.starProjection_orthogonal_apply_eq_zero (span_eq ▸ Submodule.mem_span_singleton_self x)
    have fixes := Submodule.starProjection_eq_self_iff.2 orth
    rw [map_add, map_smul, map_smul, kills, fixes, smul_zero, zero_add, Int.cast_smul_eq_zsmul]
  have quotient : quotientLattice (ℤ ∙ x) X = ℤ ∙ y := by
    refine le_antisymm ?_ fun z hz => ?_
    · rintro z ⟨w, hw, e⟩
      obtain ⟨a, b, rfl⟩ := (hX w).1 hw
      exact Submodule.mem_span_singleton.2 ⟨b, (project a b).symm.trans e⟩
    · obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hz
      exact ⟨_, (hX _).2 ⟨0, b, rfl⟩, project 0 b⟩
  have saturated : QL.IsSaturated (ℤ ∙ x) X := by
    refine ⟨(Submodule.span_singleton_le_iff_mem ..).2 ((hX x).2 ⟨1, 0, by simp⟩), fun z hz e => ?_⟩
    obtain ⟨a, b, rfl⟩ := (hX z).1 hz
    have second_zero : b • y = 0 := (project a b).symm.trans (Submodule.starProjection_orthogonal_apply_eq_zero e)
    exact Submodule.mem_span_singleton.2 ⟨a, by simp [Int.cast_smul_eq_zsmul, second_zero]⟩
  refine (isCanonical_iff h).2 ((isStableChain_iff h).1 ⟨⟨rfl, rfl, fun i hi => ?_, fun i hi => ?_⟩,
    fun i hi => ?_, fun i hi => ?_⟩)
  · interval_cases i
    exacts [(⊥ : Sat X).2, saturated, (⊤ : Sat X).2]
  · interval_cases i
    · simpa [bot_lt_iff_ne_bot] using h0
    · refine saturated.le.lt_of_ne fun e => hy (inner_self_eq_zero (𝕜 := ℝ).1 (orth y (Submodule.subset_span ?_)))
      exact e.ge ((hX y).2 ⟨0, 1, by simp⟩)
  · interval_cases i
    · simpa using semistable_span_singleton h0
    · simpa [quotient] using semistable_span_singleton hy
  · obtain rfl : i = 0 := by omega
    simpa [quotient, nd_span_singleton h0, nd_span_singleton hy] using hn

/-- After the proof of Theorem 10.1: `ℤ[√-5]` is the ring of integers of `E = ℚ(√-5)`, it has the orthogonal basis
`1, √-5` of norms `√2, √10`, and its canonical filtration as a Euclidean lattice is `0 ⊊ ℤ ⊊ ℤ[√-5]`, where `ℤ` is not a
submodule over `𝓞`. -/
theorem filtration_sqrt_neg_five (hN : finrank ℚ E = 2) {ω : E} (hω : ω ^ 2 = -5) :
    let M := canonical E
    (∀ x : E, IsIntegral ℤ x ↔ ∃ a b : ℤ, x = a + b * ω) ∧
      M.metric.inner (fun _ => 1) (fun _ => ω) = 0 ∧ M.metric.norm (fun _ => 1) = √2 ∧
        M.metric.norm (fun _ => ω) = √10 ∧
      Euclid.IsCanonical M.euclid (fun i => if i = 0 then ⊥ else if i = 1 then ℤ ∙ M.metric.emb fun _ => 1
        else M.euclid) 2 ∧ ∀ X, M.metric.euclid X ≠ ℤ ∙ M.metric.emb fun _ => 1 := by
  intro M
  have integers := isIntegral_iff_sqrt hN hω
  have root (σ : E →+* ℂ) : star (σ ω) = -σ ω ∧ ‖σ ω‖ ^ 2 = 5 := star_sqrt (by simp [← map_pow, hω, map_ofNat])
  have orth : M.metric.inner (fun _ => 1) (fun _ => ω) = 0 := by
    refine (inner_canonical ..).trans (Finset.sum_eq_zero fun σ _ => ?_)
    simpa [neg_eq_iff_add_eq_zero] using (congrArg Complex.re (root σ).1).symm
  have norm_eq (x : E) : M.metric.norm (fun _ => x) = √(∑ σ : E →+* ℂ, ‖σ x‖ ^ 2) :=
    (Real.sqrt_sq (Real.sqrt_nonneg _)).symm.trans (congrArg _ (norm_canonical x))
  have norm_one : M.metric.norm (fun _ => 1) = √2 := by simp [norm_eq, Embeddings.card, hN]
  have norm_root : M.metric.norm (fun _ => ω) = √10 := by
    simp only [norm_eq, (root _).2, Finset.sum_const, Finset.card_univ, Embeddings.card, hN]
    norm_num
  have one_ne : M.metric.emb (fun _ => 1) ≠ 0 := norm_pos_iff.1 (by rw [M.metric.norm_emb, norm_one]; positivity)
  have shorter : ‖M.metric.emb fun _ => 1‖ < ‖M.metric.emb fun _ => ω‖ := by
    rw [M.metric.norm_emb, M.metric.norm_emb, norm_one, norm_root]
    exact Real.sqrt_lt_sqrt zero_le_two (by norm_num)
  have emb_comb (a b : ℤ) :
      M.metric.emb (fun _ => a + b * ω) = (a : ℝ) • M.metric.emb (fun _ => 1) + (b : ℝ) • M.metric.emb fun _ => ω := by
    simp only [Int.cast_smul_eq_zsmul, ← map_zsmul, ← map_add]
    congr 1
    ext
    simp
  have basis (z) :
      z ∈ M.euclid ↔ ∃ a b : ℤ, z = (a : ℝ) • M.metric.emb (fun _ => 1) + (b : ℝ) • M.metric.emb fun _ => ω := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, b, e⟩ := (integers _).1 ((mem_free (h := M.metric)).1 hx ())
      exact ⟨a, b, (congrArg M.metric.emb (funext fun _ => e)).trans (emb_comb a b)⟩
    · rintro ⟨a, b, rfl⟩
      exact emb_comb a b ▸ M.metric.realizes_emb.apply_mem_imageZ.2
        ((mem_free (h := M.metric)).2 fun _ => (integers _).2 ⟨a, b, rfl⟩)
  refine ⟨integers, orth, norm_one, norm_root,
    filtration_pair (M.metric.realizes_emb.isLat M.finitelyGenerated) basis one_ne ((M.metric.inner_emb ..).trans orth)
      shorter, fun X e => ?_⟩
  have rank_one : latticeRank (M.metric.euclid X) = 1 := by rw [e, latticeRank_span_singleton one_ne]
  rw [M.metric.rk_euclid, hN] at rank_one
  omega

end HermitianLattice

end QL
