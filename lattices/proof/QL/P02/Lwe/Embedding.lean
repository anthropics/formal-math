/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Lwe.Over
import QL.Lattice.Euclid.Sub.Extension
import QL.Lattice.Euclid.Dual.Basic

/-! # Kannan's embedding (paper 2, Lemma 20.7; paper 3, Section 3.2) -/

public section

namespace QL.P02

open Euclid Matrix
open scoped InnerProductSpace Pointwise

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X : Submodule ℤ F} {k q : ℕ}
  {σ χ : ℝ} {x u : F}

theorem mem_lamOf (hσ : 0 < σ) (hχ : 0 < χ) {g : Ext F} :
    g ∈ lamOf X σ χ x ↔ σ • g.fst ∈ X ∧ ∃ i : ℤ, ⟪x, σ • g.fst⟫_ℝ + χ * g.snd = i := by
  refine ⟨?_, fun ⟨h, i, hi⟩ => ⟨_, h, i, ?_⟩⟩
  · rintro ⟨v, hv, i, rfl⟩
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, smul_inv_smul₀ hσ.ne', mul_div_cancel₀ _ hχ.ne']
    exact ⟨hv, i, by ring⟩
  · rw [inv_smul_smul₀ hσ.ne', ← hi, add_sub_cancel_left, mul_div_cancel_left₀ _ hχ.ne']
    rfl

/-- PAPER. P02, before Lemma 20.7; P03 before Lemma 3.5: the pair is the image of `(z, e)` under a homomorphism onto
`ℤ_q^k' × ℝ/ℤ`. -/
theorem Over.pair_onto (O : Over X k q) :
    (∀ z z' e e', O.pair x (z + z') (e + e') = O.pair x z e + O.pair x z' e') ∧
      Function.Surjective fun y : O.Y × ℝ => O.pair x y.1 y.2 := by
  refine ⟨fun z z' e e' => Prod.ext (O.lab.map_add ..) ?_, fun ⟨a, b⟩ => ?_⟩
  · simp only [Over.pair, Prod.snd_add, ← AddCircle.coe_add, Submodule.coe_add, inner_add_right, add_add_add_comm]
  · obtain ⟨z, rfl⟩ := O.surj a
    obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective b
    exact ⟨(z, e - ⟪x, (z : F)⟫_ℝ), by simp [Over.pair]⟩

/-- The pair vanishes if and only if `(z/σ, e/χ)` lies in `Λ(x)` (proof of Lemma 20.7). -/
theorem Over.pair_eq_zero_iff (O : Over X k q) (hσ : 0 < σ) (hχ : 0 < χ) (z : O.Y) (e : ℝ) :
    O.pair x z e = 0 ↔ WithLp.toLp 2 (σ⁻¹ • (z : F), e / χ) ∈ lamOf X σ χ x := by
  have vanishes : O.pair x z e = 0 ↔ (z : F) ∈ X ∧ ∃ i : ℤ, ⟪x, (z : F)⟫_ℝ + e = i := by
    simp only [Over.pair, Prod.mk_eq_zero, O.ker, AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one, @eq_comm ℝ]
  rw [vanishes, mem_lamOf hσ hχ, WithLp.toLp_fst, WithLp.toLp_snd, smul_inv_smul₀ hσ.ne', mul_div_cancel₀ _ hχ.ne']

/-- PAPER. P02 Lemma 20.7; P03 Lemma 3.5: the kernel of the homomorphism on `σ⁻¹ Y × ℝ` is `Λ(x)`. The span `V` of `X`
may lie in a larger space. -/
theorem Over.mem_lamOf_iff (O : Over X k q) (hσ : 0 < σ) (hχ : 0 < χ) (g : Ext F) : g ∈ lamOf X σ χ x ↔
    ∃ (z : O.Y) (e : ℝ), g = WithLp.toLp 2 (σ⁻¹ • (z : F), e / χ) ∧ O.pair x z e = 0 := by
  refine ⟨fun hg => ?_, fun ⟨z, e, eq, zero⟩ => eq ▸ (O.pair_eq_zero_iff hσ hχ z e).1 zero⟩
  obtain ⟨v, hv, i, rfl⟩ := id hg
  exact ⟨⟨v, O.le hv⟩, _, rfl, (O.pair_eq_zero_iff hσ hχ ..).2 hg⟩

/-- PAPER. P02 Lemma 20.7; P03 Lemma 3.5: `Emb(x) = Emb(u)` if `x ∈ u + X^*`. -/
theorem emb_eq (hx : x - u ∈ dual X) : emb X σ χ x = emb X σ χ u := by
  have le {x u : F} (hx : x - u ∈ dual X) : emb X σ χ x ≤ emb X σ χ u := by
    rintro _ ⟨w, hw, l, rfl⟩
    exact ⟨w + l • (x - u), add_mem hw (zsmul_mem hx l), l, by rw [smul_sub, add_assoc, sub_add_cancel]⟩
  exact (le hx).antisymm (le (neg_sub x u ▸ neg_mem hx))

/-- PAPER. P02 Lemma 20.7; P03 Lemma 3.5: every vector of this lattice is `(σ (w + l u), χ l)` for unique `w ∈ X^*` and
`l ∈ ℤ`. -/
theorem existsUnique_of_mem_emb (hσ : 0 < σ) (hχ : 0 < χ) (hx : x - u ∈ dual X) {g : Ext F} (hg : g ∈ emb X σ χ x) :
    ∃! y : F × ℤ, y.1 ∈ dual X ∧ g = WithLp.toLp 2 (σ • (y.1 + y.2 • u), χ * y.2) := by
  obtain ⟨w, hw, l, rfl⟩ := emb_eq hx ▸ hg
  refine ⟨(w, l), ⟨hw, rfl⟩, fun ⟨w', l'⟩ ⟨_, e⟩ => ?_⟩
  obtain rfl : l = l' := by simpa [hχ.ne'] using congrArg WithLp.snd e
  rw [add_right_cancel (smul_right_injective F hσ.ne' (congrArg WithLp.fst e))]

/-- PAPER. P02 Lemma 20.7; P03 Lemma 3.5: the bound for `‖w‖`. -/
theorem norm_le_of_emb (hσ : 0 < σ) (hχ : 0 < χ) {w : F} {l : ℤ} {t : ℝ}
    (h : ‖(WithLp.toLp 2 (σ • (w + l • u), χ * l) : Ext F)‖ ≤ t) : ‖w‖ ≤ √(1 + σ ^ 2 * ‖u‖ ^ 2 / χ ^ 2) * t / σ := by
  have triangle : σ * ‖w‖ ≤ σ * ‖w + l • u‖ + χ * |(l : ℝ)| * (σ * ‖u‖ / χ) := by
    have := norm_sub_le (w + l • u) (l • u)
    rw [add_sub_cancel_right, norm_zsmul ℝ, Real.norm_eq_abs] at this
    grw [this]
    exact le_of_eq (by field)
  have sq_le : (σ * ‖w + l • u‖) ^ 2 + (χ * |(l : ℝ)|) ^ 2 ≤ t ^ 2 := by
    simpa [WithLp.prod_norm_sq_eq_of_L2, norm_smul, abs_of_pos hσ, abs_of_pos hχ, -smul_add] using
      pow_le_pow_left₀ (norm_nonneg _) h 2
  have cauchy_schwarz (a b r : ℝ) : (a + b * r) ^ 2 ≤ (1 + r ^ 2) * (a ^ 2 + b ^ 2) := by
    linarith [sq_nonneg (r * a - b)]
  rw [le_div_iff₀' hσ, ← mul_pow, ← div_pow, ← Real.sqrt_sq ((norm_nonneg _).trans h), ← Real.sqrt_mul (by positivity)]
  refine triangle.trans (Real.le_sqrt_of_sq_le ?_)
  grw [cauchy_schwarz, sq_le]

/-! ## The dual of `Λ(x)`, by determinants -/

private theorem emb_eq_extension (hσ : 0 < σ) (hχ : 0 < χ) :
    emb X σ χ x = extension (σ • dual X) (ℤ ∙ χ) (.toSpanSingleton ℝ F (-(σ / χ) • x)) := by
  have twist (l : ℤ) : (l • χ) • -(σ / χ) • x = -(σ • l • x) := by
    rw [← Int.cast_smul_eq_zsmul ℝ l x]
    match_scalars
    field
  ext g
  simp only [mem_extension, mem_smul, Submodule.mem_span_singleton, LinearMap.toSpanSingleton_apply]
  refine ⟨fun ⟨w, hw, l, e⟩ => ?_, fun ⟨⟨w, hw, first⟩, l, second⟩ => ⟨w, hw, l, ?_⟩⟩
  · exact ⟨⟨w, hw, by rw [e, WithLp.toLp_snd, mul_comm, ← zsmul_eq_mul, twist]; simp⟩, l, by simp [e, mul_comm]⟩
  · rw [smul_add, first, ← second, twist, neg_add_cancel_right, mul_comm, ← zsmul_eq_mul, second]
    rfl

private theorem lamOf_eq_extension (hσ : 0 < σ) (hχ : 0 < χ) : lamOf X σ χ x =
    linearImage (LinearIsometryEquiv.withLpProdComm 2 ℝ ℝ F).toLinearMap
      (extension (ℤ ∙ χ⁻¹) (σ⁻¹ • X) ((σ / χ) • innerₗ F x)) := by
  ext g
  refine .trans ?_
    (Submodule.mem_map_equiv (e := (LinearIsometryEquiv.withLpProdComm 2 ℝ ℝ F).restrictScalars ℤ) _).symm
  rw [mem_extension, mem_lamOf hσ hχ, mem_smul_iff (inv_ne_zero hσ.ne'), inv_inv, and_comm,
    Submodule.mem_span_singleton]
  refine and_congr_left fun _ => exists_congr fun i => ?_
  simp [inner_smul_right, field]
  constructor <;> intro <;> linarith

private theorem mem_sp_line (hχ : 0 < χ) (t : ℝ) : t ∈ linearSpan (ℤ ∙ χ⁻¹) :=
  linearSpan_span_singleton (K := ℝ) χ⁻¹ ▸ Submodule.mem_span_singleton.2 ⟨t * χ, by simp [hχ.ne']⟩

theorem mem_sp_lamOf (hσ : 0 < σ) (hχ : 0 < χ) {g : Ext F} (hg : g.fst ∈ linearSpan X) :
    g ∈ linearSpan (lamOf X σ χ x) := by
  rw [lamOf_eq_extension hσ hχ, linearSpan_linearImage, Submodule.mem_map_equiv,
    mem_linearSpan_extension fun _ _ => mem_sp_line hχ _, linearSpan_smul (inv_ne_zero hσ.ne')]
  exact ⟨mem_sp_line hχ _, hg⟩

/-- The vectors of `Emb(x)` have integer inner products with the vectors of `Λ(x)`. -/
private theorem emb_le_dual (hσ : 0 < σ) (hχ : 0 < χ) (hx : x ∈ linearSpan X) : emb X σ χ x ≤ dual (lamOf X σ χ x) := by
  rintro _ ⟨w, hw, l, rfl⟩
  refine mem_dual.2 ⟨mem_sp_lamOf hσ hχ ((linearSpan X).smul_mem σ (add_mem hw.1 (zsmul_mem hx l))), ?_⟩
  rintro _ ⟨v, hv, i, rfl⟩
  obtain ⟨j, hj⟩ := (mem_dual.1 hw).2 v hv
  refine ⟨j + l * i, ?_⟩
  simp only [WithLp.prod_inner_apply, real_inner_smul_left, real_inner_smul_right, inner_add_left,
    hj, ← Int.cast_smul_eq_zsmul ℝ l x, Real.inner_apply]
  push_cast
  field

variable [FiniteDimensional ℝ F]

/-- `Λ(x)` is a lattice; its rank and determinant. -/
private theorem covol_lamOf (h : IsDiscreteLattice X) (hσ : 0 < σ) (hχ : 0 < χ) : IsDiscreteLattice (lamOf X σ χ x) ∧
    latticeRank (lamOf X σ χ x) = 1 + latticeRank X ∧ covolume (lamOf X σ χ x) =
      χ⁻¹ * (σ⁻¹ ^ latticeRank X * covolume X) := by
  have ne := inv_ne_zero hχ.ne'
  have lat := isLat_extension (C := (σ / χ) • innerₗ F x) (isLat_span_singleton ne) (h.smul σ⁻¹) fun _ _ =>
    mem_sp_line hχ _
  obtain ⟨rank, det⟩ := rk_covol_extension (C := (σ / χ) • innerₗ F x) (isLat_span_singleton ne) (h.smul σ⁻¹)
    fun _ _ => mem_sp_line hχ _
  have swap := lat.isometric_map (LinearIsometryEquiv.withLpProdComm 2 ℝ ℝ F).toLinearIsometry
  simpa [lamOf_eq_extension hσ hχ, rank, det, latticeRank_span_singleton ne, covol_span_singleton ne, h.rk_smul, hσ.ne',
    h.covol_smul (inv_pos.2 hσ), abs_of_pos hχ] using! And.intro swap.isLat (And.intro swap.rk_eq swap.covol_eq)

/-- PAPER. P02 Lemma 20.7; P03 Lemma 3.5: `Λ(x)` is a lattice. -/
theorem isLat_lamOf (h : IsDiscreteLattice X) (hσ : 0 < σ) (hχ : 0 < χ) : IsDiscreteLattice (lamOf X σ χ x) :=
  (covol_lamOf h hσ hχ).1

/-- The rank and the determinant of `Emb(x)`. -/
private theorem covol_emb (h : IsDiscreteLattice X) (hσ : 0 < σ) (hχ : 0 < χ) (hx : x ∈ linearSpan X) :
    latticeRank (emb X σ χ x) = latticeRank X + 1 ∧
      covolume (emb X σ χ x) = σ ^ latticeRank X * covolume (dual X) * χ := by
  rw [emb_eq_extension hσ hχ]
  simpa [latticeRank_span_singleton hχ.ne', covol_span_singleton hχ.ne', h.isLat_dual.rk_smul hσ.ne',
    h.isLat_dual.covol_smul hσ,
    h.rk_dual, abs_of_pos hχ] using rk_covol_extension (C := .toSpanSingleton ℝ F (-(σ / χ) • x)) (h.isLat_dual.smul σ)
      (isLat_span_singleton hχ.ne') fun _ _ => by
        rw [linearSpan_smul hσ.ne', h.linearSpan_dual]
        exact (linearSpan X).smul_mem _ ((linearSpan X).smul_mem _ hx)

/-- PAPER. P02 Lemma 20.7; P03 Lemma 3.5: the dual of `Λ(x)` is `Emb(x)`. -/
theorem dual_lamOf (h : IsDiscreteLattice X) (hσ : 0 < σ) (hχ : 0 < χ) (hx : x ∈ linearSpan X) :
    dual (lamOf X σ χ x) = emb X σ χ x := by
  obtain ⟨lat, rk_lam, covol_lam⟩ := covol_lamOf (x := x) h hσ hχ
  obtain ⟨rk_emb, covol_emb⟩ := covol_emb h hσ hχ hx
  have det_emb : covolume (emb X σ χ x) = σ ^ latticeRank X * χ / covolume X := by
    rw [covol_emb, eq_inv_of_mul_eq_one_left h.covol_dual]
    ring
  have det_lam : σ ^ latticeRank X * χ / covolume X = 1 / covolume (lamOf X σ χ x) := by
    rw [covol_lam, inv_pow]
    field_simp
  refine (lat.isLat_dual.eq_of_covol_le (emb_le_dual hσ hχ hx) (by rw [lat.rk_dual]; omega) (le_of_eq ?_)).symm
  rw [eq_inv_of_mul_eq_one_left lat.covol_dual, det_emb, det_lam, one_div]

end QL.P02
