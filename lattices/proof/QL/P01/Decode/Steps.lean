/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Decode.Lattice.Kannan
import QL.P01.Decode.Lattice.VJ
import QL.Analysis.Metric.Packing
import QL.Algo.Lattice.Rat.Sizes
import QL.Lattice.Euclid.Integer.Points
public import QLStatement.Base.Lattice.Given
import QL.Num.Logs.Basic
public import PaperDefs.P01.Notions

/-! # The mathematics of list decoding -/

namespace QL.Euclid

/-! ## The determinant of an intersection (Proposition 11.8); the planted line (Proposition 11.11) -/

section

variable {F F' : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
  [FiniteDimensional ℝ F'] {X A Y Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} {n k j : ℕ} {l : ℝ}

/-- (Additivity) and (Images) of Lemma 10.5 for covolumes: `covol (X ∩ ker f) covol f(X) ≤ covol X
c^(rk f(X))`. -/
public theorem IsDiscreteLattice.covol_ker_mul_le [FiniteDimensional ℝ F] (h : IsDiscreteLattice X) (f : F →ₗ[ℝ] F')
    (h' : IsDiscreteLattice (linearImage f X)) {c : ℝ} (hc : 0 < c) (hf : ∀ x ∈ linearSpan X, ‖f x‖ ≤ c * ‖x‖) :
    covolume (X ⊓ (LinearMap.ker f).restrictScalars ℤ) * covolume (linearImage f X) ≤
      covolume X * c ^ latticeRank (linearImage f X) := by
  have degrees := h.deg_sub_le_linearImage f h' hc hf
  have kernel_pos := (h.mono (inf_le_left : X ⊓ (LinearMap.ker f).restrictScalars ℤ ≤ X)).covol_pos
  have image_pos := h'.covol_pos
  have covol_pos := h.covol_pos
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul kernel_pos.ne' image_pos.ne',
    Real.log_mul covol_pos.ne' (by positivity), Real.log_pow]
  simp only [deg] at degrees
  linarith

section Capture

variable [FiniteDimensional ℝ F] (h : IsModLat n k X ζ) (hA : IsSubmod ζ A X) (hA' : IsSaturated A X)
  (hP : IsModLat n 1 (Euclid.quotientLattice A X) ζ) (hY : IsSubmod ζ Y X) (hYA : ¬Y ≤ A)
include hA' hY

/-- The kernel of `F → P` is `D = F ∩ A`. -/
private theorem inf_ker_eq : Y ⊓ (LinearMap.ker ((linearSpan A)ᗮ.starProjection : F →ₗ[ℝ] F)).restrictScalars ℤ =
    Y ⊓ A := by
  rw [Submodule.ker_starProjection, Submodule.orthogonal_orthogonal]
  exact Submodule.ext fun x => and_congr_right fun hx => ⟨hA'.mem x (hY.le hx), fun a => Submodule.subset_span a⟩

include hA hP hYA

/-- Proof of Proposition 11.8: the image of `F` in `P` is nonzero and invariant under `ζ`; so it has full rank. -/
private theorem rk_along_eq : latticeRank (Euclid.quotientLattice A Y) = latticeRank (Euclid.quotientLattice A X) := by
  have le : Euclid.quotientLattice A Y ≤ Euclid.quotientLattice A X := Submodule.map_mono hY.le
  have nonzero : Euclid.quotientLattice A Y ≠ ⊥ := fun zero => hYA fun y hy =>
    ((inf_ker_eq hA' hY).le ⟨hy, zero.le ⟨y, hy, rfl⟩⟩).2
  have invariant := hP.isSubmod_of_le le (hA.apply_mem_along fun _ => hY.apply_mem)
  refine le_antisymm (hP.isLat.rk_mono le) ((hP.rk_eq.trans (one_mul n)).trans_le ?_)
  exact Nat.le_of_dvd ((hP.isLat.mono le).one_le_rk nonzero) (hP.dvd_rk invariant)

include h

/-- Proof of Proposition 11.8: `F` has rank `j + 1`, and `covol F ≥ covol D · covol P`, as `F → P` has norm at
most `1`, kernel `D` and an image of finite index. -/
public theorem IsModLat.covol_inf_mul_le :
    n ∣ latticeRank (Y ⊓ A) ∧ latticeRank Y = latticeRank (Y ⊓ A) + n ∧
      covolume (Y ⊓ A) * covolume (Euclid.quotientLattice A X) ≤ covolume Y := by
  have lY := h.isLat.mono hY.le
  have le : Euclid.quotientLattice A Y ≤ Euclid.quotientLattice A X := Submodule.map_mono hY.le
  have full := rk_along_eq hA hA' hP hY hYA
  have submodule := h.isSubmod_of_le (inf_le_left.trans hY.le : Y ⊓ A ≤ X) fun _ hu =>
    ⟨hY.apply_mem hu.1, hA.apply_mem hu.2⟩
  have norm_le (x) (_ : x ∈ linearSpan Y) : ‖((linearSpan A)ᗮ.starProjection : F →ₗ[ℝ] F) x‖ ≤ 1 * ‖x‖ :=
    (Submodule.norm_starProjection_apply_le _ x).trans_eq (one_mul _).symm
  have ranks := lY.rk_linearImage_add ((linearSpan A)ᗮ.starProjection : F →ₗ[ℝ] F)
  have contraction := lY.covol_ker_mul_le _ (hP.isLat.mono le) one_pos norm_le
  rw [inf_ker_eq hA' hY] at ranks contraction
  refine ⟨h.dvd_rk submodule, ranks.symm.trans ?_, ?_⟩
  · rw [add_comm, ← one_mul n, ← hP.rk_eq, ← full]
    rfl
  calc covolume (Y ⊓ A) * covolume (Euclid.quotientLattice A X) ≤
    covolume (Y ⊓ A) * covolume (Euclid.quotientLattice A Y) :=
        mul_le_mul_of_nonneg_left (hP.isLat.covol_le_of_le le full) (lY.mono inf_le_left).covol_pos.le
    _ ≤ covolume Y := contraction.trans_eq (by rw [one_pow, mul_one])

end Capture

/-- PAPER. Before P01 Proposition 11.8: a saturated submodule `F ⊄ A` maps onto a subgroup of finite index of `X / A`,
which has rank one; so `covol (F ∩ A) ≤ covol F / covol (X / A)`. -/
public theorem IsModLat.covol_inf_le_div [FiniteDimensional ℝ F] (h : IsModLat n k X ζ) (hA : IsSubmod ζ A X)
    (hA' : IsSaturated A X) (hP : IsModLat n 1 (Euclid.quotientLattice A X) ζ) (hY : IsSubmod ζ Y X)
    (_hY' : IsSaturated Y X) (hYA : ¬Y ≤ A) :
    (Euclid.quotientLattice A Y).toAddSubgroup.relIndex (Euclid.quotientLattice A X).toAddSubgroup ≠ 0 ∧
      covolume (Y ⊓ A) ≤ covolume Y / covolume (Euclid.quotientLattice A X) :=
  ⟨hP.isLat.relIndex_ne_zero (Submodule.map_mono hY.le) (rk_along_eq hA hA' hP hY hYA),
    (le_div_iff₀ hP.isLat.covol_pos).2 (h.covol_inf_mul_le hA hA' hP hY hYA).2.2⟩

/-- PAPER. P01 Proposition 11.8, (11.3): `nd(D)^j nd(P) ≤ λ^(j+1)` for `D = F ∩ A` of rank `j` and `P = X / A` of rank
one, if `F ⊄ A` and `covol F ≤ λ^(rk F)`. -/
public theorem IsModLat.capture [FiniteDimensional ℝ F] (h : IsModLat n k X ζ) (hA : IsSubmod ζ A X)
    (hA' : IsSaturated A X) (hP : IsModLat n 1 (Euclid.quotientLattice A X) ζ) (hY : IsSubmod ζ Y X)
    (_hY' : IsSaturated Y X) (hYA : ¬Y ≤ A) (hl : 0 < l) (hc : covolume Y ≤ l ^ latticeRank Y)
    (hD : IsModLat n j (Y ⊓ A) ζ) :
    normalizedDet (Y ⊓ A) ^ j * normalizedDet (Euclid.quotientLattice A X) ≤ l ^ (j + 1) := by
  obtain ⟨-, rank, product⟩ := h.covol_inf_mul_le hA hA' hP hY hYA
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) h.pos.ne').1 ?_
  calc (normalizedDet (Y ⊓ A) ^ j * normalizedDet (Euclid.quotientLattice A X)) ^ n =
    covolume (Y ⊓ A) * covolume (Euclid.quotientLattice A X) := by
        rw [← hD.isLat.nd_pow, ← hP.isLat.nd_pow, hD.rk_eq, hP.rk_eq, one_mul, mul_pow, pow_mul]
    _ ≤ covolume Y := product
    _ ≤ l ^ latticeRank Y := hc
    _ = (l ^ (j + 1)) ^ n := by rw [rank, hD.rk_eq, ← pow_mul, add_one_mul]

variable {t x : F} {w : ℝ} {h : ℕ} {Z : Submodule ℤ (EmbSpace F n)}

/-- The intersection `Z ∩ Λ`, as a sublattice of `Λ`. -/
@[expose] public def meet (Λ : Submodule ℤ F) (Z : Submodule ℤ (EmbSpace F n)) : Submodule ℤ F :=
  Λ ⊓ Z.comap ((embInl n).restrictScalars ℤ)

public theorem mem_meet : x ∈ meet Λ Z ↔ x ∈ Λ ∧ embInl n x ∈ Z := Iff.rfl

public theorem meet_le : meet Λ Z ≤ Λ := inf_le_left

public theorem img_meet : linearImage (embInl n) (meet Λ Z) = Z ⊓ linearImage (embInl n) Λ := by
  rw [inf_comm]
  exact (Submodule.map_inf_eq_map_inf_comap ..).symm

public theorem IsDiscreteLattice.rk_covol_meet [FiniteDimensional ℝ F] (hΛ : IsDiscreteLattice Λ) :
    latticeRank (meet Λ Z) = latticeRank (Z ⊓ linearImage (embInl n) Λ) ∧ covolume (meet Λ Z) =
      covolume (Z ⊓ linearImage (embInl n) Λ) := by
  have := (hΛ.mono (meet_le (Z := Z))).isometric_linearImage (f := embInl n) (by simp)
  simpa [← img_meet, eq_comm] using And.intro this.rk_eq this.covol_eq

/-- Proof of 11.11: `λ^(j+1) / w < 2^((1-j)/2) (2w)^j` for `λ < √2 w`. -/
private theorem pow_div_lt (hw : 0 < w) (hl : 0 < l) (h : l < √2 * w) (j : ℕ) :
    l ^ (j + 1) / w < 2 ^ ((1 - (j : ℝ)) / 2) * (2 * w) ^ j := by logs

variable [FiniteDimensional ℝ F] [NeZero n] (hΛ : IsModLat n k Λ ζ) (ht : t ∈ linearSpan Λ) (hw : 0 < w)
include hΛ ht hw

/-- Ranks and covolumes of a submodule `Z ⊄ Λ` of `X^(h)` and of `D = Z ∩ Λ`. -/
public theorem IsModLat.covol_meet_mul_le (hh : 2 ^ h ∣ n) (hZ : IsSubmod (embZeta n ζ ^ 2 ^ h) Z (tower n Λ ζ t w h))
    (hZΛ : ¬Z ≤ linearImage (embInl n) Λ) :
    n / 2 ^ h ∣ latticeRank (meet Λ Z) ∧ latticeRank Z = latticeRank (meet Λ Z) + n / 2 ^ h ∧
      covolume (meet Λ Z) * w ^ (n / 2 ^ h) ≤ covolume Z := by
  have := (hΛ.isModLat_tower ht hw hh).covol_inf_mul_le (hΛ.isSubmod_img_embInl ht hw hh) (hΛ.isSat_img_embInl ht hw)
    (hΛ.isModLat_along_tower ht hw hh) hZ hZΛ
  rwa [← (hΛ.isModLat_along_tower ht hw hh).isLat.nd_pow, hΛ.nd_along_tower ht hw hh, hΛ.rk_along_tower ht hw hh,
    ← hΛ.isLat.rk_covol_meet.1, ← hΛ.isLat.rk_covol_meet.2] at this

/-- (11.3) for `X^(h)`, `Λ` and a saturated submodule `Z ⊄ Λ`: `nd(D)^j w ≤ λ^(j+1)`, where `D = Z ∩ Λ` has
rank `j` over `R_h`. -/
public theorem IsModLat.capture_tower (hh : 2 ^ h ∣ n) (hl : 0 < l)
    (hZ : IsSubmod (embZeta n ζ ^ 2 ^ h) Z (tower n Λ ζ t w h)) (hZ' : IsSaturated Z (tower n Λ ζ t w h))
    (hZΛ : ¬Z ≤ linearImage (embInl n) Λ) (hc : covolume Z ≤ l ^ latticeRank Z)
    (hj : latticeRank (meet Λ Z) = j * (n / 2 ^ h)) :
    normalizedDet (meet Λ Z) ^ j * w ≤ l ^ (j + 1) := by
  have hX := hΛ.isModLat_tower ht hw hh
  have hΛX := hΛ.isSubmod_img_embInl ht hw hh
  have hD := hX.isModLat_of_rk (hX.isSubmod_of_le (inf_le_left.trans hZ.le : Z ⊓ linearImage (embInl n) Λ ≤ _)
    fun _ hu => ⟨hZ.apply_mem hu.1, hΛX.apply_mem hu.2⟩) (hΛ.isLat.rk_covol_meet.1.symm.trans hj)
  have := hX.capture hΛX (hΛ.isSat_img_embInl ht hw) (hΛ.isModLat_along_tower ht hw hh) hZ hZ' hZΛ hl hc hD
  rw [hΛ.nd_along_tower ht hw hh] at this
  rwa [normalizedDet, hΛ.isLat.rk_covol_meet.1, hΛ.isLat.rk_covol_meet.2]

/-- Proof of Proposition 11.11: for `w = nd_min(Λ) / 2` and `‖t - x‖ < w`, the line that contains `(t - x, 1)` is the
first nonzero term of the canonical filtration of `X`. -/
public theorem IsModLat.planted (hmin : extendedMinNormalizedDet Λ = .ofReal (2 * w)) (hx : x ∈ Λ) (hd : ‖t - x‖ < w) :
    lineOf (kannan n Λ ζ t w) (embZeta n ζ) (embVec w (t - x) (ringOne n)) = term (hΛ.isLat_kannan ht hw) 1 := by
  have ht' := hΛ.pow_apply_sp ht
  have hX := hΛ.isModLat_kannan ht hw
  set u := embVec w (t - x) (ringOne n) with hu
  have huX : u ∈ kannan n Λ ζ t w := (hΛ.sub_mem_tower ht hw (h := 0) hx).1.1
  have hz : lastCoord w u ≠ 0 := by simp [hu, lastCoord_embVec hw.ne']
  have h0 : u ≠ 0 := fun e => hz (by simp [e])
  have hl := norm_pos_iff.2 h0
  have norm_lt : ‖u‖ < √2 * w := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two, norm_embVec_sq]
    simpa [two_mul] using pow_lt_pow_left₀ hd (norm_nonneg _) two_ne_zero
  have hL := hX.isLine_lineOf huX h0
  have line_le := hX.line_le_below hl hL ((hX.nd_lineOf_le huX).trans (hX.nd_cyc_le huX h0))
  have ⟨submodule, saturated⟩ : IsSubmod (embZeta n ζ ^ 2 ^ 0) (below hX.isLat ‖u‖) (tower n Λ ζ t w 0) ∧
      IsSaturated (below hX.isLat ‖u‖) (tower n Λ ζ t w 0) := by
    simpa [tower_zero ht' hw.ne'] using hX.isSubmod_below _
  have not_le : ¬below hX.isLat ‖u‖ ≤ linearImage (embInl n) Λ := fun e =>
    hz ((mem_img_embInl hw.ne').1 (e (line_le (hX.mem_lineOf_self huX)))).2
  obtain ⟨⟨j, rank_D⟩, rank_F, -⟩ := hΛ.covol_meet_mul_le ht hw (one_dvd n) submodule not_le
  have capture := hΛ.capture_tower ht hw (one_dvd n) hl submodule saturated not_le (covol_below_le _ hl)
    (rank_D.trans (mul_comm _ _))
  rw [rank_D] at rank_F
  rw [pow_zero, Nat.div_one] at rank_D rank_F
  obtain rfl : j = 0 := by
    by_contra hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj
    have lD : IsDiscreteLattice (meet Λ (below hX.isLat ‖u‖)) := hΛ.isLat.mono meet_le
    have le_nd : 2 * w ≤ normalizedDet (meet Λ (below hX.isLat ‖u‖)) := (ENNReal.ofReal_le_ofReal_iff lD.nd_pos.le).1
      (hmin ▸ ndMin_le meet_le (lD.rk_eq_zero_iff.not.1 (rank_D ▸ (Nat.mul_pos hΛ.pos i.succ_pos).ne')))
    refine lt_irrefl (normalizedDet (meet Λ (below hX.isLat ‖u‖)) ^ (i + 1)) ?_
    calc normalizedDet (meet Λ (below hX.isLat ‖u‖)) ^ (i + 1) ≤ ‖u‖ ^ (i + 1 + 1) / w := (le_div_iff₀ hw).2 capture
      _ < 2 ^ ((1 - ((i + 1 : ℕ) : ℝ)) / 2) * (2 * w) ^ (i + 1) := pow_div_lt hw hl norm_lt (i + 1)
      _ ≤ (2 * w) ^ (i + 1) := by logs
      _ ≤ normalizedDet (meet Λ (below hX.isLat ‖u‖)) ^ (i + 1) := by gcongr
  rw [mul_zero, zero_add] at rank_F
  have line_eq := (degree hX.isLat).eq_of_le_of_rk_eq (a := ⟨_, hL.isSat⟩) (b := ⟨_, isSat_below _ _⟩) line_le
    (hL.rk_eq.trans rank_F.symm)
  obtain ⟨i, hi, is_term⟩ := exists_below_eq_term hX.isLat ‖u‖
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact h0 (is_term ▸ line_le (hX.mem_lineOf_self huX) :)
  have first_pos := (degree hX.isLat).rk_strictMono ((degree hX.isLat).term_lt_term zero_lt_one (by omega))
  have first_le := (degree hX.isLat).term_mono (Nat.one_le_iff_ne_zero.2 hi0)
  refine (congrArg Subtype.val line_eq).trans
    (is_term.trans (congrArg Subtype.val ((degree hX.isLat).eq_of_le_of_rk_eq first_le ?_)).symm)
  refine le_antisymm ((degree hX.isLat).rk_mono first_le) ?_
  rw [degree_rk, ← term, ← is_term, rank_F]
  exact Nat.le_of_dvd (Nat.zero_lt_of_lt first_pos) (hX.dvd_rk (hX.isSubmod_term 1))

end

/-! ## Steps 1, 2, 3 and 5 of the proof of Theorem 11.14 -/

open Real

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n k h J : ℕ} {Λ : Submodule ℤ F}
  {ζ : F ≃ₗᵢ[ℝ] F} {t x : F} {ϱ w l : ℝ} {Z : Submodule ℤ (EmbSpace F n)} {u : EmbSpace F n}

/-- The points of `Λ` within distance `ϱ` of `t`. -/
@[expose] public def near (Λ : Submodule ℤ F) (t : F) (ϱ : ℝ) : Set F := {x | x ∈ Λ ∧ ‖t - x‖ ≤ ϱ}

/-- The numbers `w = ϱ / √J` and `λ = ϱ (1 + 1/J)^(1/2)` of Construction 11.13. -/
@[sign] public structure Radii (J : ℕ) (ϱ w l : ℝ) : Prop where
  one_le : 1 ≤ J
  pos : 0 < ϱ
  w_eq : w = ϱ / √J
  l_eq : l = ϱ * √(1 + 1 / J)

namespace Radii

variable (hr : Radii J ϱ w l)
include hr

public theorem w_pos : 0 < w := by
  rw [hr.w_eq]
  positivity

public theorem l_pos : 0 < l := by
  rw [hr.l_eq]
  positivity

public theorem w_sq : w ^ 2 = ϱ ^ 2 / J := by rw [hr.w_eq, div_pow, sq_sqrt J.cast_nonneg]

public theorem l_sq : l ^ 2 = ϱ ^ 2 * (1 + 1 / J) := by rw [hr.l_eq, mul_pow, sq_sqrt (by positivity)]

theorem sqrt_eq : √(ϱ ^ 2 + w ^ 2) = l := by
  rw [← sqrt_sq hr.l_pos.le, hr.l_sq, hr.w_sq]
  congr 1
  ring

omit hr in
/-- PAPER. Proof of P01 Corollary 11.15: «For `J = 1` we have `v_J = 2`, `w = ϱ` and `λ = √2 ϱ`», for the numbers
`w = ϱ / √J` and `λ = ϱ (1 + 1/J)^(1/2)` of Construction 11.13. -/
public theorem of_one (J : ℕ) (ϱ : ℝ) (one : J = 1) :
    decodingRatio J = 2 ∧ ϱ / √J = ϱ ∧ ϱ * √(1 + 1 / J) = √2 * ϱ := by
  subst one
  exact ⟨by simp [decodingRatio]; norm_num, by simp, by rw [mul_comm]; norm_num⟩

/-- Step 2: `λ^(j+1) / w = J^(1/2) (1 + 1/J)^((j+1)/2) ϱ^j ≤ (v_J ϱ)^j` for `j ≥ J`. -/
public theorem pow_le {j : ℕ} (hj : J ≤ j) : l ^ (j + 1) ≤ (decodingRatio J * ϱ) ^ j * w := by
  refine (div_le_iff₀ hr.w_pos).1 ?_
  calc l ^ (j + 1) / w = √J * (1 + 1 / J) ^ (((j : ℝ) + 1) / 2) * ϱ ^ j := by
        rw [hr.l_eq, hr.w_eq]
        logs [hr.one_le, hr.pos]
    _ ≤ (decodingRatio J * ϱ) ^ j := by
        rw [mul_pow]
        gcongr
        exact sqrt_mul_rpow_le_vJ_pow hr.one_le hj

end Radii

/-- A group of integer vectors is a lattice of covolume at least one. -/
private theorem one_le_covol {Y : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hY : Y ≤ integerLattice (Fin n)) :
    IsDiscreteLattice Y ∧ 1 ≤ covolume Y :=
  have lY := isLat_integerLattice.mono hY
  ⟨lY, (integral_integerLattice.mono hY).one_le_covol lY⟩

/-- Step 3: the kernel on `Z` of a map of norm at most `1/w` with values in `ℤⁿ`, whose sublattices have determinant
at least `1`, has a determinant of at most `covol Z max {1, 1/w}^n`, by (Images) and (Additivity). -/
private theorem covol_ker_le [FiniteDimensional ℝ F] (hw : 0 < w) (lZ : IsDiscreteLattice Z)
    (f : EmbSpace F n →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (hf : ∀ u, ‖f u‖ ≤ w⁻¹ * ‖u‖)
    (hR : linearImage f Z ≤ integerLattice (Fin n)) :
    covolume (Z ⊓ (LinearMap.ker f).restrictScalars ℤ) ≤ covolume Z * max 1 w⁻¹ ^ n := by
  obtain ⟨lY, one_le⟩ := one_le_covol hR
  have product := lZ.covol_ker_mul_le _ lY (inv_pos.2 hw) fun u _ => hf u
  refine (le_mul_of_one_le_right (lZ.mono inf_le_left).covol_pos.le one_le).trans (product.trans ?_)
  gcongr
  exact (pow_le_pow_left₀ (by positivity) (le_max_right 1 _) _).trans (pow_le_pow_right₀ (le_max_left _ _) lY.rk_le_fin)

variable [NeZero n]

variable (Λ ζ t ϱ w) in
/-- Step 1: `Z` is a primitive sublattice of `X^(h)` that is invariant under `ζ_h` and contains all vectors
`(t - x, 1)` with `x ∈ Λ` and `‖t - x‖ ≤ ϱ`. -/
public structure Stage (h : ℕ) (Z : Submodule ℤ (EmbSpace F n)) : Prop where
  dvd : 2 ^ h ∣ n
  isSat : IsSaturated Z (tower n Λ ζ t w h)
  isSubmod : IsSubmod (embZeta n ζ ^ 2 ^ h) Z (tower n Λ ζ t w h)
  mem : ∀ x ∈ near Λ t ϱ, embVec w (t - x) (ringOne n) ∈ Z

variable [FiniteDimensional ℝ F] (hΛ : IsModLat n k Λ ζ) (ht : t ∈ linearSpan Λ)
include hΛ ht

section

variable (hw : 0 < w)
include hw

/-- Step 1 holds for `h = 0` and `Z = X`. -/
public theorem stage_zero (ϱ : ℝ) : Stage Λ ζ t ϱ w 0 (kannan n Λ ζ t w) := by
  rw [← tower_zero (hΛ.pow_apply_sp ht) hw.ne']
  exact ⟨one_dvd n, (⊤ : Sat _).2, ⟨le_rfl, (hΛ.isModLat_tower ht hw (one_dvd n)).act_eq⟩,
    fun x hx => (hΛ.sub_mem_tower ht hw hx.1).1⟩

variable (hZ : Stage Λ ζ t ϱ w h Z)
include hZ

/-- The query `(Z, ζ_h)` is a module lattice of ring degree `n_h`. -/
public theorem Stage.isModLat : IsModLat (n / 2 ^ h) (latticeRank Z / (n / 2 ^ h)) Z (embZeta n ζ ^ 2 ^ h) :=
  (hΛ.isModLat_tower ht hw hZ.dvd).sub hZ.isSubmod

omit [FiniteDimensional ℝ F] in
/-- Proof of Theorem 11.14, Step 3: `Z`, `F` are primitive sublattices of `X`. -/
public theorem Stage.isSat_kannan : IsSaturated Z (kannan n Λ ζ t w) := hZ.isSat.trans (hΛ.isSat_tower ht hw hZ.dvd)

/-- Step 1 passes from `F` and `h` to `F ∩ z⁻¹(R_{h+1})` and `h + 1`. -/
public theorem Stage.next (hh : 2 ^ (h + 1) ∣ n) : Stage Λ ζ t ϱ w (h + 1) (Z ⊓ overSubring n w (h + 1)) := by
  have hX := hΛ.isModLat_tower ht hw hh
  have hle : Z ⊓ overSubring n w (h + 1) ≤ tower n Λ ζ t w (h + 1) := inf_le_inf_right _ fun _ hu => (hZ.isSat.le hu).1
  refine ⟨hh, ⟨hle, fun u hu hs => ⟨hZ.isSat.mem u (tower_antitone h.le_succ hu) (Submodule.span_mono inf_le_left hs),
    hu.2⟩⟩, hX.isSubmod_of_le hle fun u hu => ⟨?_, (hX.apply_mem (hle hu)).2⟩, fun x hx => ⟨hZ.mem x hx, ?_⟩⟩
  · rw [pow_succ, pow_mul]
    exact pow_apply_mem (fun _ => hZ.isSubmod.apply_mem) hu.1 2
  · rw [SetLike.mem_coe, mem_overSubring, lastCoord_embVec hw.ne']
    exact ringOne_mem_subring

omit hΛ ht [FiniteDimensional ℝ F] in
/-- Instruction 2: if `1 ∉ z(F)`, no point of `Λ` is near `t`. -/
public theorem Stage.near_eq_empty (h1 : ∀ u ∈ Z, lastCoord w u ≠ ringOne n) : near Λ t ϱ = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx => h1 _ (hZ.mem x hx) (lastCoord_embVec hw.ne' _ _)

omit [FiniteDimensional ℝ F] in
/-- Instructions 3 and 7: for `u = (y₀, 1) ∈ F` the near points are the `t - y`, `y ∈ y₀ + D`, `‖y‖ ≤ ϱ`. -/
public theorem Stage.mem_near_iff (hu : u ∈ Z) (h1 : lastCoord w u = ringOne n) :
    x ∈ near Λ t ϱ ↔ t - x - u.fst ∈ meet Λ Z ∧ ‖t - x‖ ≤ ϱ := by
  have e := embVec_lastCoord hw.ne' u
  rw [h1] at e
  have base : t - u.fst ∈ Λ := hΛ.sub_mem_of_mem_kannan ht hw (e ▸ (hZ.isSat.le hu).1 :)
  refine ⟨fun hx => ⟨⟨sub_right_comm t x _ ▸ sub_mem base hx.1, ?_⟩, hx.2⟩, fun hx => ⟨?_, hx.2⟩⟩
  · have := sub_mem (hZ.mem x hx) (e ▸ hu :)
    rwa [embVec_sub, sub_self, ← embInl_apply] at this
  · simpa using sub_mem base hx.1.1

omit hΛ ht hZ [FiniteDimensional ℝ F] in
theorem not_le_img (hu : u ∈ Z) (h1 : lastCoord w u = ringOne n) : ¬Z ≤ linearImage (embInl n) Λ := fun e => by
  simpa [h1] using ((mem_img_embInl hw.ne').1 (e hu)).2

/-- Step 3: the rank of `D = F ∩ Λ` over `ℤ` is a multiple of `n_h`, and `covol D ≤ covol F max {1, 1/w}^n`. -/
public theorem Stage.covol_meet_le (hu : u ∈ Z) (h1 : lastCoord w u = ringOne n) :
    n / 2 ^ h ∣ latticeRank (meet Λ Z) ∧ latticeRank Z = latticeRank (meet Λ Z) + n / 2 ^ h ∧
      covolume (meet Λ Z) ≤ covolume Z * max 1 w⁻¹ ^ n := by
  obtain ⟨dvd, rank, -⟩ := hΛ.covol_meet_mul_le ht hw hZ.dvd hZ.isSubmod (not_le_img hw hu h1)
  have hX (u) (hu : u ∈ Z) : u ∈ kannan n Λ ζ t w := (hZ.isSat_kannan hΛ ht hw).le hu
  have ker_lastCoord : Z ⊓ (LinearMap.ker (lastCoord w)).restrictScalars ℤ = Z ⊓ linearImage (embInl n) Λ :=
    Submodule.ext fun u => and_congr_right fun hu => by
      simp [mem_img_embInl_iff (hΛ.pow_apply_sp ht) hw.ne', hX u hu]
  refine ⟨dvd, rank, ?_⟩
  rw [hΛ.isLat.rk_covol_meet.2, ← ker_lastCoord]
  refine covol_ker_le hw (hZ.isModLat hΛ ht hw).isLat _ (norm_lastCoord_le hw) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ((mem_kannan (hΛ.pow_apply_sp ht) hw.ne').1 (hX u hu)).1

/-- Step 3: if `D` has rank less than `J` over `R_h`, the next `Z` has rank at most `2J - 1` over `R_{h+1}`. -/
public theorem Stage.rk_next_le (hh : 2 ^ (h + 1) ∣ n) (hu : u ∈ Z) (h1 : lastCoord w u = ringOne n)
    (hD : latticeRank (meet Λ Z) < J * (n / 2 ^ h)) :
    latticeRank (Z ⊓ overSubring n w (h + 1)) ≤ (2 * J - 1) * (n / 2 ^ (h + 1)) := by
  obtain ⟨⟨j, hj⟩, -⟩ := hZ.covol_meet_le hΛ ht hw hu h1
  have kernel : meet Λ (Z ⊓ overSubring n w (h + 1)) = meet Λ Z := by
    ext y
    simp [mem_meet, mem_overSubring, embInl_apply w, lastCoord_embVec hw.ne']
  have rank := ((hZ.next hΛ ht hw hh).covol_meet_le hΛ ht hw ⟨hu, mem_overSubring.2 (h1 ▸ ringOne_mem_subring)⟩ h1).2.1
  obtain ⟨m, hm⟩ := hh
  have degree_next : n / 2 ^ (h + 1) = m := Nat.div_eq_of_eq_mul_right (by positivity) hm
  have degree : n / 2 ^ h = 2 * m := Nat.div_eq_of_eq_mul_right (by positivity) (by rw [hm]; ring)
  have over_h : j ≤ J - 1 := Nat.le_sub_one_of_lt (lt_of_mul_lt_mul_right (mul_comm _ j ▸ hj ▸ hD) (Nat.zero_le _))
  have over_next : latticeRank (meet Λ Z) ≤ (2 * J - 2) * m := by
    rw [hj, degree, mul_right_comm]
    gcongr
    omega
  have J_pos : 1 ≤ J := Nat.pos_of_ne_zero fun zero => by simp [zero] at hD
  rw [rank, kernel, degree_next, show 2 * J - 1 = 2 * J - 2 + 1 by omega, add_one_mul]
  gcongr

/-- Step 3: `F ∩ z⁻¹(R_{h+1})` is the kernel on `F` of the component of `z` in the span of the `ζ^i` that lie in `R_h`
but not in `R_{h+1}`; so `covol (F ∩ z⁻¹(R_{h+1})) ≤ covol F max {1, 1/w}^n`. -/
public theorem Stage.covol_next_le (hh : 2 ^ (h + 1) ∣ n) :
    covolume (Z ⊓ overSubring n w (h + 1)) ≤ covolume Z * max 1 w⁻¹ ^ n := by
  have lZ := (hZ.isModLat hΛ ht hw).isLat
  have last (u) (hu : u ∈ Z) := (mem_subring hZ.dvd).1 (mem_overSubring.1 (hZ.isSat.le hu).2)
  let p : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun c := WithLp.toLp 2 fun j => if 2 ^ h ∣ (j : ℕ) ∧ ¬2 ^ (h + 1) ∣ (j : ℕ) then c j else 0
      map_add' _ _ := by
        ext j
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' _ _ := by ext j; simp }
  have hp (c j) : p c j = if 2 ^ h ∣ (j : ℕ) ∧ ¬2 ^ (h + 1) ∣ (j : ℕ) then c j else 0 := rfl
  have kernel : Z ⊓ (LinearMap.ker (p ∘ₗ lastCoord w)).restrictScalars ℤ = Z ⊓ overSubring n w (h + 1) :=
    Submodule.ext fun u => and_congr_right fun hu => by
      simp only [SetLike.mem_coe, mem_overSubring, mem_subring hh, (last u hu).1, true_and,
        Submodule.restrictScalars_mem, LinearMap.mem_ker, LinearMap.comp_apply, PiLp.ext_iff, hp, PiLp.zero_apply,
        ite_eq_right_iff]
      exact forall_congr' fun j => ⟨fun zero hj => by_cases (zero ⟨·, hj⟩) ((last u hu).2 j), fun zero hj => zero hj.2⟩
  rw [← kernel]
  refine covol_ker_le hw lZ _ (fun u => le_trans ?_ (norm_lastCoord_le hw u)) ?_
  · simp only [EuclideanSpace.norm_eq, LinearMap.comp_apply, hp]
    gcongr with j
    split_ifs <;> simp
  · rintro _ ⟨u, hu, rfl⟩ j
    obtain ⟨z, hz⟩ := (last u hu).1 j
    exact ⟨if 2 ^ h ∣ (j : ℕ) ∧ ¬2 ^ (h + 1) ∣ (j : ℕ) then z else 0, by simp [hp, hz]⟩

end

variable (hr : Radii J ϱ w l)
include hr

/-- Step 1: `F = Z^{≤ λ}` has the properties of `Z`. -/
public theorem Stage.below (hZ : Stage Λ ζ t ϱ w h Z) (lZ : IsDiscreteLattice Z) : Stage Λ ζ t ϱ w h (below lZ l) := by
  have hF := (hZ.isModLat hΛ ht hr.w_pos).isSubmod_below l
  refine ⟨hZ.dvd, hF.2.trans hZ.isSat, ⟨hF.1.le.trans hZ.isSat.le, hF.1.act_eq⟩, fun x hx =>
    mem_below lZ hr.l_pos (hZ.mem x hx) ?_⟩
  rw [norm_embVec_one, ← hr.sqrt_eq]
  gcongr
  exact hx.2

/-- Step 2: a sublattice `D` that is returned has `nd D ≤ v_J ϱ`. -/
public theorem Stage.nd_meet_le (hZ : Stage Λ ζ t ϱ w h Z) (hc : covolume Z ≤ l ^ latticeRank Z) (hu : u ∈ Z)
    (h1 : lastCoord w u = ringOne n)
    (hD : J * (n / 2 ^ h) ≤ latticeRank (meet Λ Z)) :
    meet Λ Z ≠ ⊥ ∧ normalizedDet (meet Λ Z) ≤ decodingRatio J * ϱ := by
  have hw := hr.w_pos
  have hm := (hZ.isModLat hΛ ht hw).pos
  have lD : IsDiscreteLattice (meet Λ Z) := hΛ.isLat.mono meet_le
  obtain ⟨⟨j, hj⟩, -⟩ := hZ.covol_meet_le hΛ ht hw hu h1
  rw [mul_comm] at hj
  have hJ : J ≤ j := le_of_mul_le_mul_right (hj ▸ hD) hm
  have capture := (hΛ.capture_tower ht hw hZ.dvd hr.l_pos hZ.isSubmod hZ.isSat (not_le_img hw hu h1) hc hj).trans
    (hr.pow_le hJ)
  have := hr.one_le
  refine ⟨lD.rk_eq_zero_iff.not.1 ((Nat.mul_pos this hm).trans_le hD).ne', ?_⟩
  exact (pow_le_pow_iff_left₀ lD.nd_pos.le (mul_pos (vJ_pos this) hr.pos).le (by omega)).1
    (le_of_mul_le_mul_right capture hw)

/-- Step 5: the near points lie in a coset of `D`, of rank `g ≤ J - 1`, and in a ball of radius `ϱ`, at mutual distances
at least `λ₁(Λ) ≥ nd_min Λ > v_J ϱ`; so there are at most `(1 + 2/v_J)^g` of them. -/
public theorem Stage.card_near_le (hZ : Stage Λ ζ t ϱ w h Z) (hu : u ∈ Z) (h1 : lastCoord w u = ringOne n)
    (hD : latticeRank (meet Λ Z) < J) (hmin : .ofReal (decodingRatio J * ϱ) < extendedMinNormalizedDet Λ) {s : Finset F}
    (hs : ∀ y ∈ s, y ∈ near Λ t ϱ) :
    (s.card : ℝ) ≤ (1 + 2 / decodingRatio J) ^ (J - 1) := by
  have hv := vJ_pos hr.one_le
  have hϱ := hr.pos
  rw [(hΛ.isLat.mono meet_le).rk_eq_finrank_linearSpan] at hD
  have coset {y : F} (hy : y ∈ s) := ((hZ.mem_near_iff hΛ ht hr.w_pos hu h1).1 (hs y hy)).1
  refine (card_le_of_separated (linearSpan (meet Λ Z)) s t hϱ.le (mul_pos hv hϱ) (fun y hy => (hs y hy).2)
    (fun y hy z hz => Submodule.subset_span ?_) fun y hy z hz e => ?_).trans ?_
  · simpa using sub_mem (coset hz) (coset hy)
  · exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 (hmin.trans_le (ndMin_le_norm
      (sub_mem (hs y hy).1 (hs z hz).1) (sub_ne_zero.2 e)))).le
  · rw [mul_div_mul_right _ _ hϱ.ne']
    exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by omega)

end QL.Euclid
