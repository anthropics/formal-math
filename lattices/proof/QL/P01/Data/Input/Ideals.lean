/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Data.Input.Bits
public import QL.Algo.Field.Near
public import QL.Data.Algebra.RealSubfield
public import QLStatement.P01.Lemmas.AppendixC.Bits
import QL.LinAlg.Hermite.Entries

/-! # The encoding of fractional ideals (Definition C.2) and their height

An ideal `𝔞` has few bits if `d 𝔞 ⊆ 𝓞` for a small `d` such that `d 𝔞` has a small norm (proof of Lemma C.8 (a)). -/

public section

namespace QL

open Matrix Finset Module
open FractionalIdeal (absNorm spanSingleton)

variable {k d e a b n : ℕ} {𝔞 𝔟 : FractionalIdealOf (EN k)}

/-- Definition C.2, ideals: the number `d`. -/
theorem isLeast_idealDen (𝔞 : FractionalIdealOf (EN k)) :
    IsLeast {d : ℕ | 1 ≤ d ∧ ∀ x ∈ 𝔞, IsIntegral ℤ (d * x)} (idealDen 𝔞) := by
  have e (d : ℕ) (x : EN k) : IsIntegral ℤ (d * x) ↔ ∀ j, ∃ z : ℤ, d * qcoord x j = z := by
    simp only [isIntegral_iff_coord, coord_natCast_mul]; rfl
  have h := NumberFields.fg_grp 𝔞
  exact ⟨⟨zDen_pos h, fun x hx => (e ..).2 ((zDen_spec h).2 x hx)⟩,
    fun d hd => Nat.le_of_dvd hd.1 (zDen_dvd h fun x hx => (e ..).1 (hd.2 x hx))⟩

@[sign] theorem idealDen_pos (𝔞 : FractionalIdealOf (EN k)) : 0 < idealDen 𝔞 := (isLeast_idealDen 𝔞).1.1

private theorem coord_zDiv (d : ℕ) (z) : coord (zDiv (EN k) d z) = fun j => (z j : ℚ) / d :=
  (qcoord_eq_coord _).symm.trans ((qcoord.apply_symm_apply _).trans (funext fun _ => inv_mul_eq_div ..))

/-- Definition C.2, ideals: the rows of `idealHNF 𝔞` are the coordinates of a `ℤ`-basis of `d 𝔞` in Hermite normal form,
and `idealBasis 𝔞` is this basis divided by `d`. -/
theorem idealHNF_spec (𝔞 : FractionalIdealOf (EN k)) : IsHNF (idealHNF 𝔞) ∧
    (∀ z, z ∈ rowSpan (idealHNF 𝔞) ↔ ∃ x ∈ 𝔞, ∀ j, coord ((idealDen 𝔞 : EN k) * x) j = z j) ∧
    ∀ i j, coord (idealBasis 𝔞 i) j = (idealHNF 𝔞 i j : ℚ) / idealDen 𝔞 := by
  have h := hnfBasis_spec (finrank_zInt (NumberFields.fg_grp 𝔞))
  have hd : (idealDen 𝔞 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (idealDen_pos 𝔞).ne'
  refine ⟨h.1, fun z => (SetLike.ext_iff.1 h.2 z).trans ⟨fun hz => ⟨_, hz, fun j => ?_⟩, fun ⟨x, hx, hz⟩ => ?_⟩,
    fun i => congrFun (coord_zDiv _ _)⟩
  · exact (coord_natCast_mul ..).trans (by rw [coord_zDiv]; exact mul_div_cancel₀ _ hd)
  · obtain rfl : x = zDiv (EN k) (idealDen 𝔞) z := coord_injective (funext fun j => by
      rw [coord_zDiv, eq_div_iff hd, mul_comm, ← hz, coord_natCast_mul])
    exact hx

/-- PAPER. (Canonical encoding) (after Definition C.2), for an ideal: the numbers that encode it are determined by the
ideal. For a matrix over `E` there is nothing to prove: `bits` is a function of the matrix. -/
theorem bits_ideal_eq {H : Matrix (Fin n) (Fin (2 ^ k)) ℤ}
    (hd : IsLeast {d : ℕ | 1 ≤ d ∧ ∀ x ∈ 𝔞, IsIntegral ℤ (d * x)} d) (hH : IsHNF H)
    (e : ∀ z, z ∈ rowSpan H ↔ ∃ x ∈ 𝔞, ∀ j, coord ((d : EN k) * x) j = z j) : bits (d, H) = bits 𝔞 := by
  obtain rfl := hd.unique (isLeast_idealDen 𝔞)
  have h := idealHNF_spec 𝔞
  have e' : rowSpan H = rowSpan (idealHNF 𝔞) := Submodule.ext fun z => (e z).trans (h.2.1 z).symm
  obtain rfl : n = _ := by rw [← hH.finrank_rowSpan, e', h.1.finrank_rowSpan]
  rw [hH.eq_of_rowSpan_eq h.1 e']; rfl

theorem zrk_ideal_eq (h : 𝔞 ≠ 0) : zrk (𝔞 : Submodule (ON k) (EN k)) = 2 ^ k := (zrk_ideal h).trans (finrank_EN k)

theorem ne_zero_of_idealBasis (i : Fin (zrk (𝔞 : Submodule (ON k) (EN k)))) : 𝔞 ≠ 0 := fun e =>
  (isBasis_zBasis (NumberFields.fg_grp 𝔞)).indep.ne_zero i
    ((FractionalIdeal.mem_zero_iff _).1 (e.le ((isBasis_zBasis (NumberFields.fg_grp 𝔞)).mem i)))

theorem zrk_ideal_le (𝔞 : FractionalIdealOf (EN k)) : zrk (𝔞 : Submodule (ON k) (EN k)) ≤ 2 ^ k :=
  (Nat.eq_zero_or_pos _).elim (·.le.trans (Nat.zero_le _)) fun h => (zrk_ideal_eq (ne_zero_of_idealBasis ⟨0, h⟩)).le

/-! ## The ideal `d 𝔞` and its norm -/

/-- The ideal `d 𝔞`. -/
@[expose]
noncomputable def idealScale (d : ℕ) (𝔞 : FractionalIdealOf (EN k)) : FractionalIdealOf (EN k) :=
  spanSingleton _ (d : EN k) * 𝔞

theorem idealScale_le_one_iff : idealScale d 𝔞 ≤ 1 ↔ ∀ x ∈ 𝔞, IsIntegral ℤ (d * x) := by
  simp only [idealScale, FractionalIdeal.spanSingleton_mul_le_iff, isIntegral_iff_mem_one]

theorem idealScale_mul : idealScale (d * e) (𝔞 * 𝔟) = idealScale d 𝔞 * idealScale e 𝔟 := by
  rw [idealScale, Nat.cast_mul, ← FractionalIdeal.spanSingleton_mul_spanSingleton, mul_mul_mul_comm, idealScale,
    idealScale]

theorem absNorm_idealScale (d : ℕ) (𝔞 : FractionalIdealOf (EN k)) :
    absNorm (idealScale d 𝔞) = d ^ 2 ^ k * absNorm 𝔞 := by
  rw [idealScale, map_mul, FractionalIdeal.absNorm_span_singleton, ← map_natCast (algebraMap ℚ (EN k)),
    Algebra.norm_algebraMap, finrank_EN]
  simp

/-- The least integer `d' ≥ 1` with `d' 𝔞 ⊆ 𝓞` divides every `d` with `d 𝔞 ⊆ 𝓞`. -/
theorem idealDen_dvd (h : idealScale d 𝔞 ≤ 1) : idealDen 𝔞 ∣ d :=
  zDen_dvd (NumberFields.fg_grp 𝔞) fun x hx j =>
    (coord_natCast_mul d x j ▸ isIntegral_iff_coord.1 (idealScale_le_one_iff.1 h x hx) j :)

section
variable (h : 𝔞 ≠ 0)
include h

/-- The HNF basis as a square matrix. -/
@[expose] noncomputable def squareHNF : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ :=
  (idealHNF 𝔞).submatrix (finCongr (zrk_ideal_eq h).symm) id

theorem absNorm_eq_det : absNorm (idealScale (idealDen 𝔞) 𝔞) = |(squareHNF h).det| := by
  have fg := NumberFields.fg_grp 𝔞
  have hd : (idealDen 𝔞 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (idealDen_pos 𝔞).ne'
  have e : (thetaInt k).localizationLocalization ℚ (nonZeroDivisors ℤ) (EN k) = thetaBasis k :=
    Basis.eq_of_apply_eq fun j => by simp
  have b := FractionalIdeal.abs_det_basis_change (thetaInt k) 𝔞
    ((isBasis_zgen fg).toBasis.reindex (finCongr (zrk_ideal_eq h)))
  rw [absNorm_idealScale, ← b, e, Basis.det_apply, ← abs_of_nonneg (a := (idealDen 𝔞 : ℚ) ^ 2 ^ k) (by positivity),
    ← abs_mul, Int.cast_abs, Int.cast_det, ← det_transpose (Matrix.map _ _)]
  refine congrArg _ (((det_smul _ _).trans (by rw [Fintype.card_fin])).symm.trans (congrArg det ?_))
  ext j i
  have := (idealHNF_spec 𝔞).2.2 (i.cast (zrk_ideal_eq h).symm) j
  rw [eq_div_iff hd, mul_comm] at this
  refine .trans (congrArg (_ * (thetaBasis k).repr · j) ?_) this
  exact (congrArg _ (Basis.reindex_apply ..)).trans ((isBasis_zgen fg).coe_toBasis _)

/-- The Gram determinant of the sublattice `d 𝔞` of `𝓞 = ℤ^N` is the square of the norm of `d 𝔞`. -/
theorem det_idealHNF : ((idealHNF 𝔞 * (idealHNF 𝔞)ᵀ).det : ℚ) = absNorm (idealScale (idealDen 𝔞) 𝔞) ^ 2 := by
  rw [absNorm_eq_det h, ← det_submatrix_equiv_self (finCongr (zrk_ideal_eq h).symm)]
  exact_mod_cast ((det_mul (squareHNF h) (squareHNF h)ᵀ).trans (by rw [det_transpose, sq_abs, sq]))

/-- (a) of C.1 for the HNF basis in the encoding of an ideal. -/
theorem abs_idealHNF_le (i j) : (|idealHNF 𝔞 i j| : ℚ) ≤ 2 ^ k * absNorm (idealScale (idealDen 𝔞) 𝔞) ^ 2 := by
  rw [← det_idealHNF h]
  have := (idealHNF_spec 𝔞).1.abs_apply_le i j
  rw [show ((zrk (𝔞 : Submodule (ON k) (EN k)) : ℕ) : ℤ) = 2 ^ k by simp [zrk_ideal_eq h]] at this
  exact_mod_cast this

end

/-- The norm of `d 𝔞` is at most `2^b` for the bit length `b` of the HNF basis, as the product of its pivots. -/
private theorem absNorm_idealScale_le_hnf (𝔞 : FractionalIdealOf (EN k)) :
    absNorm (idealScale (idealDen 𝔞) 𝔞) ≤ 2 ^ bits (idealHNF 𝔞) := by
  have key {r n} (e : r = n) {T : Matrix (Fin r) (Fin n) ℤ} (h : IsHNF T) :
      ((|(T.submatrix (finCongr e.symm) id).det| : ℤ) : ℚ) ≤ 2 ^ bits T := by
    subst e
    rw [show T.submatrix (finCongr rfl) id = T from rfl, h.det_eq_prod, Int.cast_abs, Int.cast_prod, abs_prod]
    refine (prod_le_prod₀ (g := fun i => 2 ^ bits (T i)) (fun _ _ => abs_nonneg _) fun i _ => ?_).trans_eq
      (prod_pow_eq_pow_sum ..)
    exact (abs_lt_two_pow_bits _).le.trans
      (pow_le_pow_right₀ one_le_two ((Nat.sub_le ..).trans (bits_apply_le (T i) i)))
  obtain rfl | h := eq_or_ne 𝔞 0
  · simp [idealScale]
  exact (absNorm_eq_det h).trans_le (key (zrk_ideal_eq h) (idealHNF_spec 𝔞).1)

/-- The norm of `d 𝔞` is at most `2^(bits 𝔞)`. -/
theorem absNorm_idealScale_le (𝔞 : FractionalIdealOf (EN k)) : absNorm (idealScale (idealDen 𝔞) 𝔞) ≤ 2 ^ bits 𝔞 :=
  (absNorm_idealScale_le_hnf 𝔞).trans (pow_le_pow_right₀ one_le_two (Nat.le_add_left ..))

/-! ## The height -/

/-- There is `d ≤ 2^b` with `d 𝔞 ⊆ 𝓞` and `Nm(d 𝔞) ≤ 2^b`. -/
@[expose] def IdealHt (b : ℕ) (𝔞 : FractionalIdealOf (EN k)) : Prop :=
  ∃ d, 0 < d ∧ d ≤ 2 ^ b ∧ idealScale d 𝔞 ≤ 1 ∧ absNorm (idealScale d 𝔞) ≤ 2 ^ b

namespace IdealHt

theorem of_bits (𝔞 : FractionalIdealOf (EN k)) : IdealHt (bits 𝔞) 𝔞 :=
  ⟨_, idealDen_pos 𝔞, (Nat.size_le.1 (by rw [bits_ideal, bits_nat]; omega)).le,
    idealScale_le_one_iff.2 (isLeast_idealDen 𝔞).1.2, absNorm_idealScale_le 𝔞⟩

theorem mono (h : IdealHt a 𝔞) (le : a ≤ b) : IdealHt b 𝔞 :=
  have ⟨d, pos, hd, int, norm⟩ := h
  ⟨d, pos, hd.trans (Nat.pow_le_pow_right two_pos le), int, norm.trans (pow_le_pow_right₀ one_le_two le)⟩

theorem one : IdealHt 0 (1 : FractionalIdealOf (EN k)) :=
  ⟨1, one_pos, le_rfl, by simp [idealScale], by simp [idealScale]⟩

/-- Proof of C.8 (a), last sentence: denominators and norms multiply. -/
theorem mul (h : IdealHt a 𝔞) (h' : IdealHt b 𝔟) : IdealHt (a + b) (𝔞 * 𝔟) := by
  obtain ⟨d, pos, hd, int, norm⟩ := h
  obtain ⟨e, pos', he, int', norm'⟩ := h'
  refine ⟨d * e, mul_pos pos pos', pow_add 2 a b ▸ Nat.mul_le_mul hd he, idealScale_mul ▸ mul_le_one' int int', ?_⟩
  rw [idealScale_mul, map_mul, pow_add]
  exact mul_le_mul norm norm' (FractionalIdeal.absNorm_nonneg _) (by positivity)

theorem list_prod (u : List (FractionalIdealOf (EN k))) : IdealHt (bits u) u.prod := by
  induction u with
  | nil => exact one
  | cons 𝔞 u ih => exact (of_bits 𝔞).mul ih

/-- Proof of C.8 (a), last sentence: the least `d'` divides `d`, so `Nm(d' 𝔞) ≤ Nm(d 𝔞)`, and C.1 (a) applies. -/
theorem le (h : IdealHt b 𝔞) : idealDen 𝔞 ≤ 2 ^ b ∧ ∀ i j, |idealHNF 𝔞 i j| ≤ 2 ^ (k + 2 * b) := by
  obtain ⟨d, pos, hd, int, norm⟩ := h
  have le := Nat.le_of_dvd pos (idealDen_dvd int)
  have norm' : absNorm (idealScale (idealDen 𝔞) 𝔞) ≤ 2 ^ b := by
    refine le_trans ?_ norm
    rw [absNorm_idealScale, absNorm_idealScale]
    gcongr
    exact FractionalIdeal.absNorm_nonneg _
  refine ⟨le.trans hd, fun i j => (Int.cast_le (R := ℚ)).1 ?_⟩
  push_cast
  rw [pow_add, pow_mul']
  refine (abs_idealHNF_le (ne_zero_of_idealBasis i) i j).trans ?_
  gcongr
  exact FractionalIdeal.absNorm_nonneg _

theorem bits_le (h : IdealHt b 𝔞) : bits 𝔞 ≤ b + 2 + 2 ^ k * (2 ^ k * (k + 2 * b + 2)) := by
  refine add_le_add (bits_int_le (z := idealDen 𝔞) (by exact_mod_cast h.le.1))
    ((bits_fun_le fun i => bits_fun_le fun j => bits_int_le (h.le.2 i j)).trans ?_)
  simpa using zrk_ideal_le 𝔞

end IdealHt

/-- If `𝔞 ≠ 0`, there is `q ≤ 2^(bits 𝔞)` with `q 𝔞 ⊆ 𝓞` and `q 𝓞 ⊆ 𝔞`: the norm of the integral ideal `d 𝔞` lies in
`d 𝔞`, hence in `𝔞`. -/
theorem near_bits (𝔞 : FractionalIdealOf (EN k)) : NumberFields.Near (bits 𝔞) 𝔞 := by
  have up := (isLeast_idealDen 𝔞).1.2
  obtain ⟨I, hI⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 (idealScale_le_one_iff.2 up)
  have norm_le : Ideal.absNorm I ≤ 2 ^ bits (idealHNF 𝔞) := by
    have norm := absNorm_idealScale_le_hnf 𝔞
    rw [← hI, FractionalIdeal.coeIdeal_absNorm] at norm
    exact_mod_cast norm
  obtain rfl | h0 := eq_or_ne 𝔞 0
  · exact .inl rfl
  have I_ne : I ≠ ⊥ := FractionalIdeal.coeIdeal_ne_zero.1 (hI.trans_ne <| mul_ne_zero
    (FractionalIdeal.spanSingleton_ne_zero_iff.2 (Nat.cast_ne_zero.2 (idealDen_pos 𝔞).ne')) h0)
  have mem : (Ideal.absNorm I : EN k) ∈ idealScale (idealDen 𝔞) 𝔞 :=
    hI ▸ (FractionalIdeal.mem_coeIdeal _).2 ⟨_, Ideal.absNorm_mem I, map_natCast ..⟩
  obtain ⟨x, hx, e⟩ := FractionalIdeal.mem_singleton_mul.1 mem
  refine (NumberFields.Near.of_mem (a := bits (idealDen 𝔞)) ⟨idealDen_pos 𝔞,
    (Nat.size_le.1 (by rw [bits_nat]; omega)).le⟩
    ⟨Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 I_ne), norm_le⟩ up fun _ => ?_).of_le (add_comm ..).le
  rw [e, ← nsmul_eq_mul]
  exact nsmul_mem (S := NumberFields.grp 𝔞) hx _

end QL
