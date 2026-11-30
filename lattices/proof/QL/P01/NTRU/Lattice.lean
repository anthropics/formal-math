/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Slopes
import QL.NumberField.Cyclo.Canonical
import QL.P01.NTRU.RankTwo
import QL.P01.MLWE.Lattice
import QL.Lattice.Module.Ideals
import QL.Lattice.Euclid.Tensor
public import QLStatement.P01.Side.NTRU.Trapdoors
public import QL.Lattice.Module.Lines
public import QL.Lattice.Filtration.Polygon
import QL.Lattice.Euclid.Flag.Basic
public import QL.Algebra.Negacyclic.Product
public import QL.Algebra.Negacyclic.Mod

/-! # NTRU lattices (Definition 13.7, Corollary 13.8 and the text around them) -/

public section

namespace QL.NTRU

open Euclid MLWE

variable {n q : ℕ}

/-- PAPER. Text after Definition 13.7: `M_h` is `Λ_A` for `d = m = 1` and `A = (h)`. -/
theorem ntru_eq_qary (h : NegacyclicMod n q) : ntru h = qary !![h] := by
  ext z
  change _ ↔ reduceVector q (z ∘ Sum.inr) = Matrix.mulVec !![h] (reduceVector q (z ∘ Sum.inl))
  simp [ntru, funext_iff, reduceVector, dotProduct, mul_comm]

variable [NeZero n]

theorem lat_eq_latA (h : NegacyclicMod n q) : lat h = latA 1 !![h] := by
  rw [lat, latA, ntru_eq_qary]
  congr 1
  ext (i | i) <;> rfl

private theorem vec_mem {h : NegacyclicMod n q} {f g} (hm : pair f g ∈ ntru h) : vec f g ∈ lat h := ⟨_, hm, rfl⟩

private theorem vec_ne_zero {f g : Negacyclic ℤ n} (h0 : pair f g ≠ 0) : vec f g ≠ 0 :=
  (map_ne_zero_iff _ (embedVec_injective fun _ => one_ne_zero)).2 h0

private theorem inner_vec (f g f' g' : Negacyclic ℤ n) :
    inner ℝ (vec f g) (vec f' g') = inner ℝ (embed f) (embed f') + inner ℝ (embed g) (embed g') := by
  simp [vec, pair, PiLp.inner_apply, Fintype.sum_prod_type]

theorem vec_mul (c f g : Negacyclic ℤ n) : vec (c * f) (c * g) = embedVec 1 (c • pair f g) :=
  congrArg (embedVec 1) (funext fun | .inl _ | .inr _ => rfl)

private theorem pow_vec (f g : Negacyclic ℤ n) (i : ℕ) :
    (zetaVec _ n ^ i) (vec f g) = vec (zeta ℤ n ^ i * f) (zeta ℤ n ^ i * g) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, ih, vec_mul, vec_mul, ← embedVec_zeta_smul,
      pow_succ', mul_smul]

/-- The line of `M_h` that contains `(f, g)`. -/
@[expose]
noncomputable def line (h : NegacyclicMod n q) (f g : Negacyclic ℤ n) :
    Submodule ℤ (EuclideanSpace ℝ ((Fin 1 ⊕ Fin 1) × Fin n)) :=
  lineOf (lat h) (zetaVec _ n) (vec f g)

/-- Proof of Corollary 13.8: the Gram matrix of the vectors `ζⁱ (f, g)` is the matrix of multiplication by
`f f̄ + g ḡ`. -/
theorem gram_zeta_pow (f g : Negacyclic ℤ n) : Matrix.gram ℝ (fun i : Fin n => (zetaVec _ n ^ (i : ℕ)) (vec f g)) =
    (Negacyclic.rot (f * Negacyclic.conjugate f + g * Negacyclic.conjugate g)).map (Int.cast : ℤ → ℝ) := by
  ext i l
  have h := inner_embed ((f * Negacyclic.conjugate f + g * Negacyclic.conjugate g) * zeta ℤ n ^ (l : ℕ))
    (zeta ℤ n ^ (i : ℕ))
  rw [embed_zeta_pow, EuclideanSpace.inner_single_right] at h
  rw [Matrix.gram_apply, real_inner_comm, pow_vec, pow_vec, inner_vec, inner_embed, inner_embed, ← Int.cast_add,
    ← Pi.add_apply (Negacyclic.coefficients _), ← map_add, Matrix.map_apply, Negacyclic.rot_eq]
  refine Eq.trans ?_ (h.symm.trans (by simp))
  congr 2
  simp only [map_mul]
  ring_nf

variable {a q : ℕ} (hq : q ≠ 0) (h : NegacyclicMod (2 ^ a) q) {f g : Negacyclic ℤ (2 ^ a)}

include hq in
theorem isModLat_lat : IsModLat (2 ^ a) 2 (lat h) (zetaVec _ (2 ^ a)) :=
  lat_eq_latA h ▸ isModLat_latA (d := 1) (m := 1) hq one_ne_zero _

/-- PAPER. Text after Definition 13.7: `nd M_h = √q`. -/
theorem nd_lat (hq : q ≠ 0) (h : NegacyclicMod (2 ^ a) q) : normalizedDet (lat h) = √q := by
  rw [lat_eq_latA, nd_latA two_ne_zero hq one_pos, lamq, Real.one_rpow, one_mul, Real.sqrt_eq_rpow]
  norm_num

private theorem isModLat_top : IsModLat (2 ^ a) 2 (modLat 1 (⊤ : Submodule _ (Fin 1 ⊕ Fin 1 → Negacyclic ℤ (2 ^ a))))
    (zetaVec _ (2 ^ a)) := isModLat_modLat (ι := Fin 1 ⊕ Fin 1) (M := ⊤) (fun _ => one_ne_zero) (by simp)

private theorem nd_cyc_pow (h0 : pair f g ≠ 0) : normalizedDet (cyc (zetaVec _ (2 ^ a)) (vec f g)) ^ (2 * 2 ^ a) =
    ((Algebra.norm ℤ (f * Negacyclic.conjugate f + g * Negacyclic.conjugate g) : ℤ) : ℝ) ∧
      0 < normalizedDet (cyc (zetaVec _ (2 ^ a)) (vec f g)) := by
  have h := isModLat_top (a := a)
  have hx : vec f g ∈ modLat 1 ⊤ := ⟨_, trivial, rfl⟩
  have hc := h.isLat.mono (h.isSubmod_cyc hx).le
  have hr := h.rk_cyc hx (vec_ne_zero h0)
  have basis := isBasis_of_spannedLattice_eq hc (cyc_eq_span h.pos (h.pow_apply _ hx)).symm
    (hr.trans (Fintype.card_fin _).symm)
  refine ⟨?_, hc.nd_pos⟩
  rw [Negacyclic.norm_eq_det_rot, Int.cast_det, ← gram_zeta_pow, ← basis.covol_sq, ← hc.nd_pow, hr, ← pow_mul, mul_comm]

/-- PAPER. Proof of Corollary 13.8: `nd (R z) = Nm(f f̄ + g ḡ)^(1/(2n))` for `z = (f, g)`. -/
theorem nd_cyc_vec (h0 : pair f g ≠ 0) : normalizedDet (cyc (zetaVec _ (2 ^ a)) (vec f g)) =
    ((Algebra.norm ℤ (f * Negacyclic.conjugate f + g * Negacyclic.conjugate g) : ℤ) : ℝ) ^ (1 /
      (2 * (2 ^ a : ℕ)) : ℝ) := by
  rw [← (nd_cyc_pow h0).1, one_div, ← Nat.cast_two (R := ℝ), ← Nat.cast_mul,
    Real.pow_rpow_inv_natCast (nd_cyc_pow h0).2.le (by positivity)]

/-- The geometric mean is the square of `Nm^(1/(2n))`. -/
private theorem rpow_lt_iff (h0 : pair f g ≠ 0) :
    ((Algebra.norm ℤ (f * Negacyclic.conjugate f + g * Negacyclic.conjugate g) : ℤ) : ℝ) ^ (1 / (2 * (2 ^ a : ℕ)) : ℝ) <
      √q ↔
      ((Algebra.norm ℤ (f * Negacyclic.conjugate f + g * Negacyclic.conjugate g) : ℤ) : ℝ) ^ (1 / (2 ^ a : ℕ) : ℝ) <
        q := by
  have nonneg : (0 : ℝ) ≤ (Algebra.norm ℤ (f * Negacyclic.conjugate f + g * Negacyclic.conjugate g) : ℤ) :=
    (nd_cyc_pow h0).1 ▸ pow_nonneg (nd_cyc_pow h0).2.le _
  rw [Real.lt_sqrt (Real.rpow_nonneg nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul nonneg]
  congr! 2
  field_simp
  norm_num

/-- PAPER. Corollary 13.8: `Nm` is the product of the images under the `n` embeddings of `K` into `ℂ`. -/
theorem norm_eq_prod (x : Negacyclic ℤ (2 ^ a)) :
    ((Algebra.norm ℤ x : ℤ) : ℂ) = ∏ᶠ σ : Negacyclic ℚ (2 ^ a) →+* ℂ, σ (Negacyclic.toRat x) := by
  rw [← finprod_eq_of_bijective _ bijective_cycEmb fun _ => rfl, finprod_eq_prod_of_fintype]
  refine (norm_eq_prod_cycEmb x).trans (Finset.prod_congr rfl fun j _ => ?_)
  simp [Negacyclic.eval_eq, Rat.smul_def (K := ℂ)]

variable {h} (hm : pair f g ∈ ntru h) (h0 : pair f g ≠ 0)
include hq hm h0

/-- `line h f g` is the only line of `M_h` that contains `(f, g)`. -/
theorem eq_line_iff {L} : L = line h f g ↔ IsLine (2 ^ a) (zetaVec _ (2 ^ a)) L (lat h) ∧ vec f g ∈ L :=
  have H := isModLat_lat hq h
  ⟨fun e => e ▸ ⟨H.isLine_lineOf (vec_mem hm) (vec_ne_zero h0), H.mem_lineOf_self (vec_mem hm)⟩,
    fun ⟨h₁, h₂⟩ => H.eq_lineOf h₁ h₂ (vec_ne_zero h0)⟩

omit hq hm h0 in
/-- PAPER. Text after Theorem D: if a line `L` of an NTRU lattice has `nd L < √q`, it is the line that the algorithm of
Theorem D (b) computes. -/
theorem isTheLine_of_nd_lt (hq : q ≠ 0) {L} (hL : IsLine (2 ^ a) (zetaVec _ (2 ^ a)) L (lat h))
    (lt : normalizedDet L < √q) :
    IsDenseLine (2 ^ a) (zetaVec _ (2 ^ a)) L (lat h) ∧
      ModuleLattices.IsTheLine (2 ^ a) (zetaVec _ (2 ^ a)) L (lat h) :=
  have dense : IsDenseLine _ _ L (lat h) := ⟨hL, nd_lat hq h ▸ lt⟩
  ⟨dense, (isModLat_lat hq h).isTheLine dense⟩

/-- The same for the line that contains `(f, g)`. -/
theorem isDenseLine_of_nd_lt (lt : normalizedDet (line h f g) < √q) :
    IsDenseLine (2 ^ a) (zetaVec _ (2 ^ a)) (line h f g) (lat h) :=
  (isTheLine_of_nd_lt hq ((eq_line_iff hq hm h0).1 rfl).1 lt).1

/-- Proof of Corollary 13.8, the display: `nd L ≤ nd (R z) = Nm(f f̄ + g ḡ)^(1/(2n)) < √q`. -/
theorem isDenseLine_line
    (lt : ((Algebra.norm ℤ (f * Negacyclic.conjugate f + g * Negacyclic.conjugate g) : ℤ) : ℝ) ^ (1 / (2 ^ a : ℕ) : ℝ) <
      q) :
    IsDenseLine (2 ^ a) (zetaVec _ (2 ^ a)) (line h f g) (lat h) :=
  isDenseLine_of_nd_lt hq hm h0 <| calc
    normalizedDet (line h f g) ≤ normalizedDet (cyc (zetaVec _ (2 ^ a)) (vec f g)) :=
      (isModLat_lat hq h).nd_lineOf_le (vec_mem hm)
    _ = ((Algebra.norm ℤ (f * Negacyclic.conjugate f + g * Negacyclic.conjugate g) : ℤ) : ℝ) ^ (1 /
      (2 * (2 ^ a : ℕ)) : ℝ) :=
      nd_cyc_vec h0
    _ < √q := (rpow_lt_iff h0).2 lt

/-- Corollary 13.8; `Nm` is the product of the images under the embeddings by `norm_eq_prod`. -/
theorem terms_lat
    (lt : ((Algebra.norm ℤ (f * Negacyclic.conjugate f + g * Negacyclic.conjugate g) : ℤ) : ℝ) ^ (1 / (2 ^ a : ℕ) : ℝ) <
      q) :
    terms (isModLat_lat hq h).isLat = [⊥, line h f g, lat h] ∧ ⊥ < line h f g ∧ line h f g < lat h := by
  have hL := isDenseLine_line hq hm h0 lt
  refine ⟨(isModLat_lat hq h).terms_eq_of_denseLine hL, bot_lt_iff_ne_bot.2 fun e => vec_ne_zero h0 ?_,
    hL.le.lt_of_ne fun e => hL.nd_lt.ne (congrArg normalizedDet e)⟩
  simpa [e] using ((eq_line_iff hq hm h0).1 rfl).2

omit hq hm h0 in
/-- PAPER. Text after Corollary 13.8: its hypothesis holds if `‖(f, g)‖ < √q`, as `nd (R z) ≤ ‖z‖`. -/
theorem norm_rpow_lt (h0 : pair f g ≠ 0) (lt : ‖vec f g‖ < √q) :
    ((Algebra.norm ℤ (f * Negacyclic.conjugate f + g * Negacyclic.conjugate g) : ℤ) : ℝ) ^ (1 / (2 ^ a : ℕ) : ℝ) <
      q := by
  rw [← rpow_lt_iff h0, ← nd_cyc_vec h0]
  exact (isModLat_top.nd_cyc_le ⟨_, trivial, rfl⟩ (vec_ne_zero h0)).trans_lt lt

omit hm h0

/-- For `γ > √2` a trapdoor has `‖(f, g)‖ < √q`. -/
theorem IsTrapdoor.norm_lt {γ : ℝ} (ht : IsTrapdoor γ h f g) (hγ : √2 < γ) : ‖vec f g‖ < √q := by
  have hq' : (0 : ℝ) < q := by positivity
  have one_le : (1 : ℝ) ≤ √(2 ^ a : ℕ) := Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_two_pow)
  have half {x : ℝ} (hx : 0 ≤ x) (h : √(2 ^ a : ℕ) * x ≤ √q / γ) : x ^ 2 < q / 2 := by
    have lt := ((le_mul_of_one_le_left hx one_le).trans h).trans_lt
      (div_lt_div_of_pos_left (by positivity) (by positivity) hγ)
    rwa [← Real.sqrt_div hq'.le, Real.lt_sqrt hx] at lt
  refine Real.lt_sqrt_of_sq_lt ?_
  rw [← real_inner_self_eq_norm_sq, inner_vec, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  linarith [half (norm_nonneg _) ht.left, half (norm_nonneg _) ht.right]

/-- For `γ > √2` a trapdoor has `f ≠ 0`. -/
theorem IsTrapdoor.left_ne_zero {γ : ℝ} (ht : IsTrapdoor γ h f g) (hγ : √2 < γ) : f ≠ 0 := by
  rintro rfl
  have hg : Negacyclic.reduceCoefficients q g = 0 := by simpa [ntru, pair] using ht.mem
  have small (j) : |g.coefficients j| < q := by
    have lt := ((PiLp.norm_apply_le _ (.inr 0, j)).trans_lt (ht.norm_lt hq hγ)).trans_le
      (Real.sqrt_le_self_iff.2 (.inr (by exact_mod_cast hq.bot_lt)))
    simp only [vec, pair, embedVec_apply, Pi.one_apply, Sum.elim_inr, one_mul, Real.norm_eq_abs] at lt
    exact_mod_cast lt
  obtain rfl : g = 0 :=
    Negacyclic.coefficients_eq_zero.1
      (funext fun j => Int.eq_zero_of_abs_lt_dvd ((Negacyclic.reduce_eq_zero_iff g).1 hg j) (small j))
  exact ht.ne_zero (by ext (i | i) <;> rfl)

/-- For `γ > √2` all trapdoors lie in one line, the line `L` of the text after Corollary 13.8. -/
theorem IsTrapdoor.line_eq {γ : ℝ} {f' g'} (ht : IsTrapdoor γ h f g) (ht' : IsTrapdoor γ h f' g') (hγ : √2 < γ) :
    line h f' g' = line h f g :=
  (isModLat_lat hq h).denseLine_unique
    (isDenseLine_line hq ht.mem ht.ne_zero (norm_rpow_lt ht.ne_zero (ht.norm_lt hq hγ)))
    (isDenseLine_line hq ht'.mem ht'.ne_zero (norm_rpow_lt ht'.ne_zero (ht'.norm_lt hq hγ)))

end QL.NTRU
