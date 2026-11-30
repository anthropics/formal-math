/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Decode.Correct
public import QL.Algo.Lattice.Given.Enc
public import QL.Algo.Lattice.Rat.Reduce
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.LinAlg.Positive.Factor
import QL.Algo.Lattice.Given.Sizes
import QL.P01.Decode.Lattice.VJ
import QL.Num.Logs.Basic
import QL.Comb.List.Split
import QL.Poly.Tactic.Reuse.Keep

/-! # Theorem 11.14(b): the families that are examined, bit lengths, the instructions 1 to 5 -/

public section

namespace QL

open Matrix Module Euclid

/-! ## Step 4: the number of families of coordinates that are examined -/

section
open Finset

/-- The integers in an interval of length `2 √ρ`. -/
theorem length_intsNear_le_sqrt (c ρ : ℚ) : ((intsNear c ρ).length : ℝ) ≤ 1 + 2 * √ρ := by
  have : (intsNear c ρ).toFinset ⊆ Icc ⌈(c : ℝ) - √ρ⌉ ⌊(c : ℝ) + √ρ⌋ := fun k hk => by
    have h := abs_le.1 (Real.abs_le_sqrt (x := k - c) (y := ρ)
      (by exact_mod_cast mem_intsNear.1 (List.mem_toFinset.1 hk)))
    rw [mem_Icc, Int.ceil_le, Int.le_floor]
    constructor <;> linarith [h.1, h.2]
  rw [← List.toFinset_card_of_nodup (nodup_intsNear ..)]
  refine (Nat.cast_le.2 (card_le_card this)).trans ?_
  rw [Int.card_Icc, ← Int.cast_natCast, Int.ofNat_toNat, Int.cast_max]
  push_cast
  exact max_le (by linarith [Int.floor_le ((c : ℝ) + √ρ), Int.le_ceil ((c : ℝ) - √ρ)]) (by positivity)

theorem length_gsPart_le_prod {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (t : Fin n → ℚ) (R : ℚ) {k : ℕ} (hk : k ≤ n) :
    ((gsPart G t R k).length : ℝ) ≤ ∏ i : Fin n with k ≤ i.1, (1 + 2 * √(R / gsSq G i : ℚ)) := by
  induction hk using Nat.decreasingInduction with
  | self => simp [gsPart_top, filter_false_of_mem fun (i : Fin n) _ => i.2.not_ge]
  | of_succ k hk ih =>
    lift k to Fin n using hk
    have e : univ.filter (fun i : Fin n => k.1 ≤ i.1) = insert k (univ.filter fun i => k.1 + 1 ≤ i.1) := by
      ext i
      simp [Fin.ext_iff]
      omega
    rw [gsPart_eq, gsStep, List.length_flatMap, e, prod_insert (by simp), Nat.cast_list_sum, List.map_map]
    refine (List.sum_le_length_nsmul _ (1 + 2 * √(R / gsSq G k : ℚ)) ?_).trans ?_
    · simp only [List.mem_map, Function.comp, List.length_map]
      rintro _ ⟨z, -, rfl⟩
      exact length_intsNear_le_sqrt ..
    · rw [List.length_map, nsmul_eq_mul, mul_comm]
      gcongr

theorem prod_one_add_two_rpow_le (g : ℕ) :
    ∏ i ∈ Icc 1 g, (1 + 2 ^ ((i + 1) / 2 : ℝ) : ℝ) ≤ 2 ^ (g * (g + 7) / 4 : ℝ) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [prod_Icc_succ_top (by omega)]
    exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans (by logs)

private theorem mul_two_rpow_le (g : ℕ) : (g * 2 ^ (g * (g + 7) / 4 : ℝ) : ℝ) ≤ 2 ^ (g * (g + 3)) := by logs

/-- Proof of Theorem 11.14, Step 4: in instruction 7, where `D` has rank `g ≤ J - 1` and `‖b₁‖ > ϱ`, at most
`g ∏_{i ≤ g} (1 + 2^((i+1)/2)) ≤ g 2^(g(g+7)/4) ≤ 2^((J+1)²)` families of coordinates with indices `i, …, g`,
`1 ≤ i ≤ g`, are examined. -/
theorem sum_length_gsPart_le {r g J : ℕ} {G : Matrix (Fin r) (Fin r) ℚ} (hG : G.PosDef) {D : Submodule ℤ (Fin r → ℤ)}
    (hg : finrank ℤ D = g) (hJ : g ≤ J - 1) (h1 : 1 ≤ J) {R : ℚ}
    (h : R < quad G fun i => (firstRow (reducedBasis G D) i : ℚ)) (c : Fin (finrank ℤ D) → ℚ) :
    (∑ i ∈ range g, (gsPart (rowsGram G (reducedBasis G D)) c R i).length : ℕ) ≤
        (g * ∏ i ∈ Icc 1 g, (1 + 2 ^ ((i + 1) / 2 : ℝ)) : ℝ) ∧
      (g * ∏ i ∈ Icc 1 g, (1 + 2 ^ ((i + 1) / 2 : ℝ)) : ℝ) ≤ g * 2 ^ (g * (g + 7) / 4 : ℝ) ∧
      (g * 2 ^ (g * (g + 7) / 4 : ℝ) : ℝ) ≤ 2 ^ (J + 1) ^ 2 := by
  subst hg
  refine ⟨?_, by gcongr; exact prod_one_add_two_rpow_le _, ?_⟩
  · have pos := gsSq_pos ((isGram_vecsOf hG).rows (reducedBasis_spec hG D).1).posDef
    rw [Nat.cast_sum, ← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, add_tsub_cancel_right, prod_range]
    refine (sum_le_card_nsmul _ _ _ fun k hk => ?_).trans_eq (by rw [card_range, nsmul_eq_mul])
    refine (length_gsPart_le_prod _ c R (mem_range.1 hk).le).trans ((prod_le_prod_of_subset_of_one_le₀
      (filter_subset ..) (fun _ _ => by positivity) fun _ _ _ => le_add_of_nonneg_right (by positivity)).trans
      (prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_))
    have : ((R / gsSq (rowsGram G (reducedBasis G D)) i : ℚ) : ℝ) ≤ 2 ^ (i : ℕ) := by
      exact_mod_cast (div_le_iff₀ (pos i)).2 (lt_two_pow_mul_gsSq hG D h i).le
    gcongr
    logs
  · exact (mul_two_rpow_le _).trans (pow_le_pow_right₀ one_le_two (by nlinarith [show finrank ℤ D + 1 ≤ J by omega]))

/-- The families with indices `k + 1, …, g` are among those that are counted in Step 4. -/
theorem length_gsPart_le_families {r J : ℕ} {G : Matrix (Fin r) (Fin r) ℚ} (hG : G.PosDef)
    {D : Submodule ℤ (Fin r → ℤ)} (hJ : finrank ℤ D < J) {R : ℚ}
    (h : R < quad G fun i => (firstRow (reducedBasis G D) i : ℚ)) (c : Fin (finrank ℤ D) → ℚ) {k : ℕ}
    (hk : k ≤ finrank ℤ D) :
    (gsPart (rowsGram G (reducedBasis G D)) c R k).length ≤ 2 ^ (finrank ℤ D * (finrank ℤ D + 3)) := by
  obtain rfl | hk := hk.eq_or_lt
  · rw [gsPart_top]
    exact Nat.one_le_two_pow
  obtain ⟨sum_le, prod_le, -⟩ := sum_length_gsPart_le hG rfl (by omega : _ ≤ J - 1) (by omega) h c
  have le_sum := single_le_sum (f := fun i => (gsPart (rowsGram G (reducedBasis G D)) c R i).length)
    (fun _ _ => Nat.zero_le _) (mem_range.2 hk)
  exact_mod_cast (Nat.cast_le.2 le_sum).trans (sum_le.trans (prod_le.trans (mul_two_rpow_le _)))

end

/-! ## Step 3: determinants -/

section
variable {r n k J h : ℕ} {q : Given r} {τ : Fin r → ℚ} {R : ℚ} {ϱ w l : ℝ} {Z : Submodule ℤ (Fin (r + n) → ℤ)}

/-- A bound for the squares of the covolumes of all `Z`, `F` and `D`. -/
private noncomputable def detBound (n : ℕ) (q : Given r) (τ : Fin r → ℚ) (R : ℚ) (J : ℕ) : ℚ :=
  max (q.kannan n τ (R / J)).G.det (max 1 (R * (1 + 1 / J)) ^ (r + n) * max 1 (R / J)⁻¹ ^ n) * max 1 (R / J)⁻¹ ^ n

private theorem Passed.det_le {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NeZero n] {b : Fin r → F} {Λ ζ} (H : DecodeData n k q b Λ ζ J ϱ w l R) (hZ : Passed J b Λ ζ τ ϱ w l h Z) :
    (gramOf (q.kannan n τ (R / J)).G Z).det ≤ detBound n q τ R J ∧
      (0 < h → (gramOf q.G (meetZ Z)).det ≤ detBound n q τ R J) := by
  have hX := realizes_kannan (τ := τ) H
  have max_sq {x : ℝ} (hx : 0 < x) : max 1 x ^ 2 = max 1 (x ^ 2) := by
    rcases le_total 1 x with c | c <;> simp [c, one_le_pow₀, pow_le_one₀ hx.le]
  have w_sq : (max 1 w⁻¹ ^ n) ^ 2 = max 1 (R / J : ℝ)⁻¹ ^ n := by
    rw [pow_right_comm, max_sq (inv_pos.2 H.w_pos), inv_pow, H.w_sq, H.sq]
  have covol_Z : covolume (embLat n b ζ τ w Z) ^ 2 ≤
      max ((q.kannan n τ (R / J)).G.det : ℝ) (max 1 (R * (1 + 1 / J) : ℝ) ^ (r + n) * max 1 (R / J : ℝ)⁻¹ ^ n) := by
    obtain rfl | h0 := h.eq_zero_or_pos
    · rw [hZ.first rfl]
      exact le_max_of_le_left hX.covol_top_sq.le
    · refine le_max_of_le_right ((pow_le_pow_left₀ (hX.isLat Z).covol_pos.le (hZ.covol_le h0) 2).trans_eq ?_)
      rw [mul_pow, w_sq, pow_right_comm, max_sq H.l_pos, H.l_sq, H.sq]
  simp only [← Rat.cast_le (K := ℝ), ← hX.covol_sq, ← H.covol_sq, detBound]
  push_cast [-Rat.cast_det]
  refine ⟨covol_Z.trans (le_mul_of_one_le_right ((sq_nonneg _).trans covol_Z) (one_le_pow₀ (le_max_left ..))),
    fun h0 => ?_⟩
  obtain ⟨u, hu, hu1⟩ := (oneZ_mem_map_iff (b := b) (ζ := ζ) (τ := τ) H.w_pos Z).1 (hZ.one h0)
  obtain ⟨-, -, covol_D⟩ := hZ.stage.covol_meet_le H.isModLat (H.pt_mem τ) H.w_pos hu hu1
  rw [← latOf_meetZ H.toRealizes H.w_pos] at covol_D
  grw [pow_le_pow_left₀ (H.isLat _).covol_pos.le covol_D 2, mul_pow, w_sq, covol_Z]

private theorem PassedWith.det_le {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NeZero n] {b : Fin r → F} {Λ ζ p} (H : DecodeData n k q b Λ ζ J ϱ w l R) (hp : PassedWith J b Λ ζ τ ϱ w l h p) :
    (gramOf (q.kannan n τ (R / J)).G p.1).det ≤ detBound n q τ R J ∧ (gramOf q.G p.2).det ≤ detBound n q τ R J := by
  refine ⟨(hp.toPassed.det_le H).1, ?_⟩
  rw [hp.meet]
  obtain rfl | pos := h.eq_zero_or_pos
  · rw [ite_eq_left rfl]
    have : IsEmpty (Fin (finrank ℤ (⊥ : Submodule ℤ (Fin r → ℤ)))) := by rw [finrank_bot]; infer_instance
    have one_le (x : ℚ) (m) : 1 ≤ max 1 x ^ m := one_le_pow₀ (le_max_left ..)
    rw [det_isEmpty]
    exact one_le_mul_of_one_le_of_one_le
      (le_max_of_le_right (one_le_mul_of_one_le_of_one_le (one_le ..) (one_le ..))) (one_le ..)
  · rw [ite_eq_right pos.ne']
    exact (hp.toPassed.det_le H).2 pos

private theorem IsNear.abs_le {G : Matrix (Fin r) (Fin r) ℚ} {x} (h : IsNear G τ R x) (hG : G.PosDef) (j) :
    |(x j : ℚ)| ≤ |τ j| + 1 + |G⁻¹ j j| * |R| := by
  have h1 := coord_sq_le_mul hG (i := j) le_rfl h
  have := abs_sub (τ j) (τ j - x j)
  rw [sub_sub_cancel] at this
  rw [Pi.sub_apply, ← sq_abs] at h1
  rw [← abs_mul]
  nlinarith [le_abs_self (G⁻¹ j j * R), sq_nonneg (|τ j - x j| - 1)]

theorem Given.Valid.decodeData (hv : q.Valid n k) (h0 : 0 < R) (h1 : 1 ≤ J) :
    DecodeData n k q (vecsOf q.G) q.lat q.zeta J √R (√R / √J) (√R * √(1 + 1 / J)) R :=
  hv.realizes.decodeData_sqrt (hv.realizes.isModLat hv) h1 h0

theorem length_le_of_decode_out {l} (hv : q.Valid n k) (h0 : 0 < R) (h1 : 1 ≤ J)
    (o : (decode n q τ R J).Out filtAns (.inl l)) : l.length ≤ 2 ^ (J + 1) ^ 2 := by
  have H := hv.decodeData h0 h1
  have := H.neZero
  obtain ⟨⟨F, D⟩ | y, o, c⟩ := o
  · obtain ⟨passed, rfl⟩ := passed_of_decodeLoop H o
    obtain ⟨-, hD⟩ := passed.last (Nat.lt_succ_self _)
    replace c := out_decodeLast hv.posDef c
    rw [IsLastOutput] at c
    split_ifs at c with h
    cases c
    grw [nearAmong, List.length_filter_le, List.length_map, gsList,
      length_gsPart_le_families hv.posDef hD (not_le.1 h) _ (Nat.zero_le _)]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  · exact (length_le_one_of_loop ((show _ = y from c) ▸ o)).trans Nat.one_le_two_pow

end

variable {Γ : Ctx} {r g n k h J : Γ.ι → ℕ} {q : ∀ i, Given (r i)} {G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ}
  {τ : ∀ i, Fin (r i) → ℚ} {R : Γ.ι → ℚ} {F : ∀ i, Submodule ℤ (Fin (r i + n i) → ℤ)}

/-- The lattice and the points `ζᵗ τ`, as columns. -/
private def frame {r : ℕ} (n : ℕ) (Z : Matrix (Fin r) (Fin r) ℚ) (τ : Fin r → ℚ) : Matrix (Fin r) (Fin (r + n)) ℚ :=
  of fun a => Fin.append ((1 : Matrix (Fin r) (Fin r) ℚ) a) fun t : Fin n => (Z ^ (t : ℕ) *ᵥ τ) a

section
variable {W : Γ.ι → ℚ} (hr : PBd Γ r) (hn : PBd Γ n) (action : Low Γ fun i => (q i).Z) (hτ : LowVec Γ τ)
include hr hn action hτ

private theorem Low.frame : Low Γ fun i => frame (n i) (q i).Z (τ i) := by
  have card : PBd Γ fun i => Fintype.card (Fin (r i)) := hr.of_le fun _ => (Fintype.card_fin _).le
  have powers : LowOn Γ fun i x => ∃ t ≤ n i, ∃ j k, x = ((q i).Z ^ t) j k :=
    action.map (fun i _ ht => ht.powers (n i)) fun hm => hn.mul (hm.add card)
  refine (powers.dot hτ card).imp fun i _ ht => ht.or_one_or_zero.ht fun j k => ?_
  induction k using Fin.addCases with
  | left k => exact ⟨_, ⟨_, _, fun k => ⟨0, Nat.zero_le _, j, k, rfl⟩, fun k => ⟨k, rfl⟩, rfl⟩,
      by simpa [QL.frame, one_apply] using .inr (em _)⟩
  | right t =>
    exact ⟨_, ⟨_, _, fun k => ⟨t, t.2.le, j, k, rfl⟩, fun k => ⟨k, rfl⟩, rfl⟩, .inl (by simp [QL.frame]; rfl)⟩

/-- The height of the Gram matrix of the embedding lattice. -/
@[poly] theorem Low.kannan (form : Low Γ fun i => (q i).G) (hW : LowElt Γ W) :
    Low Γ fun i => ((q i).kannan (n i) (τ i) (W i)).G :=
  have card : PBd Γ fun i => Fintype.card (Fin (r i)) := hr.of_le fun _ => (Fintype.card_fin _).le
  have columns := Low.frame hr hn action hτ
  have last : Low Γ fun i => Matrix.diagonal (Fin.append (0 : Fin (r i) → ℚ) (1 : Fin (n i) → ℚ)) :=
    Low.one.or_zero fun i j k => by
      rw [diagonal_apply, one_apply]
      induction j using Fin.addCases <;> split_ifs <;> simp
  ((columns.transpose.mul form card).mul columns card).add (.matrix_smul hW last)

omit hr hn hτ in
/-- The height of the matrix of `ζ` on the embedding lattice. -/
@[poly] theorem Low.kannan_action : Low Γ fun i => ((q i).kannan (n i) (τ i) (W i)).Z := by
  have shift : Low Γ fun i => shiftMatrix (n i) := ⟨_, .const 0, fun _ => .of_int fun j k => by
    simp only [shiftMatrix, of_apply]
    split_ifs
    exacts [⟨⟨1, rfl⟩, by simp⟩, ⟨⟨-1, rfl⟩, by simp⟩, ⟨⟨0, rfl⟩, by simp⟩]⟩
  refine (LowOn.union action shift).imp fun i _ ht => ht.or_one_or_zero.ht fun j k => ?_
  induction j using Fin.addCases with
  | left j => induction k using Fin.addCases with
    | left k => exact ⟨_, .inl ⟨j, k, rfl⟩, by simp [Given.kannan]⟩
    | right k => exact ⟨_, .inl ⟨j, j, rfl⟩, by simp [Given.kannan]⟩
  | right j => induction k using Fin.addCases with
    | left k => exact ⟨_, .inr ⟨j, j, rfl⟩, by simp [Given.kannan]⟩
    | right k => exact ⟨_, .inr ⟨j, k, rfl⟩, by simp [Given.kannan]⟩

end

namespace Poly

/-- The embedding lattice. -/
@[poly] theorem given_kannan {W : Γ.ι → ℚ} (hq : Poly Γ q) (hn : PolyU Γ n) (hτ : Poly Γ τ) (hW : Poly Γ W)
    (hr : Known hq.given_rank := by poly) (form : Known (Low.of_poly (Given.poly_G hq)) := by poly)
    (action : Known (Low.of_poly (Given.poly_Z hq)) := by poly) :
    Poly Γ fun i => (q i).kannan (n i) (τ i) (W i) := by
  replace hr : PolyU Γ r := hr
  replace form : Low Γ fun i => (q i).G := form
  replace action : Low Γ fun i => (q i).Z := action
  have hs := hr.un_add hn
  have hZ := Given.poly_Z hq
  have columns : Poly Γ fun i (t : Fin (n i)) => (q i).Z ^ (t : ℕ) *ᵥ τ i := by poly
  have framed : Poly Γ fun i => frame (n i) (q i).Z (τ i) := resize_low (columns.let_ (f := fun i C =>
    of fun a => Fin.append ((1 : Matrix (Fin (r i)) (Fin (r i)) ℚ) a) fun t => C t a) (by poly) :) hr hs
      (.frame hr.bd hn.bd action (.of_poly hτ))
  exact given_mk ((framed.let_ (f := fun i P => Pᵀ * (q i).G * P + W i • Matrix.diagonal (Fin.append 0 1))
    (by poly)).resize_low hs hs (.kannan hr.bd hn.bd action (.of_poly hτ) form (.of_poly hW)))
    (resize_low (by poly [Given.kannan, shiftMatrix]) hs hs (.kannan_action (τ := τ) (W := W) action))

@[poly] private theorem headZ {u : ∀ i, Fin (r i + n i) → ℤ} (hr : PolyU Γ r) (hu : Poly Γ u) :
    Poly Γ fun i => headZ (r i) (n i) (u i) :=
  (lam (.fin hr) (hu.weaken.app (fin_castAdd var))).resize
    (((PolyEnum.fin hr).leafCount.add hu.leafCount).of_le fun _ => leafCount_comp_le (Fin.castAdd_injective ..) _)

@[poly] private theorem lastZ {u : ∀ i, Fin (r i + n i) → ℤ} (hr : PolyU Γ r) (hn : PolyU Γ n) (hu : Poly Γ u) :
    Poly Γ fun i => lastZ (r i) (n i) (u i) :=
  (lam (.fin hn) (hu.weaken.app (by poly))).resize
    (((PolyEnum.fin hn).leafCount.add hu.leafCount).of_le fun _ => leafCount_comp_le (Fin.natAdd_injective ..) _)

@[poly] private theorem meetZ (hr : PolyU Γ r) (hn : PolyU Γ n) (hF : Poly Γ F) : Poly Γ fun i => meetZ (F i) :=
  zmap (by poly) (zinf_ker
    (by poly) hF (by poly) fun _ => Submodule.FG.of_finite) (by poly) fun _ => Submodule.FG.of_finite

end Poly

derive_poly basePoint [oneZ] given unary r, unary n

derive_poly IsNear

@[poly] private theorem Feas.decodeExit (hr : PolyU Γ r) (hn : PolyU Γ n) (hq : Poly Γ q) (hτ : Poly Γ τ)
    (hR : Poly Γ R) (hJ : Poly Γ J) (hh : PolyU Γ h) (hF : Poly Γ F) :
    Feas Γ (fun _ => filtAns) fun i => decodeExit (n i) (q i) (τ i) (R i) (J i) (h i) (F i) := by
  poly [QL.decodeExit, oneZ, subringZ]

private theorem Poly.detBound (hn : PolyU Γ n) (hq : Poly Γ q) (hτ : Poly Γ τ) (hR : Poly Γ R) (hJ : Poly Γ J)
    (hr : PolyU Γ r) (form : Low Γ fun i => (q i).G) (action : Low Γ fun i => (q i).Z) :
    Poly Γ fun i => detBound (n i) (q i) (τ i) (R i) (J i) := by
  have hW := hR.rat_div hJ.rat_natCast
  poly [QL.detBound]

/-- The members of a list that is returned have few bits. -/
private theorem Small.near (hG : Poly Γ G) (hτ : Poly Γ τ) (hR : Poly Γ R) (hp : ∀ i, (G i).PosDef) (hr : PBd Γ r)
    (low : Low Γ G) : Small Γ (fun i => Fin (r i) → ℤ) fun i => IsNear (G i) (τ i) (R i) := by
  obtain ⟨m, hm, ht⟩ := Low.inv_of_both hG low (hr.of_le fun _ => (Fintype.card_fin _).le)
  refine (Small.finPi hr (.int_abs_le_two_pow
    (n := fun i => leafCount (τ i) + (m i + leafCount (R i)) + 2) (by poly))).mono
    fun i x h j => (Int.cast_le (R := ℚ)).1 ?_
  have one_le (e : ℕ) : (1 : ℚ) ≤ 2 ^ e := one_le_pow₀ one_le_two
  push_cast
  grw [h.abs_le (hp i) j, rat_abs_le_of_leafCount (leafCount_apply_le (τ i) j), (ht i).abs_le j j,
    rat_abs_le_of_leafCount (le_refl (leafCount (R i))), ← pow_add, pow_add _ _ 2, pow_add _ (leafCount (τ i))]
  nlinarith [one_le (leafCount (τ i)), one_le (m i + leafCount (R i))]

/-! ## The construction

The form in `β` alone is `exists_listDecoding`. -/

variable (hn : PolyU Γ n) (hq : Poly Γ q) (hτ : Poly Γ τ) (hR : Poly Γ R) (hJ : Poly Γ J)
  (hv : ∀ i, (q i).Valid (n i) (k i)) (h0 : ∀ i, 0 < R i) (h1 : ∀ i, 1 ≤ J i)
include hn hq hτ hR hJ

private theorem Feas.decodeRound {X : ∀ i, Given (r i + n i)} (hX : Poly Γ X) (hh : Poly Γ h) (hF : Poly Γ F)
    (hr : PolyU Γ r) (form : Low Γ fun i => (X i).G) (action : Low Γ fun i => (X i).Z) (hp : ∀ i, (X i).G.PosDef)
    (le : ∀ i, 2 ^ h i ≤ n i) :
    Feas Γ (fun _ => filtAns) fun i => decodeRound (n i) (q i) (τ i) (R i) (J i) (X i) (h i) (F i) := by
  have hh : PolyU Γ h := .of_le hh hn fun i => Nat.lt_two_pow_self.le.trans (le i)
  have hu : PolyU Γ fun i => 2 ^ h i := .of_le (by poly) hn le
  have hs := hr.un_add hn
  keep power := hX.given_pow hu
  refine bind (askFiltration (by poly) power hF hp hs form
    (action.pow hu.bd (hs.bd.of_le fun _ => (Fintype.card_fin _).le))) ?_
  poly

include hv h0 h1

omit hn hJ in
/-- The outputs of Construction 11.13 have few bits. -/
private theorem Small.decoding {L : Γ.ι → ℕ} (hL : PBd Γ L) (hr : PolyU Γ r) (form : Low Γ fun i => (q i).G) :
    Small Γ (fun i => Decoding (r i)) fun i y =>
    IsDecoding (vecsOf (q i).G) (rationalPoint (vecsOf (q i).G) (τ i)) √(R i) (decodingRatio (J i) * √(R i)) y ∧
      ∀ l, y = .inl l → l.length ≤ L i := by
  have lists := (near (Given.poly_G hq) hτ hR (fun i => (hv i).posDef) hr.bd form).list hL
  have lattices := det_le (Given.poly_G hq) (L := fun i => max 1 (4 * R i) ^ r i) (fun i => (hv i).posDef) (by poly)
  refine (lists.sum lattices).mono fun i => ?_
  have H := (hv i).decodeData (h0 i) (h1 i)
  rintro (l | V) ⟨hy, hl⟩
  · exact ⟨hl l rfl, fun x hx => H.isNear.2 ((hy.2 x).1 hx)⟩
  · change (gramOf (q i).G V).det ≤ _
    rw [← Rat.cast_le (K := ℝ), ← H.covol_sq, ← (H.isLat V).nd_pow, pow_right_comm, H.rk_latOf]
    push_cast
    refine (pow_le_pow_left₀ (sq_nonneg _) (le_max_of_le_right ?_) _).trans
      (pow_le_pow_right₀ (le_max_left ..) (finrank_le_dim V))
    have v_pos := vJ_pos (h1 i)
    grw [hy.2, vJ_le_two (h1 i), mul_pow, H.sq]
    norm_num

/-- Theorem 11.14(b): instructions 1 to 5, in which all queries are asked, take polynomial time; in particular all
queries have `poly(β)` bits. -/
theorem Feas.decodeLoop
    (hr : Known hq.given_rank := by poly) (form : Known (Low.of_poly (Given.poly_G hq)) := by poly)
    (action : Known (Low.of_poly (Given.poly_Z hq)) := by poly) :
    Feas Γ (fun _ => filtAns) fun i => decodeLoop (n i) (q i) (τ i) (R i) (J i) := by
  replace hr : PolyU Γ r := hr
  replace form : Low Γ fun i => (q i).G := form
  replace action : Low Γ fun i => (q i).Z := action
  have H i := (hv i).decodeData (h0 i) (h1 i)
  have := fun i => (H i).neZero
  have hp i := (realizes_kannan (τ := τ i) (H i)).posDef
  have hW := hR.rat_div hJ.rat_natCast
  have hX := hq.given_kannan hn hτ hW
  have bound := Poly.detBound hn hq hτ hR hJ hr form action
  have small : Small Γ (fun i => Passing (r i) (n i)) fun i p => ∃ h, PassedWith (J i) _ _ _ (τ i) _ _ _ h p :=
    ((Small.det_le (Given.poly_G hX) hp bound).prod (.det_le (Given.poly_G hq) (fun i => (hv i).posDef) bound)).mono
      fun i p ⟨_, passed⟩ => passed.det_le (H i)
  have out := small.sum (.decoding hq hτ hR hv h0 h1 (.const 1) hr form)
  have gram := Low.kannan hr.bd hn.bd action (.of_poly hτ) form (.of_poly hW)
  have shift := Low.kannan_action (n := n) (τ := τ) (W := fun i => R i / J i) action
  refine step_share hX fun kept => ?_
  refine forEachUntil (fun p u => PassedWith (J p.1) _ _ _ (τ p.1) _ _ _ u.length)
    (fun p => passed_zero (H p.1)) (fun p u x v Z Z' c hZ o => ?_)
    (small.weaken.mono fun _ _ ⟨_, _, _, hZ⟩ => ⟨_, hZ⟩) hn.toPoly.un_log2.un_succ.list_range.weaken
    ((Poly.ztop (.fin (hr.un_add hn).weaken)).mk (.zbot (.pi_zero (.fin hr.weaken) (.const 0))))
    (resize ?_ (out.weaken.weaken.mono ?_))
  · obtain ⟨rfl, hx⟩ := List.range_eq_append_cons c
    simpa using decodeRound_sure (H p.1) (by omega) hZ.toPassed _ o
  · refine decodeRound hn.weaken⁺ hq.weaken⁺ hτ.weaken⁺ hR.weaken⁺ hJ.weaken⁺ kept.weaken
      Poly.var.fst Poly.var.snd.fst hr.weaken⁺ gram.weaken⁺ shift.weaken⁺ (fun p => hp p.1.1) ?_
    rintro ⟨p, _, _, _, c, -⟩
    exact (Nat.le_log2 (NeZero.ne _)).1 (Nat.le_of_lt_succ (List.range_eq_append_cons c).2)
  · rintro ⟨p, ⟨x, Z⟩, u, v, c, hZ⟩ y o
    obtain ⟨rfl, hx⟩ := List.range_eq_append_cons c
    have := decodeRound_sure (H p.1) (by omega) hZ.toPassed _ o
    obtain ⟨_, -, _, -, _, -, _, -, o⟩ := o
    cases y with
    | inl y => exact ⟨_, this⟩
    | inr y => exact ⟨this, fun l e => length_decodeExit_le (e ▸ o)⟩

/-- Theorem 11.14(b): all queries have `poly(β)` bits. -/
theorem decode_asks_small
    (hr : Known hq.given_rank := by poly) (form : Known (Low.of_poly (Given.poly_G hq)) := by poly)
    (action : Known (Low.of_poly (Given.poly_Z hq)) := by poly) :
    Small (Γ := Γ) (fun _ => FiltQuery) fun i x => (decode (n i) (q i) (τ i) (R i) (J i)).Asked filtAns x :=
  Small.mono (Feas.decodeLoop hn hq hτ hR hJ hv h0 h1 hr form action).asks fun _ _ => decode_asked_iff.1

omit hn hJ in
/-- The members of a list that is returned have few bits. -/
theorem Small.mem_decode
    (hr : Known hq.given_rank := by poly) (form : Known (Low.of_poly (Given.poly_G hq)) := by poly) :
    Small Γ (fun i => Fin (r i) → ℤ) fun i x =>
    ∃ l, (decode (n i) (q i) (τ i) (R i) (J i)).Out filtAns (.inl l) ∧ x ∈ l :=
  (near (Given.poly_G hq) hτ hR (fun i => (hv i).posDef) (PolyU.bd hr) form).mono fun i x ⟨_, o, hx⟩ =>
    have H := (hv i).decodeData (h0 i) (h1 i)
    H.isNear.2 (((decode_sure H _ o).2 x).1 hx)

omit hn hJ in
/-- A lattice that is returned has few bits. -/
theorem Small.inr_decode
    (hr : Known hq.given_rank := by poly) (form : Known (Low.of_poly (Given.poly_G hq)) := by poly) :
    Small Γ (fun i => Submodule ℤ (Fin (r i) → ℤ)) fun i W =>
    (decode (n i) (q i) (τ i) (R i) (J i)).Out filtAns (.inr W) :=
  have ⟨_, hm, short⟩ := decoding hq hτ hR hv h0 h1 (.const 0) hr form
  .of_le hm fun i _ o => le_trans (Nat.le_add_left ..)
    (short i (.inr _) ⟨decode_sure ((hv i).decodeData (h0 i) (h1 i)) _ o, nofun⟩)

omit hn hJ in
/-- The outputs have few bits, where `2^((J+1)²)` is polynomially bounded. -/
theorem Small.decode (h2 : PBd Γ fun i => 2 ^ (J i + 1) ^ 2)
    (hr : Known hq.given_rank := by poly) (form : Known (Low.of_poly (Given.poly_G hq)) := by poly) :
    Small Γ (fun i => Decoding (r i)) fun i => (decode (n i) (q i) (τ i) (R i) (J i)).Out filtAns :=
  (decoding hq hτ hR hv h0 h1 h2 hr form).mono fun i _ o => ⟨decode_sure ((hv i).decodeData (h0 i) (h1 i)) _ o,
    fun _ e => length_le_of_decode_out (hv i) (h0 i) (h1 i) (e ▸ o)⟩

end QL
