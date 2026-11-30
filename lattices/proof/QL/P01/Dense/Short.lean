/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Dense.Query
import QL.P01.Decode.Time
import QL.Gauss.Form.Ball
import QL.P01.Decode.Lattice.VJ
import QL.Poly.Tactic.Enc.Derive
import QL.Poly.Given.Held
import QL.Lattice.Smoothing.Subspace
import QL.Lattice.Gauss.Tail.Quadratic
import QL.Num.Interval.Tactic

/-! # Short vectors and close vectors (Corollary 13.2), over the sampler of Theorem B (d) -/

public section

namespace QL

open Alg Euclid Matrix
open scoped ENNReal

variable {r : ℕ} (n : ℕ) (q : Given r) (a : ℕ) (L : ℚ) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `l` is a list of `r` linearly independent vectors of norm at most `ρ`. -/
@[expose] def IsShortSet (b : Fin r → F) (ρ : ℝ) (l : List (Fin r → ℤ)) : Prop :=
  l.length = r ∧ (LinearIndependent ℝ fun j : Fin l.length => latticePoint b l[j]) ∧ ∀ y ∈ l, ‖latticePoint b y‖ ≤ ρ

theorem IsShortSet.of_isGram {F' : Type} [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] {G ρ l} {b : Fin r → F}
    {b' : Fin r → F'} (h : IsGram G b) (h' : IsGram G b') (short : IsShortSet b ρ l) : IsShortSet b' ρ l := by
  simp only [IsShortSet, ← pt_intCast] at short ⊢
  exact ⟨short.1,
    (h'.emb.linearIndependent_iff (V := .of _)).2 ((h.emb.linearIndependent_iff (V := .of _)).1 short.2.1), fun y hy =>
    ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ((h'.norm_pt_sq _).trans (h.norm_pt_sq _).symm)).trans_le
      (short.2.2 y hy)⟩

/-- The input of Corollary 13.2: a module lattice of rank `k ≥ 1`, and `λ = l` given by `a` and `L = λ^(2a)`. -/
structure DenseData (n k : ℕ) (q : Given r) (b : Fin r → F) (Λ : Submodule ℤ F) (ζ : F ≃ₗᵢ[ℝ] F) (a : ℕ) (L : ℚ)
    (l : ℝ) :
    Prop extends q.Realizes b Λ ζ where
  isModLat : IsModLat n k Λ ζ
  one_le : 1 ≤ k
  exp_pos : 1 ≤ a
  pos : 0 < l
  pow_eq : l ^ (2 * a) = L

/-- Corollary 13.2 (a), the number of samples. -/
theorem shortVectors_wp [denseTask.Method] {L' : Laws dgsSig} {T τ : ℝ≥0∞} :
    (shortVectors n q a L).wp (L'.fn fun _ => T) τ 0 ≤ τ + (12 * (r / n) : ℕ) * (τ + T) := by
  have := wp_forEachUntil_le (l := List.replicate (12 * (r / n)) ()) (s := ([], [])) (τ := τ) (T := T)
    (k := fun _ => shortRound n q (denseTask.run (r, a, L))) (L'.good fun _ => T) (fun _ _ => True) trivial (by simp)
    fun _ _ _ _ _ _ => (Laws.fn_le_const (p := fun _ => T) (x := 0) fun _ _ => le_rfl).trans_eq (add_zero _)
  rwa [List.length_replicate] at this

/-- Corollary 13.2 (b), one sample. -/
theorem closeVector_wp [denseTask.Method] {L' : Laws dgsSig} {T τ : ℝ≥0∞} (t) :
    (closeVector n q a L t).wp (L'.fn fun _ => T) τ 0 ≤ T :=
  (Laws.fn_le_const (p := fun _ => T) (x := 0) fun _ _ => le_rfl).trans_eq (add_zero _)

/-! ## Step 2: tail bounds -/

section
open Real

private theorem exp_neg_five_le : exp (-5) ≤ 1 / 100 := exp_neg_le_of_le_pow (n := 5) (by norm_num) (by norm_num)

variable [FiniteDimensional ℝ F] {X : Submodule ℤ F} {l s τ : ℝ} (hX : IsDiscreteLattice X) (hl : 0 < l) (hs : 0 < s)
  (le : determinantSmoothing X ≤ l) (h0 : X ≠ ⊥)

include hX hl le h0

/-- Proof of Corollary 13.2, Step 2: `λ₁(M*) ≥ nd_min(M*) = 1/nd_max(M) ≥ 1/λ`. -/
theorem inv_le_lam_dual : l⁻¹ ≤ successiveMinimum (dual X) 1 :=
  (le_lam_one_iff hX.isLat_dual (hX.dual_eq_bot_iff.not.2 h0)).2 fun _ hy hy0 =>
    (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1
      ((ENNReal.ofReal_inv_of_pos hl ▸ (inv_le_ndMin_dual hX le).2).trans (ndMin_le_norm hy hy0))

variable (wide : (√(latticeRank X) + 6.97) * l ≤ √(2 * π) * s)
include hs wide

/-- Proof of Corollary 13.2, Step 2, the display. -/
theorem dense_dual_room : √(latticeRank X) + 6.97 ≤ √(2 * π) * s * successiveMinimum (dual X) 1 :=
  calc _ ≤ √(2 * π) * s * l⁻¹ := by rwa [← div_eq_mul_inv, le_div_iff₀ hl]
    _ ≤ _ := by gcongr; exact inv_le_lam_dual hX hl le h0

/-- Proof of Corollary 13.2, Step 3: Lemma A.7 applies. -/
private theorem pr_subspace_le {V : Submodule ℝ F} (hV : ¬linearSpan X ≤ V) :
    (latticeGaussian X s 0).prob {y | (y : F) ∈ V} ≤ 3 / 4 :=
  latticeGaussian_subspace_le_of_dual hX hs (fun _ => lam_one_le)
    (le_trans (by gcongr; norm_num) (dense_dual_room hX hl hs le h0 wide)) hV

/-- Proof of Corollary 13.2, Step 2: `ξ ≤ 2 e⁻⁴`, by Lemma A.5 for `M*`, `S = ς² b` and `x = 4`. -/
theorem dense_mass_le : gaussianMass s⁻¹ ((dual X : Set F) \ {0}) ≤ 2 * exp (-4) := by
  have hD := hX.isLat_dual
  obtain ⟨e, he⟩ := exists_isBasis hD
  have hB := he.posDef_gram
  have hS := he.posDef_gramWidth (inv_pos.2 hs)
  have eB : gram ℝ e = (1 / s ^ 2) • gramWidth e s⁻¹ := by
    rw [smul_smul, inv_pow, inv_inv, one_div_mul_cancel (by positivity), one_smul]
  rw [gaussianMass_diff_zero hD (inv_pos.2 hs), he.gaussianMass_eq_formMass]
  refine formMass_sub_one_le (τ := latticeRank X / s ^ 2) (α := 1 / s ^ 2) (l := successiveMinimum (dual X) 1)
    hS hB.posSemidef
    ?_ (by positivity) (by rw [← eB, sub_self]; exact .zero) (by norm_num) (fun z hz => ?_) ?_
  · conv_lhs => enter [1, 2]; rw [eB]
    rw [Matrix.mul_smul, nonsing_inv_mul _ hS.isUnit_det, ← hX.rk_dual]
    simp [div_eq_inv_mul]
  · simp only [quad_gram, Int.cast_smul_eq_zsmul, ← latticePoint_apply, ← he.coe_point]
    refine pow_le_pow_left₀ ((inv_pos.2 hl).le.trans (inv_le_lam_dual hX hl le h0)) (lam_one_le (he.point z).2 ?_) 2
    simpa only [ne_eq, ZeroMemClass.coe_eq_zero, map_eq_zero_iff _ he.point.injective] using hz
  · rw [mul_one_div, sqrt_div' _ (sq_nonneg s), sqrt_div' _ (sq_nonneg s), sqrt_sq hs.le, ← add_div, div_le_iff₀ hs,
      mul_right_comm]
    refine le_trans ?_ (dense_dual_room hX hl hs le h0 wide)
    gcongr
    exact sqrt_le_iff.2 (by norm_num)

private theorem mass_le : gaussianMass s⁻¹ ((dual X : Set F) \ {0}) ≤ 1 / 20 := by
  linarith [dense_mass_le hX hl hs le h0 wide,
    exp_neg_le_of_le_pow (x := 4) (y := 1 / 40) (n := 4) (by norm_num) (by norm_num)]

/-- Proof of Corollary 13.2, Step 4: `1 - (1 + ξ)/(1 - ξ) e⁻⁵ - 2⁻⁴ ≥ 1/2`. -/
theorem dense_half_le :
    1 / 2 ≤ 1 - (1 + gaussianMass s⁻¹ ((dual X : Set F) \ {0})) / (1 - gaussianMass s⁻¹ ((dual X : Set F) \ {0})) *
    exp (-5) - 1 / 2 ^ 4 := by
  have hξ := mass_le hX hl hs le h0 wide
  have ratio_le :
      (1 + gaussianMass s⁻¹ ((dual X : Set F) \ {0})) / (1 - gaussianMass s⁻¹ ((dual X : Set F) \ {0})) ≤ 2 :=
    (div_le_iff₀ (by linarith)).2 (by linarith)
  linarith [mul_le_mul ratio_le exp_neg_five_le (exp_pos _).le two_pos.le]

omit hX hl hs le h0 wide in
/-- Proof of Corollary 13.2, Step 3: `1 - 3/4 - e⁻⁵ - 2⁻⁴ ≥ 1/6`. -/
theorem dense_sixth_le : 1 / 6 ≤ 1 - 3 / 4 - exp (-5) - 1 / 2 ^ 4 := by interval

variable (between : (√(latticeRank X) + 3.17) * s ≤ √(2 * π) * τ)
include between

omit hl le h0 wide in
/-- Lemma A.2 (b) for the identity operator and `x = 5`. -/
private theorem pr_far_le {c : F} (hc : c ∈ linearSpan X) :
    (latticeGaussian X s c).prob {y | τ ≤ ‖y - c‖} ≤ gaussianMass s (X : Set F) / rhoCoset s X (-c) * exp (-5) := by
  refine (PMF.pr_mono _ fun y far => ?_).trans (latticeGaussian_norm_tail hX hs hc (x := 5) (by norm_num))
  have threshold : (√(latticeRank X) + √(2 * 5)) * s ≤ √(2 * π) * ‖y - c‖ :=
    calc _ ≤ (√(latticeRank X) + 3.17) * s := by gcongr; exact sqrt_ten_le
      _ ≤ √(2 * π) * τ := between
      _ ≤ _ := by gcongr; exact far
  have squared := pow_le_pow_left₀ (by positivity) threshold 2
  rw [mul_pow, mul_pow, sq_sqrt two_pi_pos.le] at squared
  rw [Set.mem_ofPred_eq, div_mul_eq_mul_div, div_le_iff₀' two_pi_pos]
  linarith

/-- Proof of Corollary 13.2, Step 2: `‖y - c‖ ≥ τ` has probability at most `(1 + ξ)/(1 - ξ) e⁻⁵`. -/
theorem dense_far_le {c : F} (hc : c ∈ linearSpan X) : (latticeGaussian X s c).prob {y | τ ≤ ‖y - c‖} ≤
    (1 + gaussianMass s⁻¹ ((dual X : Set F) \ {0})) / (1 - gaussianMass s⁻¹ ((dual X : Set F) \ {0})) * exp (-5) := by
  have hξ := mass_le hX hl hs le h0 wide
  exact (pr_far_le hX hs between hc).trans (mul_le_mul_of_nonneg_right
    (gaussianMass_div_rhoCoset_le hX hs (flatness_eq ..).le (by linarith) (neg_mem hc)) (exp_pos _).le)

omit hl le h0 wide in
/-- Proof of Corollary 13.2, Step 2: for `c = 0` the probability is at most `e⁻⁵`. -/
theorem dense_far_zero_le : (latticeGaussian X s 0).prob {y | τ ≤ ‖(y : F)‖} ≤ exp (-5) := by
  have mass_pos := rhoCoset_pos hX hs 0
  simpa [div_self (rhoCoset_zero s X ▸ mass_pos.ne')] using pr_far_le hX hs between (zero_mem _)

end

/-! ## The span of the samples that were kept -/

section
variable {n q} {k : ℕ} {b : Fin r → F} {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} {u : List (Fin r → ℤ)} {y : Fin r → ℤ}

/-- The group generated by the points of a list. -/
noncomputable abbrev listLat (b : Fin r → F) (u : List (Fin r → ℤ)) : Submodule ℤ F := latOf b (.span ℤ {v | v ∈ u})

omit [InnerProductSpace ℝ F] in
private theorem listLat_eq : listLat b u = .span ℤ (Set.range fun j : Fin u.length => latticePoint b u[j]) := by
  rw [listLat, latOf, Submodule.map_span, ← Set.range_list_get, ← Set.range_comp]; rfl

omit [InnerProductSpace ℝ F] in
theorem rk_listLat_le : latticeRank (listLat b u) ≤ u.length :=
  listLat_eq (b := b) ▸ (finrank_range_le_card _).trans_eq (Fintype.card_fin _)

/-- The matrix of `ζ` has integer entries. -/
theorem Given.Valid.cast_pow_mulVec (hq : q.Valid n k) (y : Fin r → ℤ) (i : ℕ) :
    ratV ((q.Z.map Rat.num) ^ i *ᵥ y) = q.Z ^ i *ᵥ ratV y := by
  have integral : (q.Z.map Rat.num).map (Int.castRingHom ℚ) = q.Z := by
    ext i j
    obtain ⟨z, e⟩ := hq.int i j
    simp [e]
  rw [castVec_mulVec, Matrix.map_pow, integral]

private theorem turns_snoc : q.turns n u ++ q.turns n [y] = q.turns n (u ++ [y]) := List.flatMap_append.symm

private theorem length_turns : (q.turns n u).length = u.length * n := by
  simp [Given.turns, List.length_flatMap]

omit [InnerProductSpace ℝ F] in
theorem listLat_le {X : Submodule ℤ F} : listLat b u ≤ X ↔ ∀ y ∈ u, latticePoint b y ∈ X :=
  Submodule.map_le_iff_le_comap.trans Submodule.span_le

variable (hq : q.Realizes b Λ ζ)
include hq

theorem rk_listLat_iff [FiniteDimensional ℝ F] :
    latticeRank (listLat b u) = u.length ↔ LinearIndependent ℝ fun j : Fin u.length => latticePoint b u[j] := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, ← Submodule.span_span_of_tower ℤ,
    ← listLat_eq, (hq.isLat _).rk_eq_finrank_linearSpan, eq_comm]

theorem mem_ratSpan [FiniteDimensional ℝ F] :
    ratV y ∈ ratSpan u ↔ latticePoint b y ∈ linearSpan (listLat b u) := by
  refine ⟨fun h => pt_intCast (b := b) y ▸ ?_, fun h => ?_⟩
  · generalize ratV y = x at h
    induction h using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
      exact pt_intCast (b := b) v ▸ Submodule.subset_span ⟨v, Submodule.subset_span hv, rfl⟩
    | zero => simp
    | add _ _ _ _ h h' => exact map_add (rationalPoint b) .. ▸ add_mem h h'
    | smul c _ _ h => exact pt_smul (b := b) c _ ▸ Submodule.smul_mem _ _ h
  · obtain ⟨m, hm, h⟩ := (hq.isLat ⊤).exists_nsmul_mem (latOf_mono le_top) ⟨y, trivial, rfl⟩ h
    rw [← map_nsmul, hq.mem_latOf] at h
    have (x) (h : x ∈ Submodule.span ℤ {v | v ∈ u}) : (fun i => (x i : ℚ)) ∈ ratSpan u := by
      induction h using Submodule.span_induction with
      | mem v h => exact Submodule.subset_span (List.mem_map.2 ⟨v, h, rfl⟩)
      | zero => exact zero_mem (ratSpan u)
      | add _ _ _ _ h h' => simpa using! add_mem h h'
      | smul c _ _ h => simpa using! Submodule.smul_mem _ (c : ℚ) h
    refine (Submodule.smul_mem_iff _ (show (m : ℚ) ≠ 0 by positivity)).1 ?_
    simpa using! this _ h

theorem rk_listLat_lt [FiniteDimensional ℝ F] {v} (le : u ⊆ v) (hy : y ∈ v) (h : (fun i => (y i : ℚ)) ∉ ratSpan u) :
    latticeRank (listLat b u) < latticeRank (listLat b v) :=
  have le : listLat b u ≤ listLat b v := latOf_mono (Submodule.span_mono le)
  ((hq.isLat _).rk_mono le).lt_of_ne fun e => h ((mem_ratSpan hq).2 ((hq.isLat _).linearSpan_eq_of_rk_eq le e ▸
    Submodule.subset_span (listLat_le.1 le_rfl y hy)))

variable (hΛ : IsModLat n k Λ ζ)
include hΛ

private theorem mem_turns {x : F} :
    (∃ v ∈ q.turns n u, latticePoint b v = x) ↔ ∃ y ∈ u, ∃ i : Fin n, (ζ ^ (i : ℕ)) (latticePoint b y) = x := by
  have turned (y : Fin r → ℤ) (i : ℕ) : latticePoint b ((q.Z.map Rat.num) ^ i *ᵥ y) = (ζ ^ i) (latticePoint b y) := by
    rw [← pt_intCast, ← pt_intCast, ← (hq.pow i).zeta, (hq.valid hΛ).cast_pow_mulVec]
    rfl
  simp only [Given.turns, List.mem_flatMap, List.mem_ofFn, ← turned]
  exact ⟨fun ⟨_, ⟨y, h, i, e⟩, e'⟩ => ⟨y, h, i, e ▸ e'⟩, fun ⟨y, h, i, e⟩ => ⟨_, ⟨y, h, i, rfl⟩, e⟩⟩

private theorem cyc_le_listLat (hy : y ∈ u) : cyc ζ (latticePoint b y) ≤ listLat b (q.turns n u) := by
  rw [cyc_eq_span hΛ.pos (hΛ.pow_apply _ (hq.latticePoint_mem y)), Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨v, hv, e⟩ := (mem_turns hq hΛ).2 ⟨y, hy, i, rfl⟩
  exact ⟨v, Submodule.subset_span hv, e⟩

private theorem isSubmod_listLat : IsSubmod ζ (listLat b (q.turns n u)) Λ := by
  refine hΛ.isSubmod_of_le (listLat_le.2 fun _ _ => hq.latticePoint_mem _) fun x hx => ?_
  rw [listLat, latOf, Submodule.map_span] at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨y, hy, i, rfl⟩ := (mem_turns hq hΛ).1 h
    exact cyc_le_listLat hq hΛ hy (apply_mem_cyc (pow_apply_mem_cyc ζ _ i))
  | zero => simp
  | add _ _ _ _ h h' => simpa using add_mem h h'
  | smul c _ _ h => simpa using Submodule.smul_mem _ c h

variable [FiniteDimensional ℝ F]

/-- A sample that is kept adds `n` to the rank, as `xⁿ + 1` is irreducible. -/
private theorem rk_turns_snoc (h : latticeRank (listLat b (q.turns n u)) = u.length * n)
    (hy : (fun i => (y i : ℚ)) ∉ ratSpan (q.turns n u)) :
    latticeRank (listLat b (q.turns n (u ++ [y]))) = (u ++ [y]).length * n := by
  have lt := rk_listLat_lt hq (v := q.turns n (u ++ [y])) (by simp [Given.turns])
    (by simpa [Given.turns] using .inr ⟨⟨0, hΛ.pos⟩, by simp⟩) hy
  refine (rk_listLat_le.trans_eq length_turns).antisymm ?_
  obtain ⟨c, hc⟩ := hΛ.dvd_rk (isSubmod_listLat hq hΛ (u := u ++ [y]))
  rw [h, hc, mul_comm n] at lt
  rw [hc, mul_comm n]
  simpa using Nat.mul_le_mul_right n (Nat.lt_of_mul_lt_mul_right lt)

/-- The span of fewer than `k` samples is a proper subspace. -/
private theorem not_sp_le (h : u.length < k) : ¬linearSpan Λ ≤ linearSpan (listLat b (q.turns n u)) := fun le => by
  have := Submodule.finrank_mono le
  rw [← hΛ.isLat.rk_eq_finrank_linearSpan, ← (hq.isLat _).rk_eq_finrank_linearSpan, hΛ.rk_eq] at this
  exact h.not_ge (Nat.le_of_mul_le_mul_right (this.trans (rk_listLat_le.trans_eq length_turns)) hΛ.pos)

end

section
variable {n q a L} {k : ℕ} {b : Fin r → F} {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} {l : ℝ}
  (H : DenseData n k q b Λ ζ a L l)
include H

private theorem DenseData.valid : q.Valid n k := H.toRealizes.valid H.isModLat

private theorem DenseData.ne_bot [FiniteDimensional ℝ F] : Λ ≠ ⊥ := H.isModLat.ne_bot H.one_le

variable [denseTask.Method]

/-- The number `ς²` of Step 1. -/
local notation "ςsq" => @Prod.fst ℚ ℚ (denseTask.run (r, a, L))

/-- The number `τ²` of Step 1. -/
local notation "τsq" => @Prod.snd ℚ ℚ (denseTask.run (r, a, L))

private theorem DenseData.numbers : DenseNumbers r l ςsq τsq := by
  have power : 0 < L := mod_cast (pow_pos H.pos _).trans_eq H.pow_eq
  obtain ⟨width_pos, bound_pos, between, rest⟩ := Common.Search.Method.spec (A := denseTask) (r, a, L)
    ⟨H.valid.one_le H.one_le, H.exp_pos, power⟩
  obtain ⟨wide, short⟩ := rest l H.pos H.pow_eq
  exact ⟨width_pos, bound_pos, wide, between, short⟩

private theorem DenseData.wide : (√(latticeRank Λ) + 6.97) * l ≤ √(2 * Real.pi) * √ςsq :=
  H.rk_eq.symm ▸ H.numbers.wide

private theorem DenseData.between :
    (√(latticeRank Λ) + 3.17) * √ςsq ≤ √(2 * Real.pi) * √τsq :=
  H.rk_eq.symm ▸ H.numbers.between

private theorem DenseData.width_pos : 0 < √ςsq := Real.sqrt_pos.2 (mod_cast H.numbers.width_pos)

private theorem DenseData.width_sq : √ςsq ^ 2 = (ςsq : ℚ) :=
  Real.sq_sqrt (mod_cast H.numbers.width_pos.le)

private theorem isNear_bound {t y} : IsNear q.G t τsq y ↔ ‖rationalPoint b t - latticePoint b y‖ ≤ √τsq :=
  H.isNear_iff (Real.sqrt_nonneg _) (Real.sq_sqrt (mod_cast H.numbers.bound_pos.le))

/-- Corollary 13.2 (a), the outputs, for every oracle. -/
theorem shortVectors_sure [FiniteDimensional ℝ F] :
    (shortVectors n q a L).Sure ⊤ fun o => ∀ y ∈ o, IsShortSet b (Phi r * l / kappa r) y := by
  let I (u : List (Fin r → ℤ)) := latticeRank (listLat b (q.turns n u)) = u.length * n ∧
    ∀ y ∈ u, IsNear q.G 0 τsq y
  have last u (h : I u) (e : u.length = r / n) : IsShortSet b (Phi r * l / kappa r) (q.turns n u) := by
    refine ⟨by rw [length_turns, e, H.valid.div_eq, ← H.valid.rank_eq],
      (rk_listLat_iff H.toRealizes).1 (h.1.trans length_turns.symm), fun v hv => ?_⟩
    obtain ⟨y, hy, i, e⟩ := (mem_turns H.toRealizes H.isModLat).1 ⟨v, hv, rfl⟩
    rw [← e, LinearIsometryEquiv.norm_map]
    simpa using ((isNear_bound H).1 (h.2 y hy)).trans H.numbers.short
  refine (Sure.step (P := (· = _)) rfl).bind ?_
  rintro _ rfl
  refine (Sure.forEachUntil (P := IsShortSet b (Phi r * l / kappa r)) (fun _ s => s.2 = q.turns n s.1 ∧ I s.1)
    ⟨rfl, ?_, by simp⟩ ?_).bind
    fun o h => .pure ?_
  · simpa using! rk_listLat_le (b := b) (u := [])
  · rintro - - - ⟨u, T⟩ - ⟨rfl : T = q.turns n u, hu : I u⟩ _ ⟨_, -, y, ⟨_, -, rfl⟩, _, e, _, -, rfl⟩
    obtain rfl := out_step.1 e
    rw [turns_snoc]
    have kept (h : IsNear q.G 0 τsq y ∧ (fun i => (y i : ℚ)) ∉ ratSpan (q.turns n u)) : I (u ++ [y]) :=
      ⟨rk_turns_snoc H.toRealizes H.isModLat hu.1 h.2, List.forall_mem_append.2 ⟨hu.2, by simpa using h.1⟩⟩
    split <;> split
    exacts [last _ (kept ‹_›) ‹_›, ⟨rfl, kept ‹_›⟩, last _ hu ‹_›, ⟨rfl, hu⟩]
  · cases o <;> simp_all

/-- Corollary 13.2 (b), the outputs, for every oracle. -/
theorem closeVector_sure (t : Fin r → ℚ) :
    (closeVector n q a L t).Sure ⊤ fun o => ∀ y ∈ o, ‖rationalPoint b t - latticePoint b y‖ ≤ Phi r * l / kappa r := by
  rintro _ ⟨_, e, _, -, y, ⟨_, -, rfl⟩, _, -, rfl⟩ z hz
  obtain rfl := out_step.1 e
  obtain ⟨near, rfl⟩ : IsNear q.G t τsq y ∧ y = z :=
    (Option.ite_none_right_eq_some.1 hz).imp_right Option.some.inj
  exact ((isNear_bound H).1 near).trans H.numbers.short

variable [FiniteDimensional ℝ F] (hmax : determinantSmoothing Λ ≤ l)
include hmax

omit [FiniteDimensional ℝ F] in
/-- Proof of Corollary 13.2, Step 1: `ς ≥ ς_ε(r) nd_max(M)`, as Theorem B (d) requires. -/
theorem DenseData.minWidth_le : minWidth (1 / 16 : ℚ) r * determinantSmoothing Λ ≤ √ςsq := by
  refine (mul_le_mul_of_nonneg_left hmax (by unfold minWidth; positivity)).trans
    (le_of_mul_le_mul_left (le_trans ?_ H.numbers.wide) (Real.sqrt_pos.2 Real.two_pi_pos))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by simpa using sqrt_mul_minWidth_le r) H.pos.le

theorem denseSample_asks (c) : (denseSample n q ςsq c).Asks ⊤ (DgsQuery.Within · n k) :=
  have ⟨valid, rank⟩ := DgsQuery.valid_of H.toRealizes (c := c) (ε := 1 / 16) H.isModLat H.one_le (by norm_num)
    (by norm_num) H.width_pos H.width_sq (H.minWidth_le hmax)
  .ask ⟨valid, le_rfl, rank.le⟩

/-- Corollary 13.2 (a), the calls: inputs of the algorithm of Theorem B (d). -/
theorem shortVectors_asks : (shortVectors n q a L).Asks ⊤ (DgsQuery.Within · n k) :=
  .bind .step fun _ e => out_step.1 e ▸ (Asks.forEachUntil (fun _ _ => True) trivial (by simp) fun _ _ _ _ _ _ =>
    (denseSample_asks H hmax 0).bind fun _ _ => .bind .step fun _ _ =>
      .bind .step fun _ _ => .step).bind fun _ _ => .pure

/-- Corollary 13.2 (b), the call: an input of the algorithm of Theorem B (d). -/
theorem closeVector_asks (t) : (closeVector n q a L t).Asks ⊤ (DgsQuery.Within · n k) :=
  .bind .step fun _ e => out_step.1 e ▸ (denseSample_asks H hmax t).bind fun _ _ => .bind .step fun _ _ => .step

section
variable {c : Fin r → ℚ} {μ : PMF (Fin r → ℤ)}

private theorem denseSample_pr (hμ : μ ∈ dgsLaws ⟨n, r, q, c, 1 / 16, ςsq⟩) (P : F → Prop) :
    μ.prob {y | P (latticePoint b y)} ≤ (latticeGaussian Λ √ςsq (rationalPoint b c)).prob {y | P y} + 1 / 2 ^ 4 := by
  rw [← DgsQuery.pr_law (n := n) (ε := 1 / 16) H.toRealizes H.width_pos H.width_sq]
  exact (μ.pr_le_add_tv _ _).trans (add_le_add_right
    ((hμ.2 (denseSample_asks H hmax c _ (by rfl)).1).trans_eq (by norm_num)) _)

/-- Proof of Corollary 13.2, Step 3: as long as fewer than `k` samples are kept, a sample is kept with probability at
least `1 - 3/4 - e⁻⁵ - 2⁻⁴`. -/
theorem le_pr_kept (hμ : μ ∈ dgsLaws ⟨n, r, q, 0, 1 / 16, ςsq⟩) {u : List (Fin r → ℤ)}
    (hu : u.length < k) :
    1 - 3 / 4 - Real.exp (-5) - 1 / 2 ^ 4 ≤
      μ.prob {y | IsNear q.G 0 τsq y ∧ (fun i => (y i : ℚ)) ∉ ratSpan (q.turns n u)} := by
  let V := linearSpan (listLat b (q.turns n u))
  have sample := denseSample_pr H hmax hμ fun y => √τsq ≤ ‖y‖ ∨ y ∈ V
  rw [map_zero] at sample
  have proper := not_sp_le H.toRealizes H.isModLat hu
  have long := dense_far_zero_le H.isModLat.isLat H.width_pos H.between
  have spanned := pr_subspace_le H.isModLat.isLat H.pos H.width_pos hmax H.ne_bot H.wide proper
  have exact := (PMF.pr_union_le ..).trans (add_le_add long spanned)
  calc _ ≤ 1 - μ.prob {y | √τsq ≤ ‖latticePoint b y‖ ∨ latticePoint b y ∈ V} := by linarith! [sample, exact]
    _ = _ := (PMF.pr_compl ..).symm
    _ ≤ _ := PMF.pr_mono _ fun y hy => by
      exact (not_or.1 hy).imp (fun near => (isNear_bound H).2 (by simpa using le_of_not_ge near))
        (mt (mem_ratSpan H.toRealizes).1)

/-- Proof of Corollary 13.2, Step 4: the sample is returned with probability at least `1 - (1 + ξ)/(1 - ξ) e⁻⁵ -
2⁻⁴`. -/
theorem le_pr_close (hμ : μ ∈ dgsLaws ⟨n, r, q, c, 1 / 16, ςsq⟩) :
    1 - (1 + gaussianMass (√ςsq)⁻¹ ((dual Λ : Set F) \ {0})) /
      (1 - gaussianMass (√ςsq)⁻¹ ((dual Λ : Set F) \ {0})) * Real.exp (-5) - 1 / 2 ^ 4 ≤
      μ.prob {y | IsNear q.G c τsq y} := by
  have sample := denseSample_pr H hmax hμ fun y => √τsq ≤ ‖y - rationalPoint b c‖
  have exact := dense_far_le H.isModLat.isLat H.pos H.width_pos hmax H.ne_bot H.wide H.between (H.pt_mem c)
  calc _ ≤ 1 - μ.prob {y | √τsq ≤ ‖latticePoint b y - rationalPoint b c‖} := by linarith
    _ = _ := (PMF.pr_compl ..).symm
    _ ≤ _ := PMF.pr_mono _ fun y hy => (isNear_bound H).2 ((norm_sub_rev ..).trans_le (le_of_not_ge hy))

end

/-- Proof of Corollary 13.2, Step 3: the expected number of samples that are needed is at most `6 k`. -/
theorem shortRound_rounds : rounds dgsLaws (shortRound n q (denseTask.run (r, a, L))) ([], []) ≤ 6 * k := by
  have rank := H.valid.div_eq
  refine rounds_le (s := ([], [])) (fun s => s.2 = q.turns n s.1 ∧ s.1.length < k)
    (fun s => 6 * (k - s.1.length : ℕ)) ⟨rfl, H.one_le⟩ ?_ ?_
  · rintro ⟨u, T⟩ s' ⟨rfl : T = q.turns n u, hu : u.length < k⟩ ⟨_, -, y, ⟨_, -, rfl⟩, _, kept, _, -, e⟩
    obtain rfl := out_step.1 kept
    replace e : Sum.inl s' = _ := e
    rw [rank, turns_snoc] at e
    split at e <;> split at e <;> cases e
    · next going_on => exact ⟨rfl, lt_of_le_of_ne (by simpa using hu) going_on⟩
    · exact ⟨rfl, hu⟩
  · rintro ⟨u, T⟩ ⟨rfl : T = q.turns n u, hu : u.length < k⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hu
    let sample := denseSample n q ςsq 0
    have dropped : (sample.prob dgsLaws fun y => ¬(IsNear q.G 0 τsq y ∧
        (fun i => (y i : ℚ)) ∉ ratSpan (q.turns n u))) ≤ .ofReal (5 / 6) := by
      refine prob_ask_le (S := dgsSig) fun μ hμ => (PMF.pr_compl ..).trans_le ?_
      linarith! [dense_sixth_le, le_pr_kept H hmax hμ hu]
    have left : u.length + j + 1 - u.length = j + 1 := by omega
    refine (add_le_add_right ((wp_le_prob (t := sample) (x := 6) (y := 6 * j) (fun y _ hy => ?_) fun y _ hy => ?_).trans
      (add_le_add_left (mul_le_mul_left dropped _) _)) _).trans_eq ?_
    · dsimp only
      rw [bind_eq, wp_bind, wp_step, bind_eq, wp_bind, wp_step, ite_eq_right hy, rank, ite_eq_right hu.ne, wp_step,
        Sum.elim_inl, left]
      simp [mul_add, add_comm]
    · simp only [not_not.1 hy, rank, and_self, not_false_iff, ite_true, bind_eq, wp_bind, wp_step]
      split <;> simp [add_right_comm _ j]
    · rw [left, ← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
      ring

/-- Corollary 13.2 (a), the probability of "failure": Markov's inequality for the number of samples that are needed
(Step 3 of the proof). -/
theorem shortVectors_prob : (shortVectors n q a L).prob dgsLaws (· = none) ≤ 1 / 2 := by
  have rank := H.valid.div_eq
  have hk := H.one_le
  calc (shortVectors n q a L).prob dgsLaws (· = none)
      ≤ rounds dgsLaws (shortRound n q (denseTask.run (r, a, L))) ([], []) / (12 * (r / n) : ℕ) :=
        prob_further_le (shortRound n q _) ([], []) (by omega)
    _ ≤ 6 * k / (12 * k : ℕ) := rank ▸ ENNReal.div_le_div_right (rank ▸ shortRound_rounds H hmax) _
    _ = 1 / 2 := by
      rw [← ENNReal.mul_div_mul_left (c := 6 * k) 1 2 (by positivity) (by finiteness)]
      congr 1 <;> push_cast <;> ring

/-- Corollary 13.2 (b), the probability of "failure". -/
theorem closeVector_prob (t) : (closeVector n q a L t).prob dgsLaws (· = none) ≤ 1 / 2 := by
  let sample := denseSample n q ςsq t
  have far : (sample.prob dgsLaws fun y => ¬IsNear q.G t τsq y) ≤ .ofReal (1 / 2) := by
    refine prob_ask_le (S := dgsSig) fun μ hμ => (PMF.pr_compl ..).trans_le ?_
    linarith! [dense_half_le H.isModLat.isLat H.pos H.width_pos hmax H.ne_bot H.wide, le_pr_close H hmax hμ]
  refine le_trans (prob_mono (E := dgsLaws.fn 0) (t := sample) fun y _ failed near =>
    nomatch (ite_eq_left near).symm.trans failed) (far.trans (ENNReal.ofReal_le_of_le_toReal ?_))
  norm_num

end

section
variable {Γ : Ctx} {r n a : Γ.ι → ℕ} {q : ∀ i, Given (r i)} {L : Γ.ι → ℚ} {l : ∀ i, List (Fin (r i) → ℤ)}

@[poly] theorem Poly.mem_ratSpan {y : ∀ i, Fin (r i) → ℤ} (hy : Poly Γ y) (hl : Poly Γ l) :
    Poly Γ fun i => (fun j => (y i j : ℚ)) ∈ ratSpan (l i) := by poly [ratSpan]

derive_poly Given.turns

variable (hn : PolyU Γ n) (hq : Poly Γ q)
include hn hq

private theorem Poly.denseQuery {s : Γ.ι → ℚ} {c : ∀ i, Fin (r i) → ℚ} (hs : Poly Γ s) (hc : Poly Γ c) :
    Poly Γ fun i => DgsQuery.mk (n i) (r i) (q i) (c i) (1 / 16) (s i) :=
  .dgsQuery_mk hn.toPoly hq hc (.const _) hs

@[poly] private theorem Feas.denseSample {s : Γ.ι → ℚ} {c : ∀ i, Fin (r i) → ℚ} (hs : Poly Γ s) (hc : Poly Γ c) :
    Feas Γ (fun _ => dgsAns) fun i => denseSample (n i) (q i) (s i) (c i) :=
  askDgs (.denseQuery hn hq hs hc) (Given.poly_G hq)

private theorem Feas.shortRounds {w : Γ.ι → ℚ × ℚ} (hw : Poly Γ w) : Feas Γ (fun _ => dgsAns) fun i =>
    Alg.forEachUntil (List.replicate (12 * (r i / n i)) ()) ([], []) fun _ => shortRound (n i) (q i) (w i) := by
  have hr := hq.given_rank
  have hm := (Poly.const (UnaryNumber.mk 12)).un_mul (hr.un_div hn.toPoly)
  have query := Poly.denseQuery hn hq hw.fst (.pi_zero (.fin hr) (.const 0))
  have samples := ((Small.dgsAns query (Given.poly_G hq)).list hm.bd).image (f := fun i u => (u, (q i).turns (n i) u))
    (by poly)
  refine forEachUntil (fun i v s => s.2 = (q i).turns (n i) s.1 ∧ s.1.length ≤ v.length ∧
    ∀ y ∈ s.1, dgsAns ⟨n i, r i, q i, 0, 1 / 16, (w i).1⟩ y) (fun _ => ⟨rfl, le_rfl, by simp⟩) ?_ (samples.mono ?_)
    hm.un_units (.mk .nil .nil) ?_
  · rintro i v _ _ ⟨u, T⟩ s' - ⟨rfl : T = (q i).turns (n i) u, hu⟩ ⟨_, hy, y, ⟨_, -, rfl⟩, _, kept, _, -, e⟩
    obtain rfl := out_step.1 kept
    replace e : Sum.inl s' = _ := e
    rw [QL.denseSample, out_ask] at hy
    rw [turns_snoc] at e
    grind
  · rintro i ⟨u, T⟩ ⟨v, w, e, rfl : T = (q i).turns (n i) u, hu⟩
    exact ⟨u, ⟨hu.1.trans (by simpa using (congrArg List.length e).ge.trans' (by simp)), hu.2⟩, rfl⟩
  · poly [shortRound]

variable (ha : PolyU Γ a) (hL : Poly Γ L)
include ha hL

/-- Corollary 13.2 (a), the steps between the calls. -/
theorem Feas.shortVectors : Feas Γ (fun _ => dgsAns) fun i => shortVectors (n i) (q i) (a i) (L i) := by
  poly [shortRounds, QL.shortVectors]

/-- Corollary 13.2 (b), the steps besides the call. -/
theorem Feas.closeVector {t : ∀ i, Fin (r i) → ℚ} (ht : Poly Γ t) :
    Feas Γ (fun _ => dgsAns) fun i => closeVector (n i) (q i) (a i) (L i) (t i) := by
  poly [QL.closeVector, hq.given_rank.toPoly]

end

/-! ## Corollary 13.2 for the quantum algorithms, as algorithms that can be called -/

/-- The input of Corollary 13.2: a module lattice, and `λ` by `a` and `L = λ^(2a)`. -/
structure DenseQuery where
  /-- the ring degree -/
  n : UnaryNumber
  /-- the rank over `ℤ` -/
  r : ℕ
  /-- the module lattice -/
  q : Given r
  /-- the exponent, in unary -/
  a : UnaryNumber
  /-- `λ^(2a)` -/
  L : ℚ

instance instEncDenseQuery : Enc DenseQuery := ⟨fun x => enc (x.n, x.r, x.q, x.a, x.L)⟩

attribute [fields] instEncDenseQuery

/-- The rank over the ring. -/
@[expose] def DenseQuery.k (x : DenseQuery) : ℕ := x.r / x.n.n

/-- The hypotheses of Corollary 13.2, with `λ = l`. -/
structure DenseQuery.ValidAt (x : DenseQuery) (l : ℝ) : Prop where
  valid : x.q.Valid x.n.n x.k
  one_le : 1 ≤ x.k
  exp_pos : 1 ≤ x.a.n
  pos : 0 < l
  pow_eq : l ^ (2 * x.a.n) = x.L
  le : determinantSmoothing x.q.lat ≤ l

/-- The hypotheses of Corollary 13.2. -/
@[expose] def DenseQuery.Valid (x : DenseQuery) : Prop := ∃ l, x.ValidAt l

/-- The query is valid, of ring degree at most `n` and rank at most `k`. -/
@[expose] def DenseQuery.Within (n k : ℕ) (x : DenseQuery) : Prop := x.Valid ∧ x.n.n ≤ n ∧ x.k ≤ k

/-- The bound of Corollary 13.2 for the steps is polynomial in `β` and in this number; `k_* = k + 1`. -/
abbrev DenseQuery.cost (x : DenseQuery) : ℕ := budget x.n.n (x.k + 1)

/-- An execution of the algorithm of Corollary 13.2 (a). -/
@[expose, reducible] def shortSig : Interface := ⟨DenseQuery, fun x => Option (List (Fin x.r → ℤ))⟩

/-- An execution of the algorithm of Corollary 13.2 (b). -/
@[expose, reducible] def closeSig : Interface := ⟨Σ x : DenseQuery, Fin x.r → ℚ, fun x => Option (Fin x.1.r → ℤ)⟩

@[inherit_doc shortVectors]
noncomputable abbrev DenseQuery.short (x : DenseQuery) : Alg dgsSig (shortSig.Answer x) :=
  shortVectors x.n.n x.q x.a.n x.L

@[inherit_doc closeVector]
noncomputable abbrev DenseQuery.close (x : closeSig.Query) : Alg dgsSig (closeSig.Answer x) :=
  closeVector x.1.n.n x.1.q x.1.a.n x.1.L x.2

/-- The answer is an output of the algorithm of Corollary 13.2 (a). -/
abbrev shortAns : AllowedAnswers shortSig := fun x => x.short.Out dgsAns

/-- The answer is an output of the algorithm of Corollary 13.2 (b). -/
abbrev closeAns : AllowedAnswers closeSig := fun x => (DenseQuery.close x).Out dgsAns

/-- The algorithm of Corollary 13.2 (a) is called. -/
abbrev callShort (n : ℕ) : ShortAlg shortSig := fun g M a L => ask (S := shortSig) ⟨⟨n⟩, g, M, ⟨a⟩, L⟩

/-- The algorithm of Corollary 13.2 (b) is called. -/
abbrev callClose (n : ℕ) : CloseAlg closeSig := fun g M a L t => ask (S := closeSig) ⟨⟨⟨n⟩, g, M, ⟨a⟩, L⟩, t⟩

theorem DenseData.validAt {r n k a : ℕ} {q : Given r} {L : ℚ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {b : Fin r → F} {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} {l : ℝ}
    (H : DenseData n k q b Λ ζ a L l) (hmax : determinantSmoothing Λ ≤ l) :
    (DenseQuery.mk ⟨n⟩ r q ⟨a⟩ L).ValidAt l ∧ (DenseQuery.mk ⟨n⟩ r q ⟨a⟩ L).k = k :=
  have rank : (DenseQuery.mk ⟨n⟩ r q ⟨a⟩ L).k = k := H.valid.div_eq
  ⟨⟨rank ▸ H.valid, rank ▸ H.one_le, H.exp_pos, H.pos, H.pow_eq, H.ndMax_lat.trans_le hmax⟩, rank⟩

private theorem DenseQuery.ValidAt.data {x : DenseQuery} {l : ℝ} (h : x.ValidAt l) :
    ∃ ζ, DenseData x.n.n x.k x.q (vecsOf x.q.G) x.q.lat ζ x.a.n x.L l :=
  ⟨_, h.valid.realizes, h.valid.realizes.isModLat h.valid, h.one_le, h.exp_pos, h.pos, h.pow_eq⟩

private theorem DenseQuery.Valid.short_asks {x : DenseQuery} (h : x.Valid) :
    x.short.Asks dgsAns fun y => y.Valid ∧ budget y.n (y.k + 1) ≤ x.cost :=
  have ⟨_, h⟩ := h
  have ⟨_, data⟩ := h.data
  (shortVectors_asks data h.le).of_top.mono fun _ ⟨valid, degree, rank⟩ =>
    ⟨valid, budget_mono degree (Nat.succ_le_succ rank)⟩

private theorem DenseQuery.Valid.close_asks {x : closeSig.Query} (h : x.1.Valid) :
    (DenseQuery.close x).Asks dgsAns fun y => y.Valid ∧ budget y.n (y.k + 1) ≤ x.1.cost :=
  have ⟨_, h⟩ := h
  have ⟨_, data⟩ := h.data
  (closeVector_asks data h.le x.2).of_top.mono fun _ ⟨valid, degree, rank⟩ =>
    ⟨valid, budget_mono degree (Nat.succ_le_succ rank)⟩

section
variable {Γ : Ctx} {r n k a : Γ.ι → ℕ} {q : ∀ i, Given (r i)} {L : Γ.ι → ℚ} {t : ∀ i, Fin (r i) → ℚ}

theorem PBd.rank_of_budget (hb : PBd Γ fun i => budget (n i) (k i + 1)) : PBd Γ fun i => k i + 1 :=
  hb.of_le fun _ => Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right two_pos (((Nat.le_self_pow four_ne_zero _).trans (Nat.le_add_left ..)).trans
      (Nat.le_self_pow two_ne_zero _)))

theorem Poly.denseQuery_mk (hn : PolyU Γ n) (hq : Poly Γ q) (ha : PolyU Γ a) (hL : Poly Γ L) :
    Poly Γ fun i => DenseQuery.mk ⟨n i⟩ (r i) (q i) ⟨a i⟩ (L i) := by
  poly

theorem Poly.closeQuery_mk {x : Γ.ι → DenseQuery} {t : ∀ i, Fin (x i).r → ℚ} (hx : Poly Γ x) (ht : Poly Γ t) :
    PolyT Γ fun i => InterfaceCode.q (S := closeSig) ⟨x i, t i⟩ :=
  hx.sigma_mk (τ := fun _ (x : DenseQuery) => Fin x.r → ℚ) ht

variable (hn : PolyU Γ n) (hq : Poly Γ q) (ha : PolyU Γ a) (hL : Poly Γ L)
include hn hq ha hL

theorem Feas.callShort : Feas Γ (fun _ => shortAns) fun i => callShort (n i) _ (q i) (a i) (L i) :=
  .ask (S := fun _ => shortSig) (Poly.denseQuery_mk hn hq ha hL) (shortVectors hn hq ha hL).small

theorem Feas.callClose (ht : Poly Γ t) :
    Feas Γ (fun _ => closeAns) fun i => callClose (n i) _ (q i) (a i) (L i) (t i) :=
  .ask (S := fun _ => closeSig) ((Poly.denseQuery_mk hn hq ha hL).closeQuery_mk ht)
    (closeVector hn hq ha hL ht).small

end

variable {dgs : ∀ x : DgsQuery, Alg runSig (dgsSig.Answer x)} (hd : Samples dgs)
include hd

theorem Samples.noError {α : Type} {good : α → Prop} {n k : ℕ} {t : Alg dgsSig (Option α)}
    (asks : t.Asks ⊤ (DgsQuery.Within · n k)) (sure : t.Sure ⊤ fun o => ∀ y ∈ o, good y)
    (fail : t.prob dgsLaws (· = none) ≤ 1 / 2) : NoError (t.subst dgs) good :=
  have valid := asks.of_top.mono fun _ h => h.1
  ⟨hd.sure_subst valid sure.of_top, (hd.prob_subst valid _).trans fail⟩

/-- The algorithms `u x` over the sampler of Theorem B (d), with the outputs that they have. -/
private theorem Samples.serves {S : Interface} [InterfaceCode S] {ok : S.Query → Prop} {cost : S.Query → ℕ}
    {u : ∀ x, Alg dgsSig (S.Answer x)} (asks : ∀ x, ok x → (u x).Asks dgsAns DgsQuery.Valid)
    (event : ∀ x, ((u x).subst dgs).Event)
    (prompt : ∀ (Γ : Ctx) (x : Γ.ι → S.Query), (∀ i, ok (x i)) → PolyT Γ (fun i => InterfaceCode.q (x i)) →
      PBd Γ (fun i => cost (x i)) → Long.Prompt Γ fun i => (u (x i)).subst dgs) :
    Serves (fun x => (u x).Out dgsAns) (.on fun x => (u x).Out dgsAns) ok cost fun x => (u x).subst dgs := by
  have sure x (hx : ok x) := hd.sure_subst (asks x hx) (t := u x) fun _ o => o
  refine ⟨fun _ _ ⟨_, on, occurs⟩ => on _ occurs, sure, event, fun x hx f => ?_, prompt⟩
  exact wp_le_on (h := fun x => (u x).subst dgs) (ans' := fun x => (u x).Out dgsAns) (T := 0) (runLaws.good 0)
    (sure x hx) (wp_le_const fun _ _ => le_rfl) f

/-- Corollary 13.2 (a), the number of steps of the quantum algorithm. -/
theorem Samples.serves_short : Serves shortAns (.on shortAns) DenseQuery.Valid DenseQuery.cost
    fun x => x.short.subst dgs := by
  refine hd.serves (fun _ h => h.short_asks.mono fun _ => And.left) (fun _ => trivial) fun Γ x valid hx hb => ?_
  replace hx : Poly Γ x := hx
  refine hd.prompt_subst (.shortVectors (DenseQuery.poly_n hx) (DenseQuery.poly_q hx) (DenseQuery.poly_a hx)
    (DenseQuery.poly_L hx)) (fun i => (valid i).short_asks) hb ((PBd.const 12).mul hb.rank_of_budget)
    fun i T => (shortVectors_wp ..).trans ?_
  change 1 + (12 * (x i).k : ℕ) * (1 + T : ℝ≥0∞) ≤ _
  norm_cast
  nlinarith

/-- Corollary 13.2 (b), the number of steps of the quantum algorithm. -/
theorem Samples.serves_close : Serves closeAns (.on closeAns) (·.1.Valid) (·.1.cost)
    fun x => (DenseQuery.close x).subst dgs := by
  refine hd.serves (fun _ h => h.close_asks.mono fun _ => And.left)
    (fun _ => (hd.event _).mono fun _ => False.elim) fun Γ x valid hx hb => ?_
  replace hx : Poly Γ x := hx
  have query := hx.sigma_fst
  exact hd.prompt_subst (.closeVector (DenseQuery.poly_n query) (DenseQuery.poly_q query)
    (DenseQuery.poly_a query) (DenseQuery.poly_L query) hx.sigma_snd) (fun i => (valid i).close_asks) hb (.const 1)
    fun i T => (closeVector_wp ..).trans (by norm_cast; omega)

end QL
