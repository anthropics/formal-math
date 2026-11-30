/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Filtration.Below
public import QL.Lattice.Filtration.Canonical
public import QL.Lattice.Slope.Hull
import QL.Lattice.Euclid.Flag.Basic
import QL.Lattice.Euclid.Minkowski
import QL.LinAlg.Saturated.Integer

/-! # The numbers `nd_j` (P01 Definition 11.3, Corollary 11.4, Lemma 11.6) -/

public section

namespace QL.Euclid

open Real Module Finset InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {X W : Submodule ℤ F}
  {l : ℝ} {i j : ℕ}

/-! ## The polygon of `QL.Degree` is the canonical polygon, up to the sign -/

theorem IsDiscreteLattice.rk_mem_Icc (h : IsDiscreteLattice X) (hW : W ≤ X) :
    (latticeRank W : ℝ) ∈ Set.Icc 0 (latticeRank X : ℝ) :=
  natCast_mem_Icc (h.rk_mono hW)

/-- The points of all sublattices lie on or below the boundary. -/
theorem IsDiscreteLattice.deg_le_polygonR (h : IsDiscreteLattice X) (hW : W ≤ X) :
    deg W ≤ (degree h).polygonR (latticeRank W) := by
  have := (h.deg_le_satOf hW).trans ((degree h).deg_le_polygon (satOf X W))
  rwa [degree_rk, h.rk_satOf hW, ← (degree h).polygonR_natCast] at this

theorem IsDiscreteLattice.polygon_eq (h : IsDiscreteLattice X) {x : ℝ} (hx : x ∈ Set.Icc 0 (latticeRank X : ℝ)) :
    polygon X x = -(degree h).polygonR x := by
  refine IsGreatest.csSup_eq ⟨⟨_, (degree h).isLeast_polygonR.1.neg, fun W hW => neg_le.1 (h.deg_le_polygonR hW),
      rfl⟩, ?_⟩
  rintro _ ⟨f, hf, hle, rfl⟩
  exact le_neg.1 ((degree h).polygonR_le hf.neg (fun W => neg_le_neg (hle _ W.2.le)) hx)

theorem IsDiscreteLattice.polygon_natCast (h : IsDiscreteLattice X) {g : ℕ} (hg : g ≤ latticeRank X) :
    polygon X g = -(degree h).polygon g := by
  rw [h.polygon_eq (natCast_mem_Icc hg), (degree h).polygonR_natCast]

/-- `nd_j X = exp (-μ_j X)` (P01 Definition 10.9). -/
theorem IsDiscreteLattice.ndj_eq (h : IsDiscreteLattice X) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ latticeRank X) :
    successiveNormalizedDet X j = Real.exp (-(degree h).succSlope j) := by
  rw [successiveNormalizedDet, ← Nat.cast_pred h1, h.polygon_natCast hj, h.polygon_natCast (by omega), Degree.succSlope]
  congr 1
  ring

/-- PAPER. P01 Definition 10.9: `nd_1 ≤ … ≤ nd_r`. -/
theorem ndj_mono (h : IsDiscreteLattice X) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ latticeRank X) :
    successiveNormalizedDet X i ≤ successiveNormalizedDet X j := by
  rw [h.ndj_eq hi (hij.trans hj), h.ndj_eq (hi.trans hij) hj]
  exact Real.exp_le_exp.2 (neg_le_neg ((degree h).succSlope_anti hi hij hj))

/-- PAPER. After P01 Definition 10.9: `nd_1 = nd_min`. -/
theorem IsDiscreteLattice.ndj_one (h : IsDiscreteLattice X) (h0 : X ≠ ⊥) :
    ENNReal.ofReal (successiveNormalizedDet X 1) = extendedMinNormalizedDet X := by
  rw [h.ndMin_eq, ← (degree h).succSlope_one (h.one_le_rk h0), h.ndj_eq le_rfl (h.one_le_rk h0)]
  rfl

/-- PAPER. After P01 Definition 10.9: `nd_r = η_det`. -/
theorem IsDiscreteLattice.ndj_last (h : IsDiscreteLattice X) (h0 : X ≠ ⊥) :
    successiveNormalizedDet X (latticeRank X) = determinantSmoothing X := by
  rw [h.etaDet_eq_exp ((degree h).succSlope_last (h.one_le_rk h0)).symm, h.ndj_eq (h.one_le_rk h0) le_rfl]
  rfl

/-! ## The steps of the canonical filtration -/

/-- The number `α_i = nd (X_i / X_{i-1})` of Corollary 11.4, for `1 ≤ i ≤ s`. -/
@[expose] noncomputable def stepNd (h : IsDiscreteLattice X) (i : ℕ) : ℝ :=
  normalizedDet (quotientLattice (term h (i - 1)) (term h i))

theorem stepNd_eq_exp (h : IsDiscreteLattice X) (i : ℕ) : stepNd h i = exp (-(degree h).muTerm i) := by
  rw [stepNd, (isLat_along_term h (i.sub_le 1)).nd_eq_exp, Degree.muTerm,
    slope_eq_mu_along h ((degree h).term_mono (i.sub_le 1))]

@[sign] theorem stepNd_pos (h : IsDiscreteLattice X) (i : ℕ) : 0 < stepNd h i := stepNd_eq_exp h i ▸ exp_pos _

/-- Text after P01 Corollary 11.4: `η_det X_i = α_i`. -/
theorem ndMax_term (h : IsDiscreteLattice X) (h1 : 1 ≤ i) (hi : i ≤ (degree h).len) :
    determinantSmoothing (term h i) = stepNd h i := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
  rw [stepNd_eq_exp]
  exact (h.mono ((degree h).term (i + 1)).2.le).etaDet_eq_exp ((muMin_sub h _ _).trans ((degree h).muMinOn_term hi))

/-- Text after P01 Corollary 11.4: `nd_min (X / X_i) = α_(i+1)`. -/
theorem ndMin_along_term (h : IsDiscreteLattice X) (hi : i < (degree h).len) :
    extendedMinNormalizedDet (quotientLattice (term h i) X) = .ofReal (stepNd h (i + 1)) := by
  rw [(((degree h).term i).2.isLat_along h).ndMin_eq, muMax_along h _ ⊤ le_top, (degree h).muMaxOn_term hi,
    stepNd_eq_exp]
  rfl

private theorem exp_neg_le_iff {t : ℝ} (hl : 0 < l) : exp (-t) ≤ l ↔ -log l ≤ t := by
  rw [← le_log_iff_exp_le hl, neg_le]

/-- Corollary 11.4 (a): `X^{≤ λ} = X_i` for `α_i ≤ λ < α_{i+1}`, where `α_0 = 0`, `α_{s+1} = ∞`. -/
theorem below_eq_term_iff (h : IsDiscreteLattice X) (hl : 0 < l) (hi : i ≤ (degree h).len) :
    below h l = term h i ↔ (i = 0 ∨ stepNd h i ≤ l) ∧ (i = (degree h).len ∨ l < stepNd h (i + 1)) := by
  rw [show below h l = term h i ↔ (degree h).ge (-log l) = (degree h).term i from Sat.ext_iff.symm,
    (degree h).ge_eq_term_iff hi, stepNd_eq_exp, stepNd_eq_exp, exp_neg_le_iff hl,
    ← not_le (a := exp _), exp_neg_le_iff hl, not_le]

theorem exists_below_eq_term (h : IsDiscreteLattice X) (l : ℝ) : ∃ i ≤ (degree h).len, below h l = term h i := by
  obtain ⟨i, hi, e⟩ := (degree h).isTerm_iff.1 ⟨-log l, rfl⟩
  exact ⟨i, hi, congrArg Subtype.val e⟩

/-- P01 Lemma 11.6 (b): `X^{≤ λ}` is the largest `X_i` with `nd (X_i / X_{i-1}) ≤ λ`, or `0 = X_0` if there is none. -/
theorem below_eq_term (h : IsDiscreteLattice X) (hl : 0 < l)
    (hi : IsGreatest {i | i = 0 ∨ i ≤ (degree h).len ∧ stepNd h i ≤ l} i) : below h l = term h i := by
  have le : i ≤ (degree h).len := hi.1.elim (fun e => e ▸ Nat.zero_le _) (·.1)
  refine (below_eq_term_iff h hl le).2 ⟨hi.1.imp_right (·.2), le.eq_or_lt.imp_right fun lt => not_le.1 fun next => ?_⟩
  exact absurd (hi.2 (.inr ⟨lt, next⟩)) (by omega)

omit [FiniteDimensional ℝ F] in
@[sign] theorem ndj_pos (X : Submodule ℤ F) (j : ℕ) : 0 < successiveNormalizedDet X j := exp_pos _

/-- After P01 Definition 10.9: `nd_j X = α_i` for `rk X_{i-1} < j ≤ rk X_i`. -/
theorem ndj_eq_stepNd (h : IsDiscreteLattice X) (h1 : latticeRank (term h i) < j)
    (h2 : j ≤ latticeRank (term h (i + 1))) :
    successiveNormalizedDet X j = stepNd h (i + 1) := by
  rw [stepNd_eq_exp, h.ndj_eq (by omega) (h2.trans (h.rk_mono ((degree h).term _).2.le)),
    (degree h).succSlope_eq_muTerm h1 h2]

theorem stepNd_le_ndj_last (h : IsDiscreteLattice X) (h1 : 1 ≤ i) (hi : i ≤ (degree h).len) :
    stepNd h i ≤ successiveNormalizedDet X (latticeRank X) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
  have hlt := (degree h).rk_strictMono ((degree h).term_lt_term i.lt_succ_self hi)
  rw [← ndj_eq_stepNd h hlt le_rfl]
  exact ndj_mono h (Nat.zero_lt_of_lt hlt) ((degree h).rk_le_top _) le_rfl

/-- P01, proof of Corollary 11.4 (a): the first assertion implies the formula for `nd_j X`. -/
theorem ndj_le_iff (h : IsDiscreteLattice X) (hl : 0 < l) (h1 : 1 ≤ j) (hj : j ≤ latticeRank X) :
    successiveNormalizedDet X j ≤ l ↔ j ≤ latticeRank (below h l) := by
  obtain ⟨i, hi, a, b⟩ := (degree h).exists_term_of_le h1 hj
  obtain ⟨i', hi', e⟩ := exists_below_eq_term h l
  obtain ⟨c, d⟩ := (below_eq_term_iff h hl hi').1 e
  have mono {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ (degree h).len) : stepNd h u ≤ stepNd h v := by
    rw [stepNd_eq_exp, stepNd_eq_exp, exp_le_exp, neg_le_neg_iff]
    exact huv.eq_or_lt.elim (fun e => e ▸ le_rfl) fun e => ((degree h).muTerm_lt hu e hv).le
  rw [ndj_eq_stepNd h a b, e]
  rcases le_or_gt i' i with lt | lt
  · refine iff_of_false (not_le.2 ((d.resolve_left (by omega)).trans_le (mono (by omega) (by omega) hi))) (not_le.2 ?_)
    exact ((degree h).rk_mono ((degree h).term_mono lt)).trans_lt a
  · exact iff_of_true ((mono (by omega) lt hi').trans (c.resolve_left (by omega)))
      (b.trans ((degree h).rk_mono ((degree h).term_mono lt)))

/-- Corollary 11.4 (a): `nd_j X = min {λ > 0 : rk X^{≤ λ} ≥ j}`. -/
theorem isLeast_ndj (h : IsDiscreteLattice X) (h1 : 1 ≤ j) (hj : j ≤ latticeRank X) :
    IsLeast {l | 0 < l ∧ j ≤ latticeRank (below h l)} (successiveNormalizedDet X j) :=
  ⟨⟨ndj_pos X j, (ndj_le_iff h (ndj_pos X j) h1 hj).1 le_rfl⟩, fun _ hl => (ndj_le_iff h hl.1 h1 hj).2 hl.2⟩

/-- PAPER. P01 Corollary 11.4 (a): `nd_j X^* = 1 / nd_{r+1-j} X`. -/
theorem ndj_dual (h : IsDiscreteLattice X) (h1 : 1 ≤ j) (hj : j ≤ latticeRank X) :
    successiveNormalizedDet (dual X) j = 1 / successiveNormalizedDet X (latticeRank X + 1 - j) := by
  rw [h.isLat_dual.ndj_eq h1 (h.rk_dual ▸ hj), h.ndj_eq (by omega) (by omega), ← (isoDual h).succSlope_eq,
    (degree h).succSlope_dual h1 hj, one_div, ← exp_neg]
  rfl

/-- A product over the successive slopes, grouped by the steps of a chain on which they are constant. -/
@[to_additive /-- A sum over the successive slopes, grouped by the steps of a chain. -/]
theorem IsSaturatedChain.prod_ndj {M : Type} [CommMonoid M] {Y : ℕ → Submodule ℤ F} {k : ℕ}
    (hY : IsSaturatedChain X Y k) (h : IsDiscreteLattice X)
    {a : ℕ → ℝ} (ha : ∀ i < k, ∀ j, latticeRank (Y i) < j → j ≤ latticeRank (Y (i + 1)) →
      successiveNormalizedDet X j = a i)
    (f : ℝ → M) (hi : i ≤ k) :
    ∏ j ∈ .Icc 1 (latticeRank (Y i)), f (successiveNormalizedDet X j) =
      ∏ l ∈ .range i, f (a l) ^ latticeRank (quotientLattice (Y l) (Y (l + 1))) := by
  change ∏ j ∈ .Ioc 0 (latticeRank (Y i)), f (successiveNormalizedDet X j) = _
  induction i with
  | zero => simp [hY.zero]
  | succ i ih =>
    rw [Finset.prod_range_succ, ← ih (by omega), ← Finset.prod_Ioc_consecutive _ (Nat.zero_le _) (hY.rk_lt h hi).le,
      (hY.isSat_succ hi).rk_along (hY.isLat h hi), ← Nat.card_Ioc, ← Finset.prod_const]
    exact congrArg _ (Finset.prod_congr rfl fun j hj => by
      rw [ha i hi j (Finset.mem_Ioc.1 hj).1 (Finset.mem_Ioc.1 hj).2])

/-- P01, proof of Corollary 11.4 (a): the formula for the product, by (Additivity) along the canonical filtration. -/
private theorem prod_ndj_eq (h : IsDiscreteLattice X) {W : Sat X} (hW : (degree h).IsTerm W) :
    ∏ j ∈ Icc 1 (latticeRank W.1), successiveNormalizedDet X j = covolume W.1 := by
  obtain ⟨i, hi, rfl⟩ := (degree h).isTerm_iff.1 hW
  have chain := (isCanonical_term h).toIsSaturatedChain
  refine (chain.prod_ndj h (fun _ _ _ => ndj_eq_stepNd h) id hi).trans (.trans ?_ (chain.covol_eq_prod h hi).symm)
  exact prod_congr rfl fun l hl => (chain.isLat_along h ((mem_range.1 hl).trans_le hi)).nd_pow

/-- PAPER. P01 Corollary 11.4 (a): `∏_j nd_j X = det X`. -/
theorem prod_ndj (h : IsDiscreteLattice X) : ∏ j ∈ Icc 1 (latticeRank X), successiveNormalizedDet X j = covolume X :=
  prod_ndj_eq h (W := ⊤) (degree h).isTerm_top

theorem rk_below_le (h : IsDiscreteLattice X) (l : ℝ) : latticeRank (below h l) ≤ latticeRank X :=
  (degree h).rk_le_top _

theorem pow_div_covol_below (h : IsDiscreteLattice X) (hl : 0 < l) :
    l ^ latticeRank (below h l) / covolume (below h l) = ∏ j ∈ Icc 1 (latticeRank X),
      max 1 (l / successiveNormalizedDet X j) := by
  rw [← prod_subset (Icc_subset_Icc_right (rk_below_le h l)) fun j hj hj' => max_eq_left ?_,
    prod_congr rfl (g := fun j => l / successiveNormalizedDet X j) fun j hj => max_eq_right ?_, prod_div_distrib,
      prod_const,
    Nat.card_Icc, Nat.add_sub_cancel]
  · exact congrArg _ (prod_ndj_eq h ⟨_, rfl⟩).symm
  · rw [mem_Icc] at hj
    exact (one_le_div (ndj_pos X j)).2 ((ndj_le_iff h hl hj.1 (hj.2.trans (rk_below_le h l))).2 hj.2)
  · rw [mem_Icc] at hj hj'
    exact (div_le_one (ndj_pos X j)).2 (not_le.1 fun e => hj' ⟨hj.1, (ndj_le_iff h hl hj.1 hj.2).1 e⟩).le

/-- PAPER. P01 (11.2), the equation: `max_W λ^(rk W) / det W = ∏_j max {1, λ / nd_j X}`. -/
theorem isGreatest_pow_div_covol (h : IsDiscreteLattice X) (hl : 0 < l) :
    IsGreatest {y | ∃ W ≤ X, y = l ^ latticeRank W / covolume W}
    (∏ j ∈ Icc 1 (latticeRank X), max 1 (l / successiveNormalizedDet X j)) := by
  rw [← pow_div_covol_below h hl]
  exact ⟨⟨_, below_le h l, rfl⟩, fun _ ⟨_, hW, e⟩ => e ▸ pow_div_covol_le h hl hW⟩

/-- The terms have `det X_i ≤ max {1, det X}` (the paragraph on representations after P01 Lemma 11.5). -/
theorem covol_term_le (h : IsDiscreteLattice X) (i : ℕ) : covolume (term h i) ≤ max 1 (covolume X) := by
  have hk : latticeRank (term h i) ≤ latticeRank X := (degree h).rk_le_top _
  have hm {a b} := ndj_mono h (i := a) (j := b)
  rw [← prod_ndj_eq h ((degree h).isTerm_term i), ← prod_ndj h]
  rcases le_total (successiveNormalizedDet X (latticeRank (term h i))) 1 with e | e
  · exact le_max_of_le_left (prod_le_one₀ (fun j _ => (ndj_pos X j).le) fun j hj =>
      (hm (mem_Icc.1 hj).1 (mem_Icc.1 hj).2 hk).trans e)
  · rcases (latticeRank (term h i)).eq_zero_or_pos with e0 | e0
    · simp [e0]
    · refine le_max_of_le_right (prod_le_prod_of_subset_of_one_le₀ (Icc_subset_Icc_right hk)
        (fun j _ => (ndj_pos X j).le) fun j hj hj' => e.trans (hm e0 ?_ (mem_Icc.1 hj).2))
      grind

theorem ndj_le_ndMax (h : IsDiscreteLattice X) (hW : W ≤ X) (h1 : 1 ≤ j) (hj : j ≤ latticeRank W) :
    successiveNormalizedDet X j ≤ determinantSmoothing W := by
  have h' := h.mono hW
  have h0 : W ≠ ⊥ := h'.rk_eq_zero_iff.not.1 (by omega)
  have hm {Y : Submodule ℤ F} (hY : Y ≤ X) (e : W ≤ Y) : j ≤ latticeRank Y := hj.trans ((h.mono hY).rk_mono e)
  rw [← h'.ndj_last h0]
  exact (ndj_le_iff h (ndj_pos _ _) h1 (hm le_rfl hW)).2
    (hm (below_le _ _) (le_below_of_ndMax_le h (ndj_pos _ _) hW (h'.ndj_last h0).ge))

theorem ndMin_along_le_ndj (h : IsDiscreteLattice X) (hs : IsSaturated W X) (h1 : latticeRank W < j)
    (hj : j ≤ latticeRank X) :
    extendedMinNormalizedDet (quotientLattice W X) ≤ .ofReal (successiveNormalizedDet X j) := by
  refine not_lt.1 fun e => h1.not_ge ((isLeast_ndj h (by omega) hj).1.2.trans ?_)
  exact (h.mono hs.le).rk_mono (below_le_of_lt_ndMin h (ndj_pos _ _) hs e)

/-- Corollary 11.4 (b); `P_{m+1} = Y_{m+1} / Y_m`, and `i` stands for the paper's `i - 1`. -/
theorem ndj_mem_Icc (h : IsDiscreteLattice X) {Y : ℕ → Sat X} {p : ℕ} (hY : IsFlag Y p) (hi : i < p)
    (h1 : latticeRank (Y i).1 < j) (h2 : j ≤ latticeRank (Y (i + 1)).1) :
    ⨅ m ∈ Set.Ico i p, extendedMinNormalizedDet (quotientLattice (Y m).1 (Y (m + 1)).1) ≤
      .ofReal (successiveNormalizedDet X j) ∧
      .ofReal (successiveNormalizedDet X j) ≤
        ⨆ m ≤ i, ENNReal.ofReal (determinantSmoothing (quotientLattice (Y m).1 (Y (m + 1)).1)) := by
  constructor
  · refine (iInf_le_ndMin_along h (fun m _ hm => (hY.lt m hm).le) hi.le).trans ?_
    rw [hY.last]
    exact ndMin_along_le_ndj h (Y i).2 h1 (h2.trans ((degree h).rk_le_top _))
  · refine (ENNReal.ofReal_le_ofReal (ndj_le_ndMax h (Y (i + 1)).2.le (by omega) h2)).trans ?_
    simpa [hY.zero, Nat.lt_succ_iff] using
      ndMax_along_le_iSup h (i := 0) (j := i + 1) (fun m _ hm => (hY.lt m (by omega)).le) (Nat.zero_le _)

/-- Corollary 11.4 (b), for the Gram-Schmidt vectors of a basis (indices from `0`):
`min_{i ≥ j} ‖b̃_i‖ ≤ nd_j X ≤ max_{i ≤ j} ‖b̃_i‖`. -/
theorem ndj_mem_Icc_gramSchmidt (h : IsDiscreteLattice X) {r : ℕ} (b : Basis (Fin r) ℤ X) (j : Fin r) :
    (Ici j).inf' nonempty_Ici (fun i => ‖gramSchmidt ℝ (fun m => (b m : F)) i‖) ≤ successiveNormalizedDet X (j + 1) ∧
      successiveNormalizedDet X (j + 1) ≤
        (Iic j).sup' nonempty_Iic fun i => ‖gramSchmidt ℝ (fun m => (b m : F)) i‖ := by
  have hb := h.isBasis b
  let Y (m : ℕ) : Sat X := ⟨_, hb.isSaturated_flag m⟩
  have hal (i : Fin r) : quotientLattice (Y i).1 (Y (i + 1)).1 = _ := along_flag_succ _ i
  have hne := hb.gramSchmidtVector_ne_zero
  have hrk (m) (hm : m ≤ r) : latticeRank (Y m).1 = m := hb.latticeRank_flag hm
  have hY : IsFlag Y r :=
    .of_lt (Sat.ext (flag_zero _)) (Sat.ext ((flag_of_le _ le_rfl).trans hb.spannedLattice_eq)) fun m hm =>
      lt_of_le_of_ne (flag_mono _ m.le_succ) fun e => m.lt_succ_self.ne ((hrk m hm.le).symm.trans (e ▸ hrk _ hm))
  obtain ⟨lower, upper⟩ := ndj_mem_Icc h hY j.2 (j := j + 1) (by rw [hrk _ j.2.le]; omega) (hrk _ j.2).ge
  refine ⟨(ENNReal.ofReal_le_ofReal_iff (ndj_pos _ _).le).1 (le_trans (le_iInf₂ fun m hm => ?_) lower),
    (ENNReal.ofReal_le_ofReal_iff (le_sup'_of_le _ (mem_Iic.2 (le_refl j)) (by positivity))).1
      (upper.trans (iSup₂_le fun m hm => ?_))⟩
  · rw [hal ⟨m, hm.2⟩, (semistable_span_singleton (hne _)).ndMin_eq, nd_span_singleton (hne _)]
    exact ENNReal.ofReal_le_ofReal (inf'_le_of_le _ (b := ⟨m, _⟩) (mem_Ici.2 hm.1) le_rfl)
  · rw [hal ⟨m, hm.trans_lt j.2⟩, (semistable_span_singleton (hne _)).ndMax_eq (isLat_span_singleton (hne _)),
      nd_span_singleton (hne _)]
    exact ENNReal.ofReal_le_ofReal (le_sup'_of_le _ (b := ⟨m, _⟩) (mem_Iic.2 hm) le_rfl)

/-- PAPER. P01 Corollary 11.4 (c): `nd_j X ≤ λ_j X`. -/
theorem ndj_le_lam (h : IsDiscreteLattice X) (h1 : 1 ≤ j) (hj : j ≤ latticeRank X) :
    successiveNormalizedDet X j ≤ successiveMinimum X j := by
  have hl := (isLeast_lam h h1 hj).1
  have h0 := lam_pos h h1 hj
  rw [ndj_le_iff h h0 h1 hj, (isLat_below h _).rk_eq_finrank_linearSpan]
  exact hl.trans (Submodule.finrank_mono (Submodule.span_mono fun z hz => mem_below h h0 hz.1 hz.2))

/-- PAPER. P01 Corollary 11.4 (c): `λ_1 X ≤ √r nd_1 X`. -/
theorem lam_one_le_sqrt_mul_ndj (h : IsDiscreteLattice X) (h0 : X ≠ ⊥) :
    successiveMinimum X 1 ≤ √(latticeRank X) * successiveNormalizedDet X 1 := by
  have hT : term h 1 ≤ X := ((degree h).term 1).2.le
  have lat := h.mono hT
  have ne : term h 1 ≠ ⊥ := (isDestabilizing_term_one h h0).1.2.1
  have before : latticeRank (term h 0) < 1 := (degree h).rk_bot.trans_lt one_pos
  calc successiveMinimum X 1 ≤ √(latticeRank X) * normalizedDet (term h 1) := lam_one_le_sqrt_mul_nd_of_le h hT ne
    _ = √(latticeRank X) * successiveNormalizedDet X 1 := by
        rw [ndj_eq_stepNd h before (Nat.one_le_iff_ne_zero.2 (lat.rk_eq_zero_iff.not.2 ne)), stepNd,
          show term h (0 + 1 - 1) = ⊥ from rfl, along_bot]

end QL.Euclid
