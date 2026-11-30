/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.ApproxInfima
import QL.P01.MaxSlope.Main
import QL.P01.Rank2.Basic
import QL.P01.Weyl.Dim
import QL.P01.MaxSlope.Flag
import QL.P01.Lemmas.LatticeOver
import QL.P01.Square.Alpha
import QL.P01.Square.Theorem
public import QL.P01.ApproxAlgorithm
public import QL.P01.Square.Norms
import QL.Num.Logs.Basic
import QL.Lattice.Euclid.Sub.Primitive
import QL.LinAlg.Positive.Sup

/-! # Forms: Example 17.3, and the text of Sections 14, 17.1, 21.2, 21.5, 22.6 and 25 -/

public section

namespace QL.Text

open Matrix NumberField Module Shape
open scoped MatrixOrder

/-- PAPER. P01 Section 14.1: `τ = max_g t_g`. -/
theorem isGreatest_tau (δ : ℕ) : IsGreatest (tg δ '' Set.Iic δ) (tau δ) := by
  refine ⟨⟨δ / 2, Nat.div_le_self .., ?_⟩, fun _ ⟨_, _, e⟩ => e ▸ tg_le_tau⟩
  obtain ⟨n, rfl | rfl⟩ := δ.even_or_odd'
  · rw [tg, tau, show (2 * n) ^ 2 = 4 * (n * n) by ring, show 2 * n / 2 = n by omega, show 2 * n - n = n by omega]
    omega
  · rw [tg, tau, show (2 * n + 1) ^ 2 = 4 * (n * (n + 1)) + 1 by ring, show (2 * n + 1) / 2 = n by omega,
      show 2 * n + 1 - n = n + 1 by omega]
    omega

/-- PAPER. P01 Section 14.2: for `𝓞 = ℤ`, `φ ≤ e^Ω T` implies `2 μ(W) ≤ Ω` because the Gram determinant of `φ` on `W` is
a positive integer. The general case is Lemma 15.9 (a). -/
theorem two_mul_mu_le_of_gram {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ] {M : HermitianLattice (EN 0) ι}
    {φ : Matrix ι ι (EN 0)} (h : M.IsIntegralForm φ) {Ω : ℝ}
    (hΩ : ∀ v, M.IsAtMostAt v (φ.map v) (Real.exp Ω • M.metric.gram v)) {W : Submodule (𝓞 (EN 0)) (ι → EN 0)}
    (hW : W ≤ M.carrierModule) (h0 : W ≠ ⊥) (b : Basis σ ℤ W) :
    (∃ n : ℤ, 0 < n ∧ (of fun i j => (b i : ι → EN 0) ⬝ᵥ φ *ᵥ b j).det = n) ∧ 2 * M.metric.submoduleSlope W ≤ Ω := by
  obtain ⟨v⟩ : Nonempty (Place (EN 0)) := inferInstance
  let A : Matrix ι σ ℝ := of fun a i => v ((b i).1 a)
  have gram (F : Matrix ι ι ℝ) : Aᵀ * F * A = of fun i j => atPlace v (b i) ⬝ᵥ F *ᵥ atPlace v (b j) := by
    ext i j
    rw [Matrix.mul_assoc]
    rfl
  have hc := M.metric.covol_pos (M.fg_of_le hW)
  have e : M.metric.covol W ^ 2 = (Aᵀ * M.metric.gram v * A).det := by
    rw [M.metric.covol_sq b, gram]
    refine congrArg det (Matrix.ext fun i j => (congrArg mean (funext fun w => ?_)).trans (mean_const _))
    rw [Subsingleton.elim w v, Metric.bilinearAt_real]
    rfl
  have inj : Function.Injective A.mulVec := fun x y hxy =>
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (e ▸ (pow_pos hc 2).ne'.isUnit)) <| by
      simp only [← mulVec_mulVec, hxy]
  have hr : LinearMap.range A.mulVecLin ≤ M.fiber v := by
    rw [range_mulVecLin, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨b i, hW (b i).2, rfl⟩
  have pos := h.posDef_pull inj hr
  obtain ⟨n, hn⟩ := Rank2.isIntegral_iff.1 (IsIntegral.det (M := of fun i j => (b i : ι → EN 0) ⬝ᵥ φ *ᵥ b j)
    fun i j => h.val _ (hW (b i).2) _ (hW (b j).2))
  have hn' : (Aᵀ * φ.map v * A).det = n := by
    rw [← map_intCast v n, ← hn, RingHom.map_det, gram]
    exact congrArg det (Matrix.ext fun i j => (map_form ..).symm)
  have h1 : 0 < n := by exact_mod_cast hn' ▸ pos.det_pos
  have le := pos.posSemidef.det_mono ((hΩ v).pull_le (h.symm.map v) ((M.metric.posDef v).isSymm.smul _) hr)
  have card : Fintype.card σ = moduleRank W := by
    rw [← finrank_eq_card_basis b, finrank_int_eq_moduleRank_mul, finrank_EN, pow_zero, mul_one]
  rw [hn', Matrix.mul_smul, Matrix.smul_mul, det_smul, card] at le
  replace le := Real.log_nonneg (((mod_cast h1 : (1 : ℝ) ≤ n).trans le).trans_eq (congrArg _ e.symm))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp] at le
  have hr : (0 : ℝ) < moduleRank W := Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt moduleRank_eq_zero_iff.1 h0))
  refine ⟨⟨n, h1, hn⟩, ?_⟩
  rw [Metric.submoduleSlope, ← mul_div_assoc, div_le_iff₀' hr, M.metric.deg_eq_covol (M.fg_of_le hW), intCovol_EN,
    finrank_EN]
  norm_num at le ⊢
  linarith

/-! ## Section 17.1 -/

/-- PAPER. The text after Definition 17.1: `φ ≤ G` does not imply `Tr(G⁻¹ φ) ≤ 1` if the rank is at least two. -/
theorem exists_le_not_trace_le {ι : Type} [Fintype ι] [DecidableEq ι] (h : 2 ≤ Fintype.card ι) {G : Matrix ι ι ℝ}
    (hG : G.PosDef) : ∃ φ : Matrix ι ι ℝ, φ.PosDef ∧ φ ≤ G ∧ ¬(G⁻¹ * φ).trace ≤ 1 := by
  refine ⟨G, hG, le_rfl, ?_⟩
  rw [nonsing_inv_mul _ hG.isUnit_det, trace_one, not_le]
  exact_mod_cast h

/-- `Σ = ℤ¹⁰⁰` with `T = ∑ x_i²` and the norming set `{± e_i}`. -/
private noncomputable def cubic : NLat (EN 0) (Fin 100) where
  toHermitianLattice := .free .std
  full := inferInstance
  ideal _ := 1
  ne _ := one_ne_zero
  mod_eq := rfl
  T := 1
  over v := by simp [HermitianLattice.free, HermitianLattice.ofIdeals, Metric.std]
  P _ := {p | ∃ i, p = Pi.single i 1 ∨ p = -Pi.single i 1}
  compact _ := (((Set.finite_range fun i : Fin 100 => (Pi.single i 1 : Fin 100 → ℂ)).union
    (Set.finite_range fun i : Fin 100 => (-Pi.single i 1 : Fin 100 → ℂ))).subset (by
      rintro _ ⟨i, rfl | rfl⟩; exacts [.inl ⟨i, rfl⟩, .inr ⟨i, rfl⟩])).isCompact
  span _ := eq_top_iff.2 ((Pi.basisFun ℂ (Fin 100)).span_eq.ge.trans
    (Submodule.span_mono fun _ ⟨i, e⟩ => ⟨i, .inl (by simp [← e])⟩))
  conj _ := by rintro _ ⟨i, rfl | rfl⟩ <;> exact ⟨i, by simp⟩
  unit _ := by rintro _ ⟨i, rfl | rfl⟩ <;> simp [hermitianProduct_apply, sesq_apply, castVec_single]

/-- `y²` for `y = ∑ x_i`. -/
private noncomputable def sumSq : Matrix (Fin 100) (Fin 100) (EN 0) := vecMulVec 1 1

/-- `φ = T + 10⁴ y²`, `G = 200 T + 2 · 10⁴ y²` and `s = 20200`. -/
private noncomputable def traceForm : MForm (EN 0) (Fin 100) :=
  ⟨cubic.T + (10 ^ 4 : EN 0) • sumSq, (200 : EN 0) • cubic.T + (2 * 10 ^ 4 : EN 0) • sumSq, 20200⟩

/-- By 17.2 (e), for `l = 2` and `G₁ = 100 T`. -/
private theorem trace_example : cubic.IsMajorized traceForm ∧
    (∀ v : Place (EN 0), 10 ^ 6 < ((cubic.T.map v)⁻¹ * traceForm.φ.map v).trace) ∧
      10 ^ 6 < cubic.formOperatorNorm traceForm.φ := by
  have hT : cubic.T = 1 := rfl
  have mem {x} (hx : x ∈ cubic.carrierModule) (i) : IsIntegral ℤ (x i) := HermitianLattice.mem_free.1 hx i
  have sum {x} (hx : x ∈ cubic.carrierModule) : IsIntegral ℤ (∑ i, x i) := .sum _ fun i _ => mem hx i
  have val (x y : Fin 100 → EN 0) : x ⬝ᵥ sumSq *ᵥ y = (∑ i, x i) * ∑ i, y i := by
    simp [sumSq, dotProduct, mulVec, vecMulVec_apply, Finset.sum_mul]
  have at_place (v : Place (EN 0)) : traceForm.φ.map v = 1 + (10 ^ 4 : ℝ) • vecMulVec 1 1 := by
    ext i j
    simp [traceForm, hT, sumSq, one_apply, apply_ite v, map_ofNat]
  have integral_T : cubic.IsIntegralForm cubic.T :=
    HermitianLattice.isIntegralForm_iff.2 ⟨cubic.totPos, fun x hx y hy => by
    simpa [hT, dotProduct] using IsIntegral.sum _ fun i _ => (mem hx i).mul (mem hy i)⟩
  have integral_φ : cubic.IsIntegralForm traceForm.φ := by
    refine HermitianLattice.isIntegralForm_iff.2 ⟨fun v => ?_, fun x hx y hy => ?_⟩
    · rw [at_place]
      exact PosDef.one.add_posSemidef
        (.smul (by simpa using posSemidef_vecMulVec_self_star (1 : Fin 100 → ℝ)) (by positivity))
    · rw [traceForm, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, val]
      exact (integral_T.val x hx y hy).add (.mul (.pow (isIntegral_natCast 10) 4) ((sum hx).mul (sum hy)))
  have first : cubic.IsMajorized (.ofForm cubic.T cubic.T 100) :=
    .ofForm integral_T (x := 1) (by simp) (by simp) (by norm_num)
  have norm_y (v) : ((10 ^ 4 : ℚ) : ℝ) * supFun (cubic.P v) (atPlace v 1) ^ 2 ≤ (10 ^ 4 : ℚ) := by
    have le_one : supFun (cubic.P v) (atPlace v 1) ≤ 1 :=
      supFun_le zero_le_one (by rintro _ ⟨i, rfl | rfl⟩ <;> simp [complexValue_apply, atPlace])
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (supFun_nonneg ..) le_one)
  have condition := first.toTraceCond.sum (K := fun v => traceForm.φ.map v) (fun v => (cubic.totPos v).posSemidef) {()}
    (y := fun _ => 1) (c := fun _ => 10 ^ 4) (s := fun _ => 10 ^ 4) (by simp) (by simp) (fun _ _ => norm_y) fun v =>
      le_of_eq (by ext i j; simp [traceForm, MForm.ofForm, sumSq, map_ofNat])
  refine ⟨⟨?_, integral_φ⟩, fun v => ?_, ?_⟩
  · convert condition using 1 <;> simp [traceForm, MForm.ofForm, sumSq, smul_smul] <;> norm_num
  · rw [at_place, hT]
    simp [trace]
    norm_num
  · obtain ⟨v⟩ : Nonempty (Place (EN 0)) := inferInstance
    have := cubic.leAt_opNorm traceForm.φ v 1 ((cubic.fiber_eq_top v).ge trivial)
    rw [at_place, cubic.over v, hT] at this
    simp [dotProduct, mulVec, one_apply, Finset.sum_add_distrib] at this
    linarith

/-- PAPER. Example 17.3: `Σ = ℤ¹⁰⁰`, and `Y = y²` for `y = ∑ x_i`. -/
theorem traceExample : let Y : Matrix (Fin 100) (Fin 100) (EN 0) := vecMulVec 1 1
    ∃ S : NLat (EN 0) (Fin 100), (∀ i, S.ideal i = 1) ∧ S.T = 1 ∧
      (∀ v, S.P v = {p | ∃ i, p = Pi.single i 1 ∨ p = -Pi.single i 1}) ∧
      let φ := S.T + (10 ^ 4 : EN 0) • Y
      S.IsMajorized ⟨φ, (200 : EN 0) • S.T + (2 * 10 ^ 4 : EN 0) • Y, 20200⟩ ∧
        (∀ v : Place (EN 0), 10 ^ 6 < ((S.T.map v)⁻¹ * φ.map v).trace) ∧ 10 ^ 6 < S.formOperatorNorm φ :=
  ⟨cubic, fun _ => rfl, rfl, fun _ => rfl, trace_example⟩

/-- PAPER. The text after Definition 17.1: `u ↦ ‖u‖_P` is a norm on `Σ_v^*`, at most the norm dual to `T_v`. -/
theorem supFun_norm {E ι : Type} [Field E] [Fintype ι] [DecidableEq ι] (S : NLat E ι) (v : Place E) (u w : ι → ℝ)
    (c : ℝ) :
    supFun (S.P v) (u + w) ≤ supFun (S.P v) u + supFun (S.P v) w ∧ supFun (S.P v) (c • u) = |c| * supFun (S.P v) u ∧
      (supFun (S.P v) u = 0 ↔ u = 0) ∧ supFun (S.P v) u ≤ √(u ⬝ᵥ (S.T.map v)⁻¹ *ᵥ u) := by
  refine ⟨supFun_le (add_nonneg (supFun_nonneg _ _) (supFun_nonneg _ _)) fun p hp => ?_, ?_,
    ⟨S.eq_zero_of_supFun v, fun h => by simp [h, supFun]⟩, S.supFun_le_sqrt v u⟩
  · rw [map_add, Pi.add_apply]
    exact norm_add_le_of_le (le_supFun (S.compact v) u hp) (le_supFun (S.compact v) w hp)
  · simp [supFun, Real.mul_iSup_of_nonneg (abs_nonneg c)]

/-- PAPER. The text after Definition 17.1: `‖u‖_P` may be smaller than the norm dual to `T_v`. -/
theorem supFun_lt : ∃ (r : ℕ) (S : NLat (EN 0) (Fin r)) (u : Fin r → ℝ), ∀ v : Place (EN 0),
    supFun (S.P v) u < √(u ⬝ᵥ (S.T.map v)⁻¹ *ᵥ u) := by
  refine ⟨_, cubic, 1, fun v => (supFun_le zero_le_one ?_).trans_lt (Real.lt_sqrt_of_sq_lt ?_)⟩
  · rintro _ ⟨i, rfl | rfl⟩ <;> simp [complexValue_apply]
  · rw [show cubic.T = 1 from rfl]
    simp

/-! ## Section 21.2 -/

section Singular

open Square

variable {ι κ P Q : Type} [Fintype ι] [Fintype κ] [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
  {σ : ι × κ → ℂ} {s : P → ℝ} {a : P → ι → ℂ} {b : P → κ → ℂ}

/-- The sum of the numbers of one decomposition is at most that of another, by Bessel's inequality. -/
private theorem sum_le_sum_of_isSVD (h : IsSVD σ s a b) {s' : Q → ℝ} {a' : Q → ι → ℂ} {b' : Q → κ → ℂ}
    (h' : IsSVD σ s' a' b') : ∑ i, s i ≤ ∑ j, s' j := by
  have value (i) : (s i : ℂ) = ∑ j, s' j * (inn (a' j) (a i) * inn (b' j) (b i)) := by
    have own : inn σ (tensorOfTwo (a i) (b i)) = s i := by
      simp [h.eq, inn_sum_left, inn_smul_left, inn_tensorOfTwo, h.left _ _, h.right _ _, -Complex.coe_smul]
    rw [← own, h'.eq, inn_sum_left]
    simp only [inn_smul_left, inn_tensorOfTwo]
  have term (i) : s i ≤ ∑ j, s' j * ((‖inn (a' j) (a i)‖ ^ 2 + ‖inn (b' j) (b i)‖ ^ 2) / 2) := by
    rw [← Real.norm_of_nonneg (h.pos i).le, ← Complex.norm_real, value]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h'.pos j).le]
    gcongr
    linarith [two_mul_le_add_sq ‖inn (a' j) (a i)‖ ‖inn (b' j) (b i)‖]
  refine (Finset.sum_le_sum fun i _ => term i).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have left := h.left.sum_norm_inn_sq_le (a' j)
  have right := h.right.sum_norm_inn_sq_le (b' j)
  rw [h'.left.len_eq] at left
  rw [h'.right.len_eq] at right
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
  exact mul_le_of_le_one_right (h'.pos j).le (by linarith)

private theorem card_eq_rank_of_isSVD (h : IsSVD σ s a b) : Fintype.card P = (Matrix.ofPairs σ).rank := by
  have indep : LinearIndependent ℂ a := Fintype.linearIndependent_iff.2 fun c hc i => by
    have sum := h.left.len_sq_sum c
    rw [hc, len_zero, zero_pow two_ne_zero, eq_comm, Finset.sum_eq_zero_iff_of_nonneg (by simp)] at sum
    simpa using sum i (Finset.mem_univ i)
  have range : LinearMap.range (Matrix.ofPairs σ).mulVecLin = .span ℂ (Set.range a) := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨y, rfl⟩
      rw [mulVecLin_apply, h.mulVec]
      exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (s := (s i : ℂ)) (mod_cast (h.pos i).ne'), ← h.mulVec_star]
      exact ⟨_, rfl⟩
  rw [rank, range, finrank_span_eq_card indep]

/-- PAPER. Section 21.2: in every singular value decomposition the number of terms is the rank, and the three norms are
`∑ s_i`, `max s_i` and `(∑ s_i²)^{1/2}`. One exists by `Square.exists_svd`. -/
theorem norms_of_isSVD [DecidableEq κ] (h : IsSVD σ s a b) : Fintype.card P = (Matrix.ofPairs σ).rank ∧
    nucNorm σ = ∑ i, s i ∧ opNorm σ = ⨆ i, s i ∧ len σ = √(∑ i, s i ^ 2) := by
  obtain ⟨a', b', h'⟩ := exists_svd σ
  refine ⟨card_eq_rank_of_isSVD h, ?_, le_antisymm ?_ ?_, ?_⟩
  · exact (nucNorm_eq_sum σ).trans (le_antisymm (sum_le_sum_of_isSVD h' h) (sum_le_sum_of_isSVD h h'))
  · exact (h.opNorm_le_iff (Real.iSup_nonneg fun i => (h.pos i).le)).2 (le_ciSup (Finite.bddAbove_range s))
  · exact Real.iSup_le ((h.opNorm_le_iff (opNorm_nonneg σ)).1 le_rfl) (opNorm_nonneg σ)
  · rw [← h.len_sq, Real.sqrt_sq (len_nonneg σ)]

end Singular

/-! ## Sections 21.5 and 22.6 -/

section Pieces

open Square

variable {E : Type} [Field E] [NumberField E] {δ g m : ℕ} (U : LatData E (Fin δ)) {ϖ ε}

/-- PAPER. Convention 21.12: `pr_*` is a projection of `𝒮` with kernel `𝒮^{e_*}`. -/
theorem projLow_isProjection (hg : g ∈ Set.Ioo 0 δ) {ϖ} {X : Matrix (SST (m • ω δ g)) (SST (m • ω δ g)) E}
    (hX : X.IsSymm) :
    (projLow E hg m X).IsSymm ∧ projLow E hg m (projLow E hg m X) = projLow E hg m X ∧
      (projLow E hg m X = 0 ↔ X ∈ (pieces U hg m ϖ ε).on {α | eStar (tg δ g) ≤ α.1.size}) := by
  have sum (Y) : projLow E hg m Y =
      ∑ α : AlphaEven hg m with α.1.size < eStar (tg δ g), formOf (ssR E α.1.R) (ssComp α.1.R Y) :=
    LinearMap.sum_apply ..
  refine ⟨?_, ?_, projLow_eq_zero_iff U hg hX⟩
  · rw [sum]
    exact Finset.sum_induction _ IsSymm (fun _ _ => .add) isSymm_zero fun α _ =>
      isSymm_formOf Alpha.R_swap_even α.2 _
  · rw [sum (projLow E hg m X), sum X]
    refine Finset.sum_congr rfl fun α hα => congrArg _ ?_
    rw [map_sum, Finset.sum_eq_single_of_mem α hα fun β _ hβ =>
      ssComp_formOf_of_ne (decompHyp hg m) (Subtype.val_injective.ne hβ.symm) _, ssComp_formOf (decompHyp hg m)]

/-- PAPER. After Convention 21.12: the first element of `𝒜_m⁺` is the empty partition, the only one with `|α| < 2`, and
the `α` with `|α| ≥ e_*` form a final segment. Thus `𝒮² = 𝒮^{> ∅}`, and `𝒮^{e_*}` is `𝒮^{≥ α}` for the first `α` of this
segment, or `0` if there is none. -/
theorem ord_eq (hg : g ∈ Set.Ioo 0 δ) {ϖ} (hm : 0 < m) (hϖ : Square.IsProj U Alpha.R ϖ) (hε : IsEps δ g m ε) :
    let C := pieces U hg m ϖ ε
    let A : Set (AlphaEven hg m) := {α | eStar (tg δ g) ≤ α.1.size}
    (⊥ : AlphaEven hg m).1.sh = 0 ∧ (∀ α : AlphaEven hg m, α.1.size < 2 ↔ α = ⊥) ∧ IsUpperSet A ∧
      C.on {α | 2 ≤ α.1.size} = C.gt ⊥ ∧ (∀ α, IsLeast A α → C.on A = C.ge α) ∧ (A = ∅ → C.on A = ⊥) := by
  intro C A
  have lt_two (α : AlphaEven hg m) : α.1.size < 2 ↔ α = ⊥ := by
    obtain ⟨r, hr⟩ := α.2
    exact (by omega : _ ↔ α.1.size = 0).trans (Alpha.size_eq_zero.trans (Subtype.ext_iff (a2 := ⊥)).symm)
  have up : IsUpperSet A := fun _ _ e h => h.trans (Alpha.size_mono e)
  refine ⟨rfl, lt_two, up, congrArg C.on (Set.ext fun α => ?_), fun α hα => congrArg C.on (Set.ext fun β =>
    ⟨fun e => hα.2 e, fun e => up e hα.1⟩),
    fun e => (congrArg C.on e).trans (calculus_filtration U hg hm hϖ hε).1.on_empty⟩
  rw [Set.mem_Ioi, bot_lt_iff_ne_bot, Ne, ← lt_two, not_lt, Set.mem_ofPred_eq]

/-- PAPER. After Lemma 22.17: at every place, a form is determined modulo `𝒮^{e_*}` by its values at `n_Z` or fewer
pairs of vectors, by (Projection) of Proposition 21.13: for real forms `pr_*`, whose kernel is `𝒮^{e_*}`, is
determined. -/
theorem sub_mem_of_values_eq (hg : g ∈ Set.Ioo 0 δ) {ϖ} (hm : 0 < m) (v : Place E) :
    ∃ Z : Finset ((SST (m • ω δ g) → ℂ) × (SST (m • ω δ g) → ℂ)), Z.card ≤ nZ δ m ∧
      (∀ X Y : Matrix _ _ ℝ, X.IsSymm → Y.IsSymm → (∀ z ∈ Z, complexBilin X z.1 z.2 = complexBilin Y z.1 z.2) →
        projLow ℝ hg m X = projLow ℝ hg m Y) ∧
      ∀ X Y : Matrix _ _ E, X.IsSymm → Y.IsSymm →
        (∀ z ∈ Z, complexBilin (X.map v) z.1 z.2 = complexBilin (Y.map v) z.1 z.2) →
        X - Y ∈ (pieces U hg m ϖ ε).on {α | eStar (tg δ g) ≤ α.1.size} := by
  obtain ⟨Z, card, -, bound⟩ := calculus_projection U hg hm v
  have real (X Y : Matrix _ _ ℝ) (hX : X.IsSymm) (hY : Y.IsSymm)
      (h : ∀ z ∈ Z, complexBilin X z.1 z.2 = complexBilin Y z.1 z.2) : projLow ℝ hg m X = projLow ℝ hg m Y := by
    have values (z : Z) : ‖complexBilin (X - Y) z.1.1 z.1.2‖ ≤ 0 := by
      rw [map_sub, Pi.sub_apply, Pi.sub_apply, h z z.2, sub_self, norm_zero]
    have zero := (formNorm_le_iff ((U.weylN _).totPos v) (isSymm_projLow hg _)).1 ((bound _ (hX.sub hY)).trans
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (Real.iSup_le values le_rfl)))
    rw [← sub_eq_zero, ← map_sub]
    ext i j
    simpa [bilin_apply, -map_sub] using zero (Pi.single i 1) (Pi.single j 1)
  refine ⟨Z, card, real, fun X Y hX hY h => (projLow_eq_zero_iff U hg (hX.sub hY)).1 ?_⟩
  have same := real _ _ (hX.map v) (hY.map v) h
  rw [← projLow_map, ← projLow_map] at same
  rw [map_sub, Matrix.map_injective v.injective same, sub_self]

end Pieces

section Orders

open Square Descent

/-- PAPER. Before Lemma 22.17: the form `T - ψ₀²` vanishes at the flag vectors. -/
theorem T_sub_sqf_flag [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] {k δ g j : ℕ} (U : LatData (EN k) (Fin δ))
    (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j) (y : SST ((2 * j) • ω δ g) → EN k) (hy : IsFlagSS _ y) :
    y ⬝ᵥ ((calculus U hg j).L.T - sqf (calculus U hg j).psi₀) *ᵥ y = 0 := by
  have h := valid_calculus U hg j hj
  have e : (calculus U hg j).Q (calculus U hg j).psi₀ = (calculus U hg j).L.T := by
    simp [Calculus.Q, Calculus.Tpsi, h.T_eq]
  have z : TotLe 0 (((1 / 4 : ℚ) : EN k) • (calculus U hg j).L'.T) := totLe_smul_iff.2 fun v => by
    rw [Matrix.map_zero _ (map_zero v)]
    exact (((calculus U hg j).L'.totPos v).posSemidef.smul (by norm_num)).nonneg
  have := (h.reference (ψ := (calculus U hg j).psi₀) (by rw [sub_self, map_zero]; exact ⟨z, by rwa [neg_zero]⟩)).2.2.1
  rw [e] at this
  exact (h.mem_ord_two _ (Calculus.ord_le_space 2 this)).1 this y hy

end Orders

section Rank

variable {E ι : Type} [Field E] [Fintype ι] [DecidableEq ι]

/-- If the norming sets are orbits, a pair `(G, s)` that satisfies the trace condition for `λ T` has `s ≥ λ rk Σ`. -/
theorem mul_card_le {S : NLat E ι} (hS : S.Orbits) (v : Place E) {lam : ℝ} {G : Matrix ι ι E} {s : ℚ}
    (h : S.TraceCond (fun v => lam • S.T.map v) G s) : lam * Fintype.card ι ≤ s := by
  have hs : (0 : ℝ) < s := mod_cast h.s_pos
  obtain hl | hl := le_or_gt lam 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hl (Nat.cast_nonneg _)).trans hs.le
  have hT := S.totPos v
  have hG := h.pos v
  have h₁ := ((hS v).trace_le hT (S.unit v) hG.posSemidef).trans
    (mul_le_mul_of_nonneg_right (h.sup_le v) (Nat.cast_nonneg _))
  have h₂ := h.trace_le v
  generalize S.T.map v = T, G.map v = G at *
  have h₃ := Matrix.trace_inv_mul_nonneg hT (hG.inv.posSemidef.conjTranspose_mul_mul_same ((s : ℝ)⁻¹ • G - T))
  have eT := hT.isUnit.invertible
  have eG := hG.isUnit.invertible
  have e : T⁻¹ * (((s : ℝ)⁻¹ • G - T)ᴴ * G⁻¹ * ((s : ℝ)⁻¹ • G - T)) =
      ((s : ℝ)⁻¹ * (s : ℝ)⁻¹) • (T⁻¹ * G) - (2 * (s : ℝ)⁻¹) • 1 + G⁻¹ * T := by
    rw [show ((s : ℝ)⁻¹ • G - T)ᴴ = _ from (hG.isHermitian.smul (IsSelfAdjoint.all _)).sub hT.isHermitian]
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    module
  rw [e, trace_add, trace_sub, trace_smul, trace_smul, trace_one] at h₃
  rw [Matrix.mul_smul, trace_smul] at h₂
  simp only [smul_eq_mul] at h₂ h₃
  have h₄ : Fintype.card ι ≤ s * (G⁻¹ * T).trace := by
    have := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (s : ℝ)⁻¹ * (s : ℝ)⁻¹ by positivity)
    have e' : (s : ℝ)⁻¹ * (s : ℝ)⁻¹ * (s * Fintype.card ι) = (s : ℝ)⁻¹ * Fintype.card ι := by field_simp
    rw [← inv_mul_le_iff₀ hs]
    linarith
  nlinarith

/-- PAPER. After Lemma 22.17: every pair `(G, s)` that satisfies the trace condition for `λ T` on `Σ = L_ν` has
`s ≥ λ rk Σ`. -/
theorem mul_rk_le [NumberField E] [IsTotallyReal E] {δ : ℕ} (U : LatData E (Fin δ)) (ν : Shape δ) {lam : ℝ}
    {G : Matrix (SST ν) (SST ν) E} {s : ℚ} (h : (U.weylN ν).TraceCond (fun v => lam • (U.weylN ν).T.map v) G s) :
    lam * (U.weylN ν).rank ≤ s := by
  rw [HermitianLattice.rk_eq_card]
  exact mul_card_le (U.orbits_weylN ν) (Classical.arbitrary _) h

end Rank

/-! ## Section 25 -/

variable {δ k : ℕ}

/-- PAPER. Overview, on Theorem 25.1 (a): `μ_max(L_ν(U))` exceeds `p_U(ν)` by at most a term that is logarithmic in the
number of columns. -/
theorem muMax_weyl_le_log {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜]
    (U : HermitianLattice E (Fin δ) 𝕜) [U.Full] {ν : Shape δ} (hν : ν ≠ 0) :
    (weylLattice ν U).muMax ≤ (ν.eval U.polygon + δ ^ 2 / 4 * Real.log (ν.cols + δ) : ℝ) :=
  (U.muMax_weyl_le hν).trans (EReal.coe_le_coe_iff.2 (by linarith [ν.log_ddProd_le]))

private theorem exists_isFlagFor (U : HermitianLattice (EN k) (Fin δ)) [U.Full] (ν : Shape δ) :
    ∃ W : ℕ → U.Saturated, IsFlagFor ν W := by
  refine ⟨fun g => U.saturatedCut (.span _ (basisVec 1 '' {a | a.1 < g})), fun g hg => ?_, fun g g' _ _ =>
    (le_total g g').imp ?_ ?_⟩
  · change moduleRank (U.intersection _) = g
    rw [moduleRank, HermitianLattice.span_intersection, HermitianLattice.Full.span_eq, top_inf_eq,
      finrank_span_basisVec_lt _ (not_lt.1 (mt ν.mult_of_lt hg))]
  all_goals exact fun h x hx => ⟨hx.1, Submodule.span_mono (Set.image_mono fun a ha => lt_of_lt_of_le ha h) hx.2⟩

/-- PAPER. Section 25, second sentence: there is an integral form `φ` on `L_ν(U)` for which `(log |φ|_T) / 2` exceeds
`p_U(ν)` by at most a term that, for fixed `N = 2^k` and `δ`, is logarithmic in the number of columns. -/
theorem exists_isIntegralForm_log (U : HermitianLattice (EN k) (Fin δ)) [U.Full] {ν : Shape δ} (hν : ν ≠ 0) :
    ∃ φ, (weylLattice ν U).IsIntegralForm φ ∧ Real.log ((weylLattice ν U).formOperatorNorm φ) / 2 ≤
      ν.eval U.polygon + (3 / 2 * Real.log (2 * 2 ^ k) + δ ^ 2 * Real.log (ν.cols + δ)) := by
  obtain ⟨W, hW⟩ := exists_isFlagFor U ν
  obtain ⟨_, ⟨⟨φ, hφ, rfl⟩, -⟩, -, -, le⟩ := duality_forms hν hW
  exact ⟨φ, hφ, by linarith [U.log_error_le ν (N := 2 ^ k) (by positivity)]⟩

open Alg Approx

/-- The logarithm of the operator norm of the integral form exceeds the logarithm of the bound by at most
`log rk L_ν(U)`, by Lemma 17.2 (a). -/
theorem log_opNorm_le (U : LatData (EN k) (Fin δ)) {ν : Shape δ} {c : MForm (EN k) (SST ν)}
    (hc : (U.weylN ν).IsMajorized c) :
    Real.log ((U.weylN ν).formOperatorNorm c.φ) ≤ c.logBound + Real.log (weylLattice ν U.lat).rank := by
  have s_pos : (0 : ℝ) < c.s := mod_cast hc.s_pos
  have dim_pos : (0 : ℝ) < dimV ν := mod_cast dimV_pos ν
  have ne_bot : (U.weylN ν).carrierModule ≠ ⊥ := fun e =>
    Fintype.card_ne_zero ((U.weylN ν).rk_eq_card.symm.trans (moduleRank_eq_zero_iff.2 e))
  rw [rk_weylLattice, MForm.logBound, ← Real.log_mul s_pos.ne' dim_pos.ne']
  refine Real.log_le_log (hc.integral.opNorm_pos ne_bot) (HermitianLattice.opNorm_le (by positivity) fun v x _ => ?_)
  rw [(U.weylN ν).over v, dimV_eq_card]
  exact quad_mono ((hc.le v).trans (hc.le_of_orbit (U.orbits_weylN ν v))) x

/-- PAPER. Section 25.1, comparison with Theorem 14.1. The text `run` is Approx with any last line; that of Approx reads
the output off the chain `𝒲 = r.1` and the table `r.2` of majorized forms with which the outer iterations end. In every
execution `p_𝒲 ≤ p_U`, and the forms have the two bounds that are printed there, with `A_* = η / (4 τ)`. -/
theorem end_sure [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] (U : LatData (EN k) (Fin δ)) (hδ : 2 ≤ δ) {η : ℚ} (h₀ : 0 < η)
    (h₁ : η ≤ 1) :
    let D := DOf (2 ^ k) δ η
    let run (α : Type) (last : ℕ → List U.Sub × (kitOf U η).Tab D → Alg (Two (EN k)) α) : Alg (Two (EN k)) α := do
      let n ← Alg.step [17, 15, 0] (mcOf (2 ^ k) δ η, MOf (2 ^ k) δ η, D, par k δ η)
      let b ← Test.scale U U.T
      let a ← slackText U b
      let O ← (ones U η D).inl
      let C ← initText U D b (scaleOf (2 ^ k) a.1 a.2)
      let r ← (cycles n.2.1 η O C (ends U) a.2).subst (calls U η)
      last n.1 r
    approx U η = (run _ fun mc r => Alg.step [17, 15, 3] (output U mc r.1 r.2)) ∧
    (run _ fun _ r => .pure r).Sure ⊤ fun r => let p := U.lat.polygonOf (U.lat.satSet r.1)
      (∀ g ≤ δ, p g ≤ U.lat.polygon g) ∧ ∀ ν : Shape δ, ν.IsReduced → ν ≠ 0 → ν.cols ≤ D →
        (U.weylN ν).IsMajorized (r.2.get ν) ∧
        MForm.logBound (r.2.get ν) ≤ 2 * ν.eval p + η / (4 * tau δ) * ν.f + Boot.cErr Const.Cc (2 ^ k) δ ν.cols ∧
        Real.log ((U.weylN ν).formOperatorNorm (r.2.get ν).φ) ≤
          MForm.logBound (r.2.get ν) + Real.log (weylLattice ν U.lat).rank := by
  have h : ParOk (2 ^ k, δ, η) := ⟨Nat.one_le_two_pow, hδ, h₀, h₁⟩
  refine ⟨rfl, ?_⟩
  refine .step_bind ((Test.plain_scale ..).sure_bind ((plain_slackText ..).sure_bind ?_))
  refine .bind (.inl (ones_sure U h)) fun O hO => (plain_initText ..).sure_bind ?_
  obtain ⟨start, Astar_lt⟩ := inv_approx U h hO
  refine .bind (.subst (calls_sure U h) (start.cycles_sure Const.boot_good Astar_lt)) ?_
  rintro ⟨W, C⟩ ⟨final, -⟩
  refine .pure ⟨fun g hg => U.lat.degree.polygonOf_le_polygon final.bot final.top (hg.trans rk_top.ge),
    fun ν reduced ne cols_le => ?_⟩
  have majorized : (U.weylN ν).IsMajorized (C.get ν) := final.family ν reduced ne cols_le
  have slack := (Model.H_of_isReduced reduced).ge.trans (final.slack.le ν reduced ne cols_le)
  rw [cast_astar (P := setting h)] at slack
  exact ⟨majorized, slack, log_opNorm_le U majorized⟩

end QL.Text
