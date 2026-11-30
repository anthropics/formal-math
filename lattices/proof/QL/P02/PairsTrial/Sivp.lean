/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Prob.Test.Solvers
import QL.P02.Probe.Properties
import QL.P02.PairsTrial.Mirror
public import QL.P02.Probe.Coins
import QL.Text.Alg.Loops.Lifts
import QL.Lattice.Smoothing.Closure
import QL.P02.Hidden
import QL.P02.Haar.Hom
import QL.Num.Field.Grid
import QL.Num.Logs.Basic
import QL.Lattice.Reduce.Reduced
import QL.Lattice.Smoothing.Bounds
public import QL.Algo.Problems.Blind

/-! # Paper 2, Section 16.1: the reduction from SIVP to `HSVP^±` on `𝒲_n` -/

public section

namespace QL.P02.Rand

open Euclid Module Real Submodule Matrix End Alg
open scoped ENNReal Pointwise

/-! ## Lemma 16.3: a short vector outside a subspace -/

section
variable {n : ℕ} {g δ σ : ℚ} {B : QMat n}

/-- The success probability of `ask` for `A` on `𝒲_n` is at least `δ`. -/
@[expose] def Succeeds {β : Type} (δ : ℝ) (ask : IMat n → PMF (Option β)) (A : Common.Search (QMat n) fun _ => β) :
    Prop :=
  δ ≤ (WnZ n).expectation fun H => A.wins (ratM H) (ask H)

/-- The success probability on `𝒲_n`. -/
theorem success_Wn {β : Type} (𝒪 : Common.RandomFunction (QMat n) fun _ => β) (A : Common.Search (QMat n) fun _ => β) :
    𝒪.success A (randomLattice n) = (End.WnZ n).expectation fun H => A.wins (ratM H) (𝒪 (ratM H)) := by
  rw [Common.RandomFunction.success_eq_ex, randomLattice_eq, PMF.ex_map_eq (f := fun x => A.wins x (𝒪 x))]

/-- With probability at least `x`, a vector outside `V'` of norm at most `ρ` is returned, for every proper subspace
`V'`. -/
@[expose] def Avoids (μ : PMF (Option (QVec n))) (ρ x : ℝ) : Prop :=
  ∀ V' : Submodule ℝ (Vec (Fin n)), V' ≠ ⊤ → x ≤ μ.prob {o | ∃ w, o = some w ∧ toSpace w ∉ V' ∧ ‖toSpace w‖ ≤ ρ}

theorem validPm_false (ask : IMat n → PMF (Option (QVec n × Bool))) (H : IMat n) :
    validPm (exact n) ask g false H = (ask H).map (dualSol g H) := rfl

theorem Range.cast_le (h : Range n δ) : 2 * (2⁻¹ : ℝ) ^ n ≤ δ := by simpa using (Rat.cast_le (K := ℝ)).2 h.le

theorem Range.pos (h : Range n δ) : 0 < δ := lt_of_lt_of_le (by positivity) h.le

/-- The loss in Corollary 15.3 is small. -/
theorem Range.loss_le (h : Range n δ) : (2 : ℝ) ^ (-1.1 * n : ℝ) ≤ δ / 256 := by logs [large_real h.large, h.le]

/-- For typical `ℒ` and `Y = S ℒ^*`: `λ₁(Y) ≥ √n/10`, so `η_(2^(-n))(Y^*) ≤ 10`, and `Y^* = S⁻¹ ℒ` is `10`-smooth. -/
theorem Typical.isSmooth (hn : 1 ≤ n) {H : IMat n} (h : Typical H) :
    IsSmooth (2⁻¹ ^ n) 10 ((dilation n : ℝ)⁻¹ • latI H) := by
  have full : IsFullRankLattice (yLat H) := full_yLat h.hnf.det_ne_zero
  have long : √n / 10 ≤ successiveMinimum (yLat H) 1 := by
    grw [lam_smul (full_latI h.hnf.det_ne_zero).dual.isLattice, abs_of_pos (by positivity), ← h.le_lam_dual]
    exact le_of_eq (by field_simp)
  have smoothing : Euclid.smoothingParameter (2⁻¹ ^ n) (Euclid.dual (yLat H)) ≤ 10 := by
    have transfer := Euclid.eta_two_pow_le full.dual.isLattice
    grw [full.dual.rk_eq_fin, full.isLattice.dual_dual, ← long] at transfer
    exact transfer.trans_eq (by field_simp)
  rw [← dual_yLat h.hnf.det_ne_zero]
  exact isSmooth_of_smoothing_le (by positivity) full.dual.isLattice (full.dual.ne_bot_fin hn) smoothing

/-- A lattice has a basis with `‖B̃‖ ≤ λ_n` (Fact 2.1 (b)). -/
theorem exists_isBasis_gsMax_le {L : Submodule ℤ (Vec (Fin n))} (hL : IsFullRankLattice L) (hn : 1 ≤ n) :
    ∃ b : Fin (latticeRank L) → Vec (Fin n), IsBasis b L ∧ maxGramSchmidtNorm b ≤ successiveMinimum L n := by
  obtain ⟨u, full, norm_eq⟩ := exists_isFull_lam hL.isLattice
  obtain ⟨b, basis, gs_le⟩ := exists_isBasis_gramSchmidtVector_le hL.isLattice full
  refine ⟨b, basis, maxGramSchmidtNorm_le (lam_pos hL.isLattice hn hL.rk_eq_fin.ge).le fun i => ?_⟩
  grw [gs_le i, norm_gramSchmidtVector_le u i, norm_eq i]
  exact lam_mono hL.isLattice (i.2.trans_le hL.rk_eq_fin.le) hL.rk_eq_fin.ge

/-- The first step in the proof of Lemma 16.3: `η_(10⁻³)(L; 𝒯) ≤ r σ / √2`. -/
theorem etaOn_typical_le (hn : nZero ≤ n) {L : Submodule ℤ (Vec (Fin n))} (hL : IsFullRankLattice L) {σ : ℝ}
    (hσ : 150 * √n * successiveMinimum L n ≤ σ) : etaOn (10⁻¹ ^ 3) L {H | Typical H} ≤ rW n * σ / √2 := by
  have one : 1 ≤ n := one_le_of_large hn
  have lam_pos : 0 < successiveMinimum L n := lam_pos hL.isLattice one hL.rk_eq_fin.ge
  have σ_pos : 0 < σ := lt_of_lt_of_le (by positivity) hσ
  have width : √2 * 1 * (successiveMinimum L n * 10) ≤ rW n * σ := by logs [rW]
  have small : 10 ^ 4 * n ^ 2 * (2 : ℝ)⁻¹ ^ n ≤ 1 := by logs [large_real hn]
  have power : (1 + 2⁻¹ ^ n : ℝ) ^ n ^ 2 - 1 ≤ 2 * ((n ^ 2 : ℕ) * 2⁻¹ ^ n) :=
    one_add_pow_sub_one_le (by positivity) (by push_cast; linarith)
  refine (etaOn_le_iff (fun H h => (h.eligible hn).1) (by positivity)).2 fun H h => ?_
  have full : IsFullRankLattice ((dilation n : ℝ)⁻¹ • latI H) := (full_latI h.hnf.det_ne_zero).smul (by positivity)
  obtain ⟨b, basis, gs_le⟩ := exists_isBasis_gsMax_le hL one
  obtain ⟨T, -, swap⟩ := exists_transpose (n := n)
  obtain ⟨lattice, rank, -⟩ := latTensor_full full hL
  have smooth : IsSmooth (2⁻¹ ^ n) (1 * (successiveMinimum L n * 10)) (latTensor L ((dilation n : ℝ)⁻¹ • latI H)) :=
    ((h.isSmooth one).tensor (by positivity) (by norm_num) lam_pos full.isLattice basis gs_le).of_img
      (A := (T.toLinearEquiv : MS n →ₗ[ℝ] MS n)) (by positivity) (by positivity) one_pos (latTensor_full hL full).1
      (fun x _ => by simp) lattice (swap ..).le fun y hy => subset_span ((swap ..).ge hy)
  rw [one_mul] at smooth
  grw [← dual_yLat h.hnf.det_ne_zero,
    smoothing_le_iff one hL.isLattice (hL.ne_bot_fin one) (full_yLat h.hnf.det_ne_zero) σ_pos
    (by norm_num), dual_yLat h.hnf.det_ne_zero,
    smooth.rhoSet_scale_le (by positivity) (by positivity) lattice rank.le le_rfl width, one_pow, rpow_one, power]
  push_cast
  linarith

/-- The sums for the two cases add up to at least `0.99 δ`, as `δ - 2^(1 - 1.1 n) ≥ 0.99 δ`. -/
theorem le_tsum_pValid (h : Range n δ) {ask : IMat n → PMF (Option (QVec n × Bool))}
    (ha : Succeeds δ ask (HermiteSVPOrDual n g)) : 0.99 * δ ≤
      ∑' H : {H : IMat n | Typical H}, (WnZ n).real H * pValid (validPm (exact n) ask g false) H +
        ∑' H : {H : IMat n | Typical H}, (WnZ n).real H * pValid (validPm (exact n) ask g true) H := by
  have large : (1000 : ℝ) ≤ n := large_real h.large
  have mem : ∀ H, pValid (validPm (exact n) ask g false) H ∈ Set.Icc 0 1 := pValid_mem
  have mirrored (H : IMat n) : (mirror (exact n) ask H).prob {o | ∃ A H' a, o = some (A, H', a) ∧
      a ∈ {a | ∃ u, a = some (u, false) ∧ (HermiteSVPOrDual n g).IsSolution (ratM H') (u, false)}} =
        pValid (validPm (exact n) ask g true) H := by
    refine ((PMF.pr_map ..).trans (congrArg _ (Set.ext fun o => ?_))).symm
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Option.ne_none_iff_exists', primalSol_eq_some]
    constructor
    · rintro ⟨_, A, H', u, rfl, short, -⟩
      exact ⟨A, H', _, rfl, u, rfl, short⟩
    · rintro ⟨A, H', _, rfl, u, rfl, short⟩
      exact ⟨_, A, H', u, rfl, short, rfl⟩
  have primal := le_tsum_mirror_held h.large ask fun H =>
    {a | ∃ u, a = some (u, false) ∧ (HermiteSVPOrDual n g).IsSolution (ratM H) (u, false)}
  simp only [mirrored] at primal
  have dual : (WnZ n).expectation (pValid (validPm (exact n) ask g false)) ≤ ∑' H : {H : IMat n | Typical H},
      (WnZ n).real H * pValid (validPm (exact n) ask g false) H + (WnZ n).prob {H | Typical H}ᶜ := by
    rw [PMF.tsum_subtype_mul]
    exact PMF.ex_le_ex_add_pr (fun H => (mem H).2) (Set.indicator_nonneg fun H _ => (mem H).1)
      fun H _ typical => (Set.indicator_of_mem (not_not.1 typical) _).ge
  have both : (WnZ n).expectation (fun H => (HermiteSVPOrDual n g).wins (ratM H) (ask H)) ≤
      (WnZ n).expectation (pValid (validPm (exact n) ask g false)) +
      (WnZ n).expectation fun H =>
        (ask H).prob {a | ∃ u, a = some (u, false) ∧ (HermiteSVPOrDual n g).IsSolution (ratM H) (u, false)} := by
    rw [← PMF.HasEx.ex_add]
    refine PMF.ex_le_ex fun H _ => ?_
    rw [pValid, validPm_false, PMF.pr_map]
    refine le_trans (PMF.pr_mono _ ?_) (PMF.pr_union_le ..)
    rintro _ ⟨⟨u, _ | _⟩, rfl, hu⟩
    · exact .inr ⟨u, rfl, hu⟩
    · exact .inl (Option.ne_none_iff_exists'.2 ⟨u, dualSol_eq_some.2 ⟨rfl, sol_hermiteSVPOrDual_iff.1 hu⟩⟩)
  have atypical : (2 : ℝ) ^ (-1.2 * n : ℝ) ≤ 2 ^ (-1.1 * n : ℝ) := rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  rw [PMF.pr_compl] at dual
  calc 0.99 * δ ≤ δ - 2 * (2 : ℝ) ^ (-1.1 * n : ℝ) := by linarith [h.loss_le, Rat.cast_pos (K := ℝ).2 h.pos]
    _ ≤ _ := by linarith [ha.trans both, le_pr_typical h.large]

/-- Proposition 14.7 (d), combined: a short vector outside `V'` is returned with probability at least
`0.27 f - 2 e^(-20n)`. -/
theorem le_pr_outside {s : ℚ} {σ g : ℝ} {valid : IMat n → PMF (Option (QVec n))} {E : Set (IMat n)}
    (h : ProbeInput B s σ) (hg : 0 < g) (hv : ValidOk g valid) (hE : ∀ H ∈ E, Eligible H)
    {M'' : Submodule ℤ (Vec (Fin n))} (le : M'' ≤ Common.latticeOf B) (h0 : M'' ≠ ⊥)
    (smooth : etaOn (10⁻¹ ^ 3) M'' E ≤ rW n * σ / √2) {V' : Submodule ℝ (Vec (Fin n))}
    (hV : ¬∀ v ∈ M'', v ∈ V') : 0.27 * fIn valid B s E σ - 2 * exp (-20 * n) ≤
      (probeLaw valid B s σ).prob {r | ∃ w, r.vec = some w ∧ toSpace w ∉ V' ∧ ‖toSpace w‖ ≤ 2 * g * σ} := by
  have cases : {r : Run n | r.In E} ⊆ ({r | ∃ w, r.vec = some w ∧ toSpace w ∉ V' ∧ ‖toSpace w‖ ≤ 2 * g * σ} ∪
      {r | r.In E ∧ ∃ w, r.vec = some w ∧ toSpace w ∈ V'})
        ∪ {r | ∃ w, r.vec = some w ∧ 2 * g * σ < ‖toSpace w‖} := by
    intro r hr
    obtain ⟨H, U, u, run, -⟩ := id hr
    have vec : r.vec = some ((dilation n : ℚ) • U *ᵥ u) := by simp [Run.vec, run]
    by_cases mem : toSpace ((dilation n : ℚ) • U *ᵥ u) ∈ V'
    · exact .inl (.inr ⟨hr, _, vec, mem⟩)
    · exact (le_or_gt _ _).imp (fun short => .inl ⟨_, vec, mem, short⟩) fun long => ⟨_, vec, long⟩
  have union := PMF.pr_mono (probeLaw valid B s σ) cases
  obtain ⟨long, inside⟩ := nondegenerate h hg hv hE le h0
  grw [PMF.pr_union_le, PMF.pr_union_le, inside smooth V' hV, long] at union
  unfold fIn at *
  linarith

theorem probeInput_of_le (hn : nZero ≤ n) (hB : B.det ≠ 0)
    (hσ : 150 * √n * successiveMinimum (Common.latticeOf B) n ≤ σ) :
    ProbeInput B σ σ :=
  have one := one_le_of_large hn
  have := lam_pos (full_ratLat hB).isLattice one (full_ratLat hB).rk_eq_fin.ge
  probeInput_same hn hB (Rat.cast_pos.1 (lt_of_lt_of_le (by positivity) hσ))

/-- PAPER. P02 Lemma 16.3. -/
theorem shortOutside (hn : nZero ≤ n) (hg : 0 < g) (le : 2 * 2⁻¹ ^ n ≤ δ) (le' : δ ≤ 1)
    {𝒪 : Common.RandomFunction (RatMatrix n n) fun _ => QVec n × Bool}
    (success : δ ≤ 𝒪.success (HermiteSVPOrDual n g) (randomLattice n)) (hB : Common.HasIndependentColumns B)
    (hσ : 150 * √n * successiveMinimum (Common.latticeOf B) n ≤ σ) {V' : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hV' : V' ≠ ⊤) :
    0.02 * δ ≤ (probePm (exact n) (fun H => 𝒪 (ratM H)) g B σ).prob
      {r | ∃ w, r.2 = some w ∧ toSpace w ∉ V' ∧ ‖toSpace w‖ ≤ 2 * g * σ} := by
  have h : Range n δ := ⟨hn, le, le'⟩
  have one : 1 ≤ n := one_le_of_large hn
  have det : B.det ≠ 0 := Common.isBasis_iff_det.1 hB
  have full : IsFullRankLattice (Common.latticeOf B) := full_ratLat det
  have input := probeInput_of_le hn det hσ
  have smooth := etaOn_typical_le hn full hσ
  have eligible (H) (hH : H ∈ {H : IMat n | Typical H}) : Eligible H := (hH.eligible hn).1
  have sums := le_tsum_pValid h (success.trans_eq (success_Wn ..))
  generalize (fun H : IMat n => 𝒪 (ratM H)) = ask at sums ⊢
  let f (b : Bool) : ℝ := fIn (validPm (exact n) ask g b) B σ {H | Typical H} σ
  have top (b) : 0.17 * ∑' H : {H : IMat n | Typical H}, (WnZ n).real H * pValid (validPm (exact n) ask g b) H ≤ f b :=
    le_fIn input eligible smooth
  have mean : 0.084 * δ ≤ (f false + f true) / 2 :=
    calc 0.084 * δ ≤ 1 / 2 * 0.17 * (0.99 * δ : ℝ) := by linarith [Rat.cast_pos (K := ℝ).2 h.pos]
      _ ≤ _ := by linarith [top false, top true]
  have outside (b) : 0.27 * f b - 2 * exp (-20 * n) ≤ (probeLaw (validPm (exact n) ask g b) B σ σ).prob
      (Run.out ⁻¹' {r | ∃ w, r.2 = some w ∧ toSpace w ∉ V' ∧ ‖toSpace w‖ ≤ 2 * g * σ}) :=
    le_pr_outside input (mod_cast hg) (validOk_validPm hn hg ask b) eligible le_rfl (full.ne_bot_fin one) smooth
      fun mem => hV' (top_le_iff.1 (full.top.ge.trans (span_le.2 mem)))
  have coin : probePm (exact n) ask g B σ =
      ((PMF.uniformOfFintype Bool).bind fun b => probeLaw (validPm (exact n) ask g b) B σ σ).map Run.out := by
    simp only [probePm, noise_exact one σ input.pos, exact_draw, probe_exact, Bind.bind, PMF.map_bind]
    rfl
  have small : 1000 * exp (-20 * n) ≤ 2⁻¹ ^ n := by logs
  rw [coin, PMF.pr_map, PMF.pr_bind, PMF.ex_bool, real_bit, real_bit]
  calc 0.02 * δ ≤ 0.27 * (0.084 * δ) - 2 * exp (-20 * n) := by linarith [h.cast_le, exp_pos (-20 * n)]
    _ ≤ _ := by linarith [outside false, outside true]

/-- Lemma 16.3 for an oracle that is defined on the Hermite normal forms. -/
theorem avoids_probePm (h : Range n δ) (hg : 0 < g) {ask : IMat n → PMF (Option (QVec n × Bool))}
    (ha : Succeeds δ ask (HermiteSVPOrDual n g)) (hB : B.det ≠ 0)
    (hσ : 150 * √n * successiveMinimum (Common.latticeOf B) n ≤ σ) :
    Avoids ((probePm (exact n) ask g B σ).map Prod.snd) (2 * g * σ) (0.02 * δ) := fun _ hV' => by
  have bound := shortOutside h.large hg h.le h.le_one (𝒪 := fun X => ask (X.map Rat.num))
    (by simpa only [success_Wn, Matrix.map_num_intCast, Succeeds] using ha) (Common.isBasis_iff_det.2 hB) hσ hV'
  simp only [Matrix.map_num_intCast] at bound
  rwa [PMF.pr_map]

end

/-! ## Proposition 16.1: the algorithm, given the runs of the query procedure -/

section
variable {n : ℕ}

/-- `v` solves `SIVP` within `γ`. -/
@[expose] def IsSivp (B : QMat n) (γ : ℝ) (v : List (QVec n)) : Prop :=
  IsFull (Common.latticeOf B) (fam v) ∧ ∀ u ∈ v, ‖toSpace u‖ ≤ γ * Euclid.successiveMinimum (Common.latticeOf B) n

/-- The returned vectors lie in the lattice. -/
@[expose] def runAns : AllowedAnswers (runSig n) :=
  fun q o => q.1.det ≠ 0 → 0 < q.2 → ∀ w ∈ o, toSpace w ∈ Common.latticeOf q.1

variable {B : QMat n} {g δ σ ρ : ℚ} {J : ℕ} {l : List (QVec n)}

theorem lll_cols (hB : B.det ≠ 0) :
    Indep (lll (cols B)) ∧ (lll (cols B)).length = n ∧ latL (lll (cols B)) = Common.latticeOf B ∧
      IsSiegelReduced (fam (lll (cols B))) :=
  have ⟨indep, lattice, length, reduced, _⟩ := (indep_cols_iff.2 hB).lll
  ⟨indep, length.trans (length_cols B), lattice.trans (lat_eq_latL B).symm, reduced⟩

theorem sigmaTop_pos (l : List (QVec n)) : 0 < sigmaTop l := by unfold sigmaTop; positivity

theorem normSq_le_iff {u : QVec n} (hρ : 0 ≤ ρ) : normSq u ≤ ρ ^ 2 ↔ ‖toSpace u‖ ≤ ρ := by
  rw [← Rat.cast_le (K := ℝ), ← norm_vecR_sq, Rat.cast_pow, sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast hρ)]

theorem isFull_of_length (hB : B.det ≠ 0) (h : Indep l) (e : l.length = n)
    (mem : ∀ u ∈ l, toSpace u ∈ Common.latticeOf B) :
    IsFull (Common.latticeOf B) (fam l) :=
  ⟨h, fun _ => mem _ (List.getElem_mem _), e.trans (full_ratLat hB).rk_eq_fin.symm⟩

theorem isFull_lll (hB : B.det ≠ 0) : IsFull (Common.latticeOf B) (fam (lll (cols B))) :=
  have ⟨indep, length, lattice, _⟩ := lll_cols hB
  isFull_of_length hB indep length fun _ hu => lattice ▸ mem_spanZ.1 (subset_span hu)

/-- The list for `σ`: independent vectors of the lattice of norm at most `ρ = 2 g σ`. -/
private def Gathered (B : QMat n) (ρ : ℚ) (v : List (QVec n)) : Prop :=
  Indep v ∧ ∀ u ∈ v, toSpace u ∈ Common.latticeOf B ∧ normSq u ≤ ρ ^ 2

private theorem extend_cases (ρ : ℚ) (l : List (QVec n)) (o) :
    extend ρ l o = l ∨ ∃ u ∈ o, normSq u ≤ ρ ^ 2 ∧ u ∉ listSpan ℚ l ∧ extend ρ l o = l ++ [u] := by
  obtain _ | u := o
  · simp [extend]
  · by_cases new : normSq u ≤ ρ ^ 2 ∧ u ∉ listSpan ℚ l <;> simp [extend, Option.filter, new]

private theorem indep_extend (h : Indep l) (o) : Indep (extend ρ l o) := by
  obtain same | ⟨u, -, -, outside, longer⟩ := extend_cases ρ l o
  exacts [same.symm ▸ h, longer ▸ indep_concat.2 ⟨h, outside⟩]

private theorem Gathered.extend (h : Gathered B ρ l) {o} (mem : ∀ w ∈ o, toSpace w ∈ Common.latticeOf B) :
    Gathered B ρ (extend ρ l o) := by
  refine ⟨indep_extend h.1 o, ?_⟩
  obtain same | ⟨u, hu, short, -, longer⟩ := extend_cases ρ l o
  · exact same.symm ▸ h.2
  · rw [longer, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨h.2, mem u hu, short⟩

private theorem sure_phase (hB : B.det ≠ 0) (hσ : 0 < σ) : (phase J g B σ).Sure runAns (Gathered B (2 * g * σ)) :=
  .forEach (fun _ => Gathered B (2 * g * σ)) ⟨indep_nil, nofun⟩ fun _ _ _ _ _ h =>
    .bind (P := runAns (B, σ)) (fun _ => id) fun _ mem => .step (h.extend (mem hB hσ))

/-- As long as the list does not span `ℝ^n`, each run appends a vector with probability at least `x`; so the Chernoff
bound applies. -/
theorem prob_phase {L : Laws (runSig n)} {x : ℝ} (hρ : 0 ≤ 2 * g * σ) (hx : x ∈ Set.Icc 0 1)
    (h : ∀ μ ∈ L (B, σ), Avoids μ (2 * g * σ) x) :
    (phase J g B σ).prob L (·.length < n) ≤ .ofReal (2 ^ n * (1 - x / 2) ^ J) := by
  refine ((upper_laws L).pr_forEach_le_successes (I := ⊤) (isLowerSet_Iio n) hx (fun _ _ l _ => ?_)
    (fun _ _ l _ lt => ?_)
    trivial).trans (ENNReal.ofReal_le_ofReal ?_)
  · exact .bind (P := ⊤) (fun _ _ => trivial) fun o _ => .step ⟨trivial, by simp [extend]⟩
  · refine prob_ask_le fun μ hμ => ?_
    refine le_trans (PMF.pr_mono _ fun o stays => ?_) ((μ.pr_compl _).trans_le
      (sub_le_sub_left (h μ hμ _ (spanL_ne_top lt)) 1))
    rintro ⟨w, rfl, outside, short⟩
    have new : normSq w ≤ (2 * g * σ) ^ 2 ∧ w ∉ listSpan ℚ l :=
      ⟨(normSq_le_iff hρ).2 (mod_cast short), mt mem_spanQ.1 outside⟩
    exact stays (by simp [extend, Option.filter, new])
  · simpa [(PMF.real_bernoulliReal hx).1] using (PMF.bernoulliReal x).pr_successes_lt_pow J n

theorem sivpRuns_asks : (sivpRuns J g B).Asks ⊤ fun q => q.1 = B ∧ 0 < q.2 := by
  refine .step_bind (.bind (.collect fun j _ => .step_bind ?_) fun _ _ => .step)
  exact .forEach ⊤ trivial (fun _ _ _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ =>
    .bind (.ask ⟨rfl, div_pos (sigmaTop_pos _) (by positivity)⟩) fun _ _ => .step

theorem sivpRuns_calls {ans} {p : ℝ≥0∞} :
    (sivpRuns J g B).wp ((Laws.on ans).fn fun _ => p) 0 0 ≤ ((n + 1) * J : ℕ) * p := by
  have each σ : (phase J g B σ).wp ((Laws.on ans).fn fun _ => p) 0 0 ≤ J * p := by
    refine (wp_forEach_le (T := p) (good_on ..) ⊤ trivial (fun _ _ _ _ _ _ _ _ => trivial)
      fun _ _ _ _ _ _ => ?_).trans_eq (by simp)
    exact (Laws.fn_le_const (L := .on ans) (p := fun _ => p) (q := (B, σ)) (x := 0) fun _ _ => le_rfl).trans_eq
      (add_zero _)
  refine (wp_collect_le (n := n + 1) (f := fun j => (Alg.step [16, 1, 2] (sigmaTop (cols B) / 2 ^ j)).bind
    (phase J g B)) fun j _ => each _).trans_eq ?_
  rw [add_zero, add_zero, Nat.cast_mul, mul_assoc]

theorem pick_mem (B : List (QVec n)) (ls) : pick B ls = B ∨ pick B ls ∈ ls ∧ (pick B ls).length = n := by
  unfold pick
  cases e : (ls.filter (·.length = n)).argmin maxNormSq with
  | none => exact .inl rfl
  | some v => exact .inr (by simpa using List.argmin_mem e)

theorem maxNormSq_pick_le (B : List (QVec n)) {ls v} (h : v ∈ ls) (e : v.length = n) :
    maxNormSq (pick B ls) ≤ maxNormSq v := by
  have hv : v ∈ ls.filter (·.length = n) := by simp [h, e]
  obtain ⟨u, -, chosen, least⟩ := List.exists_argmin maxNormSq (List.ne_nil_of_mem hv)
  rw [pick, chosen]
  exact least v hv

private theorem sure_lists (hB : B.det ≠ 0) {σ₀ : ℚ} (pos : 0 < σ₀) :
    (collect (n + 1) fun j => (Alg.step [16, 1, 2] (σ₀ / 2 ^ j)).bind (phase J g (redOf B))).Sure runAns fun ls =>
      ls.length = n + 1 ∧ ∀ c (hc : c < ls.length), Gathered B (2 * g * (σ₀ / 2 ^ c)) ls[c] := by
  refine Sure.collect (P := fun c => Gathered B (2 * g * (σ₀ / 2 ^ c))) fun _ _ => .step_bind ?_
  unfold Gathered
  rw [← lat_redOf hB]
  exact sure_phase (det_redOf_ne hB) (by positivity)

private theorem isFull_pick (hB : B.det ≠ 0) {ls : List (List (QVec n))}
    (h : ∀ c (hc : c < ls.length), Indep ls[c] ∧ ∀ u ∈ ls[c], toSpace u ∈ Common.latticeOf B) :
    IsFull (Common.latticeOf B) (fam (pick (lll (cols B)) ls)) := by
  obtain e | ⟨m, e⟩ := pick_mem (lll (cols B)) ls
  · exact e.symm ▸ isFull_lll hB
  · obtain ⟨c, hc, e'⟩ := List.getElem_of_mem m
    exact isFull_of_length hB (e' ▸ (h c hc).1) e (e' ▸ (h c hc).2)

/-- `λ_n ≤ max ‖b_i‖ ≤ 2^((n-1)/2) λ_n` for an LLL-reduced basis (Fact 2.1 (a)), in squares. -/
private theorem maxNormSq_lll_mem (hn : 1 ≤ n) (hB : B.det ≠ 0) : (maxNormSq (lll (cols B)) : ℝ) ∈
    Set.Icc (Euclid.successiveMinimum (Common.latticeOf B) n ^ 2)
    (2 ^ (n - 1) * Euclid.successiveMinimum (Common.latticeOf B) n ^ 2) := by
  obtain ⟨indep, length, lattice, reduced⟩ := lll_cols hB
  generalize lll (cols B) = l at *
  obtain ⟨gs_le, ⟨i, -, le_norm⟩, norm_le⟩ := reduced.lam_mem ⟨indep, lattice⟩ ⟨n - 1, by omega⟩
  simp only [show n - 1 + 1 = n by omega, length, Nat.sub_self, pow_zero, inv_one, one_mul] at gs_le le_norm norm_le
  have member (k : Fin l.length) :
      (normSq l[k] : ℝ) ≤ 2 ^ (n - 1) * Euclid.successiveMinimum (Common.latticeOf B) n ^ 2 := by
    grw [← norm_vecR_sq, show ‖toSpace l[k]‖ ≤ _ from norm_le k (by simp [Fin.le_def]; omega), gs_le, mul_pow,
      ← pow_mul, mul_comm _ 2, pow_mul, sq_sqrt zero_le_two]
  constructor
  · grw [le_norm, fam, norm_vecR_sq]
    exact mod_cast le_maxNormSq (List.getElem_mem _)
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
    obtain ⟨r, above, below⟩ := exists_rat_btwn hy
    have r_nonneg : 0 ≤ r := Rat.cast_nonneg.1 (le_trans (by positivity) above.le)
    refine le_trans (Rat.cast_le.2 ((maxNormSq_le_iff r_nonneg).2 fun u hu => ?_)) below.le
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    exact Rat.cast_le.1 ((member ⟨k, hk⟩).trans above.le)

/-- `σ₀ ∈ [1, 2] · 150 √n max ‖b_i‖` -/
private theorem sigmaTop_sq_mem (pos : 0 < n * maxNormSq l) :
    ((sigmaTop l / 150) ^ 2 : ℝ) ∈ Set.Icc (n * maxNormSq l : ℝ) (4 * (n * maxNormSq l)) := by
  obtain ⟨lower, upper⟩ := Int.sq_two_zpow_clog_mem pos
  rw [sigmaTop, Rat.cast_mul, Rat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num)]
  exact ⟨mod_cast lower, mod_cast upper.le⟩

/-- There is a `j` with `150 √n λ_n ≤ σ_j ≤ 300 √n λ_n`. -/
theorem exists_sigma (hn : 1 ≤ n) (hB : B.det ≠ 0) : ∃ j ≤ n,
    150 * √n * Euclid.successiveMinimum (Common.latticeOf B) n ≤ (sigmaTop (lll (cols B)) / 2 ^ j : ℚ) ∧
      (sigmaTop (lll (cols B)) / 2 ^ j : ℚ) ≤ 300 * √n * Euclid.successiveMinimum (Common.latticeOf B) n := by
  have lam_pos : 0 < Euclid.successiveMinimum (Common.latticeOf B) n :=
    lam_pos (full_ratLat hB).isLattice hn (full_ratLat hB).rk_eq_fin.ge
  obtain ⟨le_max, max_le⟩ := maxNormSq_lll_mem hn hB
  have max_pos : 0 < maxNormSq (lll (cols B)) := Rat.cast_pos.1 (lt_of_lt_of_le (by positivity) le_max)
  obtain ⟨le_top, top_le⟩ := sigmaTop_sq_mem (l := lll (cols B)) (by positivity)
  have top_pos : (0 : ℝ) < sigmaTop (lll (cols B)) := mod_cast sigmaTop_pos _
  push_cast
  generalize Euclid.successiveMinimum (Common.latticeOf B) n = lam, (sigmaTop (lll (cols B)) : ℝ) = σ₀ at *
  have square : (√n * lam) ^ 2 = n * lam ^ 2 := by rw [mul_pow, sq_sqrt n.cast_nonneg]
  have lower : √n * lam ≤ σ₀ / 150 := le_of_sq_le_sq (by grw [square, le_max, le_top]) (by positivity)
  have upper : σ₀ / 150 < 2 ^ (n + 1) * (√n * lam) := lt_of_pow_lt_pow_left₀ 2 (by positivity) <|
    calc (σ₀ / 150) ^ 2 ≤ 4 * 2 ^ (n - 1) * (n * lam ^ 2) := by grw [top_le, max_le]; exact le_of_eq (by ring)
      _ < (2 ^ (n + 1)) ^ 2 * (n * lam ^ 2) := by gcongr; logs
      _ = _ := by rw [mul_pow _ (√n * lam), square]
  obtain ⟨j, hj, above, below⟩ := exists_div_pow_mem_Ico two_pos lower upper
  rw [div_right_comm] at above below
  exact ⟨j, hj, by linarith, by linarith⟩

/-- `2^n (1 - 0.019 δ/2)^J ≤ 2^(-n-1)` for `J = ⌈400 n/δ⌉`. -/
private theorem two_pow_mul_pow_runs_le (hn : 1 ≤ n) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    2 ^ n * (1 - 0.019 * δ / 2 : ℝ) ^ runs n δ ≤ 2⁻¹ ^ (n + 1) := by logs [runs]

/-- The analysis in the proof of Proposition 16.1; the runs may depend on what precedes them. -/
theorem sivpRuns_prob (hn : 1 ≤ n) (hB : B.det ≠ 0) (hg : 0 < g) (hδ : 0 < δ) (hδ' : δ ≤ 1) {L : Laws (runSig n)}
    (form : ∀ q o, L.ans q o → runAns q o)
    (h : ∀ (B' : QMat n) (σ : ℚ), B'.det ≠ 0 → Common.latticeOf B' = Common.latticeOf B →
      150 * √n * Euclid.successiveMinimum (Common.latticeOf B) n ≤ σ →
      ∀ μ ∈ L (B', σ), Avoids μ (2 * g * σ) (0.019 * δ)) :
    (sivpRuns (runs n δ) g (redOf B)).prob L (fun v => ¬IsSivp B (600 * √n * g) v) ≤ .ofReal (2⁻¹ ^ (n + 1)) := by
  obtain ⟨j, hj, le_σ, σ_le⟩ := exists_sigma hn hB
  have δ_le : (δ : ℝ) ≤ 1 := mod_cast hδ'
  have top_pos : 0 < sigmaTop (lll (cols B)) := sigmaTop_pos _
  have complete := (prob_phase (J := runs n δ) (by positivity) ⟨by positivity, by linarith⟩
    (h _ _ (det_redOf_ne hB) (lat_redOf hB) le_σ)).trans
      (ENNReal.ofReal_le_ofReal (two_pow_mul_pow_runs_le hn hδ hδ'))
  have fails := prob_collect_at (L := L) (n := n + 1) (j := j) (Q := (·.length < n))
    (f := fun j => (Alg.step [16, 1, 2] (sigmaTop (lll (cols B)) / 2 ^ j)).bind (phase (runs n δ) g (redOf B)))
    complete
  rw [sivpRuns, cols_redOf hB]
  refine le_trans (prob_mono (P := fun ls => ¬IsSivp B (600 * √n * g) (pick (lll (cols B)) ls)) fun ls out bad => ?_)
    fails
  obtain ⟨length, lists⟩ := sure_lists hB top_pos ls (out.mono form)
  refine ⟨_, List.getElem?_eq_getElem (by omega), (lists j (by omega)).1.length_le.lt_of_ne fun complete =>
    bad ⟨?_, fun u hu => ?_⟩⟩
  · exact isFull_pick hB fun c hc => ⟨(lists c hc).1, fun u hu => ((lists c hc).2 u hu).1⟩
  · have short : normSq u ≤ (2 * g * (sigmaTop (lll (cols B)) / 2 ^ j)) ^ 2 := by
      grw [le_maxNormSq hu, maxNormSq_pick_le _ (List.getElem_mem _) complete]
      exact (maxNormSq_le_iff (sq_nonneg _)).2 fun u hu => ((lists j (by omega)).2 u hu).2
    calc ‖toSpace u‖ ≤ 2 * g * (sigmaTop (lll (cols B)) / 2 ^ j : ℚ) := by
          grw [(normSq_le_iff (by positivity)).1 short, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat]
      _ ≤ 2 * g * (300 * √n * Euclid.successiveMinimum (Common.latticeOf B) n) := by gcongr
      _ = 600 * √n * g * Euclid.successiveMinimum (Common.latticeOf B) n := by ring

/-- The number of queries is `O(n²/δ)`. -/
theorem runs_le (hn : 9 ≤ n) (hδ : 0 < δ) (hδ' : δ ≤ 1) : (n + 1) * runs n δ ≤ ⌊500 * n ^ 2 / δ⌋₊ :=
  Nat.le_floor (by logs [runs])

end

/-! ## Appendix A.3: the query procedure with random bits -/

section
/-- Lemma 16.3 for the distributions of the samplers with random bits, with `0.019 δ` (Appendix A.3). -/
theorem avoids_probePm_coins {n p : ℕ} {B : QMat n} {g σ : ℚ} {δ : ℚ} (h : Range n δ) (hg : 0 < g)
    {ask : IMat n → PMF (Option (QVec n × Bool))} (ha : Succeeds δ ask (HermiteSVPOrDual n g)) (hB : B.det ≠ 0)
    (hσ : 150 * √n * successiveMinimum (Common.latticeOf B) n ≤ σ) (hp : 2 * n ≤ p) :
    Avoids ((probePm (apxDraws n p) ask g B σ).map Prod.snd) (2 * g * σ) (0.019 * δ) := by
  intro V' hV'
  have large : 1000 ≤ n := h.large
  have near : (probePm (apxDraws n p) ask g B σ).totalVariation (probePm (exact n) ask g B σ) ≤
      (8 : ℕ) * (n ^ 2 * 2⁻¹ ^ p) :=
    ((sound_near (by omega) (by omega)).probePm (probeInput_of_le h.large hB hσ) (nearJudge_asks ask)).1
  have loss :=
    neg_le_of_abs_le
      ((PMF.abs_pr_sub_le_tv _ _ {o | ∃ w, o = some w ∧ toSpace w ∉ V' ∧ ‖toSpace w‖ ≤ 2 * g * σ}).trans
    ((PMF.tv_map_le _ _ Prod.snd).trans near))
  have small : 8000 * n ^ 2 * (2 : ℝ)⁻¹ ^ p ≤ 2⁻¹ ^ n := by logs [large_real h.large]
  push_cast at loss
  linarith [avoids_probePm h hg ha hB hσ V' hV', h.cast_le, pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) n]

variable {Γ : Ctx} {n p : Γ.ι → ℕ} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {B : ∀ i, QMat (n i)}
  {g g' s σ : Γ.ι → ℚ} {ans : ∀ i, AllowedAnswers (S i)}

/-- Appendix A.3: sizes and running time of Algorithm 16.2. -/
theorem brisk_probePm (hn : PolyU Γ n) (hp : PolyU Γ p) (hB : Poly Γ B) (hg : Poly Γ g) (hσ : Poly Γ σ)
    (large : ∀ i, nZero ≤ n i) (det : ∀ i, (B i).det ≠ 0) (pos : ∀ i, 0 < σ i) (pos' : ∀ i, 0 < g i)
    {ask : ∀ i, IMat (n i) → Alg (coinSig ⊞ S i) (Option (QVec (n i) × Bool))} (h : Quick Γ ans ask) :
    Brisk Γ (fun i => anyBits (ans i)) fun i =>
      probePm (coinDraws (S i) (n i) (p i)) (ask i) (g i) (B i) (σ i) := by
  have input (i) : ProbeInput (B i) (σ i) (σ i) := probeInput_same (large i) (det i) (pos i)
  refine .bind (brisk_draw brisk_bit) (brisk_probe hn.weaken hp.weaken (fun _ => (input _).one_le) (fun _ => det _)
    (fun _ => pos _) hB.weaken hσ.weaken ?_ ?_)
  · exact brisk_noise hn.weaken hp.weaken hσ.weaken hσ.weaken fun _ => input _
  · exact brisk_validPm hn.weaken.weaken hp.weaken.weaken .var (fun _ => large _) (fun i => i.2.2) hg.weaken.weaken
      (fun _ => pos' _) (h.le Ctx.Le.refl.ext⁺) Poly.var.weaken

/-- Appendix A.3: sizes and running time of the query procedure in Algorithm 17.3. -/
theorem brisk_probePair (hn : PolyU Γ n) (hp : PolyU Γ p) (hB : Poly Γ B) (hg : Poly Γ g) (hg' : Poly Γ g')
    (hs : Poly Γ s) (hσ : Poly Γ σ) (inp : ∀ i, ProbeInput (B i) (s i) (σ i)) (pos : ∀ i, 0 < g i)
    (pos' : ∀ i, 0 < g' i)
    {ask : ∀ i, IMat (n i) → Alg (coinSig ⊞ S i) (Option (QVec (n i) × (Fin (n i) → QVec (n i))))}
    (h : Quick Γ ans ask) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => probe (coinDraws (S i) (n i) (p i))
      (noise (coinDraws (S i) (n i) (p i)) (s i) (σ i)) (validPair (coinDraws (S i) (n i) (p i)) (ask i) (g i) (g' i))
      (B i) (s i) := by poly [brisk_validPair, brisk_probe, brisk_noise, ProbeInput.one_le]

end

/-! ## Proposition 16.1: the algorithm with random bits -/

section
variable {n : ℕ}

/-- The distribution of the vector that a run of Algorithm 16.2 with random bits returns. -/
@[expose] noncomputable def runLaw (ask : IMat n → PMF (Option (QVec n × Bool))) (g : ℚ) (q : QMat n × ℚ) :
    PMF (Option (QVec n)) :=
  (probePm (apxDraws n (2 * n)) ask g q.1 q.2).map Prod.snd

variable {B : QMat n} {g δ : ℚ} {J : ℕ}

theorem sivpRuns_asks_input (hn : nZero ≤ n) (hB : B.det ≠ 0) {ans} :
    (sivpRuns J g B).Asks ans fun q => ProbeInput q.1 q.2 q.2 :=
  (sivpRuns_asks.mono fun _ ⟨basis, pos⟩ => probeInput_same hn (basis ▸ hB) pos).of_top

theorem sure_runPm {S : Interface} {ans : AllowedAnswers (coinSig ⊞ S)} (hn : nZero ≤ n) (hg : 0 < g)
    {ask : IMat n → Alg (coinSig ⊞ S) (Option (QVec n × Bool))} (q) : (runPm ask g q).Sure ans (runAns q) :=
  fun _ ⟨r, o, e⟩ h h' => e ▸ (sound_sure.probePm (probeInput_same hn h h') (asks_sure ask)).sure r o hg

/-- The vectors that a run with random bits returns lie in the lattice. -/
theorem runAns_of_mem_support (hn : nZero ≤ n) (hg : 0 < g) {ask : IMat n → PMF (Option (QVec n × Bool))} {q o}
    (ho : o ∈ (runLaw ask g q).support) : runAns q o := fun h₁ h₂ => by
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
  exact ((sound_dist (p := 2 * n) _).probePm (probeInput_same hn h₁ h₂) (hasLaws_ask ask).asks).2 r hr hg

/-- Proposition 16.1 for runs whose distributions come from oracles that succeed. -/
theorem sivpRuns_prob_of (h : Range n δ) (hg : 0 < g) (hB : B.det ≠ 0) :
    (sivpRuns (runs n δ) g (redOf B)).prob
      (fun q => {ν | ∃ ask', Succeeds δ ask' (HermiteSVPOrDual n g) ∧ ν = runLaw ask' g q})
      (fun v => ¬IsSivp B (600 * √n * g) v) ≤ .ofReal (2⁻¹ ^ (n + 1)) := by
  refine sivpRuns_prob (one_le_of_large h.large) hB hg h.pos h.le_one ?_ ?_
  · rintro q o ⟨_, ⟨ask', -, rfl⟩, ho⟩
    exact runAns_of_mem_support h.large hg ho
  · rintro B' σ h₁ h₂ h₃ _ ⟨ask', ha, rfl⟩
    exact avoids_probePm_coins h hg ha h₁ (h₂ ▸ h₃) le_rfl

section
open Common
variable {p : ℕ} {I ω α : Type} {O : I → Type} {step : ω → ∀ x : I, PMF (Option (O x) × ω)} {m : ω}

variable (step m) in
/-- In the state `m`, the answer of `ask` to a query `H` has the distribution `ask' H`. -/
@[expose] def HasSt (ask : IMat n → Alg (Ask I O) α) (ask' : IMat n → PMF α) : Prop :=
  ∀ H, Query H → StLaw step m (ask H) (ask' H)

variable (step) in
/-- In every state of the given oracle, the answer of `ask` on `𝒲_n` solves `A` with probability at least `x`. -/
@[expose] def Serves (ask : IMat n → Alg (Ask I O) (Option α)) (x : ℝ) (A : Search (QMat n) fun _ => α) : Prop :=
  ∀ m, ∃ ask', HasSt step m ask ask' ∧ Succeeds x ask' A

variable (step m) in
/-- `t` has the distribution `ν` in the state `m`; in every state if it does not query. -/
structure StRun (t : Alg (Ask I O) α) (ν : PMF α) (c : Bool) (P : α → Prop) : Prop where
  supp : Supp ν P
  stLaw : StLaw step m t ν
  dist : c = false → t.Dist (Laws.fair.add ⊤) ν
  tame : c = false → Tame ⊤ ⊥ 0 t 0 P

variable (step m) in
/-- Runs that make at most one query, as their last call, and start in the state `m`. -/
@[expose] def stJudge : Judge (Alg (Ask I O)) PMF where
  J t ν _ c P := StRun step m t ν c P
  pure h := ⟨.pure h, .pure _, fun _ => .pure _, fun _ => .pure h⟩
  bind h hk :=
    { supp := h.supp.bind fun a ha => (hk a ha).supp
      stLaw := .bind (h.dist rfl) (h.tame rfl).asks fun a ha => (hk a (h.supp a ha)).stLaw
      dist c := (h.dist rfl).bind fun a ha => (hk a (h.supp a ha)).dist c
      tame c := (h.tame rfl).first fun a ha => (hk a ha).tame c }
  map h hf := ⟨h.supp.map hf, h.stLaw.map _, fun c => (h.dist c).map _, fun c => (h.tame c).map hf⟩
  mono h _ hP := ⟨h.supp.mono hP, h.stLaw, h.dist, fun c => (h.tame c).imp hP⟩

theorem sound_st : (coinDraws (askSig I O) n p).Sound (stJudge step m) (apxDraws n p) :=
  sound_coinDraws (fun {_ _ μ _ _} dist sure =>
    { supp a ha := sure a ((dist.out ha).mono fun _ _ _ => trivial)
      stLaw := μ.bind_pure ▸ fun f =>
        StLaw.bind (step := step) (m := m) (L := ⊤) (.inl dist) (Tame.coins (pr := 0) (q := 0) sure).asks
          (fun a _ => .pure a) f
      dist _ := .inl dist
      tame _ := Tame.coins sure })
    fun h hk hf =>
      { supp := h.supp.map hf
        stLaw f := by
          rw [wp_bind, funext fun a => (hk a).wp _ 0 f]
          simpa only [wp_bind, wp_pure] using h.stLaw.map _ f
        dist c := (h.dist c).bind fun a _ => (hk a).dist _
        tame c := Tame.then_plain (h.tame c) hk hf }

theorem HasSt.asks {ask : IMat n → Alg (Ask I O) α} {ask'} (h : HasSt step m ask ask') :
    (stJudge step m).Asks ask ask' :=
  fun H hH => ⟨fun _ _ => trivial, h H hH, nofun, nofun⟩

/-- P02, after Theorem B: a run of Algorithm 16.2 that starts in the state `m` of the given oracle is a run with the
stateless oracle `ask'`, because it makes at most one query. (For Proposition 14.7 in every state:
`properties_inState`.) -/
theorem HasSt.probePm {B : QMat n} {g σ : ℚ} {ask : IMat n → Alg (Ask I O) _} {ask'} (h : HasSt step m ask ask')
    (hB : ProbeInput B σ σ) :
    StLaw step m (probePm (coinDraws (askSig I O) n p) ask g B σ) (probePm (apxDraws n p) ask' g B σ) :=
  (sound_st.probePm hB h.asks).stLaw

/-- A run of Algorithm 16.2 with random bits makes at most one query, to the given oracle or to one that is constructed
from it: its calls cost at most as much as those of one query. -/
theorem cost_probePm_le {S : Interface} {ans : AllowedAnswers (coinSig ⊞ S)} {pr : S.Query → ℝ≥0∞} {q : ℝ≥0∞}
    {B : QMat n} {g σ : ℚ} {ask} (hB : ProbeInput B σ σ) (ha : ∀ H, Query H → cost ans pr (ask H) ≤ q) :
    cost ans pr (probePm (coinDraws S n p) ask g B σ) ≤ q :=
  (sound_tame.probePm hB (asks_cost ha)).cost

variable (step) in
/-- The run ends, and its output satisfies `P`. -/
private def endJudge : Judge (Alg (Ask I O)) PMF where
  J t _ _ _ P := t.Sure ⊤ P ∧ Ends (.ofKernel (logKernel step)) t
  pure h := ⟨.pure h, .pure⟩
  bind h hk := ⟨h.1.bind fun a ha => (hk a ha).1, h.2.bind fun a out => (hk a (h.1 a out)).2⟩
  map h hf := ⟨h.1.bind fun a ha => .pure (hf a ha), h.2.bind fun _ _ => .pure⟩
  mono h _ hP := ⟨h.1.mono hP, h.2⟩

private theorem sound_end : (coinDraws (askSig I O) n p).Sound (endJudge step) (apxDraws n p) :=
  sound_coinDraws (fun dist sure => And.intro (.inl sure) (.inl dist)) fun h hk hf =>
    And.intro (h.1.bind fun a ha _ out => ((hk a).out ..).1 out ▸ hf a ha) <|
      h.2.bind fun a _ m => (congrFun ((hk a).wp (logFn step) 0 fun _ _ => 1) m).ge

/-! ### The queries depend on the coins only -/

variable {bd : I → ℕ} {W : ℕ} [Enc I] [∀ x, Enc (O x)]

variable (bd W) in
/-- The coins determine the queries and, if there is no query, the output. -/
private def blindJudge : Judge (Alg (Ask I O)) PMF where
  J t _ _ c P := t.Sure ⊤ P ∧ Blind bd W t t fun a a' => c = false → a = a'
  pure h := ⟨.pure h, .pure fun _ => rfl⟩
  bind h hk := ⟨h.1.bind fun a ha => (hk a ha).1, (h.2.mono fun a _ out _ same => And.intro (h.1 a out) (same rfl)).bind
    fun a _ ⟨ha, same⟩ => same ▸ (hk a ha).2⟩
  map h hf := ⟨h.1.bind fun a ha => .pure (hf a ha), h.2.bind fun _ _ same => .pure fun c => same c ▸ rfl⟩
  mono h _ hP := ⟨h.1.mono hP, h.2⟩

private theorem sound_blind : (coinDraws (askSig I O) n p).Sound (blindJudge bd W) (apxDraws n p) :=
  sound_coinDraws (fun _ sure => And.intro (.inl sure) ((Blind.inl _).mono fun _ _ _ _ same _ => same)) fun h hk hf =>
    And.intro (h.1.bind fun a ha _ out => ((hk a).out ..).1 out ▸ hf a ha) <| h.2.bind fun a a' same =>
      .of_plain (hk a) (hk a') fun c => by rw [same c]

end

variable {Γ : Ctx} {n : Γ.ι → ℕ} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {B : ∀ i, QMat (n i)} {g δ : Γ.ι → ℚ}
  {ans : ∀ i, AllowedAnswers (S i)} {l : ∀ i, List (QVec (n i))}

derive_poly sigmaTop given unary n

@[poly] theorem poly_extend {w : ∀ i, Option (QVec (n i))} (hg : Poly Γ g) (hl : Poly Γ l) (hw : Poly Γ w) :
    Poly Γ fun i => extend (g i) (l i) (w i) := by
  exact hl.list_append (hw.option_filter (.and' (by poly) (poly_mem_spanQ .var hl.weaken).not)).option_toList

private theorem argmin_eq_map {α β : Type} [LinearOrder β] (f : α → β) (l : List α) :
    l.argmin f = ((l.map fun a => (f a, a)).argmin Prod.fst).map Prod.snd := by
  have tagged : (l.map fun a => (f a, a)).argmin Prod.fst = (l.argmin f).map fun a => (f a, a) := by
    rw [List.argmin, List.argmin, List.foldl_map]
    refine List.foldl_hom (init := none) (Option.map fun a => (f a, a)) ?_
    rintro (_ | a) b <;> simp [List.argAux, apply_ite (Option.map fun a => (f a, a))]
  simp [tagged, Function.comp_def]

/-- The largest norm of each list is computed once. -/
@[poly] theorem poly_pick {ls : ∀ i, List (List (QVec (n i)))} (hn : PolyU Γ n) (hl : Poly Γ l) (hw : Poly Γ ls) :
    Poly Γ fun i => pick (l i) (ls i) := by
  simp only [pick, argmin_eq_map maxNormSq]
  poly

@[poly] theorem polyU_runs (hn : PolyU Γ n) (hδ : Poly Γ δ) (bδ : PBd Γ fun i => ⌈(δ i)⁻¹⌉₊) :
    PolyU Γ fun i => runs (n i) (δ i) :=
  .of_bd (by unfold runs; poly) ((((PBd.const 400).mul hn.bd).mul bδ).of_le fun i => by
    simpa [runs] using Nat.ceil_div_le (400 * n i) (δ i))

private theorem brisk_phase {σ : Γ.ι → ℚ} {J : Γ.ι → ℕ} {run : ∀ i, QMat (n i) × ℚ → Alg (S i) (Option (QVec (n i)))}
    (hJ : PolyU Γ J) (hg : Poly Γ g) (hσ : Poly Γ σ) (h : Brisk Γ ans fun i => run i (B i, σ i)) :
    Brisk Γ ans fun i => (phase (J i) (g i) (B i) (σ i)).subst (S := runSig (n i)) (run i) := by
  simp only [phase, bind_eq, subst, subst_step, subst_forEach]
  refine .forEach (fun i u l => l.length ≤ u.length ∧ ∀ w ∈ l, (run i (B i, σ i)).Out (ans i) (some w))
    (fun _ => ⟨le_rfl, nofun⟩) (fun i u _ _ l _ ⟨short, out⟩ => .bind (fun _ => id) fun o ho => .step ?_) ?_
    (.list_replicate hJ (.const ())) .nil (by poly)
  · obtain same | ⟨w, rfl, -, -, longer⟩ := extend_cases (2 * g i * σ i) l o
    · exact same.symm ▸ ⟨by simpa using short.trans (Nat.le_succ _), out⟩
    · exact longer ▸ ⟨by simpa using short, by simpa [or_imp, forall_and] using ⟨out, ho⟩⟩
  · refine ((h.feas.small.of_leafCount_le fun i w ho => ⟨some w, ho, Nat.le_add_left ..⟩).list hJ.bd).mono ?_
    rintro i l ⟨u, v, e, short, out⟩
    exact ⟨short.trans (by simpa using (congrArg List.length e).ge.trans' (by simp)), out⟩

/-- The running time of the algorithm of Proposition 16.1, given the number `J` of runs. -/
private theorem brisk_runs {J : Γ.ι → ℕ} {ask : ∀ i, IMat (n i) → Alg (coinSig ⊞ S i) (Option (QVec (n i) × Bool))}
    (hn : PolyU Γ n) (hJ : PolyU Γ J) (hB : Poly Γ B) (hg : Poly Γ g) (large : ∀ i, nZero ≤ n i)
    (det : ∀ i, (B i).det ≠ 0) (pos : ∀ i, 0 < g i) (h : Quick Γ ans ask) :
    Brisk Γ (fun i => anyBits (ans i)) fun i => (reduceText (B i)).inl.bind fun B' =>
      (sivpRuns (J i) (g i) B').subst (S := runSig (n i)) (runPm (ask i) (g i)) := by
  refine brisk_reduce_bind (p := fun _ => 0) hn hB det ?_
  simp only [sivpRuns, bind_eq, subst, subst_step, subst_collect]
  refine .step_let (by poly) (.bind (.collect_unary (by poly) (.step_let ?_
    (brisk_phase (by poly) (by poly) .var (.bind ?_ (.pure (by poly)))))) (.step _ (by poly)))
  · exact Poly.var.weaken.rat_div ((Poly.const 2).rat_pow (.of_le .var hn.weaken⁺ fun p => Nat.lt_succ_iff.1 p.2.2))
  · refine brisk_probePm (by poly) (by poly) (by poly) (by poly) .var (fun _ => large _) (fun p => ?_) (fun p => ?_)
      (fun _ => pos _) (h.le Ctx.Le.refl.ext⁺)
    · exact (congrArg Matrix.det p.1.1.1.2.2).trans_ne (det_redOf_ne (det _))
    · exact (div_pos ((sigmaTop_pos _).trans_eq p.1.1.2.2.symm) (by positivity)).trans_eq p.2.2.symm

end

open Common in
/-- What Proposition 16.1 claims of its algorithm; the procedure `ask` stands for the oracle, which may be stateful. -/
structure SivpClaims : Prop where
  wins : ∀ {n : ℕ} {B : QMat n} {g δ : ℚ} {I ω : Type} {O : I → Type} {step : ω → ∀ x, PMF (Option (O x) × ω)} {m ask},
    Range n δ → 0 < g → B.det ≠ 0 → Serves step ask δ (HermiteSVPOrDual n g) →
    probT step (sivp ask g δ B) (fun v => ¬IsSivp B (600 * √n * g) v) m ≤ .ofReal (2⁻¹ ^ (n + 1))
  ends : ∀ {n : ℕ} {B : QMat n} {g δ : ℚ} {I ω : Type} {O : I → Type} {step : ω → ∀ x, PMF (Option (O x) × ω)} {ask},
    nZero ≤ n → B.det ≠ 0 → (∀ H, Ends (.ofKernel (logKernel step)) (ask H)) → Ends (.ofKernel (logKernel step))
      (sivp ask g δ B)
  calls : ∀ {n : ℕ} {B : QMat n} {g δ : ℚ} {S : Interface} {ans : AllowedAnswers (coinSig ⊞ S)} {ask ok},
    nZero ≤ n → 0 < g → B.det ≠ 0 → (∀ H, Query H → Calls ans (ask H) ok) → Calls ans (sivp ask g δ B) ok
  count : ∀ {n : ℕ} {B : QMat n} {g δ : ℚ} {S : Interface} {ans : AllowedAnswers (coinSig ⊞ S)} {ask pr q},
    nZero ≤ n → 0 < g → B.det ≠ 0 → (∀ H, Query H → cost ans pr (ask H) ≤ q) →
    cost ans pr (sivp ask g δ B) ≤ ((n + 1) * runs n δ : ℕ) * q
  blind : ∀ {n : ℕ} {B : QMat n} {g δ : ℚ} {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] {bd : I → ℕ} {W : ℕ}
    {ask : IMat n → Alg (Ask I O) _}, nZero ≤ n → B.det ≠ 0 → (∀ H, Blind bd W (ask H) (ask H) ⊤) →
    Blind bd W (sivp ask g δ B) (sivp ask g δ B) ⊤
  time : ∀ {Γ : Ctx} {n : Γ.ι → ℕ} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {B : ∀ i, QMat (n i)}
    {g δ : Γ.ι → ℚ}
    {ans : ∀ i, AllowedAnswers (S i)} {ask}, PolyU Γ n → Poly Γ B → Poly Γ g → Poly Γ δ → (PBd Γ fun i => ⌈(δ i)⁻¹⌉₊) →
    (∀ i, nZero ≤ n i) → (∀ i, (B i).det ≠ 0) → (∀ i, 0 < g i) → Quick Γ ans ask →
    Brisk Γ (fun i => anyBits (ans i)) fun i => sivp (ask i) (g i) (δ i) (B i)

open Common in
/-- P02 Proposition 16.1, and P02 Theorem B (a). -/
theorem sivp_claims : SivpClaims where
  wins h hg hB ha := by
    refine ((sound_st (p := 0).reduce hB).stLaw _).trans ((PMF.tsum_pure_mul ..).trans_le (iSup_le fun m => ?_))
    refine (probT_subst_le (fun q o m => ?_) _).trans (sivpRuns_prob_of h hg hB)
    obtain ⟨ask', law, succeeds⟩ := ha m
    exact ⟨_, ⟨ask', succeeds, rfl⟩, (law.probePm (sivpRuns_asks_input h.large (det_redOf_ne hB) q o)).map _⟩
  ends {_ B g _ _ _ _ step ask} hn hB ha := by
    have reduce := (sound_end (step := step) (p := 0)).reduce hB
    refine reduce.2.bind fun _ out => ?_
    obtain rfl := reduce.1 _ out
    have run (σ : ℚ) (pos : 0 < σ) : Ends (.ofKernel (logKernel step)) (runPm ask g (redOf B, σ)) :=
      (sound_end.probePm (ask' := fun _ => .pure none) (probeInput_same hn (det_redOf_ne hB) pos) fun H _ =>
        And.intro (fun _ _ => trivial) (ha H)).2.bind fun _ _ => .pure
    simp only [sivpRuns, phase, bind_eq, subst, subst_step, subst_collect, subst_forEach]
    refine .step_bind (.bind (.collect fun j => .step_bind (.forEach fun _ _ => ?_)) fun _ _ => .step)
    exact (run _ (div_pos (sigmaTop_pos _) (by positivity))).bind fun _ _ => .step
  calls hn hg hB ha := by
    refine (sound_tame (p := 0) (pr := 0) (q := 0).reduce hB).asks.bind fun _ out => ?_
    rw [(sound_sure (p := 0).reduce hB).sure _ out]
    exact .subst (sure_runPm hn hg) (sivpRuns_asks_input hn (det_redOf_ne hB)) fun _ input =>
      (sound_tame.probePm input (asks_calls ha)).asks.bind fun _ _ => .pure
  count {_ _ _ _ _ _ _ _ q} hn hg hB ha := by
    refine (wp_bind_le (good_on ..) (sound_tame (p := 0) (ok := ⊤) (q := 0).reduce hB).cost fun _ out => ?_).trans_eq
      (zero_add _)
    rw [(sound_sure (p := 0).reduce hB).sure _ out]
    exact (wp_subst_le_on (ans := runAns) (T := fun _ => q) (good_on ..) (fun q _ => sure_runPm hn hg q) (fun x o =>
      cost_probePm_le (sivpRuns_asks_input hn (det_redOf_ne hB) x o) ha) 0).trans sivpRuns_calls
  blind {_ B g _ _ O _ _ bd W ask} hn hB ha := by
    have reduce := (sound_blind (O := O) (bd := bd) (W := W) (p := 0)).reduce hB
    refine (reduce.2.mono fun _ _ out out' _ => And.intro (reduce.1 _ out) (reduce.1 _ out')).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    have run (σ : ℚ) (pos : 0 < σ) : Blind bd W (runPm ask g (redOf B, σ)) (runPm ask g (redOf B, σ)) ⊤ :=
      (sound_blind.probePm (ask' := fun _ => .pure none) (probeInput_same hn (det_redOf_ne hB) pos) fun H _ =>
        And.intro (fun _ _ => trivial) ((ha H).mono fun _ _ _ _ _ => nofun)).2.bind fun _ _ _ => .pure trivial
    simp only [sivpRuns, phase, bind_eq, subst, subst_step, subst_collect, subst_forEach]
    refine .step_bind (.bind (.collect fun j => .step_bind (.forEach fun _ _ _ => ?_)) fun _ _ _ => .step)
    exact (run _ (div_pos (sigmaTop_pos _) (by positivity))).bind fun _ _ _ => .step
  time hn hB hg hδ bδ large det pos h := .share (polyU_runs hn hδ bδ) fun count =>
    brisk_runs hn.weaken count hB.weaken hg.weaken (fun _ => large _) (fun _ => det _) (fun _ => pos _)
      (h.le Ctx.Le.refl.ext)

end QL.P02.Rand
