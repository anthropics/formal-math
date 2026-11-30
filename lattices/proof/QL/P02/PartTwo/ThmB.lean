/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.PartTwo.Small
import QL.Run.Texts.Compose
import QL.Close.Words.Shapes
import QL.P02.Haar.Compare
import QL.Prob.Test.Solvers
import QL.Algo.Lattice.Basis.Solve
import QL.Num.Logs.Basic
import QL.Tree.Bits

/-! # Paper 2, Part 2: Proposition 16.1, Corollaries 16.4 and 16.6, Theorems 17.2 and B for programs of the trusted
machine -/

public section

namespace QL.P02.Rand

open Euclid Real MeasureTheory Matrix End
open scoped Matrix.Norms.L2Operator

/-! ## Paper 2, Corollary 16.6 in all dimensions: under its hypothesis, `g ≥ 1/50` -/

section Perturbed

variable {n : ℕ}

section
variable (hn : 1 ≤ n) {Y : Lats n} {T : RMat n} (hY : Y.1 ∈ Set.Ioo (1 / 2 : ℝ) 2) (hT : ‖T - 1‖ ≤ 1 / 2)
include hn hY hT

private theorem det_perturbed_ne : (T * bas Y).det ≠ 0 := by
  have pos : 0 < Y.1 := one_half_pos.trans hY.1
  rw [det_mul, det_bas hn pos]
  exact mul_ne_zero (det_ne_zero_of_near_one hT (by norm_num)) pos.ne'

private theorem nd_perturbed_mem : normalizedDet (latM (T * bas Y)) ∈ Set.Icc (1 / 4 : ℝ) 4 := by
  have pos : 0 < Y.1 := one_half_pos.trans hY.1
  have le_det := le_abs_det_of_near_one hT (by norm_num)
  have det_le := abs_det_le_of_near_one hT
  rw [Fintype.card_fin] at le_det det_le
  have full := isFullRankLattice_latM (det_perturbed_ne hn hY hT)
  have pow_eq : normalizedDet (latM (T * bas Y)) ^ n = |T.det| * Y.1 := by
    rw [full.nd_pow_fin, covol_latM (det_perturbed_ne hn hY hT), det_mul, det_bas hn pos, abs_mul, abs_of_pos pos]
  refine ⟨le_of_pow_le_pow_left₀ (n := n) (by omega) full.isLattice.nd_pos.le ?_,
    le_of_pow_le_pow_left₀ (n := n) (by omega) (by norm_num) ?_⟩ <;> rw [pow_eq]
  · calc (1 / 4 : ℝ) ^ n ≤ (1 - 1 / 2) ^ n * (1 / 2) := by logs
      _ ≤ |T.det| * Y.1 := by gcongr; exact hY.1.le
  · calc |T.det| * Y.1 ≤ (1 + 1 / 2) ^ n * 2 := by gcongr; exact hY.2.le
      _ ≤ 4 ^ n := by logs

/-- A solution for `g < 1/50` gives a short vector in `Y` or in its dual. -/
private theorem mem_shortLats {g : ℝ} (hg : 0 < g) (lt : g < 1 / 50) {Θ : QMat n}
    (e : Common.latticeOf Θ = latM (T * bas Y)) {a} (h : (HermiteSVPOrDual n g).IsSolution Θ a) :
    Y ∈ shortLats n (1 / 6) := by
  have pos : 0 < Y.1 := one_half_pos.trans hY.1
  have det_ne := det_ne_zero_of_near_one hT (by norm_num)
  obtain ⟨le_nd, nd_le⟩ := nd_perturbed_mem hn hY hT
  obtain ⟨u, _ | _⟩ := a <;> obtain ⟨mem, ne, le⟩ := h <;> rw [e] at mem le <;>
    replace le := (lam_one_le mem (toSpace_eq_zero.not.2 ne)).trans le
  · have short : successiveMinimum (latM (T * bas Y)) 1 < 1 / 12 := le.trans_lt (by nlinarith)
    have moved := lam_latM_le det_ne (det_bas_ne hn pos) (a := 2)
      ((norm_inv_le_of_near_one hT (by norm_num)).trans (by norm_num))
    exact .inl ⟨pos, by linarith [latM_bas Y ▸ moved]⟩
  · have short : successiveMinimum (dual (latM (T * bas Y))) 1 < 1 / 12 :=
      le.trans_lt ((div_lt_iff₀ (by linarith)).2 (by linarith))
    have moved := lam_dual_latM_le det_ne (det_bas_ne hn pos) (a := 2) ((norm_le_of_near_one hT).trans (by norm_num))
    exact .inr ⟨pos, by linarith [latM_bas Y ▸ moved]⟩

end

private theorem ball_le (hn : 2 ≤ n) : √(2 * π * exp 1 / n) * (1 / 6) ≤ 2⁻¹ := by interval

private theorem success_le_pr_solvable {I β : Type} (𝒪 : Common.RandomFunction I fun _ => β)
    (A : Common.Search I fun _ => β) (ν : PMF I) : 𝒪.success A ν ≤ ν.prob {x | ∃ y, A.IsSolution x y} := by
  rw [Common.RandomFunction.success_eq_ex, ← one_mul (ν.prob _)]
  exact PMF.ex_le_mul_pr (fun _ _ _ => PMF.pr_le_one ..)
    (fun x _ unsolvable => (wins_eq_zero (not_exists.1 unsolvable) _).le) (.of_bdd ⟨1, fun _ => PMF.abs_pr_le_one ..⟩)

/-- Under the hypothesis of Corollary 16.6, `g ≥ 1/50`. -/
theorem le_of_perturbed (hn : 2 ≤ n) {g δ : ℚ} (hg : 0 < g) (le : 8 * 2⁻¹ ^ n ≤ δ)
    {𝒪 : Common.RandomFunction (QMat n) fun _ => QVec n × Bool}
    (h : ∀ ν, End.Perturbed ν → δ ≤ 𝒪.success (HermiteSVPOrDual n g) ν) :
    (1 / 50 : ℝ) ≤ g := by
  by_contra! lt
  have one_le : 1 ≤ n := by omega
  obtain ⟨ν, hν⟩ := exists_perturbed_any one_le
  have success := (h ν hν).trans (success_le_pr_solvable ..)
  obtain ⟨P, hP, haar, ae, law⟩ := hν
  have measurable := measurableSet_shortLats one_le (1 / 6)
  have rare := HaarScaled.real_shortLats_le hn haar
    ((ae_map_iff measurable_fst.aemeasurable (measurable_fst measurableSet_Ioo)).2 (ae.mono fun _ h => h.1))
    (show (0 : ℝ) < 1 / 6 by norm_num)
  grw [ball_le hn] at rare
  have solvable_le : ν.prob {Θ | ∃ a, (HermiteSVPOrDual n g).IsSolution Θ a} ≤ P.fst.real (shortLats n (1 / 6)) := by
    rw [← PMF.real_toMeasure _ .of_discrete, ← law, Measure.snd, Measure.snd,
      Measure.map_map measurable_snd measurable_snd,
      map_measureReal_apply (measurable_snd.comp measurable_snd) .of_discrete,
      Measure.fst, map_measureReal_apply measurable_fst measurable]
    refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae (ae.mono ?_))
    rintro z ⟨det, near, -, lat_eq⟩ ⟨a, ha⟩
    have near' : ‖z.2.1 - 1‖ ≤ 1 / 2 :=
      near.trans ((pow_le_of_le_one (by norm_num) (by norm_num) (by omega)).trans (by norm_num))
    exact mem_shortLats one_le det near' (mod_cast hg) lt (by rwa [latM_mul, latM_bas]) ha
  have loss : (8 : ℝ) * 2⁻¹ ^ n ≤ δ := by simpa using cast_le_of le
  have pos : (0 : ℝ) < 2⁻¹ ^ n := by positivity
  linarith

end Perturbed

open Common Mic08

/-! ## Section 16 -/

/-- P02 Proposition 16.1, for the machine. Nothing is assumed. Oracles exist for `g ≥ √n`: `exists_oracle_pm`. -/
theorem exists_sivpFromHsvp : ∃ᵈ s : MadeAfter, ∀ n₀ C, Fit n₀ C → SivpFromHsvp n₀ s.oalg C 2 := by
  obtain ⟨s, does⟩ := exists_carries (fun _ => exactSMP) poly_exactSMP_small
    (ι := Inst 2) (u := fun i => ⌈i.δ⁻¹⌉₊) (a := fun i => (i.g, i.δ))
    (t := fun i => sivpText i.g i.δ i.B) (·.basis) (·.a.fst.un_leafCount) (fun hn => (polyDec_vec hn).prod .bool)
    fun G _ h => brisk_sivpText G.n G.B (fun p => not_lt.1 p.2) (·.1.basis) G.a.fst G.a.snd G.u.bd (·.1.pos) (h _)
  refine ⟨s, fun n₀ C hC => ⟨inferInstance, inferInstance, fun n hn g δ hg le le' => ?_⟩⟩
  have pos : 0 < δ := pos_of_le two_pos le
  have factor : (600 : ℝ) ≤ C := mod_cast le_trans (by decide : 600 ≤ cB) hC.le
  have calls : ⌊500 * n ^ 2 / δ⌋₊ ≤ ⌊(C * n ^ 2 / δ : ℚ)⌋₊ := by
    gcongr
    exact_mod_cast le_trans (by decide : 500 ≤ cB) hC.le
  refine And.imp_right (⟨fun B hB => ?_, ·⟩) <| finds_orElse exactSMP (fun B hB => does ⟨n, g, δ, B, hg, le, le', hB⟩)
    (small := fun lt _ m _ hB => sivp_exact hB (hC.one_le_pm hn lt hg pos m))
    (clip := clip_Wn (fits_hermiteSVPOrDual (le_two_pow_leafCount g)))
    (wins := fun hn _ hB => wins_sivpText hn hB hg le le')
    (sub := fun _ _ _ h => sivp_mono h (by gcongr))
    (asks := fun hn _ hB _ => ⟨asks_top, (count_sivpText hn hB hg le le').trans (mod_cast calls)⟩)
  refine Blind.nonAdaptive (R := ⊤) (fun W => ?_) (does ⟨n, g, δ, B, hg, le, le', hB⟩).executes
  unfold orElse
  split_ifs with lt
  · exact .pure trivial
  · exact (sivp_claims.blind (not_lt.1 lt) (isBasis_iff_det.1 hB) fun _ => .query _).bind fun _ _ _ => .pure trivial

/-- P02 Theorem B (a), is the case `δ ≥ 2^(2-n)` of Proposition 16.1. -/
theorem _root_.QL.P02.End.SivpFromHsvp.partA {n₀ C : ℕ} {P : PolyOracleProgram} (h : SivpFromHsvp n₀ P C 2) :
    SivpFromHsvp n₀ P C 4 :=
  have ⟨reals, logs, h⟩ := h
  ⟨reals, logs, fun n hn g δ hg le => h n hn g δ hg (le_trans (by gcongr; norm_num) le)⟩

/-- Abstract: SIVP reduces to Hermite-SVP on random lattices. Nothing is assumed.
Oracles exist for `g ≥ √n`: `oraclesExist`. -/
theorem exists_sivpFromPrimal : ∃ᵈ s : MadeAfter, SivpFromPrimal cB s.oalg cB ∧ SivpFromPrimal 2 s.oalg cAll := by
  obtain ⟨s, does⟩ := exists_carries (fun _ => exactSMP) poly_exactSMP_small
    (ι := Inst 2) (u := fun i => ⌈i.δ⁻¹⌉₊) (a := fun i => (i.g, i.δ))
    (t := fun i => primalText i.g i.δ i.B) (·.basis) (·.a.fst.un_leafCount) polyDec_vec
    fun G _ h => brisk_primalText G.n G.B (fun p => not_lt.1 p.2) (·.1.basis) G.a.fst G.a.snd G.u.bd (·.1.pos) (h _)
  suffices reduces : ∀ n₀ C, Fit n₀ C → SivpFromPrimal n₀ s.oalg C from
    ⟨s, reduces _ _ fit_cB, reduces _ _ fit_cAll⟩
  refine fun n₀ C hC => ⟨inferInstance, inferInstance, fun n hn g δ hg le le' => ?_⟩
  have factor : (600 : ℝ) ≤ C := mod_cast le_trans (by decide : 600 ≤ cB) hC.le
  exact finds_orElse exactSMP (fun B hB => does ⟨n, g, δ, B, hg, le, le', hB⟩)
    (small := fun lt _ m _ hB => sivp_exact hB
      (hC.one_le_of_cLow hn lt hg fun one_le_n => one_le_of_HSVP one_le_n lt.le hg (pos_of_le two_pos le) m))
    (clip := clip_Wn ((fits_HSVP (le_two_pow_leafCount g)).mono fun _ _ => le_ansBd ..))
    (wins := fun hn _ hB => wins_primalText hn hB hg le le')
    (sub := fun _ _ _ h => sivp_mono h (by gcongr))

/-- P02 Corollary 16.4. Nothing is assumed. Oracles exist: `oraclesExist`. -/
theorem exists_selfReduction : ∃ᵈ s : MadeAfter, ∀ n₀ ≥ 2, SelfReduction n₀ s.oalg cB := by
  obtain ⟨s, does⟩ := exists_carries (fun _ => exactSMP) poly_exactSMP_small
    (ι := {i : Inst 4 // 1 ≤ i.g}) (u := fun i => ⌈i.1.δ⁻¹⌉₊)
    (a := fun i => (i.1.g, i.1.δ)) (t := fun i => selfText i.1.g i.1.δ i.1.B) (·.1.basis) (·.a.fst.un_leafCount)
    (fun hn => polyDec_vecs hn hn)
    fun G _ h => brisk_selfText G.n G.B (fun p => not_lt.1 p.2) (·.1.1.basis) G.a.fst G.a.snd G.u.bd (·.1.2) (h _)
  refine ⟨s, fun _ h₀ => ⟨inferInstance, inferInstance, fun n hn γ δ hγ le le' => ?_⟩⟩
  have pos : 0 < γ := one_pos.trans_le hγ
  have one_le_n : (1 : ℚ) ≤ n := mod_cast one_le_two.trans (h₀.trans hn)
  have one_le_factor : (1 : ℚ) ≤ cB * n * γ := by unfold cB; bound
  exact finds_orElse exactSMP (fun B hB => does ⟨⟨n, γ, δ, B, pos, le, le', hB⟩, hγ⟩)
    (small := fun _ _ _ _ hB => sivp_exact hB (mod_cast one_le_factor))
    (clip := clip_Wn fits_SIVP_ansBd)
    (wins := fun hn _ hB => wins_selfText hn hB hγ le le')
    (sub := fun _ _ _ h => sivp_mono h (by unfold cB; gcongr; norm_num))

private theorem length_le_pow {n : ℕ} (hn : 2 ≤ n) {Θ : QMat n} (h : leafCount Θ ≤ (n + 2) ^ 8) :
    (bitsOf Θ).length ≤ n ^ cB := by
  have length := length_bitsOf Θ
  calc (bitsOf Θ).length ≤ 2 * (n + 2) ^ 8 := by omega
    _ ≤ n * (n * n) ^ 8 := by gcongr; nlinarith
    _ = n ^ 17 := by ring
    _ ≤ n ^ cB := Nat.pow_le_pow_right (by omega) (by decide)

/-- P02 Corollary 16.6; P03 Corollary 4.4, for the machine. Nothing is assumed. Oracles exist for `g ≥ √n`:
`exists_oracle_pm`. -/
theorem exists_sivpFromHaar : ∃ᵈ s : MadeAfter, ∀ n₀ ≥ 2, SivpFromHaar n₀ s.oalg cB := by
  obtain ⟨s, does⟩ := exists_carries (fun _ => exactSMP) poly_exactSMP_small
    (ι := Inst 8) (u := fun i => ⌈i.δ⁻¹⌉₊) (a := fun i => (i.g, i.δ))
    (t := fun i => haarText i.g i.δ i.B) (·.basis) (·.a.fst.un_leafCount) (fun hn => (polyDec_vec hn).prod .bool)
    fun G _ h => haar_claims.time G.n G.B (fun p => not_lt.1 p.2) (·.1.basis) G.a.fst G.a.snd G.u.bd (·.1.pos) (h _)
  refine ⟨s, fun _ h₀ => ⟨inferInstance, inferInstance, fun n hn g δ hg le le' => ?_⟩⟩
  have two_le_n : 2 ≤ n := h₀.trans hn
  have pos : 0 < δ := pos_of_le (by norm_num) le
  have one_le_factor (low : (1 / 50 : ℝ) ≤ g) : (1 : ℝ) ≤ cB * √n * g := by logs [cB]
  have calls : ⌊1000 * n ^ 2 / δ⌋₊ ≤ ⌊(cB * n ^ 2 / δ : ℚ)⌋₊ := by gcongr; norm_num [cB]
  refine finds_orElse exactSMP (fun B hB => does ⟨n, g, δ, B, hg, le, le', hB⟩)
    (small := fun _ _ m _ hB => sivp_exact hB (one_le_factor (le_of_perturbed two_le_n hg le m)))
    (clip := fun _ 𝒪 m ν hν => (m ν hν).trans_eq ?_)
    (wins := fun hn _ hB => haar_claims.wins hn hB hg le le')
    (sub := fun _ _ _ h => sivp_mono h (by unfold cB; gcongr; norm_num))
    (asks := fun hn _ hB _ => ⟨?_, (haar_claims.count hn hB hg le le').trans (mod_cast calls)⟩)
  · exact ((fits_hermiteSVPOrDual (le_two_pow_leafCount g)).success_clip 𝒪 (isBasis_of_perturbed hν)).symm
  · exact (haar_claims.calls hn hB hg).mono fun | .inl _, _ => trivial | .inr _, h => ⟨h.1, length_le_pow two_le_n h.2⟩

/-! ## Section 17 -/

/-- P02 Theorem 17.2, for the machine. Nothing is assumed. Oracles exist for `g = g_* ≥ 11 √n`:
`exists_oracle_pairs`. -/
theorem exists_filtrationFromPairs : ∃ᵈ s : MadeAfter, ∀ n₀ ≥ 2, FiltrationFromPairs n₀ s.oalg cPair := by
  obtain ⟨s, does⟩ := exists_carries (fun _ => exactSMP) poly_exactSMP_small
    (ι := {i : Inst 2 × ℚ // 0 < i.2})
    (u := fun i => ⌈i.1.1.δ⁻¹⌉₊) (a := fun i => (i.1.1.g, i.1.2, i.1.1.δ))
    (t := fun i => pairsText i.1.1.g i.1.2 i.1.1.δ i.1.1.B) (·.1.1.basis)
    (fun G => G.a.fst.un_leafCount.un_add G.a.snd.fst.un_leafCount)
    (fun hn => (polyDec_vec hn).prod (polyDec_vecs hn hn))
    fun G _ h => brisk_pairsText G.n G.B (fun p => not_lt.1 p.2) (·.1.1.1.basis) G.a.fst G.a.snd.snd G.u.bd G.a.snd.fst
      (·.1.1.1.pos) (·.1.2) (·.1.1.1.le) (·.1.1.1.le_one) (h _)
  refine ⟨s, fun _ h₀ => ⟨inferInstance, inferInstance, inferInstance, fun n hn g g' δ hg hg' le le' => ?_⟩⟩
  have pos : 0 < δ := pos_of_le two_pos le
  have fits : (PrimalDualPair n g g').Fits (ansBd (leafCount g + leafCount g')) :=
    fits_primalDualPair ((le_two_pow_leafCount g).trans (pow_le_pow_right₀ one_le_two le_self_add))
      ((le_two_pow_leafCount g').trans (pow_le_pow_right₀ one_le_two le_add_self))
  exact finds_orElse exactSMP (fun B hB => does ⟨(⟨n, g, δ, B, hg, le, le', hB⟩, g'), hg'⟩)
    (small := fun lt _ m _ hB => pairs_exact (h₀.trans hn) lt pos le'
      (one_le_of_primalDualPair (one_le_two.trans (h₀.trans hn)) pos m) hB)
    (clip := clip_Wn fits)
    (wins := fun hn _ hB => wins_pairsText hn hB hg hg' le le')
    (sub := fun _ _ _ => id)

/-- The program carries out `sameText`; in small dimensions it returns an exact solution of `SMP`. -/
@[expose] def CarriesSame (P : PolyOracleProgram) : Prop := ∀ (n : ℕ) (γ : ℚ) (B : QMat n), 1 ≤ γ →
  Common.HasIndependentColumns B → Carries P 0 (γ, B) (ansBd (leafCount γ)) (orElse n (exactSMP B) (sameText γ B))

theorem exists_carriesSame : ∃ᵈ s : MadeAfter, CarriesSame s.oalg := by
  obtain ⟨s, does⟩ := exists_carries (fun _ => exactSMP) poly_exactSMP_small
    (ι := {i : Inst 0 // 1 ≤ i.g}) (u := fun _ => 0) (a := (·.1.g))
    (t := fun i => sameText i.1.g i.1.B) (·.1.basis) (·.a.un_leafCount) (fun hn => polyDec_vecs hn hn)
    fun G _ h => same_claims.time G.n G.B (fun p => not_lt.1 p.2) (·.1.1.basis) G.a (·.1.2) (h _)
  exact ⟨s, fun n γ B hγ hB => does ⟨⟨n, γ, 1, B, one_pos.trans_le hγ, by simp, le_rfl, hB⟩, hγ⟩⟩

theorem CarriesSame.minimaFromSivp {P : PolyOracleProgram} (carries : CarriesSame P) (untold : P.Untold) :
    ∀ n₀ ≥ 2, ∀ C ≥ 2 ^ 26, MinimaFromSivp n₀ P C := by
  refine fun _ h₀ C hC => ⟨inferInstance, inferInstance, inferInstance, fun n hn γ hγ => ?_⟩
  have factor : (2 : ℝ) ^ 26 ≤ C := mod_cast hC
  have one_le_factor := one_le_sameFactor (h₀.trans hn) (le_trans (by norm_num) hC) hγ
  exact And.imp_left (⟨(total_SIVP (mod_cast hγ)).exists_orc, ·⟩) <| finds_orElse exactSMP (carries n γ · hγ)
    (small := fun _ _ _ _ hB => minimaSvp_of_minima hB (minima_exact hB one_le_factor) le_rfl)
    (clip := fun _ _ => fits_SIVP_ansBd.solves_clip.2)
    (wins := fun hn _ hB => same_claims.wins hn hB hγ)
    (sub := fun _ hB _ h => minimaSvp_of_minima hB h.1 (by gcongr))
    (untold := untold)

/-- P02 Theorem B (b); P03 Theorem 4.7; for the machine. Nothing is assumed. -/
theorem exists_minimaFromSivp : ∃ᵈ s : MadeAfter, ∀ n₀ ≥ 2, ∀ C ≥ 2 ^ 26, MinimaFromSivp n₀ s.oalg C :=
  have ⟨s, carries⟩ := exists_carriesSame
  ⟨s, carries.minimaFromSivp rfl⟩

/-- The output of the algorithm of Theorem B (b) has a law, for every oracle. -/
theorem exists_dist_sameText {n : ℕ} {γ : ℚ} {B : QMat n} (hn : nZero ≤ n) (hγ : 1 ≤ γ)
    (hB : Common.HasIndependentColumns B) (𝒪 : RandomFunction (QMat n) fun _ => Fin n → QVec n) :
    ∃ μ, (sameText γ B).Dist (askLaws (ansBd (leafCount γ)) 𝒪.spec) μ :=
  have ⟨_, _, events⟩ := (same_claims.time (Γ := .of Unit) (.un_const n) (.const B) (fun _ => hn) (fun _ => hB)
    (.const γ) (fun _ => hγ) (shortOn_ansBd (.un_const (leafCount γ)) _)).events
  exists_dist_ask (events ()) 𝒪

/-- P02 Theorem B (c), for the machine. Nothing is assumed. Oracles exist for `g ≥ √n`: `oraclesExist`. -/
theorem exists_minimaFromHsvp : ∃ᵈ s : MadeAfter, ∀ n₀ C, Fit n₀ C → MinimaFromHsvp n₀ s.oalg C := by
  obtain ⟨s, does⟩ := exists_carries (fun _ => exactSMP) poly_exactSMP_small
    (ι := Inst 4) (u := fun i => ⌈i.δ⁻¹⌉₊) (a := fun i => (i.g, i.δ))
    (t := fun i => hsvpText i.g i.δ i.B) (·.basis) (·.a.fst.un_leafCount) polyDec_vec
    fun G _ h => brisk_hsvpText G.n G.B (fun p => not_lt.1 p.2) (·.1.basis) G.a.fst G.a.snd G.u.bd (·.1.pos)
      (·.1.le) (·.1.le_one) (h _)
  refine ⟨s, fun _ C hC => ⟨inferInstance, inferInstance, inferInstance, fun n hn g δ hg le le' => ?_⟩⟩
  have factor : (2 : ℝ) ^ 32 ≤ C := mod_cast hC.le
  exact finds_orElse exactSMP (fun B hB => does ⟨n, g, δ, B, hg, le, le', hB⟩)
    (small := fun lt _ m _ hB => minima_exact hB (hC.one_le_hsvp hn lt hg (pos_of_le four_pos le) le' m))
    (clip := clip_Wn ((fits_HSVP (le_two_pow_leafCount g)).mono fun _ _ => le_ansBd ..))
    (wins := fun hn _ hB => wins_hsvpText hn hB hg le le')
    (sub := fun _ _ _ h => minima_mono h (by gcongr))

/-- P02 Theorem B: for `n ≥ 2^32`, and with a larger constant for `n ≥ 2`; the first program is that of Proposition
16.1. Nothing is assumed. -/
theorem exists_theoremB : ∃ᵈ s : MadeAfter × MadeAfter × MadeAfter,
    (TheoremB cB s.1.oalg cB s.2.1.oalg s.2.2.oalg ∧ TheoremB 2 s.1.oalg cAll s.2.1.oalg s.2.2.oalg) ∧
      SivpFromHsvp cB s.1.oalg cB 2 ∧ SivpFromHsvp 2 s.1.oalg cAll 2 := by
  obtain ⟨a, partA⟩ := exists_sivpFromHsvp
  obtain ⟨b, partB⟩ := exists_minimaFromSivp
  obtain ⟨c, partC⟩ := exists_minimaFromHsvp
  have whole {n₀ C} (h : Fit n₀ C) : TheoremB n₀ a.oalg C b.oalg c.oalg :=
    ⟨(partA n₀ C h).partA, partB n₀ h.two C (le_trans (by decide) h.le), partC n₀ C h⟩
  exact ⟨(a, b, c), ⟨whole fit_cB, whole fit_cAll⟩, partA _ _ fit_cB, partA _ _ fit_cAll⟩

end QL.P02.Rand
