/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.DescentSetup.Sketch
import QL.LinAlg.Field.Rank
import QL.LinAlg.Positive.NormLe
public import QL.P01.Round.Rounding
import QL.Num.Logs.Basic
import QL.LinAlg.Positive.Sup

/-! # The metrics `K` and `G` (Proposition 22.19): the steps of the proof -/

public section

namespace QL.Descent.Calculus

open Matrix
open scoped MatrixOrder

attribute [sign] LowIn

section Real

variable {ι : Type} [Fintype ι]

private theorem rank_smul_le (c : ℝ) (A : Matrix ι ι ℝ) : (c • A).rank ≤ A.rank := by
  classical
  simpa using rank_mul_le_right (c • (1 : Matrix ι ι ℝ)) A

private theorem rank_sum_le {α : Type} (s : Finset α) (y : α → ι → ℝ) : (∑ a ∈ s, sqf (y a)).rank ≤ s.card := by
  refine (Finset.le_sum_of_subadditive (rank (R := ℝ)) rank_zero.le rank_add_le s _).trans ?_
  simpa using s.sum_le_card_nsmul _ 1 fun a _ => rank_vecMulVec_le (y a) (y a)

/-- Step 3: `G = 2 m K^* + 2 R K_2` is a metric with `Tr(G⁻¹ (K^* + K_2)) ≤ 1` if `K^*` has rank at most `m`. -/
private theorem trace_le_one [DecidableEq ι] [Nonempty ι] {Ks K₂ : Matrix ι ι ℝ} (hs : 0 ≤ Ks) (h₂ : K₂.PosDef) {m : ℝ}
    (h0 : 0 < m) (hm : Ks.rank ≤ m) : ((2 * m) • Ks + (2 * Fintype.card ι : ℝ) • K₂).PosDef ∧
      (((2 * m) • Ks + (2 * Fintype.card ι : ℝ) • K₂)⁻¹ * (Ks + K₂)).trace ≤ 1 := by
  have psd : Ks.PosSemidef := nonneg_iff_posSemidef.1 hs
  have hG : ((2 * m) • Ks + (2 * Fintype.card ι : ℝ) • K₂).PosDef :=
    (h₂.smul (by positivity)).posSemidef_add (psd.smul (by positivity))
  have trace_low := Matrix.trace_inv_mul_le_rank hG psd (x := (2 * m)⁻¹) <| by
    rw [smul_add, inv_smul_smul₀ (by positivity), le_add_iff_nonneg_right]
    exact smul_nonneg (by positivity) (smul_nonneg (by positivity) h₂.posSemidef.nonneg)
  have trace_rest := Matrix.trace_inv_mul_le_card hG (K := K₂) (x := (2 * Fintype.card ι : ℝ)⁻¹) <| by
    rw [smul_add, inv_smul_smul₀ (by positivity), le_add_iff_nonneg_left]
    exact smul_nonneg (by positivity) (smul_nonneg (by positivity) hs)
  have half_low : (2 * m)⁻¹ * Ks.rank ≤ 1 / 2 := (inv_mul_le_iff₀ (by positivity)).2 (by linarith)
  have half_rest : (2 * Fintype.card ι : ℝ)⁻¹ * Fintype.card ι = 1 / 2 := by field_simp
  refine ⟨hG, ?_⟩
  rw [Matrix.mul_add, trace_add]
  linarith

end Real

variable {k : ℕ} {ι ι' υ 𝒜 : Type} {κ : 𝒜 → Type} [Fintype ι] [Fintype ι'] [∀ α, Fintype (κ α)] [Fintype 𝒜]
  (C : Calculus (EN k) ι ι' υ 𝒜 κ)

/-- `B_i = K_1 + 2 W_i`. -/
@[expose]
noncomputable def toSketch (lam : ℚ) (K₀ W : Matrix ι ι (EN k)) : Matrix ι ι (EN k) := C.K₁ lam K₀ + (2 : EN k) • W

/-- From `W_i` and `∑_{i' < i} 2^{-i'-1} A_{i'}` to the same with `i + 1`, for `A_i = A`. -/
@[expose]
noncomputable def sumStep (lam : ℚ) (K₀ : Matrix ι ι (EN k)) (i : ℕ) (s : Matrix ι ι (EN k) × Matrix ι ι (EN k))
    (A : Matrix ι ι (EN k)) : Matrix ι ι (EN k) × Matrix ι ι (EN k) :=
  (C.proj (C.toSketch lam K₀ s.1 - A), s.2 + ((1 / 2 ^ (i + 1) : ℚ) : EN k) • A)

/-- What holds of `W_i` and `K = ∑_{i' < i} 2^{-i'-1} A_{i'}` (Step 1). The field `eq` is the second formula of (22.4),
as `∑_{i' < i} 2^{i-1-i'} pr_* A_{i'} = 2^i pr_* K`. -/
structure SumInv (n : ℕ) (lam : ℚ) (K₀ : Matrix ι ι (EN k)) (i : ℕ) (s : Matrix ι ι (EN k) × Matrix ι ι (EN k)) :
    Prop where
  W_symm : s.1.IsSymm
  proj_W : C.proj s.1 = s.1
  W_le : ∀ v : Place (EN k), NormLe (C.L.T.map v) (s.1.map v) (3 * lam / 2 ^ 5)
  eq : s.1 = (2 ^ i - 1 : EN k) • C.proj (C.K₁ lam K₀) - (2 ^ i : EN k) • C.proj s.2
  nonneg : TotLe 0 s.2
  rank_le : ∀ v : Place (EN k), (s.2.map v).rank ≤ i * n
  sup_le : ∀ v, supForm (C.L.P v) (s.2.map v) ≤ (1 - 1 / 2 ^ i) * (n * (3 * lam))

variable {C} {a₀ Θ lam : ℚ} {F Ψ K₀ : Matrix ι ι (EN k)} {cs : ∀ α, MForm (EN k) (κ α)} {ρ : 𝒜 → ℚ} {n i : ℕ}
  {s : Matrix ι ι (EN k) × Matrix ι ι (EN k)}

theorem coe_highSet : ↑C.highSet = {α | eStar C.t ≤ C.size α} \ ∅ := by simp [highSet]

variable [Fintype υ] [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι] [DecidableEq ι']

theorem Valid.ne_bot (h : C.Valid) {α : 𝒜} (hα : α ∈ C.highSet) : α ≠ ⊥ := fun e => by
  have small := (h.size_lt_two α).2 e
  have large : 4 * C.t + 8 ≤ C.size α := (Finset.mem_filter.1 hα).2
  omega

/-- Step 2: numbers `ϱ_α ≥ Θ^{1/2} ε_α s_α^{1/2}` are as Lemma 19.5 requires. -/
theorem Valid.theta0_le (h : C.Valid) (hΘ : C.Large a₀ Θ) {α : 𝒜} {s ϱ : ℝ} (hϱ : √Θ * C.eps α * √s ≤ ϱ) :
    Theta0 (2 ^ k) C.nZ * C.fil.ε α * √s ≤ ϱ := by
  refine le_trans ?_ hϱ
  rw [h.eps_eq]
  gcongr
  exact_mod_cast hΘ.round

variable [∀ α, DecidableEq (κ α)]

omit [Fintype 𝒜] [Fintype υ] [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι] [DecidableEq ι'] [∀ α, DecidableEq (κ α)] in
private theorem T_nonneg (v : Place (EN k)) : 0 ≤ C.L.T.map v := (C.L.totPos v).posSemidef.nonneg

omit [∀ α, DecidableEq (κ α)] in
private theorem lam₀_mul (h : C.Valid) (lam : ℚ) : (C.lam₀ lam : ℝ) * Fintype.card ι = lam / 16 := by
  unfold lam₀
  push_cast
  field

@[sign] private theorem LowIn.lam₀_pos (h : C.Valid) (hx : C.LowIn Θ lam F Ψ K₀ cs ρ) : (0 : ℝ) < C.lam₀ lam := by
  unfold lam₀
  positivity

private theorem LowIn.lam₀_le (h : C.Valid) (hx : C.LowIn Θ lam F Ψ K₀ cs ρ) : (C.lam₀ lam : ℝ) ≤ lam / 32 := by
  have two_le : (2 : ℝ) ≤ Fintype.card ι := mod_cast h.two_le_card
  linarith [lam₀_mul h lam, mul_le_mul_of_nonneg_left two_le (hx.lam₀_pos h).le]

omit [Fintype 𝒜] [Fintype υ] [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι] [DecidableEq ι'] [∀ α, DecidableEq (κ α)] in
private theorem map_K₁ (v : Place (EN k)) : (C.K₁ lam K₀).map v = K₀.map v - (3 * C.lam₀ lam : ℝ) • C.L.T.map v := by
  ext; simp [K₁, map_ofNat]

omit [Fintype υ] [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι] [DecidableEq ι'] in
private theorem LowIn.K₁_symm (hx : C.LowIn Θ lam F Ψ K₀ cs ρ) : (C.K₁ lam K₀).IsSymm :=
  hx.K₀_symm.sub (C.L.totPos.isSymm.smul _)

/-- `λ T / 4 ≤ K_1 ≤ 2 λ T`. -/
private theorem LowIn.K₁_between (h : C.Valid) (hx : C.LowIn Θ lam F Ψ K₀ cs ρ) (v : Place (EN k)) :
    (lam / 4 : ℝ) • C.L.T.map v ≤ (C.K₁ lam K₀).map v ∧ (C.K₁ lam K₀).map v ≤ (2 * lam : ℝ) • C.L.T.map v := by
  have lo : (lam / 2 : ℝ) • C.L.T.map v ≤ K₀.map v := by simpa using smul_totLe_iff.1 hx.lo v
  have hi : K₀.map v ≤ (2 * lam : ℝ) • C.L.T.map v := by simpa using totLe_smul_iff.1 hx.hi v
  have gap : 0 ≤ (lam / 4 - 3 * C.lam₀ lam : ℝ) • C.L.T.map v :=
    smul_nonneg (by linarith [hx.lam₀_le h, hx.lam₀_pos h]) (T_nonneg v)
  have removed : 0 ≤ (C.lam₀ lam : ℝ) • C.L.T.map v := smul_nonneg (hx.lam₀_pos h).le (T_nonneg v)
  rw [map_K₁]
  constructor
  · linear_combination (norm := (apply le_of_eq; module)) lo + gap
  · linear_combination (norm := (apply le_of_eq; module)) hi + (3 : ℝ) • removed

omit [Fintype υ] [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι] [DecidableEq ι'] in
theorem LowIn.sumInv_zero (hx : C.LowIn Θ lam F Ψ K₀ cs ρ) : C.SumInv n lam K₀ 0 (0, 0) where
  W_symm := isSymm_zero
  proj_W := map_zero _
  W_le v := by
    simpa using (NormLe.zero (C.L.T.map v)).mono (σ := 3 * lam / 2 ^ 5) (by positivity)
  eq := by simp
  nonneg := .refl _
  rank_le := by simp
  sup_le v := supForm_le (by simp) (by simp)

/-- Step 1: `0 ≤ B_i ≤ b T` for `b = 3 λ`. -/
theorem SumInv.between (h : C.Valid) (hx : C.LowIn Θ lam F Ψ K₀ cs ρ) (hs : C.SumInv n lam K₀ i s) :
    TotLe 0 (C.toSketch lam K₀ s.1) ∧ TotLe (C.toSketch lam K₀ s.1) (((3 * lam : ℚ) : EN k) • C.L.T) := by
  have map_eq (v : Place (EN k)) : (C.toSketch lam K₀ s.1).map v = (C.K₁ lam K₀).map v + (2 : ℝ) • s.1.map v := by
    ext; simp [toSketch, map_ofNat]
  refine ⟨fun v => ?_, totLe_smul_iff.2 fun v => ?_⟩
  all_goals
    obtain ⟨W_le, neg_W_le⟩ := (normLe_iff (C.L.totPos v) (hs.W_symm.map v)).1 (hs.W_le v)
    obtain ⟨le_K, K_le⟩ := hx.K₁_between h v
    have nonneg : 0 ≤ (lam : ℝ) • C.L.T.map v := smul_nonneg (mod_cast hx.lam_pos.le) (T_nonneg v)
    rw [map_eq]
  · rw [Matrix.map_zero _ (map_zero v)]
    linear_combination (norm := (apply le_of_eq; module)) le_K + (2 : ℝ) • neg_W_le + (1 / 16 : ℝ) • nonneg
  · push_cast
    linear_combination (norm := (apply le_of_eq; module)) K_le + (2 : ℝ) • W_le + (13 / 16 : ℝ) • nonneg

omit [Fintype υ] [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι] [DecidableEq ι'] [∀ α, DecidableEq (κ α)] [Fintype 𝒜] in
/-- The first formula of (22.4): `W_{i+1} = pr_* K_1 + 2 W_i - pr_* A_i`, as `pr_* W_i = W_i`. -/
private theorem SumInv.next_eq (hs : C.SumInv n lam K₀ i s) (A : Matrix ι ι (EN k)) :
    (C.sumStep lam K₀ i s A).1 = C.proj (C.K₁ lam K₀) + (2 : EN k) • s.1 - C.proj A := by
  simp only [sumStep, toSketch, map_sub, map_add, map_smul, hs.proj_W]

/-- Step 1, the induction. -/
theorem SumInv.step (h : C.Valid) (hx : C.LowIn Θ lam F Ψ K₀ cs ρ) (hs : C.SumInv n lam K₀ i s)
    {f : Fin n → ι → EN k} (hf : C.IsSketch (3 * lam) (C.toSketch lam K₀ s.1) f) :
    C.SumInv n lam K₀ (i + 1) (C.sumStep lam K₀ i s (meanSq f)) := by
  have map_eq (v : Place (EN k)) : (C.sumStep lam K₀ i s (meanSq f)).2.map v =
      s.2.map v + (1 / 2 ^ (i + 1) : ℝ) • (meanSq f).map v := by
    ext; simp [sumStep, map_ofNat]
  refine ⟨h.mem_space.1 (h.proj_mem _), h.proj_proj _, fun v => (hf.near v).mono (by simp), ?_, fun v => ?_,
    fun v => ?_, fun v => ?_⟩
  · rw [hs.next_eq, hs.eq, sumStep, map_add, map_smul]
    push_cast
    match_scalars <;> field_simp <;> ring
  · rw [map_eq, Matrix.map_zero _ (map_zero v)]
    exact add_nonneg (by simpa using hs.nonneg v) (smul_nonneg (by positivity) (by simpa using meanSq_nonneg f v))
  · have rank_new : ((1 / 2 ^ (i + 1) : ℝ) • (meanSq f).map v).rank ≤ n := by
      rw [map_meanSq, smul_smul]
      exact (rank_smul_le _ _).trans (by simpa using rank_sum_le Finset.univ fun i => atPlace v (f i))
    rw [map_eq, add_mul, one_mul]
    exact (rank_add_le _ _).trans (add_le_add (hs.rank_le v) rank_new)
  · have weight_le : (1 : ℝ) / 2 ^ (i + 1) ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
    refine supForm_le (mul_nonneg (by linarith) (by positivity)) fun p hp => ?_
    have old := (le_supForm (C.L.compact v) _ hp).trans (hs.sup_le v)
    have new : hermitianProduct ((meanSq f).map v) p ≤ n * (3 * lam) := by
      simpa using (le_supForm (C.L.compact v) _ hp).trans (hf.sup_le v)
    rw [map_eq, map_add, Pi.add_apply, hermitianProduct_smul]
    calc _ ≤ (1 - 1 / 2 ^ i) * (n * (3 * lam)) + (1 / 2 ^ (i + 1) : ℝ) * (n * (3 * lam)) := by gcongr
      _ = _ := by field_simp; ring

/-- Step 2: `F^*` is the sum of `K^* + W^* - K_1` and `K_0 - Ψ - F`; so it lies in `𝒮^{e_*}`. -/
theorem SumInv.target_sub_mem (h : C.Valid) (hx : C.LowIn Θ lam F Ψ K₀ cs ρ) (hs : C.SumInv n lam K₀ i s) :
    C.target lam K₀ s.2 - Ψ - F ∈ C.high := by
  have symm : (C.K₁ lam K₀ - s.2).IsSymm := hx.K₁_symm.sub (hs.nonneg.isSymm_of_nonneg (Classical.arbitrary _))
  have squares : s.2 + C.proj (C.K₁ lam K₀ - s.2) - C.K₁ lam K₀ ∈ C.high := by
    convert neg_mem (h.sub_proj_mem (h.mem_space.2 symm)) using 1
    abel
  have given : K₀ - Ψ - F ∈ C.high := by
    convert neg_mem hx.mem using 1
    abel
  convert add_mem squares given using 1
  simp only [target, K₁]
  abel

/-- Step 1: `‖pr_* K_1‖ ≤ 2 c_* λ`. -/
private theorem LowIn.normLe_proj (h : C.Valid) (hx : C.LowIn Θ lam F Ψ K₀ cs ρ) (v : Place (EN k)) :
    NormLe (C.L.T.map v) ((C.proj (C.K₁ lam K₀)).map v) (C.cStar * (2 * lam)) := by
  obtain ⟨Z, -, unit, norm_le⟩ := h.low v
  obtain ⟨lo, hi⟩ := hx.K₁_between h v
  have psd : ((C.K₁ lam K₀).map v).PosSemidef :=
    nonneg_iff_posSemidef.1 ((smul_nonneg (by positivity) (T_nonneg v)).trans lo)
  have herm_le {z} (hz : hermitianProduct (C.L.T.map v) z = 1) :
      hermitianProduct ((C.K₁ lam K₀).map v) z ≤ 2 * lam := by
    simpa [hz] using hermitianProduct_mono hi z
  refine norm_le _ (h.mem_space.2 hx.K₁_symm) _ (by positivity) fun z hz => le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ hermitianProduct ((C.K₁ lam K₀).map v) z.1 * hermitianProduct ((C.K₁ lam K₀).map v) z.2 :=
    normSq_complexBilin_le _ _ psd
    _ ≤ 2 * lam * (2 * lam) :=
        mul_le_mul (herm_le (unit z hz).1) (herm_le (unit z hz).2) (hermitianProduct_nonneg psd _) (by positivity)
    _ = _ := (sq _).symm

omit [Fintype υ] [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι] [DecidableEq ι'] [∀ α, DecidableEq (κ α)] [Fintype 𝒜] in
/-- Step 1: `W^* = 2^{-i_0} (pr_* K_1 + W_{i_0})`, by (22.4). -/
private theorem SumInv.rest_eq (hs : C.SumInv n lam K₀ i s) :
    C.proj (C.K₁ lam K₀ - s.2) = (2 ^ i : EN k)⁻¹ • (C.proj (C.K₁ lam K₀) + s.1) := by
  rw [hs.eq, map_sub]
  match_scalars <;> field

/-- Step 1: `‖W^*‖ ≤ 2^{-i_0} 2^{O(δ²)} λ ≤ 2⁻⁴ λ/R = λ_0`; the factor `2^{O(δ²)}` is `3 c_*`. -/
private theorem SumInv.normLe_rest (h : C.Valid) (hΘ : C.Large a₀ Θ) (hx : C.LowIn Θ lam F Ψ K₀ cs ρ)
    (hs : C.SumInv n lam K₀ i s) (hi : (Θ : ℝ) * Fintype.card ι ≤ 2 ^ i) (v : Place (EN k)) :
    NormLe (C.L.T.map v) ((C.proj (C.K₁ lam K₀ - s.2)).map v) (C.lam₀ lam) := by
  have map_eq : (C.proj (C.K₁ lam K₀ - s.2)).map v =
      (2 ^ i : ℝ)⁻¹ • ((C.proj (C.K₁ lam K₀)).map v + s.1.map v) := by
    rw [hs.rest_eq]
    ext
    simp [map_ofNat, mul_add]
  refine map_eq ▸ (((hx.normLe_proj h v).add (hs.W_le v)).smul _).mono ?_
  have lam_pos : (0 : ℝ) < lam := mod_cast hx.lam_pos
  have one_le : (1 : ℝ) ≤ C.cStar := mod_cast h.one_le_cStar
  have Θ_pos := hΘ.pos
  rw [abs_of_pos (by positivity)]
  calc ((2 ^ i)⁻¹ * (C.cStar * (2 * lam) + 3 * lam / 2 ^ 5) : ℝ) ≤ (2 ^ i)⁻¹ * (3 * C.cStar * lam) := by
        gcongr
        nlinarith
    _ ≤ (Θ * Fintype.card ι : ℝ)⁻¹ * (Θ / 2 ^ 4 * lam) := by gcongr; linarith [hΘ.proj]
    _ = lam / 2 ^ 4 / Fintype.card ι := by field
    _ = C.lam₀ lam := by rw [lam₀, div_div]; norm_cast

omit [∀ α, DecidableEq (κ α)] in
/-- Step 3: `0 < i_0 n_s` and `6 i_0 n_s² + 1 ≤ Θ`, as `n_s ≤ 4 Θ^{1/4}` and `i_0 = O(log Θ + log R)`. -/
private theorem rounds_le (h : C.Valid) (hΘ : C.Large a₀ Θ) (hn : Near n ((Θ : ℝ) ^ (1 / 4 : ℝ)))
    (hi : Near (2 ^ i) (Θ * Fintype.card ι)) : (0 : ℝ) < i * n ∧ (6 * i * n ^ 2 + 1 : ℝ) ≤ Θ := by
  have big := hΘ.two_pow_le
  have n_pos := hn.pos
  have i_pos : 0 < i := by logs [hi.le, h.two_le_card]
  have i_le : i ≤ Real.logb 2 (4 * Θ * Fintype.card ι) :=
    (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).2 (by simpa [mul_assoc] using hi.le_four)
  have n_le : n ≤ 4 * (Θ : ℝ) ^ (1 / 4 : ℝ) := hn.le_four
  have mul_le : (100 * i * n ^ 2 : ℝ) ≤ 16 * Θ :=
    calc (100 * i * n ^ 2 : ℝ) ≤ √Θ * (4 * (Θ : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by gcongr; linarith [hΘ.rounds]
      _ = 16 * Θ := by logs
  exact ⟨by positivity, by linarith⟩

/-- Step 2: `K = K^* + K_2` with `λ_0 T ≤ K_2 ≤ 5 λ_0 T`, if `F''` differs from `F^*` by a form of norm at most
`λ_0`. -/
private theorem SumInv.rest_between (h : C.Valid) (hΘ : C.Large a₀ Θ) (hx : C.LowIn Θ lam F Ψ K₀ cs ρ)
    (hs : C.SumInv n lam K₀ i s) (hi : (Θ : ℝ) * Fintype.card ι ≤ 2 ^ i) {F'' : Matrix ι ι (EN k)} {v : Place (EN k)}
    (symm : (F'' - (C.target lam K₀ s.2 - Ψ - F)).IsSymm)
    (err : NormLe (C.L.T.map v) ((F'' - (C.target lam K₀ s.2 - Ψ - F)).map v) (C.lam₀ lam)) :
    (C.lam₀ lam : ℝ) • C.L.T.map v ≤ (F + F'' + Ψ).map v - s.2.map v ∧
      (F + F'' + Ψ).map v - s.2.map v ≤ (5 * C.lam₀ lam : ℝ) • C.L.T.map v := by
  obtain ⟨W_le, neg_W_le⟩ :=
    (normLe_iff (C.L.totPos v) ((h.mem_space.1 (h.proj_mem _)).map v)).1 (hs.normLe_rest h hΘ hx hi v)
  obtain ⟨err_le, neg_err_le⟩ := (normLe_iff (C.L.totPos v) (symm.map v)).1 err
  have rest_eq : (F + F'' + Ψ).map v - s.2.map v = (C.proj (C.K₁ lam K₀ - s.2)).map v +
      (3 * C.lam₀ lam : ℝ) • C.L.T.map v + (F'' - (C.target lam K₀ s.2 - Ψ - F)).map v := by
    ext
    simp [target, map_ofNat]
    ring
  rw [rest_eq]
  constructor
  · linear_combination (norm := (apply le_of_eq; module)) neg_W_le + neg_err_le
  · linear_combination (norm := (apply le_of_eq; module)) W_le + err_le

/-- Step 3: the trace condition for `K` and `G`, if `K - K^*` is positive definite and at most `5 λ_0 T`. -/
private theorem SumInv.traceCond (h : C.Valid) (hΘ : C.Large a₀ Θ) (hx : C.LowIn Θ lam F Ψ K₀ cs ρ)
    (hs : C.SumInv n lam K₀ i s) (hn : Near n ((Θ : ℝ) ^ (1 / 4 : ℝ))) (hi : Near (2 ^ i) (Θ * Fintype.card ι))
    {K : Matrix ι ι (EN k)} (pos : ∀ v : Place (EN k), (K.map v - s.2.map v).PosDef)
    (le : ∀ v : Place (EN k), K.map v - s.2.map v ≤ (5 * C.lam₀ lam : ℝ) • C.L.T.map v) :
    C.L.TraceCond (fun v => K.map v) (C.majorant n i s.2 K) (Θ * lam) := by
  have := h.nonempty
  have lam_pos : (0 : ℝ) < lam := mod_cast hx.lam_pos
  have Θ_pos := hΘ.pos
  obtain ⟨rounds_pos, rounds_le⟩ := rounds_le h hΘ hn hi
  have map_eq (v : Place (EN k)) : (C.majorant n i s.2 K).map v =
      (2 * (i * n) : ℝ) • s.2.map v + (2 * Fintype.card ι : ℝ) • (K.map v - s.2.map v) := by
    ext; simp [majorant, map_ofNat, mul_assoc]
  have trace (v) := trace_le_one (by simpa using hs.nonneg v) (pos v) rounds_pos (mod_cast hs.rank_le v)
  refine ⟨fun v => map_eq v ▸ (trace v).1, mul_pos (mod_cast Θ_pos) hx.lam_pos, fun v => ?_,
    fun v => supForm_le (by push_cast; positivity) fun p hp => ?_⟩
  · simpa only [map_eq, add_sub_cancel] using (trace v).2
  · have low : hermitianProduct (s.2.map v) p ≤ n * (3 * lam) :=
      ((le_supForm (C.L.compact v) _ hp).trans (hs.sup_le v)).trans
      (mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity)))
    have rest : hermitianProduct (K.map v - s.2.map v) p ≤ 5 * C.lam₀ lam := by
      simpa only [hermitianProduct_smul, C.L.unit v p hp, mul_one] using hermitianProduct_mono (le v) p
    rw [map_eq, map_add, Pi.add_apply, hermitianProduct_smul, hermitianProduct_smul]
    push_cast
    calc _ ≤ (2 * (i * n) * (n * (3 * lam)) + 2 * Fintype.card ι * (5 * C.lam₀ lam) : ℝ) := by gcongr
      _ = 2 * i * n * (n * (3 * lam)) + 10 * Fintype.card ι * C.lam₀ lam := by ring
      _ ≤ 6 * lam * i * n ^ 2 + lam := by linarith [lam₀_mul h lam]
      _ ≤ Θ * lam := by linarith [mul_le_mul_of_nonneg_right rounds_le lam_pos.le]

/-- Proof of Proposition 22.19, the output, for `2^{i_0} ≃ Θ R` and `n_s ≃ Θ^{1/4}`: `F' = F + F''` for any `F''` that
is rounded from `F^*` by functionals that pass the tests of Lemma 19.5. The `α` with `|α| ≥ e_*` form a final segment;
if it is empty, there is no rounding and `F'' = 0`. -/
theorem SumInv.isLowRank (h : C.Valid) (hΘ : C.Large a₀ Θ) (hx : C.LowIn Θ lam F Ψ K₀ cs ρ)
    (hs : C.SumInv n lam K₀ i s) (hn : Near n ((Θ : ℝ) ^ (1 / 4 : ℝ))) (hi : Near (2 ^ i) (Θ * Fintype.card ι))
    {χ : ∀ α, κ α → EN k} (hχ : C.fil.Passed C.L.T C.highSet ρ (C.target lam K₀ s.2 - Ψ - F) χ) :
    C.IsLowRank Θ lam F Ψ K₀ (F + C.fil.rounded C.highSet χ)
      (C.majorant n i s.2 (F + C.fil.rounded C.highSet χ + Ψ)) := by
  obtain ⟨val, mem, err_mem, err_eq, err_le⟩ :=
    h.filtered.orders_upper C.L.over (h.isUpperSet _) coe_highSet (hs.target_sub_mem h hx) hχ
  rw [h.filtered.on_empty, Submodule.mem_bot, sub_eq_zero] at err_eq
  rw [← err_eq] at err_mem err_le
  generalize C.fil.rounded C.highSet χ = F'' at *
  have between (v) := hs.rest_between h hΘ hx hi.le (h.mem_space.1 (ord_le_space _ err_mem))
    ((C.L.over v ▸ err_le v).mono (mod_cast hx.sum_le))
  have rest_pos (v : Place (EN k)) : ((F + F'' + Ψ).map v - s.2.map v).PosDef :=
    ((C.L.totPos v).smul (hx.lam₀_pos h)).of_le (between v).1
  have lo : TotLe ((C.lam₀ lam : EN k) • C.L.T) (F + F'' + Ψ) :=
    smul_totLe_iff.2 fun v => (between v).1.trans (sub_le_self _ (by simpa using hs.nonneg v))
  refine ⟨fun x hx' y hy => ?_, by rwa [add_sub_cancel_left], lo.totPos fun v => ?_, lo, ?_,
    hs.traceCond h hΘ hx hn hi rest_pos fun v => (between v).2⟩
  · rw [add_mulVec, dotProduct_add]
    exact (hx.F_val x hx' y hy).add (val x hx' y hy)
  · exact map_ratCast_smul v (C.lam₀ lam) C.L.T ▸ (C.L.totPos v).smul (hx.lam₀_pos h)
  · convert add_mem hx.mem mem using 1
    abel

end QL.Descent.Calculus
