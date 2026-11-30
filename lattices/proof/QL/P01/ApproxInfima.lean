/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Counts.Theorems.ApproxTheoremR
public import QLStatement.P01.Lemmas.Three.Majorized
public import QLStatement.P01.Lemmas.Degrees
import QL.P01.Boot.Main
import QL.Close.Vegas.Exists
import QL.Num.Logs.Basic
import QL.P01.Boot.Params
import QL.P01.Major.SpecialShapes
import QL.P01.Descent.Rule

/-! # The infima of the logarithms of the bounds (Remark 17.10; Section 14.2; the text after Theorem 22.4) -/

public section

namespace QL.Approx

open Shape Real Alg Finset
open scoped MatrixOrder ENNReal

variable {k δ : ℕ} (U : LatData (EN k) (Fin δ))

/-- The infimum is finite: there is a majorized form on `L_ν` (Remark 17.10). -/
theorem logBounds_nonempty (ν : Shape δ) : (logBounds U ν).Nonempty := by
  obtain ⟨b, b_pos, valued⟩ : ∃ b : ℕ, 0 < b ∧ U.lat.HasIntegralValues ((b : EN k) • U.T) :=
    ⟨_, U.lat.denScale_spec U.T⟩
  have majorized : (U.weylN ν).IsMajorized
      (.ofForm (ssForm ν ((b : EN k) • U.T)) (ssForm ν U.T) (b ^ ν.size * Fintype.card (SST ν))) := by
    refine .ofForm (S := U.weylN ν) (U.isIntegralForm_ssForm (U.isIntegralForm_smul b_pos valued) ν)
      (x := b ^ ν.size) (fun v => ?_) (by push_cast; rfl) (by positivity)
    simp [ssForm_smul, Matrix.map_smul_ringHom]
  exact ⟨_, _, majorized, rfl⟩

/-- The infimum is finite: the logarithms of the bounds are bounded from below (Remark 17.10). -/
theorem bddBelow_logBounds (ν : Shape δ) : BddBelow (logBounds U ν) := by
  obtain ⟨y, y_ne, flag⟩ := exists_isFlagSS (F := EN k) ν
  let L := (U.weyl ν).lat
  have span_line := (L.span_intersection _).trans
    (inf_eq_right.2 fun x (_ : x ∈ Submodule.span (EN k) {y}) => L.mem_span x)
  refine ⟨2 * (U.weylN ν).metric.degree (L.line y).1, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  exact hc.two_mul_deg_le (L.line y).2.le (L.rk_line (L.mem_span y) y_ne) (U.spannedByReal_weylN y_ne flag span_line)

theorem infBound_zero : infBound U 0 = 0 := ite_eq_left rfl

/-- PAPER. Remark 17.10: `H(ν)` is the infimum, and it is finite. -/
theorem isGLB_infBound {ν : Shape δ} (h : ν ≠ 0) : IsGLB (logBounds U ν) (infBound U ν) := by
  rw [infBound, ite_eq_right h]
  exact isGLB_csInf (logBounds_nonempty U ν) (bddBelow_logBounds U ν)

variable {U} {ν : Shape δ}

private theorem infBound_eq : infBound U ν = sInf (logBounds U ν) := by
  unfold infBound
  split_ifs with h
  · subst h
    symm
    refine IsLeast.csInf_eq ⟨⟨_, U.isMajorized_unit, by simp [MForm.logBound]⟩, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    simpa using LatData.two_mul_eval_le hc (W := fun _ => ⊤) ⟨fun g h => by simp at h, fun _ _ _ _ => .inl le_rfl⟩
  · rfl

theorem infBound_le {c : MForm (EN k) (SST ν)} (h : (U.weylN ν).IsMajorized c) : infBound U ν ≤ c.logBound :=
  infBound_eq ▸ csInf_le (bddBelow_logBounds U ν) ⟨c, h, rfl⟩

theorem le_infBound {x : ℝ} (h : ∀ c, (U.weylN ν).IsMajorized c → x ≤ c.logBound) : x ≤ infBound U ν :=
  infBound_eq ▸ le_csInf (logBounds_nonempty U ν) fun _ ⟨c, hc, e⟩ => e ▸ h c hc

theorem exists_logBound_lt (U : LatData (EN k) (Fin δ)) (ν : Shape δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c, (U.weylN ν).IsMajorized c ∧ c.logBound < infBound U ν + ε := by
  by_contra! h
  exact (lt_add_of_pos_right _ hε).not_ge (le_infBound h)

/-- PAPER. Section 14.2, weak duality: `2 m deg W ≤ H(m ω_g)`. -/
theorem two_mul_deg_le_infBound {g : ℕ} (m : ℕ) (h0 : 0 < g) (hg : g < δ) {W : U.lat.Saturated}
    (hW : moduleRank W.1 = g) :
    2 * m * U.lat.metric.degree W.1 ≤ infBound U (m • ω δ g) := le_infBound fun _ hc => LatData.rule_weak h0 hg hc hW

variable (U)

/-- PAPER. Section 14.2, subadditivity. -/
theorem infBound_add (ν ν' : Shape δ) : infBound U (ν + ν') ≤ infBound U ν + infBound U ν' := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c, hc, lt⟩ := exists_logBound_lt U ν (half_pos hε)
  obtain ⟨c', hc', lt'⟩ := exists_logBound_lt U ν' (half_pos hε)
  obtain ⟨majorized, logBound_eq⟩ := LatData.rule_product hc hc'
  linarith [infBound_le majorized]

/-- PAPER. Section 14.2, the bootstrap argument: if `α` has `a` columns, then
`H(ν(α)) ≤ 2 H((m - a) ω_g) + H(ν(α) - 2 (m - a) ω_g)`; the last shape is `λ⁻(α) + λ⁺(α)` by (16.1). -/
theorem infBound_nuOf_le (g m : ℕ) (α : Shape δ) : infBound U (nuOf g m α) ≤
    2 * infBound U ((m - α.cols) • ω δ g) + infBound U (lamMinus g α + lamPlus g α) := by
  rw [nuOf, two_mul, add_smul, add_assoc, two_mul]
  exact (infBound_add U ..).trans (add_le_add_left (infBound_add U ..) _)

private theorem exists_of_sure {α : Type} {t : Alg SamplingAndCoins α} {P : α → Prop} (h : t.Sure ⊤ P) {T : ℝ≥0∞}
    (events : t.events gauss ≤ T) (finite : T ≠ ⊤ := by finiteness) : ∃ a, P a :=
  have ⟨a, out⟩ := exists_out nonempty_gauss (ne_top_of_le_ne_top finite events)
  ⟨a, h.of_top a out⟩

/-- PAPER. Section 14.2, rank-one bound. -/
theorem infBound_top (l : ℕ) : infBound U (l • ω δ δ) ≤ 2 * l * U.lat.deg + cphi (2 ^ k) :=
  have ⟨_, majorized, le⟩ := exists_of_sure (U.rule_one l) (LatData.rankOne_events _)
  (infBound_le majorized).trans le

/-- PAPER. Section 14.2, square-root bound, with `z'(l) = ϑ₀ + z(l)`. -/
theorem infBound_root (hδ : 2 ≤ δ) {ν : Shape δ} (h0 : 1 ≤ ν.cols) :
    infBound U ν ≤ (⨆ μ : Set.Iic (2 • ν), infBound U μ) / 2 + theta0 (2 ^ k) + Boot.zErr Const.Cz δ ν.cols := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  choose c hc lt using fun α : Path ν ν => exists_logBound_lt U α.shape hε
  have bounds (α : Path ν ν) : (c α).logBound ≤ (⨆ μ : Set.Iic (2 • ν), infBound U μ) + ε := by
    linarith [lt α, le_ciSup (f := fun μ : Set.Iic (2 • ν) => infBound U μ) (Finite.bddAbove_range _)
      ⟨α.shape, two_smul ℕ ν ▸ α.shape_le⟩]
  obtain ⟨r, hr⟩ := exists_of_sure (Square.root_sure hc hδ (cols_pos.1 h0)) (Square.root_events hc)
  linarith [infBound_le (hr _ bounds).majorized, (hr _ bounds).log_le]

/-- Remark 17.10: there is a least power of two `2 ^ n` with `S ≤ 2 ^ n` and `log 2 ^ n > b`; the power `2 ^ (n - 1)`
fails one of the two conditions, and so `log 2 ^ n ≤ max {b, log S} + log 2`. -/
private theorem exists_isLeast_pow (S b : ℝ) :
    ∃ n : ℤ, IsLeast {n : ℤ | S ≤ 2 ^ n ∧ b < log (2 ^ n)} n ∧ log (2 ^ n) ≤ max b (log S) + log 2 := by
  have bounded (n : ℤ) (hn : S ≤ 2 ^ n ∧ b < log (2 ^ n)) : ⌊b / log 2⌋ ≤ n := by
    have lt : b / log 2 < n := by logs [hn.2]
    exact_mod_cast (Int.floor_le _).trans lt.le
  have inhabited : ∃ n : ℤ, S ≤ 2 ^ n ∧ b < log (2 ^ n) := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max S (exp b)) one_lt_two
    use m
    rw [zpow_natCast, lt_log_iff_exp_lt (by positivity)]
    exact (max_lt_iff.1 hm).imp_left le_of_lt
  obtain ⟨n, hn, least⟩ := Int.exists_least_of_bdd ⟨_, bounded⟩ inhabited
  have pred_le : log (2 ^ (n - 1)) ≤ max b (log S) := by
    by_contra h
    obtain ⟨b_lt, log_lt⟩ := max_lt_iff.1 (not_le.1 h)
    exact (least _ ⟨by logs, b_lt⟩).not_gt (sub_one_lt n)
  exact ⟨n, ⟨hn, least⟩, by logs⟩

/-- If the bounds `Ω_α` rise by at most `2`, the logarithm of the left-hand side of (17.3) rises by at most `1`. -/
private theorem log_sum_le {ι : Type} [Fintype ι] {w Ω Ω' : ι → ℝ} (pos : ∀ a, 0 < w a) (le : ∀ a, Ω a ≤ Ω' a + 2) :
    log (∑ a, w a * exp (Ω a / 2)) ≤ log (∑ a, w a * exp (Ω' a / 2)) + 1 := by
  cases isEmpty_or_nonempty ι
  · simp
  have sum_pos (x : ι → ℝ) : 0 < ∑ a, w a * exp (x a / 2) :=
    sum_pos (fun a _ => mul_pos (pos a) (exp_pos _)) univ_nonempty
  rw [log_le_iff_le_exp (sum_pos Ω), exp_add, exp_log (sum_pos Ω'), sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [mul_assoc, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [le a])) (pos a).le

variable {U} {D g j : ℕ} {Θ : ℚ}

/-- The text after Theorem 22.4: for `Ω_sum > 2 m d_U(g)` no saturated submodule `W` of rank `g` has `2 m deg W ≥
Ω_sum`. -/
theorem not_le_two_mul_deg {m : ℕ} {Ω : ℝ} (h : 2 * m * U.lat.degree.dmax g < Ω) {W : U.lat.Saturated}
    (hW : moduleRank W.1 = g) :
    ¬Ω ≤ 2 * m * U.lat.metric.degree W.1 := by
  subst hW
  refine not_le.2 (h.trans_le' ?_)
  gcongr
  exact U.lat.degree.deg_le_dmax W

/-- The improvement procedure, with `e^Ω_sum` the least power of two such that (17.3) holds and `Ω_sum > b`, where
`b ≥ 2 m d_U(g)`: no saturated submodule is returned. -/
private theorem infBound_le_of_forms [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (hΘ : Near Θ (Delta (2 ^ k) δ D ^ Const.CTheta)) (h0 : 0 < g) (hg : g < δ) (h4 : 4 ≤ 2 * j) (hD : 2 * j ≤ D)
    {cs : ∀ α : Pset δ g j, MForm (EN k) (SST (nuOf g (2 * j) α.1))}
    (hcs : ∀ α, (U.weylN _).IsMajorized (cs α)) {b : ℝ} (hb : 2 * (2 * j : ℕ) * U.lat.degree.dmax g ≤ b) :
    infBound U ((2 * j) • ω δ g) ≤
      max b (log (∑ α : Pset δ g j, descentWeight δ g j α * exp ((cs α).logBound / 2))) + log 2 + 22 * log Θ := by
  obtain ⟨n, ⟨⟨sum_le, b_lt⟩, -⟩, log_le⟩ :=
    exists_isLeast_pow (∑ α : Pset δ g j, descentWeight δ g j α * exp ((cs α).logBound / 2)) b
  obtain ⟨x, hx⟩ : ∃ x : ℚ, (x : ℝ) = 2 ^ n := ⟨2 ^ n, by push_cast; rfl⟩
  have pow : IsPow2 x := ⟨n, hx⟩
  rw [← hx] at sum_le b_lt log_le
  obtain ⟨_, c, hc, -⟩ := logBounds_nonempty U ((2 * j) • ω δ g)
  have input : Descent.Input U D g j c cs x := ⟨⟨h0, hg⟩, h4, hD, hc, hcs, pow, sum_le⟩
  have le_Δ : 32 ≤ Delta (2 ^ k) δ D := le_Delta Nat.one_le_two_pow (by omega) (h4.trans hD)
  let P : Descent.Par := ⟨Θ, RankTwo.a0 (2 ^ k), hΘ.pow, by logs [hΘ.le]⟩
  have hP : P.For k δ D := ⟨hΘ, RankTwo.near_a0 Nat.one_le_two_pow⟩
  obtain ⟨r, out⟩ := exists_out (RankTwo.nonempty_gaussTwo (RankTwo.near_a0 Nat.one_le_two_pow))
    (ne_top_of_le_ne_top (by finiteness) (input.descentOn_wp hP (τ := 1) (y := 1) (p := 1) fun _ => le_rfl))
  match r, (input.descentOn_sure hP).of_top r out with
  | .inl c', ⟨majorized, _, le⟩ => linarith [infBound_le majorized]
  | .inr W, ⟨rank, le⟩ => exact absurd le (not_le_two_mul_deg (hb.trans_lt b_lt) rank)

/-- The text after Theorem 22.4: if `2 m d_U(g)` is at least the logarithm of the left-hand side of
(17.3) for some majorized forms, the infimum lies between `2 m d_U(g)` and `2 m d_U(g) + c_Q + O(1)`. -/
theorem infBound_mem_Icc [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (hΘ : Near Θ (Delta (2 ^ k) δ D ^ Const.CTheta)) (h0 : 0 < g) (hg : g < δ) (h4 : 4 ≤ 2 * j) (hD : 2 * j ≤ D)
    {cs : ∀ α : Pset δ g j, MForm (EN k) (SST (nuOf g (2 * j) α.1))}
    (hcs : ∀ α, (U.weylN _).IsMajorized (cs α))
    (h : log (∑ α : Pset δ g j, descentWeight δ g j α * exp ((cs α).logBound / 2)) ≤
      2 * (2 * j : ℕ) * U.lat.degree.dmax g) :
    infBound U ((2 * j) • ω δ g) ∈ Set.Icc (2 * (2 * j : ℕ) * U.lat.degree.dmax g)
      (2 * (2 * j : ℕ) * U.lat.degree.dmax g + 22 * log Θ + 2) := by
  refine ⟨le_infBound fun _ hc => LatData.rule_weak_dmax h0 hg hc, ?_⟩
  refine (infBound_le_of_forms hΘ h0 hg h4 hD hcs le_rfl).trans ?_
  rw [max_eq_left h]
  linarith [log_two_lt_one]

/-- PAPER. The text after Theorem 22.4, for `m = 2 j`, the largest degree `d = d_U(g)` of a saturated submodule of rank
`g` and `c_Q = 22 log Θ`. -/
theorem sInf_logBound_mem [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (hΘ : Near Θ (Delta (2 ^ k) δ D ^ Const.CTheta)) (h0 : 0 < g) (hg : g < δ) (h4 : 4 ≤ 2 * j) (hD : 2 * j ≤ D)
    {d : ℝ} (hd : IsGreatest {x | ∃ W : U.lat.Saturated, moduleRank W.1 = g ∧ U.lat.metric.degree W.1 = x} d) :
    (∀ Ω, 2 * (2 * j : ℕ) * d < Ω →
      ¬∃ W : U.lat.Saturated, moduleRank W.1 = g ∧ Ω ≤ 2 * (2 * j : ℕ) * U.lat.metric.degree W.1) ∧
    ∀ cs : ∀ α : Pset δ g j, MForm (EN k) (SST (nuOf g (2 * j) α.1)), (∀ α, (U.weylN _).IsMajorized (cs α)) →
      log (∑ α : Pset δ g j, wOf δ g j (fun α => Square.epsNear δ g (2 * j) α) α * exp ((cs α).logBound / 2)) ≤
        2 * (2 * j : ℕ) * d →
      ∃ H ∈ Set.Icc (2 * (2 * j : ℕ) * d) (2 * (2 * j : ℕ) * d + 22 * log Θ + 2),
        IsGLB {Ω | ∃ c, (U.weylN ((2 * j) • ω δ g)).IsMajorized c ∧ c.logBound = Ω} H := by
  obtain rfl : U.lat.degree.dmax g = d := hd.csSup_eq
  exact ⟨fun Ω lt ⟨W, rank, le⟩ => not_le_two_mul_deg lt rank le, fun cs hcs le =>
    ⟨_, infBound_mem_Icc hΘ h0 hg h4 hD hcs le, isGLB_infBound U (smul_ω_ne_zero (by omega) h0 hg.le)⟩⟩

variable (U) in
/-- PAPER. Section 14.2, weighted bound, for all `4 ≤ m = 2 j ≤ D`, with `c_Q = 22 log Θ` (Definition 22.2). -/
theorem infBound_weighted [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (hΘ : Near Θ (Delta (2 ^ k) δ D ^ Const.CTheta)) (h0 : 0 < g) (hg : g < δ) (h4 : 4 ≤ 2 * j) (hD : 2 * j ≤ D) :
    infBound U ((2 * j) • ω δ g) ≤ max (2 * (2 * j : ℕ) * U.lat.polygon g)
      (log (∑ α ∈ Pset δ g j, descentWeight δ g j α * exp (infBound U (nuOf g (2 * j) α) / 2))) + 22 * log Θ + 2 := by
  choose cs hcs lt using fun α : Pset δ g j => exists_logBound_lt U (nuOf g (2 * j) α.1) two_pos
  have weight_pos (α : Pset δ g j) : 0 < descentWeight δ g j α :=
    (Square.isEps_epsNear (by omega) (by omega)).wOf_pos (by omega) α.2
  have dmax_le : 2 * (2 * j : ℕ) * U.lat.degree.dmax g ≤ 2 * (2 * j : ℕ) * U.lat.polygon g := by
    gcongr
    exact U.lat.degree.dmax_le_polygon (hg.le.trans rk_top.ge)
  refine (infBound_le_of_forms hΘ h0 hg h4 hD hcs dmax_le).trans ?_
  rw [← sum_coe_sort (Pset δ g j)]
  grw [log_sum_le weight_pos fun α => (lt α).le, log_two_lt_one, le_add_of_nonneg_right (a := 2 * _ * _) zero_le_one,
    max_add_add_right]
  linarith

section Boot

variable [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
variable (U) {η : ℝ} {mc M : ℕ} (hδ : 2 ≤ δ) (hη : 0 < η) (hη' : η ≤ 1)
  (hmc : Near mc (Boot.mcBound Const.Cm (2 ^ k) δ η)) (hM : Near M (exp (Const.CM * Boot.bigL (2 ^ k) δ η)))
  (hΘ : Near Θ (Delta (2 ^ k) δ (16 * tau δ * M) ^ Const.CTheta))

/-- Remark 17.10: `H` has the properties of Proposition 16.6 for `p = p_U`, with `D = 16 τ M`, `c_Q = 22 log Θ` and the
numbers `w_α` of Definition 21.10. That `H` is finite is `isGLB_infBound`. -/
theorem infBound_properties : (Const.setting Nat.one_le_two_pow hδ hη hη' hmc hM hΘ).Properties U.lat.polygon
    (descentWeight δ) (infBound U) := by
  have p_top : U.lat.polygon δ = U.lat.deg :=
    (congrArg U.lat.degree.polygon rk_top).symm.trans U.lat.degree.polygon_top
  have two_le := (Const.setting Nat.one_le_two_pow hδ hη hη' hmc hM hΘ).two_le_M Const.boot_good
  exact ⟨infBound_zero U, infBound_add U, fun l _ => p_top ▸ infBound_top U l, fun _ pos _ => infBound_root U hδ pos,
    fun g j h0 hg M_lt le_D => infBound_weighted U hΘ h0 hg (by omega) le_D⟩

/-- The numbers `w_α` of Definition 21.10 satisfy (16.5), as `M ≥ 2^(δ²)` (after Proposition 17.9). -/
theorem weights_descentWeight {N : ℕ} (P : Boot.Setting Const.boot N δ η) : P.Weights (descentWeight δ) := by
  intro g j h0 hg M_lt _
  have isEps : IsEps δ g (2 * j) fun α => Square.epsNear δ g (2 * j) α := Square.isEps_epsNear P.two_le_δ (by omega)
  have large : 2 ^ δ ^ 2 ≤ 2 * j := (P.two_pow_le_M Const.boot_good).trans M_lt.le
  exact ⟨fun _ => isEps.wOf_pos (by omega), isEps.weightBound h0 hg large⟩

end Boot

/-- PAPER. Section 14.2, the bootstrap argument: `H` satisfies (Shape bound) for `η / (4 τ)` and `p_U`, for a `D` with
`log D = O(log 2N + δ² + log(1/η))`. -/
theorem slack_infBound (U : LatData (EN k) (Fin δ)) {η : ℝ} (P : Boot.Setting Const.boot (2 ^ k) δ η) :
    P.Slack U.lat.polygon (infBound U) (η / (4 * tau δ)) ∧
      log P.D ≤ (Const.CM + 3) * (log (2 * (2 ^ k : ℕ)) + δ ^ 2 + log (1 / η)) := by
  have four_le : 4 ≤ P.D := by linarith [P.M_le_D, P.M_pos]
  have le_Δ : 32 ≤ Delta (2 ^ k) δ P.D := le_Delta P.one_le_N P.two_le_δ four_le
  obtain ⟨Θ, near⟩ := exists_nat_near (one_le_pow₀ (n := Const.CTheta) (le_trans (by norm_num) le_Δ))
  have slack := Boot.Setting.boot Const.boot_good (U.lat.degree.concave_polygon.mono rk_top.ge)
    U.lat.degree.polygon_zero (weights_descentWeight _)
    (infBound_properties U (Θ := Θ) P.two_le_δ P.η_pos P.η_le_one P.mc_near P.M_near (mod_cast near))
  exact ⟨⟨slack.nonneg, slack.le⟩, P.log_D_le⟩

/-- PAPER. Section 14.2, end of the first paragraph: `H(m ω_g) < 2 m (p_U(g) + η)` for a suitable `m` and all
`0 < g < δ`. -/
theorem exists_infBound_lt (U : LatData (EN k) (Fin δ)) {η : ℝ} (hη : 0 < η) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ g, 0 < g → g < δ → infBound U (m • ω δ g) < 2 * m * (U.lat.polygon g + η) := by
  rcases lt_or_ge δ 2 with hδ | hδ
  · exact ⟨1, le_rfl, fun g _ _ => by omega⟩
  obtain ⟨q, q_pos, q_lt⟩ := exists_rat_btwn (lt_min hη one_pos)
  obtain ⟨lt_η, lt_one⟩ := lt_min_iff.1 q_lt
  have ok : ParOk (2 ^ k, δ, q) := ⟨Nat.one_le_two_pow, hδ, mod_cast q_pos, mod_cast lt_one.le⟩
  have mc_pos : 0 < (setting ok).mc := lt_of_lt_of_le (by positivity) ((setting ok).mc_bound Const.boot_good).2
  refine ⟨_, mc_pos, fun g h0 hg => ?_⟩
  calc _ ≤ 2 * (setting ok).mc * (U.lat.polygon g + 3 / 16 * q) :=
        Boot.Setting.Slack.le_mc (P := setting ok) Const.boot_good (slack_infBound U _).1 h0 hg
    _ < _ := by
        gcongr
        linarith

/-- PAPER. Section 14.2, first paragraph: majorized forms on the `L_{m,g}` with logarithms of the bounds at most
`2 m (p_𝒲(g) + η)` give `p_U ≤ p_𝒲 + η`; then `𝒲` contains the terms of ranks `g` with `μ_g - μ_{g+1} > 2 η`. -/
theorem polygon_le_of_majorized {𝒲 : Finset U.lat.Saturated} (hb : ⊥ ∈ 𝒲) (ht : ⊤ ∈ 𝒲) {η : ℝ} (hη : 0 ≤ η) {m : ℕ}
    (hm : 1 ≤ m)
    (h : ∀ g, 0 < g → g < δ → ∃ c, (U.weylN (m • ω δ g)).IsMajorized c ∧
      c.logBound ≤ 2 * m * (U.lat.polygonOf 𝒲 g + η)) :
    (∀ g ≤ δ, U.lat.polygon g ≤ U.lat.polygonOf 𝒲 g + η) ∧ ∀ W, U.lat.IsProperTerm W →
      2 * η < Part3.slope U (moduleRank W.1) - Part3.slope U (moduleRank W.1 + 1) → W ∈ 𝒲 := by
  let Dg := U.lat.degree
  have deg_le (W : U.lat.Saturated) : Dg.deg W ≤ U.lat.polygonOf 𝒲 (Dg.rk W) + η := by
    by_cases mem : W ∈ 𝒲
    · exact (Dg.deg_le_polygonOf hb ht mem).trans (le_add_of_nonneg_right hη)
    have rk_pos : 0 < Dg.rk W := Dg.rk_bot.ge.trans_lt (Dg.rk_strictMono (ne_of_mem_of_not_mem hb mem).symm.bot_lt)
    have rk_lt : Dg.rk W < δ := (Dg.rk_strictMono (ne_of_mem_of_not_mem ht mem).symm.lt_top).trans_eq rk_top
    obtain ⟨c, hc, le⟩ := h _ rk_pos rk_lt
    exact le_of_mul_le_mul_left ((LatData.rule_weak rk_pos rk_lt hc rfl).trans le) (by positivity)
  have concave : ConcaveUpTo (Dg.rk ⊤) fun g => U.lat.polygonOf 𝒲 g + η := fun g hg => by
    linarith [Dg.concave_polygonOf hb ht g hg]
  have polygon_le (g : ℕ) (hg : g ≤ Dg.rk ⊤) : U.lat.polygon g ≤ U.lat.polygonOf 𝒲 g + η :=
    Dg.polygon_le concave deg_le hg
  exact ⟨fun g hg => polygon_le g (hg.trans rk_top.ge), fun W ⟨term, ne_bot, ne_top⟩ =>
    U.lat.degree.mem_of_polygon_le hb ht hη polygon_le (term.imp fun _ => (U.lat.eq_ge_iff W).2) ne_bot ne_top⟩

/-- PAPER. Section 14.2, the bootstrap argument: `c_φ = O(log 2N)`, `z'(l) = ϑ₀ + z(l) = O(log 2N + δ² log(1 + l))` and
`c(l) = O(log 2N + δ² (1 + log l))`. -/
theorem exists_error_terms : ∃ C : ℝ, ∀ N δ l : ℕ, 1 ≤ N → 1 ≤ l → cphi N ≤ C * log (2 * N) ∧
    theta0 N + Boot.zErr Const.Cz δ l ≤ C * (log (2 * N) + δ ^ 2 * log (1 + l)) ∧
    Boot.cErr Const.Cc N δ l ≤ C * (log (2 * N) + δ ^ 2 * (1 + log l)) := by
  refine ⟨40, fun N δ l hN hl => ?_⟩
  have log_two_le : log 2 ≤ log (2 * N : ℝ) := log_le_log two_pos (by num)
  have z_nonneg : 0 ≤ (δ : ℝ) ^ 2 * log (1 + l) := mul_nonneg (by positivity) (log_nonneg (by simp))
  have c_nonneg : 0 ≤ (δ : ℝ) ^ 2 * (1 + log l) := by positivity
  obtain ⟨Cz_eq, Cc_eq, -⟩ := Const.values
  simp only [cphi, Boot.zErr, Boot.cErr, Cz_eq, Cc_eq, mul_assoc, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_⟩ <;> linarith [log_two_gt_d9, theta0_le hN]

end QL.Approx
