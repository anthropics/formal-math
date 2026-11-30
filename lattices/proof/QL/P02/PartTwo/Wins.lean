/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Pairs
public import QL.P02.Solutions
import QL.Algo.Lattice.Basis.Solve
public import QLStatement.P02.PartTwo
import QL.Prob.Test.Solvers
import QL.Num.Logs.Basic

/-! # Paper 2, Part 2: the algorithms as texts with one oracle, and their success

Theorems B and 17.2, Proposition 16.1, Corollaries 16.4 and 16.6. The oracle may be stateful. -/

public section

namespace QL.P02.Rand

open Real Matrix End Common Euclid
open Alg (Ends)

variable {n : ℕ}

/-- With every oracle whose states are members of `𝒮`, the text solves `A` on `B` with probability at least
`1 - 2^(-n)`. -/
abbrev Wins {β γ : Type} (t : Alg (AskM n β) (Option γ)) (𝒮 : Set (RandomFunction (QMat n) fun _ => β))
    (A : Search (QMat n) fun _ => γ) (B : QMat n) : Prop := Rarely t 𝒮 (fun o => ¬∃ v ∈ o, A.IsSolution B v) (2⁻¹ ^ n)

variable {β β' : Type} {g g' γ δ : ℚ} {B : QMat n} {H : IMat n}

/-! ## The numbers -/

/-- The number `g` lies between `11 √n γ` and `12 √n γ`. -/
theorem parG_mem (hn : nZero ≤ n) (hγ : 1 ≤ γ) : 0 < parG n γ ∧ 11 * √n * γ ≤ parG n γ ∧ parG n γ ≤ 12 * √n * γ := by
  have root_le : √n ≤ n.sqrt + 1 := real_sqrt_le_nat_sqrt_succ
  have le_root : (n.sqrt : ℝ) ≤ √n := nat_sqrt_le_real_sqrt
  have root_large : 11 ≤ √n := by logs [large_real hn]
  logs [parG]

/-- `δ/2 ≥ 2^(1-n)` -/
theorem range_half {c : ℚ} (hn : nZero ≤ n) (hc : 4 ≤ c) (le : c * 2⁻¹ ^ n ≤ δ) (le' : δ ≤ 1) : Range n (δ / 2) := by
  have four_le : 4 * 2⁻¹ ^ n ≤ δ := le_trans (by gcongr) le
  have pos : (0 : ℚ) < 2⁻¹ ^ n := by positivity
  exact ⟨hn, by linarith, by linarith⟩

theorem range_two_fifths (hn : nZero ≤ n) : Range n (2 / 5) := by
  have small : (2⁻¹ : ℚ) ^ n ≤ 2⁻¹ ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (by decide) hn)
  exact ⟨hn, by linarith, by norm_num⟩

theorem cast_le_of {c : ℚ} (le : c * 2⁻¹ ^ n ≤ δ) : (c : ℝ) * 2⁻¹ ^ n ≤ δ := by
  simpa using (Rat.cast_le (K := ℝ)).2 le

private theorem rpow_le_half_pow (n : ℕ) : (2 : ℝ) ^ (-1.2 * n : ℝ) ≤ 2⁻¹ ^ n := by logs

private theorem sqrt_logb_le {x y : ℝ} (hx : 1000 ≤ x) (hy : 0 < y) (le : y ≤ 2 ^ 2 * x) :
    √(logb 2 y) ≤ 1.5 * √(logb 2 x) := by
  have log_le : logb 2 y ≤ 1.5 ^ 2 * logb 2 x := by logs
  grw [log_le]
  logs [1 ≤ logb 2 x]

/-! ## Typical lattices -/

theorem isBasis_ratM (h : H.det ≠ 0) : Common.HasIndependentColumns (ratM H) :=
  isBasis_iff_det.2 (det_ratM_ne h)

theorem isBasis_of_mem_support_Wn (hn : nZero ≤ n) : ∀ x ∈ (randomLattice n).support, Common.HasIndependentColumns x :=
  fun _ hx => by
  obtain ⟨H, hH, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  exact isBasis_ratM ((mem_support_WnZ (one_le_of_large hn)).1 hH).1.det_ne_zero

theorem Typical.isBasis (h : Typical H) : Common.HasIndependentColumns (ratM H) := isBasis_ratM h.hnf.det_ne_zero

theorem Typical.isBasis_dual (h : Typical H) : Common.HasIndependentColumns (ratM H)⁻¹ᵀ := h.isBasis.inv_transpose

theorem first_eq (hn : 1 ≤ n) (v : Fin n → QVec n) : first v = v ⟨0, hn⟩ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [first, List.ofFn_succ]

section
variable (hn : nZero ≤ n) (h : Typical H) {x : ℝ} (hx : 0 ≤ x)
include hn h hx

/-- Lemma 13.7: every vector of a solution of `SIVP_x` for a typical lattice solves `HSVP` within `11 √n x`. -/
theorem Typical.hsvp {v} (hv : (SIVP n x).IsSolution (ratM H) v) (i) :
    (HSVP n (11 * √n * x)).IsSolution (ratM H) (v i) := by
  refine ⟨hv.1.1 _, hv.1.2.ne_zero _, (hv.2 _).trans ?_⟩
  change x * Euclid.successiveMinimum (Common.latticeOf (ratM H)) n ≤
    11 * √n * x * Euclid.normalizedDet (Common.latticeOf (ratM H))
  rw [lat_ratM]
  grw [(h.eligible hn).2.1]
  exact le_of_eq (by ring)

/-- The first vector of a solution solves `HSVP_g`, and hence, with the bit that specifies `ℒ`, `HSVP^±_g`. -/
theorem Typical.primal_first (le : 11 * √n * x ≤ g) {v} (hv : (SIVP n x).IsSolution (ratM H) v) :
    (HermiteSVPOrDual n g).IsSolution (ratM H) (first v, false) := by
  rw [first_eq (one_le_of_large hn)]
  obtain ⟨mem, ne, short⟩ := h.hsvp hn hx hv ⟨0, one_le_of_large hn⟩
  exact ⟨mem, ne, short.trans (mul_le_mul_of_nonneg_right le (Euclid.nd_nonneg _))⟩

/-- A solution in the lattice and a solution of `SIVP_x` for the dual lattice form a bounded pair. -/
theorem Typical.pair (le : 11 * √n * x ≤ g') {u w} (hu : (HSVP n g).IsSolution (ratM H) u)
    (hw : (SIVP n x).IsSolution (ratM H)⁻¹ᵀ w) : (PrimalDualPair n g g').IsSolution (ratM H) (u, w) := by
  have lat_eq := h.isBasis.lat_inv_transpose
  refine ⟨hu, hw.1.2, fun i => ⟨lat_eq ▸ hw.1.1 i, (hw.2 i).trans ?_⟩⟩
  change x * Euclid.successiveMinimum (Common.latticeOf (ratM H)⁻¹ᵀ) n ≤
    g' / Euclid.normalizedDet (Common.latticeOf (ratM H))
  rw [lat_eq, lat_ratM]
  grw [(h.eligible hn).2.2, ← le]
  exact le_of_eq (by ring)

end

/-- After Theorem B: with probability at least `1 - 2^(-n)` over `𝒲_n`, the vectors of a solution of `SIVP_γ` solve
`HSVP` within `11 √n γ`. -/
theorem le_pr_hsvp_of_sivp (hn : nZero ≤ n) : 1 - 2⁻¹ ^ n ≤
    (randomLattice n).prob {B | ∀ x : ℝ, 0 ≤ x →
      ∀ v, (SIVP n x).IsSolution B v → ∀ i, (HSVP n (11 * √n * x)).IsSolution B (v i)} := by
  rw [randomLattice_eq, PMF.pr_map]
  have typical : 1 - 2⁻¹ ^ n ≤ (WnZ n).prob {H | Typical H} :=
    (sub_le_sub_left (rpow_le_half_pow n) 1).trans (le_pr_typical hn)
  exact typical.trans (PMF.pr_mono _ fun H (h : Typical H) x hx v hv => h.hsvp hn hx hv)

/-- Only the typical lattices matter. -/
theorem le_ex_of_typical (hn : nZero ≤ n) {p q : IMat n → ℝ} {e : ℝ} (he : 0 ≤ e)
    (hp : ∀ H, |p H| ≤ 1) (hq : ∀ H, q H ∈ Set.Icc 0 1) (h : ∀ H, Typical H → p H ≤ q H + e) :
    (WnZ n).expectation p - e - 2 ^ (-1.2 * n : ℝ) ≤ (WnZ n).expectation q := by
  have rare : (WnZ n).prob {H | Typical H}ᶜ ≤ 2 ^ (-1.2 * n : ℝ) := by
    rw [PMF.pr_compl]
    linarith [le_pr_typical hn]
  have shifted : ((WnZ n).expectation fun H => q H + e) = (WnZ n).expectation q + e := by
    rw [PMF.HasEx.ex_add, PMF.ex_const]
  have split := PMF.ex_le_ex_add_pr (μ := WnZ n) (S := {H | Typical H}ᶜ) (f := p) (g := fun H => q H + e)
    (fun H => (abs_le.1 (hp H)).2) (fun H => add_nonneg (hq H).1 he) fun H _ typical => h H (not_not.1 typical)
  linarith

/-! ## The constructed oracles -/

private theorem stLaw_query_step {ω : Type} (step : ω → ∀ _ : QMat n, PMF (Option β × ω)) (m) (x) [Enc β'] (l)
    (f : Option β → β') : StLaw step m ((query x).bind fun a => .step l (f a)) ((stateOrc step m x).map f) :=
  fun g => (StLaw.query (step := step) (m := m) x).map f g

theorem IsSivp.sol {x y : ℝ} {v : List (QVec n)} (hB : Common.HasIndependentColumns B) (h : IsSivp B x v) (le : x ≤ y) :
    (SIVP n y).IsSolution B (toFn v) :=
  ⟨h.1.toFn hB, fun i => (h.2 _ (toFn_mem (h.1.length_eq hB) i)).trans (mul_le_mul_of_nonneg_right le (lam_nonneg ..))⟩

theorem wins_eq_zero {I : Type} {A : Search I fun _ => β} {x : I} (h : ∀ y, ¬A.IsSolution x y) (μ : PMF (Option β)) :
    A.wins x μ = 0 :=
  PMF.pr_eq_zero fun _ _ solved => solved.elim fun y hy => h y hy.2

/-- An oracle that loses at most `e` on each typical lattice succeeds with probability at least
`δ - e - 2^(-1.2 n)`. -/
private theorem succeeds_of_typical (hn : nZero ≤ n) {𝒪 : RandomFunction (QMat n) fun _ => β} {A : Search _ fun _ => β}
    (h : δ ≤ 𝒪.success A (randomLattice n)) {ask : IMat n → PMF (Option β')} {A' : Search _ fun _ => β'} {e : ℝ}
    (he : 0 ≤ e)
    (typical : ∀ H, Typical H → A.wins (ratM H) (𝒪 (ratM H)) ≤ A'.wins (ratM H) (ask H) + e) :
    Succeeds (δ - e - 2 ^ (-1.2 * n : ℝ)) ask A' := by
  rw [success_Wn] at h
  refine le_trans (by gcongr) (le_ex_of_typical hn (p := fun H => A.wins (ratM H) (𝒪 (ratM H))) he
    (fun _ => PMF.abs_pr_le_one ..) (fun _ => ⟨PMF.pr_nonneg .., PMF.pr_le_one ..⟩) typical)

/-- In each state, a procedure that ends on the queries is an oracle. -/
private theorem exists_hasSt {ω : Type} {step : ω → ∀ _ : QMat n, PMF (Option β × ω)}
    {ask : IMat n → Alg (AskM n β) (Option β')} (ends : ∀ H, Query H → Ends (.ofKernel (logKernel step)) (ask H))
      (m : ω)
    (A : Search (QMat n) fun _ => β') : ∃ ask', HasSt step m ask ask' ∧ ∀ H, Query H → ∀ x : ℝ, x ≤ 1 →
      probT step (ask H) (fun o => ¬∃ y ∈ o, A.IsSolution (ratM H) y) m ≤ .ofReal (1 - x) →
        x ≤ A.wins (ratM H) (ask' H) := by
  have : Nonempty (PMF (Option β')) := ⟨.pure none⟩
  choose! law stLaw le_pr using fun H (h : Query H) => (ends H h).exists_stLaw m
  exact ⟨law, stLaw, fun H h => le_pr H h _⟩

/-- The problem `HSVP^±_g` is invariant under scaling. -/
private theorem sol_of_smul (hn : 1 ≤ n) (hB : B.det ≠ 0) {c : ℚ} (hc : 0 < c) {a}
    (h : (HermiteSVPOrDual n g).IsSolution (c⁻¹ • B) a) :
    (HermiteSVPOrDual n g).IsSolution B (if a.2 then c⁻¹ • a.1 else c • a.1, a.2) := by
  have pos : (0 : ℝ) < c := mod_cast hc
  have full := full_ratLat hB
  have nd_pos := full.isLattice.nd_pos
  obtain ⟨u, _ | _⟩ := a <;> obtain ⟨mem, ne, short⟩ := h <;>
    rw [lat_smul, Rat.cast_inv, full.isLattice.nd_smul (full.ne_bot_fin hn) (inv_pos.2 pos)] at *
  · refine ⟨?_, smul_ne_zero hc.ne' ne, ?_⟩ <;> simp only [Bool.false_eq_true, ite_false, toSpace_smul]
    · rwa [Euclid.mem_smul_iff (inv_ne_zero pos.ne'), inv_inv] at mem
    · rw [norm_smul, norm_of_nonneg pos.le]
      exact (mul_le_mul_of_nonneg_left short pos.le).trans_eq (by field_simp)
  · refine ⟨?_, smul_ne_zero (inv_ne_zero hc.ne') ne, ?_⟩ <;> simp only [ite_true, toSpace_smul, Rat.cast_inv]
    · rwa [dual_smul (inv_ne_zero pos.ne'), inv_inv, Euclid.mem_smul_iff pos.ne'] at mem
    · rw [norm_smul, norm_of_nonneg (inv_pos.2 pos).le]
      exact (mul_le_mul_of_nonneg_left short (inv_pos.2 pos).le).trans_eq (by field_simp)

theorem serves_direct {ω : Type} {step : ω → ∀ _ : QMat n, PMF (Option β × ω)} {A : Search (QMat n) fun _ => β} {x : ℝ}
    (h : ∀ m, x ≤ (stateOrc step m).success A (randomLattice n)) : Serves step direct x A :=
  fun m => ⟨_, fun _ _ => .query _, (h m).trans_eq (success_Wn ..)⟩

section
variable {ω : Type} (hn : nZero ≤ n)
include hn

/-- Proof of Corollary 16.4: the constructed oracle succeeds with probability at least `δ / 2`, as
`δ - 2^(-1.2 n) ≥ δ / 2`. -/
theorem serves_selfAsk {step : ω → ∀ _ : QMat n, PMF (Option (Fin n → QVec n) × ω)} (hγ : 1 ≤ γ)
    (le : 4 * 2⁻¹ ^ n ≤ δ) (h : ∀ m, δ ≤ (stateOrc step m).success (SIVP n γ) (randomLattice n)) :
    Serves step selfAsk (δ / 2 : ℚ) (HermiteSVPOrDual n (parG n γ)) := fun m => by
  have half : ((δ / 2 : ℚ) : ℝ) ≤ δ - 0 - 2 ^ (-1.2 * n : ℝ) := by
    push_cast
    linarith [rpow_le_half_pow n, cast_le_of le, pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) n]
  refine ⟨_, fun _ _ => stLaw_query_step _ _ _ _ _,
    half.trans (succeeds_of_typical hn (h m) le_rfl fun H typical => ?_)⟩
  refine ((PMF.pr_mono _ ?_).trans_eq (PMF.pr_map ..).symm).trans_eq (add_zero _).symm
  rintro _ ⟨v, rfl, hv⟩
  exact ⟨_, rfl, typical.primal_first hn (by positivity) (parG_mem hn hγ).2.1 hv⟩

/-- Proof of Corollary 16.6: the constructed oracle succeeds with probability at least `δ / 2`, as
`δ - 2^(2 - 4n) ≥ δ / 2`. -/
theorem serves_haarAsk {step : ω → ∀ _ : QMat n, PMF (Option (QVec n × Bool) × ω)} (le : 8 * 2⁻¹ ^ n ≤ δ)
    (h : ∀ m ν, End.Perturbed ν → δ ≤ (stateOrc step m).success (HermiteSVPOrDual n g) ν) :
    Serves step haarAsk (δ / 2 : ℚ) (HermiteSVPOrDual n g) := fun m => by
  obtain ⟨ν, ν', hν, replaced, close⟩ := exists_perturbed hn
  refine ⟨_, fun _ _ => stLaw_query_step _ _ _ _ _, ?_⟩
  have success := h m ν hν
  generalize stateOrc step m = 𝒪 at success ⊢
  have conditional : δ - 2 * 2⁻¹ ^ (4 * n) ≤ 𝒪.success (HermiteSVPOrDual n g) ν' := by
    linarith [(abs_le.1 ((RandomFunction.abs_success_sub_le_tv 𝒪 (HermiteSVPOrDual n g) _ _).trans replaced)).2]
  have scaled : δ - 4 * 2⁻¹ ^ (4 * n) ≤
      𝒪.success (HermiteSVPOrDual n g) ((WnZ n).map fun H => (dilation n : ℚ)⁻¹ • ratM H) := by
    linarith [(abs_le.1 ((RandomFunction.abs_success_sub_le_tv 𝒪 (HermiteSVPOrDual n g) _ _).trans close)).2,
      pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) (4 * n)]
  have half : ((δ / 2 : ℚ) : ℝ) ≤ δ - 4 * 2⁻¹ ^ (4 * n) := by
    push_cast
    linarith [half_pow_le (K := ℝ) (by omega : n ≤ 4 * n), cast_le_of le]
  rw [RandomFunction.success_eq_ex _ _ (PMF.map ..), PMF.ex_map_eq] at scaled
  refine (half.trans scaled).trans (PMF.ex_le_ex fun H hH => ?_)
  refine (PMF.pr_mono _ ?_).trans_eq (PMF.pr_map ..).symm
  rintro _ ⟨a, rfl, ha⟩
  have one := one_le_of_large hn
  exact ⟨_, rfl, sol_of_smul one (det_ratM_ne ((mem_support_WnZ one).1 hH).1.det_ne_zero) (by positivity) ha⟩

section
variable {step : ω → ∀ _ : QMat n, PMF (Option (Fin n → QVec n) × ω)} (hγ : 1 ≤ γ)
  (h : ∀ m, (stateOrc step m).Solves (SIVP n γ) (2 / 3))
include hγ h

/-- On a typical lattice, both queries are answered correctly with probability at least `4/9`; then the output is a
bounded pair. -/
private theorem probT_sameAsk (typical : Typical H) (m : ω) :
    probT step (sameAsk H) (fun o => ¬∃ y ∈ o, (PrimalDualPair n (parG n γ) (parG n γ)).IsSolution (ratM H) y) m ≤
      .ofReal (1 - 4 / 9) := by
  have le_par := (parG_mem hn hγ).2.1
  have solves m B (hB : Common.HasIndependentColumns B) :
      2 / 3 ≤ (stateOrc step m B).prob {o | ∃ v ∈ o, (SIVP n γ).IsSolution B v} :=
    h m B hB
  refine (probT_query_le (e := 1 / 3) (A := {o | ∃ v ∈ o, (SIVP n γ).IsSolution (ratM H) v}) (by norm_num) ?_).trans
    (ENNReal.ofReal_le_ofReal (by linarith [solves m _ typical.isBasis]))
  rintro _ ⟨v, rfl, hv⟩ m'
  refine (probT_query_le (e := 0) (A := {o | ∃ w ∈ o, (SIVP n γ).IsSolution (ratM H)⁻¹ᵀ w}) le_rfl ?_).trans
    (ENNReal.ofReal_le_ofReal (by linarith [solves m' _ typical.isBasis_dual]))
  rintro _ ⟨w, rfl, hw⟩ _
  exact probT_pure (not_not.2
    ⟨_, rfl, typical.pair hn (by positivity) le_par (typical.primal_first hn (by positivity) le_par hv) hw⟩)

/-- Proof of Theorem B (b): the constructed oracle returns a bounded pair with probability at least `0.4`. -/
theorem serves_sameAsk : Serves step sameAsk (2 / 5 : ℚ) (PrimalDualPair n (parG n γ) (parG n γ)) := fun m => by
  have ends (H : IMat n) : Ends (.ofKernel (logKernel step)) (sameAsk H) :=
    (Ends.query _).bind fun _ _ => (Ends.query _).bind fun _ _ => .step
  obtain ⟨ask', law, le_wins⟩ := exists_hasSt (fun H _ => ends H) m (PrimalDualPair n (parG n γ) (parG n γ))
  have on_typical H (typical : Typical H) :
      4 / 9 ≤ (PrimalDualPair n (parG n γ) (parG n γ)).wins (ratM H) (ask' H) + 0 :=
    (le_wins H (typical.eligible hn).1.query _ (by norm_num) (probT_sameAsk hn hγ h typical m)).trans_eq
      (add_zero _).symm
  have numbers : ((2 / 5 : ℚ) : ℝ) ≤ 4 / 9 - 0 - 2 ^ (-1.2 * n : ℝ) := by
    push_cast
    linarith [rpow_le_half_pow n, half_pow_le (K := ℝ) (le_trans (by decide : 5 ≤ nZero) hn)]
  refine ⟨ask', law, (numbers.trans_eq ?_).trans (le_ex_of_typical hn le_rfl (p := fun _ => 4 / 9)
    (fun _ => by norm_num [abs_of_pos]) (fun _ => ⟨PMF.pr_nonneg .., PMF.pr_le_one ..⟩) on_typical)⟩
  rw [PMF.ex_const]

end

variable {step : ω → ∀ _ : QMat n, PMF (Option (QVec n) × ω)} (hg : 0 < g) (le : 4 * 2⁻¹ ^ n ≤ δ) (le' : δ ≤ 1)
  (h : ∀ m, δ ≤ (stateOrc step m).success (HSVP n g) (randomLattice n))

omit hn in
include h in
/-- An oracle for `HSVP_g`, regarded as an oracle for `HSVP^±_g`. -/
private theorem serves_primalAsk : Serves step primalAsk δ (HermiteSVPOrDual n g) := fun m => by
  refine ⟨_, fun _ _ => stLaw_query_step _ _ _ _ _, ((h m).trans_eq (success_Wn ..)).trans (PMF.ex_le_ex fun H _ => ?_)⟩
  refine (PMF.pr_mono _ ?_).trans_eq (PMF.pr_map ..).symm
  rintro _ ⟨u, rfl, hu⟩
  exact ⟨_, rfl, hu⟩

/-- A bounded pair, as the vectors that part (a) finds on `ℒ^*` have norm at most `600 √n g · 11 √n /
nd(ℒ)`. -/
private theorem Typical.pair_of_hsvp (typical : Typical H) (hg : 0 < g) {u w} (hu : (HSVP n g).IsSolution (ratM H) u)
    (hw : (SIVP n (600 * √n * g)).IsSolution (ratM H)⁻¹ᵀ w) :
    (PrimalDualPair n g (6600 * n * g : ℚ)).IsSolution (ratM H) (u, w) := by
  refine typical.pair hn (by positivity) ?_ hu hw
  push_cast
  exact le_of_eq (by linear_combination 6600 * g * mul_self_sqrt (n.cast_nonneg (α := ℝ)))

include hg le le' h

/-- After a correct answer, the algorithm of part (a) fails on the dual lattice with probability at most `2^(-n)`. -/
private theorem probT_hsvpAsk (typical : Typical H) (m : ω) :
    probT step (hsvpAsk g δ H) (fun o => ¬∃ y ∈ o, (PrimalDualPair n g (6600 * n * g : ℚ)).IsSolution (ratM H) y) m ≤
      .ofReal (1 - (HSVP n g).wins (ratM H) (stateOrc step m (ratM H)) * (1 - 2⁻¹ ^ n)) := by
  have range : Range n δ := ⟨hn, le_trans (by gcongr; norm_num) le, le'⟩
  refine probT_query_le (step := step) (x := ratM H) (k := fun a => (sivp primalAsk g δ (ratM H)⁻¹ᵀ).bind fun v =>
    .step [12, 3, 2] (a.map (·, toFn v))) (A := {o | ∃ u ∈ o, (HSVP n g).IsSolution (ratM H) u}) (by positivity) ?_
  rintro _ ⟨u, rfl, hu⟩ m'
  calc _ ≤ probT step (sivp primalAsk g δ (ratM H)⁻¹ᵀ) (fun v => ¬IsSivp (ratM H)⁻¹ᵀ (600 * √n * g) v) m' :=
        probT_map_le (t := sivp ..) (g := fun v => some (u, toFn v))
          (P := fun o => ¬∃ y ∈ o, (PrimalDualPair n g (6600 * n * g : ℚ)).IsSolution (ratM H) y)
          fun v bad good => bad ⟨_, rfl, typical.pair_of_hsvp hn hg hu (good.sol typical.isBasis_dual le_rfl)⟩
    _ ≤ .ofReal (2⁻¹ ^ (n + 1)) :=
        sivp_claims.wins range hg (isBasis_iff_det.1 typical.isBasis_dual) (serves_primalAsk h)
    _ ≤ .ofReal (2⁻¹ ^ n) := ENNReal.ofReal_le_ofReal (half_pow_le n.le_succ)

/-- Proof of Theorem B (c): the constructed oracle returns a bounded pair with probability at least `δ / 2`, as
`δ - 2^(-n) - 2^(-1.2 n) ≥ δ / 2`. -/
theorem serves_hsvpAsk : Serves step (hsvpAsk g δ) (δ / 2 : ℚ) (PrimalDualPair n g (6600 * n * g : ℚ)) := fun m => by
  have ends (H : IMat n) (query : Query H) : Ends (.ofKernel (logKernel step)) (hsvpAsk g δ H) :=
    (Ends.query _).bind fun _ _ => (sivp_claims.ends hn (by simpa using det_ratM_ne query.hermite.det_ne_zero)
      fun _ => (Ends.query _).bind fun _ _ => .step).bind fun _ _ => .step
  obtain ⟨ask', law, le_wins⟩ := exists_hasSt ends m (PrimalDualPair n g (6600 * n * g : ℚ))
  have half : ((δ / 2 : ℚ) : ℝ) ≤ δ - 2⁻¹ ^ n - 2 ^ (-1.2 * n : ℝ) := by
    push_cast
    linarith [rpow_le_half_pow n, cast_le_of le]
  refine ⟨ask', law, half.trans (succeeds_of_typical hn (h m) (by positivity) fun H typical => ?_)⟩
  have both := probT_hsvpAsk hn hg le le' h typical m
  have q_mem : (HSVP n g).wins (ratM H) (stateOrc step m (ratM H)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨PMF.pr_nonneg .., PMF.pr_le_one ..⟩
  generalize (HSVP n g).wins (ratM H) (stateOrc step m (ratM H)) = q at both q_mem ⊢
  have loss : q * 2⁻¹ ^ n ∈ Set.Icc (0 : ℝ) (2⁻¹ ^ n) :=
    ⟨mul_nonneg q_mem.1 (by positivity), mul_le_of_le_one_left (by positivity) q_mem.2⟩
  linarith [le_wins H (typical.eligible hn).1.query _ (by linarith [q_mem.2, loss.1]) both, loss.2]

end

/-! ## The texts -/

theorem minimaSvp_of_minima {γ γ' : ℝ} {v} (hB : Common.HasIndependentColumns B)
    (h : (MinimaFiltration n γ).IsSolution B v) (le : γ ≤ γ') :
    (MinimaSvp n γ').IsSolution B v := ⟨minima_mono h le, svp_of_minima hB (minima_mono h le)⟩

theorem wins_finish {t : Alg (AskM n β) (List (QVec n))} {𝒮} {A : Search (QMat n) fun _ => Fin n → QVec n}
    {P : List (QVec n) → Prop} {k : ℕ} (h : Rarely t 𝒮 (¬P ·) (2⁻¹ ^ (n + k)))
    (e : ∀ v, P v → A.IsSolution B (toFn v)) :
    Wins (finish t) 𝒮 A B :=
  h.map (fun v bad good => bad ⟨_, rfl, e v good⟩) (half_pow_le le_self_add)

/-- A solution is chosen from the output, and recorded. -/
theorem wins_select {V : Type} [Enc V] {t : Alg (AskM n β) (Option β')} {𝒮 A l} {A' : Search (QMat n) fun _ => V}
    {f : β' → Option V} (h : Wins t 𝒮 A B) (e : ∀ v, A.IsSolution B v → ∃ w ∈ f v, A'.IsSolution B w) :
    Wins (t.bind fun o => .step l (o.bind f)) 𝒮 A' B := by
  refine h.map (g := (·.bind f)) (P := fun o => ¬∃ w ∈ o, A'.IsSolution B w) fun _ => mt ?_
  rintro ⟨v, rfl, hv⟩
  exact e v hv

private theorem wins_step {α : Type} [Enc α] {l} {a : α} {k : α → Alg (AskM n β) (Option β')} {𝒮 A}
    (h : Wins (k a) 𝒮 A B) : Wins ((Alg.step l a).bind k) 𝒮 A B := h

variable (hn : nZero ≤ n) (hB : Common.HasIndependentColumns B)
include hn hB

/-- Proposition 16.1 and Theorem B (a) for the text. -/
theorem wins_sivpText (hg : 0 < g) (le : 2 * 2⁻¹ ^ n ≤ δ) (le' : δ ≤ 1) :
    Wins (sivpText g δ B) {𝒪 | δ ≤ 𝒪.success (HermiteSVPOrDual n g) (randomLattice n)} (SIVP n (600 * √n * g)) B :=
  wins_finish (fun _ _ _ mem _ => sivp_claims.wins ⟨hn, le, le'⟩ hg (isBasis_iff_det.1 hB) (serves_direct mem))
    fun _ h => h.sol hB le_rfl

/-- Theorem B (a) with an oracle for `HSVP_g`, for the text. -/
theorem wins_primalText (hg : 0 < g) (le : 2 * 2⁻¹ ^ n ≤ δ) (le' : δ ≤ 1) :
    Wins (primalText g δ B) {𝒪 | δ ≤ 𝒪.success (HSVP n g) (randomLattice n)} (SIVP n (600 * √n * g)) B :=
  wins_finish (fun _ _ _ mem _ => sivp_claims.wins ⟨hn, le, le'⟩ hg (isBasis_iff_det.1 hB) (serves_primalAsk mem))
    fun _ h => h.sol hB le_rfl

/-- Corollary 16.4 for the text. -/
theorem wins_selfText (hγ : 1 ≤ γ) (le : 4 * 2⁻¹ ^ n ≤ δ) (le' : δ ≤ 1) :
    Wins (selfText γ δ B) {𝒪 | δ ≤ 𝒪.success (SIVP n γ) (randomLattice n)} (SIVP n (7200 * n * γ)) B := by
  obtain ⟨pos, -, par_le⟩ := parG_mem hn hγ
  refine wins_step <| wins_finish (fun _ _ _ mem _ => sivp_claims.wins (range_half hn le_rfl le le') pos
    (isBasis_iff_det.1 hB) (serves_selfAsk hn hγ le mem)) fun _ h => h.sol hB ?_
  calc 600 * √n * parG n γ ≤ 600 * √n * (12 * √n * γ) := by gcongr
    _ = 7200 * n * γ := by linear_combination 7200 * γ * mul_self_sqrt (n.cast_nonneg (α := ℝ))

/-- Corollary 16.6 for the text. -/
theorem wins_haarText (hg : 0 < g) (le : 8 * 2⁻¹ ^ n ≤ δ) (le' : δ ≤ 1) : Wins (haarText g δ B)
    {𝒪 | ∀ ν, End.Perturbed ν → δ ≤ 𝒪.success (HermiteSVPOrDual n g) ν} (SIVP n (600 * √n * g)) B :=
  wins_finish (fun _ _ _ mem _ => sivp_claims.wins (range_half hn (by norm_num) le le') hg (isBasis_iff_det.1 hB)
    (serves_haarAsk hn le mem)) fun _ h => h.sol hB le_rfl

/-- Theorem 17.2 for the text. -/
theorem wins_pairsText (hg : 0 < g) (hg' : 0 < g') (le : 2 * 2⁻¹ ^ n ≤ δ) (le' : δ ≤ 1) :
    Wins (pairsText g g' δ B) {𝒪 | δ ≤ 𝒪.success (PrimalDualPair n g g') (randomLattice n)}
      ⟨Common.HasIndependentColumns, fun B v =>
      (SmoothingFiltration n ((δ / n) ^ cPair) (cPair * √n * g * g')).IsSolution B v ∧
        (MinimaFiltration n (cPair * √(n * logb 2 (n / δ)) * g * g')).IsSolution B v⟩ B := by
  refine wins_finish (fun _ _ _ mem _ => pairs_claims.wins ⟨hn, le, le'⟩ hg hg' (isBasis_iff_det.1 hB)
    (serves_direct mem)) fun _ ⟨smooth, minima⟩ => ⟨?_, minima.sol hB⟩
  exact (smooth.mono (by unfold cPair; gcongr; norm_num)).sol hB

/-- Theorem B (b) for the text. -/
theorem wins_sameText (hγ : 1 ≤ γ) : Wins (sameText γ B) {𝒪 | 𝒪.Solves (SIVP n γ) (2 / 3)}
    (MinimaSvp n (2 ^ 26 * √n ^ 3 * √(logb 2 n) * γ ^ 2)) B := by
  obtain ⟨pos, -, par_le⟩ := parG_mem hn hγ
  have large : (1000 : ℝ) ≤ n := mod_cast hn
  refine wins_step <| wins_finish (fun _ _ _ mem _ => pairs_claims.wins (range_two_fifths hn) pos pos
    (isBasis_iff_det.1 hB) (serves_sameAsk hn hγ mem)) fun _ h => minimaSvp_of_minima hB (h.2.sol hB) ?_
  have log_le : √(logb 2 (n / (2 / 5 : ℚ))) ≤ 1.5 * √(logb 2 n) :=
    sqrt_logb_le large (by positivity) (by push_cast; linarith)
  calc (cPair : ℝ) * √(n * logb 2 (n / (2 / 5 : ℚ))) * parG n γ * parG n γ
      ≤ cPair * (√n * (1.5 * √(logb 2 n))) * (12 * √n * γ) * (12 * √n * γ) := by
        rw [sqrt_mul n.cast_nonneg]
        gcongr
    _ = 216 * cPair * √n ^ 3 * √(logb 2 n) * γ ^ 2 := by ring
    _ ≤ 2 ^ 26 * √n ^ 3 * √(logb 2 n) * γ ^ 2 := by gcongr ?_ * _ * _ * _; norm_num [cPair]

/-- Theorem B (c) for the text. -/
theorem wins_hsvpText (hg : 0 < g) (le : 4 * 2⁻¹ ^ n ≤ δ) (le' : δ ≤ 1) :
    Wins (hsvpText g δ B) {𝒪 | δ ≤ 𝒪.success (HSVP n g) (randomLattice n)}
      (MinimaFiltration n (2 ^ 32 * √n ^ 3 * √(logb 2 (n / δ)) * g ^ 2)) B := by
  have δ_pos : (0 : ℝ) < δ := mod_cast lt_of_lt_of_le (by positivity) le
  have n_pos : 0 < n := one_le_of_large hn
  refine wins_step <| wins_finish (fun _ _ _ mem _ => pairs_claims.wins (range_half hn le_rfl le le') hg (by positivity)
    (isBasis_iff_det.1 hB) (serves_hsvpAsk hn hg le le' mem)) fun _ h => (h.2.mono ?_).sol hB
  have ratio := Range.le_ratio ⟨hn, le_trans (by gcongr; norm_num) le, le'⟩
  have halved : (n / (δ / 2 : ℚ) : ℝ) = 2 * (n / δ) := by push_cast; field_simp
  have log_le : √(logb 2 (n / (δ / 2 : ℚ))) ≤ 1.5 * √(logb 2 (n / δ)) :=
    halved ▸ sqrt_logb_le ratio (by linarith) (by linarith)
  calc (cPair : ℝ) * √(n * logb 2 (n / (δ / 2 : ℚ))) * g * (6600 * n * g : ℚ)
      ≤ cPair * (√n * (1.5 * √(logb 2 (n / δ)))) * g * (6600 * √n ^ 2 * g) := by
        grw [sqrt_mul n.cast_nonneg, log_le, sq_sqrt n.cast_nonneg]
        push_cast
        rfl
    _ = 9900 * cPair * √n ^ 3 * √(logb 2 (n / δ)) * g ^ 2 := by ring
    _ ≤ 2 ^ 32 * √n ^ 3 * √(logb 2 (n / δ)) * g ^ 2 := by gcongr ?_ * _ * _ * _; norm_num [cPair]

end QL.P02.Rand
