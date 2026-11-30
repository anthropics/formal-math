/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Words.Untold
public import QLStatement.Base.Math.Coupling
import QL.P02.PartTwo.Texts
import QL.P02.Haar.Compare
import QL.Text.Alg.Law.Chance
import QL.P02.Probe.Law
import QL.P02.Probe.Properties
import QL.P02.PairsTrial.Mirror
import QL.Prob.Test.Solvers
import QL.P02.PairsTrial.Trial
import QL.Algo.Lattice.Basis.Solve
public import QLStatement.P02.PartTwo
public import QL.P02.PairsTrial.Basic
import QL.Data.Read.Spells

/-! # Paper 2, Part 2: claims of the running text; oracles as in the hypotheses exist -/

public section

namespace QL.P02

open End Common Submodule Matrix MeasureTheory Euclid
open scoped Pointwise

variable {n : ℕ}

namespace Rand

/-! ## Claims of Section 12.1 -/

/-- The paragraph after P02 Definition 12.2, by Proposition 13.5. -/
theorem nearHaar : NearHaar nZero := fun n hn μ hμ => by
  obtain ⟨τ, ν, _, _, far, range, close⟩ := exists_noise hn hμ
  have prob := hμ.isProbability
  refine ⟨τ, ν, perturb, ‹_›, ‹_›, far, range, measurable_perturb, fun H T hH hT => ?_, fun E hE => ?_⟩
  · rw [perturb, lat_toLats (one_le_of_large hn) (det_perturb_ne (det_realM_ne hH.det_ne_zero) hT), latM_mul]
    rw [realM, ← map_intCast_map (Rat.castHom ℝ), ← map_natCast (Rat.castHom ℝ), ← map_inv₀, ← map_smul_ringHom]
    rfl
  · refine le_trans (le_of_eq ?_) ((Measure.abs_real_sub_le_tv _ _ hE).trans close)
    simp only [PMF.real_mix _ _ hE, map_measureReal_apply (measurable_perturb _) hE]
    rfl

/-- P02 Remark 14.3, for the machine. -/
theorem exists_samplesWn : ∃ᵈ s : MadeAfter, SamplesWn nZero s.oalg 5 := by
  let Γ := told (fun i : ℕ × ℕ => i.1 + i.2) id
  have given : Poly Γ fun i => (UnaryNumber.mk (i.1 + i.2), i) := .given
  have fast : Fast Γ (fun _ _ => 0) fun i => sampleWn (coinDraws (askSig Empty fun _ => Unit) i.1 i.2) :=
    ⟨brisk_sampleWn (.of_le given.snd.fst given.fst fun _ => le_self_add) (.of_le given.snd.snd given.fst fun _ =>
      le_add_self), .const _, .unit⟩
  obtain ⟨s, carries⟩ := fast.exists_untold (of_input fun h => h.fst.nat_add h.snd)
  refine ⟨s, rfl, inferInstance, inferInstance, fun n hn => ?_⟩
  obtain ⟨success, often, law⟩ := sampleWn_real hn
  refine ⟨⟨_, often, fun H => by rw [← law, success, mul_div_cancel₀ _ (by linarith)]⟩, fun p hp =>
    ⟨(carries (n, p)).executes, (carries (n, p)).returns (L := nofun) fun μ hμ => ?_⟩⟩
  rw [hμ.eq_of_dist (sound_dist _).sampleWn.1]
  exact (sound_near (one_le_of_large hn) hp).sampleWn.1

/-- The partial converse after P02 Theorem B, by Lemma 13.7. -/
theorem partialConverse : PartialConverse nZero 11 := fun _ hn => mod_cast le_pr_hsvp_of_sivp hn

/-! ## Appendix A.3: the statements with random bits

They are stated for some procedures that approximate the real numbers within their error bounds (`HasApp`); the proofs
take those of the library. -/

section
variable {β : Type} (𝒪 : RandomFunction (QMat n) fun _ => β)

private theorem hasLaws_direct : HasLaws (.one (S := askSig (QMat n) fun _ => β) 𝒪) direct fun H => 𝒪 (ratM H) :=
  fun _ _ => .ask rfl

variable {𝒪} in
private theorem distributed_of_dist {α : Type} {t : Alg (AskM n β) α} {μ : PMF α}
    (h : t.Dist (Laws.fair.add (.one (S := askSig (QMat n) fun _ => β) 𝒪)) μ) :
    t.Distributed (.fresh (besideBits 𝒪)) μ := by
  refine Alg.Law.distributed ?_
  convert h
  exact funext fun | .inl _ | .inr _ => rfl

end

/-- PAPER. P02 Appendix A.3, first item, for the samplers of `coinDraws`: a bit, uniform numbers (`drawHnf` draws the
entries of `H` so), the two kinds of acceptance, and, under the hypothesis of Lemma A.2 (a), the columns of a matrix as
`n` independent samples. The numbers `d_j` are in `zetaBits`. -/
theorem sampleBits : ∃ (_ : Draw.Reals) (_ : Logs), ∀ n p : ℕ, 8 ≤ p →
    let Near {α : Type} (t : Alg coinSig α) (ν : PMF α) :=
      ∃ μ, t.Distributed (.fresh fairBits) μ ∧ μ.totalVariation ν ≤ 2⁻¹ ^ p
    Near coin (exact n).bit ∧ (∀ a ≥ 1, Near (Draw.unif a p) ((exact n).unif a)) ∧
    (∀ θ : ℚ, 0 ≤ θ → θ ≤ 1 → Near (Draw.bern θ p) ((exact n).bern θ)) ∧
    (∀ τ, Near (Draw.bern (tentQ τ (p + 1)) (p + 1)) ((exact n).bernW τ)) ∧
    ∀ (B C : QMat n) (sq : ℚ), B.det ≠ 0 → 0 < sq → gsOf B * √(Real.log (2 * n + 4) / Real.pi) ≤ √sq →
      ∃ μ : Fin n → PMF (QVec n),
        (drawCols p B sq C).Distributed (.fresh fairBits) ((PMF.pi μ).map fun f => of fun i j => f j i) ∧
        ∀ j, (μ j).totalVariation (ptLaw B √sq (toSpace (C.col j))) ≤ 2⁻¹ ^ p :=
  ⟨inferInstance, inferInstance, fun _ p hp =>
    ⟨⟨_, Alg.Law.distributed dist_coin, (PMF.tv_self _).trans_le (by positivity)⟩,
      fun a ha => ⟨_, Alg.Law.distributed (Draw.dist_unif a p), Draw.tv_unifApx ha p⟩,
      fun θ h0 h1 => ⟨_, Alg.Law.distributed (Draw.dist_bern θ p), tv_bernoulliReal h0 h1⟩,
      fun τ => ⟨_, Alg.Law.distributed (Draw.dist_bern _ _), tv_bernW τ⟩,
      fun _ _ _ det pos le => ⟨_, Alg.Law.distributed dist_drawCols, fun _ => ColsOk.tv_column ⟨det, pos, le⟩ hp _⟩⟩⟩

/-- PAPER. P02 Appendix A.3, second item: the output is within `(3p + 1) 2^(-2p) ≤ 2^(-p)` of the exact sample. -/
theorem zetaBits {j p : ℕ} (hj : 2 ≤ j) (hp : 8 ≤ p) : ∃ μ, (zeta j p).Distributed (.fresh fairBits) μ ∧
    μ.totalVariation (zetaLaw j) ≤ (3 * p + 1) * 2⁻¹ ^ (2 * p) ∧ (3 * p + 1) * (2⁻¹ : ℝ) ^ (2 * p) ≤ 2⁻¹ ^ p :=
  ⟨_, Alg.Law.distributed (dist_zeta j p), tv_zetaApx_le_mul hj, mul_inv_pow_two_mul_le hp⟩

/-- PAPER. P02 Appendix A.3, third item and «Coupling»: `σ'` against `σ = s e^(t' Υ)` for the truncated number `t'`,
against `s e^(t Υ)` for the number `t` of the idealized run, and the matrix `R''`. -/
theorem widthBits : ∃ (_ : Logs) (_ : Reals), ∀ (n p : ℕ) (g g' δ P η s : ℚ) (B : List (QVec n)),
    PairParams n δ g g' P η → TrialPair (2 * g) B s →
    let ρ := ratioQ (P * η) (gsMaxSq B) s
    let Υ := ups P η B s
    (∀ t' : ℚ, t' ∈ Set.Icc 0 1 → (widthApx ρ s t' p : ℝ) / (s * Real.exp (t' * Υ)) ∈ Set.Icc (1 : ℝ) (1 + 2⁻¹ ^ p) ∧
      (widthApx ρ s t' p : ℝ) ∈ Set.Icc (s : ℝ) (2 ^ (2 * n) * s)) ∧
    (∀ t ≥ 0, |Real.log (s * Real.exp (t * Υ)) - Real.log (widthApx ρ s ((⌊t * (2 ^ p : ℕ)⌋₊ : ℕ) / 2 ^ p) p)| ≤
      (Υ + 1) * 2⁻¹ ^ p) ∧ (Υ + 1) * 2⁻¹ ^ p ≤ (2 * n + 1) * 2⁻¹ ^ p ∧
    ∀ (σ' : ℚ) (U₁ : QMat n),
      frob (matR (scoreQ ρ (projL B) (σ'⁻¹ • U₁ - 1) p) - Υ • (matR (projL B) * scoreAt σ' U₁)) ≤ 2⁻¹ ^ p := by
  refine ⟨inferInstance, inferInstance, fun n p g g' δ P η s B par pair => ⟨fun t' ht => ?_,
    fun _ => abs_log_sub_le_ups par pair, by grw [(ups_mem par pair).le], fun _ => scoreQ_spec par pair⟩⟩
  have pos := mul_pos (scale_pos par pair) (Real.exp_pos (t' * ups P η B s))
  obtain ⟨lower, upper⟩ := sigmaQ_spec (p := p) par pair ht.1
  have input := probeInput_sigmaQ (p := p) par pair ht.1 ht.2
  exact ⟨⟨(one_le_div pos).2 lower, (div_le_iff₀ pos).2 upper⟩, input.le, input.le'⟩

/-- PAPER. P02 Appendix A.3, last paragraph, and proof of Theorem 17.2: `g g_* ≥ 1` follows from the hypothesis of the
theorem. -/
theorem one_le_of_success {g g' δ : ℚ} (h : Range n δ)
    {𝒪 : RandomFunction (RatMatrix n n) fun _ => QVec n × (Fin n → QVec n)}
    (success : δ ≤ 𝒪.success (PrimalDualPair n g g') (randomLattice n)) : 1 ≤ g * g' :=
  Succeeds.one_le (ask := fun H => 𝒪 (ratM H)) h (success.trans_eq (success_Wn ..))

/-- PAPER. P02 Appendix A.3: a run of Algorithm 17.3 with random bits is coupled with an idealized run, with
`C = 43008`. -/
theorem pairTrialCoupled :
    ∃ (_ : Draw.Reals) (_ : Logs) (_ : Reals), ∀ (n p : ℕ) (g g' δ P η s : ℚ)
    (𝒪 : RandomFunction (RatMatrix n n) fun _ => QVec n × (Fin n → QVec n)) (B : List (QVec n)),
    PairParams n δ g g' P η → TrialPair (2 * g) B s → 8 ≤ p →
    ∃ μ, (pairTrialQ (coinDraws _ n p) direct g g' P η p B s).Distributed (.fresh (besideBits 𝒪)) μ ∧
      Measure.Coupled (P02.Close (43008 * n ^ 4 * 2⁻¹ ^ p)) (pairTrial (fun H => 𝒪 (ratM H)) g g' P η B s) (realLaw μ)
        (43008 * n ^ 4 * 2⁻¹ ^ p + Real.exp (-20 * n)) :=
  ⟨inferInstance, inferInstance, inferInstance, fun _ _ _ _ _ _ _ _ 𝒪 _ par pair hp =>
    ⟨_, distributed_of_dist ((sound_dist _).pairTrialQ par pair (hasLaws_direct 𝒪).asks).1,
      coupled_pairTrialQ par pair hp⟩⟩

/-- PAPER. P02 Appendix A.3: under the hypotheses of Proposition 17.4, the procedure with random bits is a trial with
parameters `(κ, 2K)`, for `p = precision n = 4n`. -/
theorem pairTrialBits :
    ∃ (_ : Draw.Reals) (_ : Logs) (_ : Reals), ∀ n ≥ nZero,
    ∀ (g g' δ P η s : ℚ) (𝒪 : RandomFunction (RatMatrix n n) fun _ => QVec n × (Fin n → QVec n)) (B : List (QVec n)),
    let ε : ℝ := (δ / n) ^ 2 ^ 18
    0 < g → 0 < g' → 2 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 → δ ≤ 𝒪.success (PrimalDualPair n g g') (randomLattice n) →
    g * g' ≤ 2 ^ n → 16 * √n * g' ≤ P → P ≤ 32 * √n * g' → integerSmoothing ε ≤ η → η ≤ 2 * integerSmoothing ε →
      TrialPair (2 * g) B s →
    ∃ μ, (pairTrialQ (coinDraws _ n (precision n)) direct g g' P η (precision n) B s).Distributed
      (.fresh (besideBits 𝒪)) μ ∧ IsTrial ε (2 * g) P (0.06 * δ) (2 * (800 * n ^ 2)) B s (realLaw μ) := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun n hn g g' δ P η s 𝒪 B hg hg' le le' success small le_P P_le
    le_eta eta_le pair => ?_⟩
  have solves : Succeeds δ (fun H => 𝒪 (ratM H)) (PrimalDualPair n g g') := success.trans_eq (success_Wn ..)
  have par : PairParams n δ g g' P η :=
    ⟨⟨hn, le, le'⟩, hg, hg', one_le_of_success ⟨hn, le, le'⟩ success, small, le_P, P_le, le_eta, eta_le⟩
  exact ⟨_, distributed_of_dist ((sound_dist _).pairTrialQ par pair (hasLaws_direct 𝒪).asks).1,
    isTrial_pairTrialQ par pair solves⟩

/-- PAPER. P02 Appendix A.3: Lemma 16.3 holds with random bits (`p = 2n`), with `0.019 δ`. -/
theorem shortOutsideBits :
    ∃ (_ : Draw.Reals) (_ : Logs), ∀ n ≥ nZero, ∀ (g δ σ : ℚ)
    (𝒪 : RandomFunction (RatMatrix n n) fun _ => QVec n × Bool) (B : RatMatrix n n), 0 < g → 2 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 →
    δ ≤ 𝒪.success (HermiteSVPOrDual n g) (randomLattice n) → HasIndependentColumns B →
      150 * √n * successiveMinimum (Common.latticeOf B) n ≤ σ →
    ∃ μ, (runPm direct g (B, σ)).Distributed (.fresh (besideBits 𝒪)) μ ∧ ∀ V' :
      Submodule ℝ (EuclideanSpace ℝ (Fin n)), V' ≠ ⊤ →
      0.019 * δ ≤ μ.prob {o | ∃ w, o = some w ∧ toSpace w ∉ V' ∧ ‖toSpace w‖ ≤ 2 * g * σ} := by
  refine ⟨inferInstance, inferInstance, fun n hn g δ σ 𝒪 B hg le le' success hB long => ?_⟩
  have det := isBasis_iff_det.1 hB
  exact ⟨_, distributed_of_dist
    (((sound_dist _).probePm (probeInput_of_le hn det long) (hasLaws_direct 𝒪).asks).1.map Prod.snd),
    avoids_probePm_coins ⟨hn, le, le'⟩ hg (success.trans_eq (success_Wn ..)) det long le_rfl⟩

/-! ## Oracles exist -/

theorem exists_oracle_Wn {β : Type} (hn : nZero ≤ n) {A : Search (RatMatrix n n) fun _ => β} (h : A.Total)
    (inst : ∀ x, Common.HasIndependentColumns x → A.IsInstance x) :
    ∃ O : RandomFunction (RatMatrix n n) fun _ => β, 1 ≤ O.success A (randomLattice n) :=
  h.exists_orc.imp fun _ solves => solves.le_success _ fun x hx => inst x (isBasis_of_mem_support_Wn hn x hx)

theorem exists_oracle_pm (hn : nZero ≤ n) {g : ℝ} (hg : √n ≤ g) :
    ∃ O : RandomFunction (RatMatrix n n) fun _ => RatVector n × Bool,
    (∀ ν, Perturbed ν → 1 ≤ O.success (HermiteSVPOrDual n g) ν) ∧
      1 ≤ O.success (HermiteSVPOrDual n g) (randomLattice n) := by
  have total : (HermiteSVPOrDual n g).Total := fun B hB =>
    have ⟨v, sol⟩ := total_HSVP (d := n) (one_le_of_large hn) hg B hB
    ⟨(v, false), sol⟩
  exact total.exists_orc.imp fun _ solves => ⟨fun ν hν => solves.le_success ν (isBasis_of_perturbed hν),
    solves.le_success _ (isBasis_of_mem_support_Wn hn)⟩

theorem exists_oracle_pairs (hn : nZero ≤ n) {g : ℚ} (hg : 11 * √n * 1 ≤ g) :
    ∃ O : RandomFunction (RatMatrix n n) fun _ => RatVector n × (Fin n → RatVector n),
      1 - 0 - 2 ^ (-1.2 * n : ℝ) ≤ O.success (PrimalDualPair n g g) (randomLattice n) := by
  obtain ⟨O, solves⟩ :=
    Search.Total.exists_orc (p := 1)
      (A := ⟨fun x => ∃ y, (PrimalDualPair n g g).IsSolution x y, (PrimalDualPair n g g).IsSolution⟩) fun _ => id
  refine ⟨O, ?_⟩
  rw [success_Wn]
  refine le_trans (by rw [PMF.ex_const]) (le_ex_of_typical hn le_rfl (p := fun _ => 1) (fun _ => by simp)
    (fun _ => ⟨PMF.pr_nonneg .., PMF.pr_le_one ..⟩) fun H typical => ?_)
  obtain ⟨v, hv⟩ := total_SIVP (γ := 1) le_rfl _ typical.isBasis
  obtain ⟨w, hw⟩ := total_SIVP (γ := 1) le_rfl _ typical.isBasis_dual
  rw [add_zero]
  exact solves _ ⟨_, typical.pair hn zero_le_one hg (typical.primal_first hn zero_le_one hg hv) hw⟩

/-- The hypotheses on the oracles can be met if `g` is large enough. -/
theorem oraclesExist : OraclesExist nZero := fun _ hn _ =>
  ⟨fun hg => exists_oracle_Wn hn (total_SIVP (mod_cast hg)) fun _ => id,
    fun hg => exists_oracle_Wn hn (total_HSVP (one_le_of_large hn) hg) fun _ => id,
    fun hg => (exists_oracle_pm hn hg).imp fun _ => And.symm,
    fun hg => by simpa only [sub_zero] using exists_oracle_pairs hn ((mul_one _).trans_le hg)⟩

end Rand

end QL.P02
