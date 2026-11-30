/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P02.Haar.Hom
import QL.P02.Probe.Law
public import QL.P02.Probe.Properties
public import QL.P02.Probe.Coins
import QL.P02.PairsTrial.Basic
import QL.P02.Background.Basic
import QL.Num.Logs.Basic
import QL.Close.Format.Printed
public import QLStatement.P02.Lemmas.Stateful

/-! # Paper 2, Part 2: claims in the running text -/

public section

namespace QL.P02.Rand

open Euclid Module InnerProductSpace Real Submodule Matrix End
open scoped ENNReal Matrix.Norms.L2Operator Pointwise

variable {n p : ℕ} {B : QMat n} {H : IMat n} {s g g' : ℚ} {σ : ℝ} {valid : IMat n → PMF (Option (QVec n))}

/-! ## The distribution of `Ũ`, given the query -/

/-- The conditional probabilities of the values `σ U` of `Ũ`, given an event that contains them. -/
private theorem exists_weight_given (h : ProbeInput B s σ) (hH : Eligible H) {X : Set (Option (IMat n × QMat n))}
    (hX : ∀ V, ‖σ⁻¹ • matR V - 1‖ ≤ 0.9 → some (H, V) ∈ X) :
    ∃ κ > 0, ∀ U : NearIn (homLat (yLat H) (σ⁻¹ • Common.latticeOf B)), |reach B s σ H (σ • U.1) /
      ((noiseLaw n s σ).bind (toQuery (exact n) B s)).prob X / (κ * phi U.1) - 1| ≤ 2⁻¹ ^ (9 * n) := by
  obtain ⟨κ, -, hκ, weight⟩ := exists_weight h hH
  set P := ((noiseLaw n s σ).bind (toQuery (exact n) B s)).prob X
  have inside (U : NearIn (homLat (yLat H) (σ⁻¹ • Common.latticeOf B))) : reach B s σ H (σ • U.1) ≤ P := by
    refine PMF.pr_mono _ ?_
    rintro _ ⟨V, rfl, e⟩
    exact hX V (by rw [show matR V = _ from e, inv_smul_smul₀ h.sigma_pos.ne']; exact U.2.2)
  have nonneg : 0 ≤ P := PMF.pr_nonneg ..
  obtain zero | pos := nonneg.eq_or_lt
  · refine ⟨1, one_pos, fun U => absurd (weight U) ?_⟩
    have never : reach B s σ H (σ • U.1) = 0 := le_antisymm (zero ▸ inside U) (PMF.pr_nonneg ..)
    have small : (2⁻¹ : ℝ) ^ (9 * n) ≤ 10⁻¹ ^ 30 := inv_pow_le_of_large h.large (by omega)
    rw [never, zero_div, zero_div, zero_sub, abs_neg, abs_one, not_le]
    exact small.trans_lt (by norm_num)
  · refine ⟨κ / P, by positivity, fun U => ?_⟩
    convert weight U using 3
    field_simp

/-- PAPER. P02 Section 14.3, first sentence: given the query `ℒ` and `‖Ũ/σ - Id‖ ≤ 0.9`, the matrix `Ũ/σ` takes a value
`U` with a probability proportional to `φ(U)`, up to a factor in `[1 - 2^(-9n), 1 + 2^(-9n)]`. -/
theorem exists_weight_given_near (h : ProbeInput B s σ) (hH : Eligible H) :
    ∃ κ > 0, ∀ U : NearIn (homLat (yLat H) (σ⁻¹ • Common.latticeOf B)),
    |reach B s σ H (σ • U.1) / ((noiseLaw n s σ).bind (toQuery (exact n) B s)).prob
      {o | ∃ V, o = some (H, V) ∧ ‖σ⁻¹ • matR V - 1‖ ≤ 0.9} / (κ * phi U.1) - 1| ≤ 2⁻¹ ^ (9 * n) :=
  exists_weight_given h hH fun V near => ⟨V, rfl, near⟩

/-- PAPER. P02, sentence after Theorem 14.4: given the query, the probabilities of the values `V = σ U` of `Ũ` with
`‖U - Id‖ ≤ 0.9` are, up to the factors `1 + θ`, proportional to those of the discrete Gaussian of width `r σ` with
center `σ Id` on `Hom(Y, M)`. -/
theorem exists_weight_given_query (h : ProbeInput B s σ) (hH : Eligible H) :
    ∃ κ > 0, ∀ V : homLat (yLat H) (Common.latticeOf B), ‖σ⁻¹ • Tens.mat V.1 - 1‖ ≤ 0.9 →
    |reach B s σ H (Tens.mat V.1) / ((noiseLaw n s σ).bind (toQuery (exact n) B s)).prob {o | ∃ V, o = some (H, V)} /
      (κ * (latticeGaussian (homLat (yLat H) (Common.latticeOf B)) (rW n * σ) (ofMat (σ • 1))).real V) - 1| ≤
        2⁻¹ ^ (9 * n) := by
  have hσ := h.sigma_pos
  have lattice := (homLat_eq (full_yLat hH.hnf.det_ne_zero) (full_ratLat h.det_ne)).2.1
  have mass := rhoCoset_pos lattice (s := rW n * σ) (by positivity) (-ofMat (σ • 1))
  obtain ⟨κ, hκ, weight⟩ := exists_weight_given h hH (X := {o | ∃ V, o = some (H, V)}) fun V _ => ⟨V, rfl⟩
  refine ⟨κ * (rW n)⁻¹ ^ n ^ 2 * rhoCoset (rW n * σ) (homLat (yLat H) (Common.latticeOf B)) (-ofMat (σ • 1)), by
    positivity,
    fun V near => ?_⟩
  have density :
      gaussianWeight (rW n * σ) (V.1 - ofMat (σ • 1)) = gaussianWeight (rW n) (ofMat (σ⁻¹ • Tens.mat V.1 - 1)) := by
    have scaled : ofMat (σ⁻¹ • Tens.mat V.1 - 1) = σ⁻¹ • (V.1 - ofMat (σ • 1)) := by
      rw [smul_sub, ← ofMat_smul _ (σ • 1), inv_smul_smul₀ hσ.ne']
      rfl
    rw [scaled, gaussianWeight, gaussianWeight, norm_smul_of_nonneg (by positivity)]
    congr 1
    field_simp
  have bound := weight ⟨σ⁻¹ • Tens.mat V.1, smul_mem_homLat V.2, near⟩
  rw [smul_inv_smul₀ hσ.ne', phi, ← density] at bound
  rwa [latticeGaussian_real lattice (by positivity), mul_assoc, mul_div_cancel₀ _ mass.ne', mul_assoc]

/-- PAPER. P02 Section 12.2, «The query procedure», last sentence: for eligible `ℒ`, the probability that the query is
`ℒ` and `‖Ũ/σ - Id‖ ≤ 0.9` is, up to a factor close to `1`, proportional to `𝒲_n(ℒ)` times the determinant of
`σ⁻¹ M ⊗ S⁻¹ ℒ` times the Gaussian mass of the points of operator norm at most `0.9` in its translate by `-Id`. -/
theorem pr_query_near_mem (h : ProbeInput B s σ) (hH : Eligible H) :
    let Λ := σ⁻¹ • latTensor (Common.latticeOf B) ((dilation n : ℝ)⁻¹ • latI H)
    let x := cW n / 4 * (rW n)⁻¹ ^ n ^ 2 *
      ((WnZ n).real H * (covolume Λ * ∑' U : NearIn Λ, gaussianWeight (rW n) (ofMat (U.1 - 1))))
    ((noiseLaw n s σ).bind (toQuery (exact n) B s)).prob {o | ∃ V, o = some (H, V) ∧ ‖σ⁻¹ • matR V - 1‖ ≤ 0.9} ∈
      Set.Icc ((1 - 2⁻¹ ^ (9 * n)) * x) ((1 + 2⁻¹ ^ (9 * n)) * x) := by
  classical
  rw [← homLat_scale hH.hnf.det_ne_zero]
  intro Λ x
  have hσ := h.sigma_pos
  have : Fintype (NearIn Λ) := (finite_nearIn (h.isLat_homLat hH)).fintype
  have total : ((noiseLaw n s σ).bind (toQuery (exact n) B s)).prob
      {o | ∃ V, o = some (H, V) ∧ ‖σ⁻¹ • matR V - 1‖ ≤ 0.9} = ∑ U : NearIn Λ, reach B s σ H (σ • U.1) := by
    simp only [reach, ← PMF.ex_indicator_one]
    rw [← PMF.HasEx.ex_sum]
    refine PMF.ex_congr fun o ho => ?_
    by_cases near : ∃ V, o = some (H, V) ∧ ‖σ⁻¹ • matR V - 1‖ ≤ 0.9
    · obtain ⟨V, rfl, near⟩ := near
      obtain ⟨U₁, -, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
      have mem := smul_mem_homLat (σ := σ) ((sound_exact.toQuery h.one_le h.det_ne h.pos).2 _ ho _ rfl).mem
      rw [Finset.sum_eq_single (⟨σ⁻¹ • matR V, mem, near⟩ : NearIn Λ) (fun U _ ne => ?_) (by simp)]
      · simp [near, hσ.ne', show V.map Rat.cast = matR V from rfl]
      · refine Set.indicator_of_notMem ?_ _
        rintro ⟨_, ⟨⟩, e⟩
        exact ne (Subtype.ext ((eq_inv_smul_iff₀ hσ.ne').2 e.symm))
    · rw [Set.indicator_of_notMem (by exact near), Finset.sum_eq_zero fun U _ => Set.indicator_of_notMem ?_ _]
      exact fun ⟨V, e, e'⟩ => near ⟨V, e, by rw [show matR V = _ from e', inv_smul_smul₀ hσ.ne']; exact U.2.2⟩
  have each (U : NearIn Λ) : reach B s σ H (σ • U.1) ∈
      Set.Icc ((1 - 2⁻¹ ^ (9 * n)) * (cW n / 4 * (WnZ n).real H * covolume Λ * phi U.1))
        ((1 + 2⁻¹ ^ (9 * n)) * (cW n / 4 * (WnZ n).real H * covolume Λ * phi U.1)) := by
    obtain ⟨θ, small, law⟩ := reach_eq h hH U.2.1 U.2.2
    have := cW_pos (one_le_of_large h.large)
    have := (WnZ n).real_nonneg H
    have := (h.isLat_homLat hH).covol_pos
    rw [law, mul_assoc (1 + θ), mul_assoc (1 + θ), mul_assoc (1 + θ)]
    constructor <;> gcongr <;> linarith [abs_le.1 small]
  have sum : x = ∑ U : NearIn Λ, cW n / 4 * (WnZ n).real H * covolume Λ * phi U.1 := by
    simp only [x, phi, tsum_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun U _ => by ring
  rw [total, sum, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun U _ => (each U).1, Finset.sum_le_sum fun U _ => (each U).2⟩

/-- PAPER. P02 Section 12.2, «Small values of σ», third sentence: for the set `ℰ` of all eligible lattices, `f(σ)` is
the probability of a valid answer; Proposition 14.7 (b) compares its derivative with `tr G(σ)`. -/
theorem fIn_eligible (hn : 1 ≤ n) (hB : B.det ≠ 0) (hs : 0 < s) (σ : ℝ) :
    fIn valid B s {H | Eligible H} σ = (probeLaw valid B s σ).prob {r | r.vec.isSome} := by
  refine le_antisymm (PMF.pr_mono _ fun _ => Run.In.isSome) (PMF.pr_le_of_support fun r hr valid => ?_)
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 valid
  obtain ⟨⟨H, U, o⟩, e, hw⟩ := Option.bind_eq_some_iff.1 hw
  obtain ⟨u, rfl, -⟩ := Option.map_eq_some_iff.1 hw
  exact ⟨H, U, u, e, ((course_support hn hB hs hr).2 _ e).1.eligible⟩

/-! ## Section 12.2: large and small values of `σ` -/

private theorem eta_le_of_typical
    (h : ProbeInput B s σ) (large : 150 * √n * successiveMinimum (Common.latticeOf B) n ≤ σ)
    (hH : Typical H) :
    smoothingParameter (10⁻¹ ^ 3) (latTensor (Common.latticeOf B) ((dilation n : ℝ)⁻¹ • latI H)) ≤ rW n * σ / √2 :=
  (etaOn_le_iff (fun _ h' => (Typical.eligible h.large h').1) (by positivity)).1
    (etaOn_typical_le h.large (full_ratLat h.det_ne) large) H hH

/-- PAPER. P02 Section 12.2, «Large values of σ», first sentence: for typical `ℒ` the product of the determinant and the
Gaussian mass is `r^(n²)`, up to a factor close to `1`; «large» is `σ ≥ 150 √n λ_n(M)`. -/
theorem covol_mul_mass_mem (h : ProbeInput B s σ) (large : 150 * √n * successiveMinimum (Common.latticeOf B) n ≤ σ)
    (hH : Typical H) :
    let Λ := σ⁻¹ • latTensor (Common.latticeOf B) ((dilation n : ℝ)⁻¹ • latI H)
    covolume Λ * ∑' U : NearIn Λ, gaussianWeight (rW n) (ofMat (U.1 - 1)) ∈
      Set.Icc (0.998 * rW n ^ n ^ 2) (1.001 * rW n ^ n ^ 2) := by
  have eligible := (hH.eligible h.large).1
  obtain ⟨-, lattice, rank, span, -⟩ :=
    homLat_eq (full_yLat hH.hnf.det_ne_zero) ((full_ratLat h.det_ne).smul (inv_ne_zero h.sigma_pos.ne'))
  have flat := h.flat_homLat eligible (eta_le_of_typical h large hH)
  have lower := le_covol_mul_tsum h.large lattice rank span flat
  have upper := covol_mul_tsum_le h.large lattice rank span flat
  simp only [phi, inv_pow, ← div_eq_inv_mul, tsum_div_const, ← mul_div_assoc] at lower upper
  rw [← homLat_scale hH.hnf.det_ne_zero]
  exact ⟨(le_div_iff₀ (by positivity)).1 lower, (div_le_iff₀ (by positivity)).1 upper⟩

/-- PAPER. P02 Section 12.2, the same sentence: the query is `ℒ` with probability at least `0.17 𝒲_n(ℒ)`. -/
theorem le_pr_query_of_typical (h : ProbeInput B s σ) (large : 150 * √n * successiveMinimum (Common.latticeOf B) n ≤ σ)
    (hH : Typical H) :
    0.17 * (WnZ n).real H ≤ ((noiseLaw n s σ).bind (toQuery (exact n) B s)).prob {o | ∃ U, o = some (H, U)} :=
  le_pr_query h (hH.eligible h.large).1 (eta_le_of_typical h large hH)

/-- PAPER. P02 Section 12.2, the next sentence: given that the query is typical and the answer is valid, `w̄` lies
outside a proper subspace with probability at least `0.26`, if this event has probability at least `e^(-19 n)`. -/
theorem le_pr_notMem (h : ProbeInput B s σ) (large : 150 * √n * successiveMinimum (Common.latticeOf B) n ≤ σ) {a : ℝ}
    (ha : 0 < a) (hv : ValidOk a valid)
    (often : exp (-19 * n) ≤ fIn valid B s {H | Typical H} σ) {V' : Submodule ℝ (Vec (Fin n))} (hV : V' ≠ ⊤) :
    0.26 ≤ (probeLaw valid B s σ).prob {r | r.In {H | Typical H} ∧ ∃ w, r.vec = some w ∧ toSpace w ∉ V'} /
      fIn valid B s {H | Typical H} σ := by
  have full := full_ratLat h.det_ne
  have inside := (nondegenerate (E := {H | Typical H}) h ha hv (fun _ h' => (Typical.eligible h.large h').1) le_rfl
    (full.ne_bot_fin h.one_le)).2 (etaOn_typical_le h.large full large) V' fun all =>
      hV (top_unique (full.top.ge.trans (span_le.2 all)))
  have rare : 100 * exp (-20 * n) ≤ exp (-19 * n) := by logs [large_real h.large]
  have split : fIn valid B s {H | Typical H} σ ≤
      (probeLaw valid B s σ).prob {r | r.In {H | Typical H} ∧ ∃ w, r.vec = some w ∧ toSpace w ∈ V'} +
        (probeLaw valid B s σ).prob {r | r.In {H | Typical H} ∧ ∃ w, r.vec = some w ∧ toSpace w ∉ V'} := by
    refine (PMF.pr_mono _ fun r hr => ?_).trans (PMF.pr_union_le ..)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (Run.In.isSome hr)
    exact (em (toSpace w ∈ V')).imp (⟨hr, w, hw, ·⟩) (⟨hr, w, hw, ·⟩)
  rw [le_div_iff₀ ((exp_pos _).trans_le often)]
  linarith

/-- PAPER. P02 Section 12.2, «Small values of σ», fifth sentence: (14.6) for `μ = 1`. -/
theorem eta_scale_tensor_le {M'' : Submodule ℤ (Vec (Fin n))} {ε s' a : ℝ} (hH : H.det ≠ 0) (hσ : 0 < σ)
    (hM : IsDiscreteLattice M'') (h0 : M'' ≠ ⊥) (hε : 0 < ε) (hs : 0 < s') (smooth : IsSmooth ε s' M'')
    (small : (1 + ε) ^ (n ^ 2) - 1 ≤ 10⁻¹ ^ 3) {u : Fin n → Vec (Fin n)} (hu : IsFull ((dilation n : ℝ)⁻¹ • latI H) u)
    (ha : ∀ i, ‖u i‖ ≤ a) :
    smoothingParameter ((1 + ε) ^ (n ^ 2) - 1) (latTensor (σ⁻¹ • M'') ((dilation n : ℝ)⁻¹ • latI H)) ≤ a * s' / σ := by
  rw [← dual_yLat hH] at hu ⊢
  have bound := smoothing_tensor_le hM h0 (full_yLat hH) hε hs smooth small hu ha le_rfl
  rw [one_pow, rpow_one, one_mul] at bound
  rw [latTensor, tensorBy_smul_left, eta_smul (by positivity), div_eq_inv_mul]
  gcongr

/-! ## Section 15, first paragraph -/

/-- PAPER. P02 Section 15, first paragraph: `A ℒ^* ⊆ ℤ^n` if the rows of `A` lie in `ℒ`. -/
theorem img_dual_le_intLat {L : Submodule ℤ (Vec (Fin n))} {A : RMat n} (rows : ∀ i, WithLp.toLp 2 (A i) ∈ L) :
    linearImage (lin A) (dual L) ≤ integerLattice (Fin n) := by
  rintro _ ⟨y, hy, rfl⟩ i
  obtain ⟨z, hz⟩ := (mem_dual.1 hy).2 _ (rows i)
  exact ⟨z, by simpa [PiLp.inner_apply, lin_apply, mulVec, dotProduct] using hz⟩

/-- PAPER. P02 Section 15, first paragraph: in general `S² ℒ^*` is not contained in `ℤ^n`, also for an index in the
range of `𝒲_n`. The proof takes the odd index `S^n + 1` and `ℒ = {x : x_1 ≡ 0}` modulo this index. -/
theorem exists_not_scale_dual_le (hn : 1 ≤ n) : ∃ H : IMat n, IsHermiteForm H ∧ InRange H ∧
    ¬(dilation n ^ 2 : ℝ) • dual (latI H) ≤ integerLattice (Fin n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  set S := dilation (k + 1) with hS
  set m : ℤ := S ^ (k + 1) + 1 with hm
  have two_le : (2 : ℤ) ≤ S ^ (k + 1) := mod_cast Nat.one_lt_pow (by omega) (Nat.one_lt_two_pow (by omega))
  let H : IMat (k + 1) := diagonal (Fin.cons m 1)
  have det : H.det = m := by simp [H, Fin.prod_univ_succ]
  have pos (i) : 0 < H i i := by
    refine i.cases ?_ fun _ => ?_ <;> simp [H]
    omega
  have hermite : IsHermiteForm H := ⟨fun _ _ lt => diagonal_apply_ne _ lt.ne', pos, fun i j lt => by
    rw [show H i j = 0 from diagonal_apply_ne _ lt.ne]
    exact ⟨le_rfl, pos i⟩⟩
  refine ⟨H, hermite, by rw [InRange, det, ← hS]; omega, fun le => ?_⟩
  have ne : (m : ℝ) ≠ 0 := mod_cast (show m ≠ 0 by omega)
  have mem : EuclideanSpace.single 0 (m : ℝ)⁻¹ ∈ dual (latI H) :=
    (full_latI hermite.det_ne_zero).mem_dual.2 fun y hy => by
    obtain ⟨z, rfl⟩ := mem_latM.1 hy
    exact ⟨z 0, by simp [EuclideanSpace.inner_single_left, H, mulVec, dotProduct, diagonal_apply, ne]⟩
  obtain ⟨z, hz⟩ := le ⟨_, mem, rfl⟩ 0
  have dvd : m ∣ S ^ 2 := ⟨z, Int.cast_injective (α := ℝ) (by push_cast; rw [← hz]; simp [field, -CharP.cast_eq_zero])⟩
  have coprime : IsCoprime m (S ^ 2) := IsCoprime.pow_right ⟨1, -S ^ k, by rw [hm]; ring⟩
  have := Int.isUnit_iff.1 (coprime.isUnit_of_dvd' dvd_rfl dvd)
  omega

/-! ## The numbers of samples and queries; oracles with a state (for exact samples) -/

section
variable {ω α : Type} {tick : ℕ → ω → ω}

private theorem sound_stateDraws (hn : 1 ≤ n) {𝒥 : Judge (StateT ω PMF) PMF}
    (bits : ∀ {α} {μ : PMF α} {P}, Supp μ P → 𝒥.J (sample id μ) μ 0 false P)
    (draws : ∀ {α} {μ : PMF α} {P k}, k ≤ n ^ 2 → Supp μ P → 𝒥.J (sample (tick k) μ) μ 1 false P) :
    (stateDraws n tick).Sound 𝒥 (exact n) :=
  have row : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  { step _ _ := 𝒥.pure rfl
    last := 𝒥.map
    lastMap h hf := by simpa only [stateDraws, exact_step, pure_bind] using 𝒥.map h hf
    reduce _ := 𝒥.pure rfl
    orth _ _ := 𝒥.pure rfl
    bit := bits sound_exact.bit.2
    bits k := bits (sound_exact.bits k).2
    cols C h := draws row (sound_exact.cols C h).2
    zetas := draws (n.sub_le 1 |>.trans row) sound_exact.zetas.2
    unif h := draws (hn.trans row) (sound_exact.unif h).2
    bern h h' := draws (hn.trans row) (sound_exact.bern h h').2
    bernW h := draws (hn.trans row) (sound_exact.bernW h).2
    hnf h := draws (n.choose_le_pow 2) (sound_exact.hnf h).2 }

/-- The state counts the samples. -/
private def countJudge (n : ℕ) : Judge (StateT ℕ PMF) PMF where
  J t _ d _ P := ∀ k, Supp (t k) fun x => P x.1 ∧ x.2 ≤ k + d * n ^ 2
  pure h _ := .pure ⟨h, Nat.le_add_right ..⟩
  bind h hk k := (h k).bind fun x hx => (hk x.1 hx.1 x.2).mono fun _ hy => ⟨hy.1, by nlinarith [hx.2, hy.2]⟩
  map h hf k := (h k).bind fun x hx => .pure ⟨hf _ hx.1, hx.2⟩
  mono h le hP k := (h k).mono fun _ hx => ⟨hP _ hx.1, hx.2.trans (by gcongr)⟩

/-- PAPER. P02 Appendix A.3: a run of Algorithm 14.1 draws at most `C n²` samples; the state counts them, and those of
the oracle are not counted. -/
theorem count_probe_le (hn : 1 ≤ n) (hB : B.det ≠ 0) (hs : 0 < s) :
    ∀ x ∈ (probe (stateDraws n fun k m => m + k) (sample (· + n) (noiseLaw n s σ)) (fun H => sample id (valid H))
      B s 0).support, x.2 ≤ 7 * n ^ 2 := by
  have bits {α} {μ : PMF α} {P c} (h : Supp μ P) : (countJudge n).J (sample id μ) μ 0 c P :=
    fun _ => h.map fun _ ha => ⟨ha, Nat.le_add_right ..⟩
  have draws {α} {μ : PMF α} {P k} (le : k ≤ n ^ 2) (h : Supp μ P) :
      (countJudge n).J (sample (· + k) μ) μ 1 false P := fun _ => h.map fun _ ha => ⟨ha, by simpa using le⟩
  have sound := sound_stateDraws (tick := fun k m => m + k) hn bits draws
  have run := sound.lastMap (Q := ⊤) (l := [14, 1, 5]) (f := Run.vec) (g := fun r w => (r.1, w))
    (sound.course (valid' := valid) (V := ⊤) (c := true) hn hB hs
      (draws (μ := noiseLaw n s σ) (P := ⊤) (Nat.le_self_pow two_ne_zero n) fun _ _ => trivial)
      fun _ _ => bits fun _ _ => trivial) fun _ _ => trivial
  exact fun x hx => by simpa using (run 0 x hx).2

/-- The state counts the queries. -/
private def queryJudge : Judge (StateT ℕ PMF) PMF where
  J t _ _ c P := ∀ k, Supp (t k) fun x => P x.1 ∧ x.2 ≤ k + c.toNat
  pure h _ := .pure ⟨h, Nat.le_add_right ..⟩
  bind h hk k := (h k).bind fun x hx => (hk x.1 hx.1 x.2).mono fun _ hy => ⟨hy.1, hy.2.trans (by gcongr; exact hx.2)⟩
  map h hf k := (h k).bind fun x hx => .pure ⟨hf _ hx.1, hx.2⟩
  mono h _ hP k := (h k).mono fun _ hx => ⟨hP _ hx.1, hx.2⟩

/-- PAPER. P02, after Theorem B: every run of the query procedure, in Algorithm 16.2 and in Algorithm 17.3, makes at
most one query to its oracle `ask`; the state counts the queries. -/
theorem queries_probe_le {σ : ℚ} (h : ProbeInput B s σ) :
    let D := stateDraws n fun _ (k : ℕ) => k
    let counted {α : Type} (ask : IMat n → PMF α) (H : IMat n) : StateT ℕ PMF α := sample (· + 1) (ask H)
    (∀ ask b, ∀ x ∈ (probe D (noise D s σ) (validPm D (counted ask) g b) B s 0).support, x.2 ≤ 1) ∧
      ∀ ask, ∀ x ∈ (probe D (noise D s σ) (validPair D (counted ask) g g') B s 0).support, x.2 ≤ 1 := by
  have draws {α} {μ : PMF α} {P d} (h : Supp μ P) : queryJudge.J (sample id μ) μ d false P :=
    fun _ => h.map fun _ ha => ⟨ha, le_rfl⟩
  have sound := sound_stateDraws (tick := fun _ => id) h.one_le draws fun _ => draws
  have asks {α} (ask : IMat n → PMF α) : queryJudge.Asks (fun H => sample (· + 1) (ask H)) ask :=
    fun H _ _ => Supp.map (P := ⊤) (fun _ _ => trivial) fun _ _ => ⟨trivial, le_rfl⟩
  exact ⟨fun ask b x hx => (sound.probe_noise h (fun _ hH => sound.validPm h.large hH (asks ask) b) 0 x hx).2,
    fun ask x hx => (sound.probePair h (asks ask) 0 x hx).2⟩

/-- The output has the distribution `ν` from the state `m` on, and only a query changes the state. -/
private def stateJudge (m : ω) : Judge (StateT ω PMF) PMF where
  J t ν _ c P := (t m).map Prod.fst = ν ∧ Supp ν P ∧ (c = false → t m = ν.map (·, m))
  pure h := ⟨PMF.pure_map .., .pure h, fun _ => (PMF.pure_map (·, m) _).symm⟩
  bind {_ _ t ν _ _ _ _ _ k κ} h hk := by
    have run : (t >>= k) m = ν.bind fun a => k a m :=
      (congrArg (PMF.bind · fun x : _ × ω => k x.1 x.2) (h.2.2 rfl)).trans (PMF.bind_map ..)
    refine ⟨?_, h.2.1.bind fun a ha => (hk a ha).2.1, fun c => ?_⟩ <;> rw [run]
    · exact (PMF.map_bind ..).trans (PMF.bind_congr_support fun a ha => (hk a (h.2.1 a ha)).1)
    · exact (PMF.bind_congr_support fun a ha => (hk a (h.2.1 a ha)).2.2 c).trans (PMF.map_bind ..).symm
  map {_ _ t ν _ _ _ _ f} h hf := by
    have run : (t >>= fun a => pure (f a)) m = (t m).map (Prod.map f id) := rfl
    refine ⟨?_, h.2.1.map hf, fun c => ?_⟩ <;> rw [run]
    · rw [← h.1]
      exact (PMF.map_comp ..).trans (PMF.map_comp Prod.fst _ f).symm
    · rw [h.2.2 c]
      exact (PMF.map_comp ..).trans (PMF.map_comp f ν (·, m)).symm
  mono h _ hP := ⟨h.1, h.2.1.mono hP, h.2.2⟩

variable {valid : ω → IMat n → PMF (Option (QVec n) × ω)} {m : ω}

/-- A run sees the oracle in one state only. -/
private theorem probeFrom_eq (hn : 1 ≤ n) (hB : B.det ≠ 0) (hs : 0 < s) :
    probeFrom valid m B s = probeLaw (Common.stateOrc valid m) B s := funext fun σ => by
  have draws {α} {μ : PMF α} {P d} (h : Supp μ P) : (stateJudge m).J (sample id μ) μ d false P :=
    ⟨(PMF.map_comp ..).trans μ.map_id, h, fun _ => rfl⟩
  exact ((sound_stateDraws (tick := fun _ => id) hn draws fun _ => draws).course (d := 0) (d' := 0) (P := ⊤) (V := ⊤)
    (c := true) hn hB hs (draws fun _ _ => trivial) fun _ _ => ⟨rfl, fun _ _ => trivial, nofun⟩).1

/-- PAPER. P02, after Theorem B: the properties in Proposition 14.7 hold in every state `m` of the given oracle; `p(ℒ)`
is the probability of a valid answer in this state. (For Algorithm 16.2 with random bits, see `HasSt.probePm`.) -/
theorem properties_inState (h : ProbeInput B s σ) {a : ℝ} (ha : 0 < a)
    (hv : ValidOk a fun H => (valid m H).map Prod.fst) {E : Set (IMat n)} (hE : ∀ H ∈ E, Eligible H)
    {M'' : Submodule ℤ (Vec (Fin n))} (sub : M'' ≤ Common.latticeOf B) (h0 : M'' ≠ ⊥) :
    let I : Set ℝ := Set.Icc s (2 ^ (2 * n) * s)
    let f (σ : ℝ) := (probeFrom valid m B s σ).prob {r | r.In E}
    let G := exMat (probeFrom valid m B s σ) ({r : Run n | r.In E}.indicator fun r => scoreAt σ r.1)
    (etaOn (10⁻¹ ^ 3) (Common.latticeOf B) E ≤ rW n * σ / √2 →
      0.17 * ∑' H : E, (WnZ n).real H * pValid (fun H => (valid m H).map Prod.fst) H ≤ f σ) ∧
    (ContDiffOn ℝ 1 f I ∧ |σ * derivWithin f I σ - G.trace| ≤ exp (-3 ^ n)) ∧
    (∀ e, 0 < e → e ≤ 10⁻¹ ^ 3 → etaOn e M'' E ≤ rW n * σ / √2 → ∀ w ∈ linearSpan M'',
      ‖lin Gᵀ w‖ ≤ (110 * n * e + exp (-4 * n)) * ‖w‖) ∧
    (probeFrom valid m B s σ).prob {r | ∃ w, r.vec = some w ∧ 2 * a * σ < ‖toSpace w‖} ≤ exp (-20 * n) ∧
    (etaOn (10⁻¹ ^ 3) M'' E ≤ rW n * σ / √2 → ∀ V' : Submodule ℝ (Vec (Fin n)), (¬∀ x ∈ M'', x ∈ V') →
      (probeFrom valid m B s σ).prob {r | r.In E ∧ ∃ w, r.vec = some w ∧ toSpace w ∈ V'} ≤ 0.73 * f σ +
        exp (-20 * n)) := by
  rw [probeFrom_eq h.one_le h.det_ne h.pos]
  obtain ⟨smooth, slope⟩ := deriv_fIn (valid := Common.stateOrc valid m) (E := E) h.large h.det_ne h.pos
  exact ⟨le_fIn h hE, ⟨smooth, slope σ ⟨h.le, h.le'⟩⟩, fun _ he he' le _ => norm_gIn_le h hE sub h0 he he' le,
    nondegenerate h ha hv hE sub h0⟩

end

/-! ## Appendix A.3: the sizes of `U₁`, `m₀` and `H` -/

/-- The entries of `U₁` have small denominators, being integer multiples of `h₀`, and are not much larger than
`σ ≤ 2^(2n) s`. -/
private theorem sure_noise {S : Interface} {ans : AllowedAnswers (coinSig ⊞ S)} {σ : ℚ} (h : ProbeInput B s σ) :
    (noise (coinDraws S n p) s σ).Sure ans fun U => ∀ i j,
    (U i j).den ≤ 2 ^ (12 * n + leafCount s) ∧ |U i j| ≤ 2 ^ (2 * n + leafCount s + (Draw.hOf n p + n + 2)) := by
  have ok := colsOk_noise h
  have hσ := h.sigma_pos
  have scale : (σ : ℝ) ≤ 2 ^ (2 * n + leafCount s) := by logs [h.le', le_two_pow_leafCount (K := ℝ) s, h.pos]
  have width : √((σ ^ 2 / (100 * n) : ℚ) : ℝ) + gsOf (hZero n s • (1 : QMat n)) ≤ 2 * σ := by
    have root : rW n ≤ 1 := by logs [rW, h.one_le]
    have grid := (le_mul_of_one_le_left (by have := h.pos; positivity) (one_le_pow₀ one_le_two)).trans h.grid_le
    grw [sqrt_noise h.one_le (mod_cast hσ), gsOf_grid_le (by have := h.pos; positivity), grid, root]
    exact le_of_eq (by ring)
  have factor : (1 + Draw.hOf n p * √n * 2 : ℝ) ≤ 2 ^ (Draw.hOf n p + n + 2) := by
    grw [sqrt_natCast_le, (Draw.hOf n p).cast_le_two_pow, n.cast_le_two_pow]
    logs
  have column (j : Fin n) : (Draw.klein (cols (hZero n s • (1 : QMat n))) (σ ^ 2 / (100 * n))
      (-(σ • (1 : QMat n)).col j) p).Sure ⊤ fun y =>
      ∀ i, |(y + (σ • (1 : QMat n)).col j) i| ≤ 2 ^ (2 * n + leafCount s + (Draw.hOf n p + n + 2)) := by
    refine (Draw.sure_klein_norm (ok.klein 0).indep (ok.klein _).mem).mono ?_
    rintro y (rfl | short) i
    · simp
    have center : |((σ • (1 : QMat n)).col j i : ℝ)| ≤ σ := by
      by_cases e : i = j <;> simp [e, abs_of_pos hσ, hσ.le]
    rw [congrArg Nat.cast (length_cols _), congrArg (Draw.hOf · p) (length_cols _)] at short
    rw [← Rat.cast_le (K := ℝ)]
    push_cast [Pi.add_apply]
    grw [abs_add_le, center, show |(y i : ℝ)| ≤ ‖toSpace y‖ from PiLp.norm_apply_le (toSpace y) i, short, width,
      pow_add, ← factor, ← scale]
    exact le_of_eq (by ring)
  refine .inl (Alg.Sure.of_top fun U out i j => ⟨?_, ?_⟩)
  · obtain ⟨N, rfl⟩ := Common.latP_le_latP_iff.1 (sure_drawCols U out)
    refine (Rat.den_le_of_mul_eq (d := 2 ^ (12 * n) * s.den) (z := s.num * N i j) (by positivity) ?_).trans ?_
    · rw [Int.cast_mul, ← Rat.mul_den_eq_num s]
      simp [hZero, field]
    · grw [pow_add, den_lt_two_pow_leafCount]
  · exact sure_drawCols_of (P := fun _ y => ∀ i, |y i| ≤ _) column U out j i

/-- The judgment `Brisk`, from which the running times come, bounds the sizes of all values along with the time; the
bound for `H` is read off it. The size of `σ` does not matter. -/
private theorem exists_pbd_index {Γ : Ctx} {n p : Γ.ι → ℕ} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {B : ∀ i, QMat (n i)} {s σ : Γ.ι → ℚ} (hp : PolyU Γ p) (hB : Poly Γ B)
    (hs : Poly Γ s) (h : ∀ i, ProbeInput (B i) (s i) (σ i)) :
    ∃ k, PBd Γ k ∧ ∀ i U, (noise (coinDraws (S i) (n i) (p i)) (s i) (σ i)).Out (anyBits (ans i)) U → U.det ≠ 0 →
      |logb 2 (|U.det| / |(B i).det| : ℚ)| ≤ k i ∧ ∀ H,
        (sparsify (coinDraws (S i) (n i) (p i)) (|U.det| / |(B i).det|)).Out (anyBits (ans i)) (some H) →
          ∀ j l, leafCount (H j l) ≤ k i := by
  have hn : PolyU Γ n := hB.un_dim
  have small : Small Γ (fun i => QMat (n i)) fun i =>
      (noise (coinDraws (S i) (n i) (p i)) (s i) (σ i)).Out (anyBits (ans i)) :=
    (Small.matrix (.fin hn) (.fin hn)
      (.rat (by poly [hs.leafCount]) (by poly [hs.leafCount]))).mono fun i => sure_noise (h i)
  have index : Poly (Γ.ext _ fun i => (noise (coinDraws (S i) (n i) (p i)) (s i) (σ i)).Out (anyBits (ans i)))
      fun x => |x.2.1.det| / |(B x.1).det| := by poly
  obtain ⟨b, hb, log_le⟩ := PLog.ratCast index
  obtain ⟨k, hk, le⟩ := hb.of_ext small
  obtain ⟨k', hk', le'⟩ := small.bind (β := fun i => Option (IMat (n i)))
    (Q := fun x => (sparsify (coinDraws (S x.1) (n x.1) (p x.1)) _).Out (anyBits (ans x.1)))
    (brisk_sparsify hn.weaken hp.weaken index).small
  refine ⟨_, ((PBd.const 2).mul hk).max hk', fun i U out ne => ⟨?_, fun H hH j l => le_max_of_le_right ?_⟩⟩
  · have half : (2⁻¹ : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
    grw [logb, abs_div, log_le ⟨i, U, out⟩, le i U out, abs_of_pos (log_pos one_lt_two), ← half, ← Nat.le_max_left]
    exact le_of_eq (by push_cast; ring)
  · exact (leafCount_entry_le H j l).trans (le_trans (Nat.le_add_left ..) (le' i _ ⟨U, out, hH⟩))

/-- PAPER. P02 Appendix A.3: if `det U₁ ≠ 0`, then `|lg m₀|` and the sizes of the entries of `H` are bounded by a
polynomial in `p` and the sizes of `B` and `s`. (Steps 1 and 2 do not call the oracle.) For some procedures that
approximate the real numbers. -/
theorem exists_bound_index : ∃ (_ : Draw.Reals) (_ : Logs) (c : ℕ), ∀ (n p : ℕ) (B : QMat n) (s σ : ℚ),
    ProbeInput B s σ → (noise (coinDraws coinSig n p) s σ).Sure ⊤ fun U₁ => U₁.det ≠ 0 →
      let m₀ := |U₁.det| / |B.det|
      |logb 2 m₀| ≤ (p + leafCount B + leafCount s + 1) ^ c ∧ (sparsify (coinDraws coinSig n p) m₀).Sure ⊤ fun o =>
        ∀ H ∈ o, ∀ i j, leafCount (H i j) ≤ (p + leafCount B + leafCount s + 1) ^ c := by
  let ι := Σ n : ℕ, {x : ℕ × QMat n × ℚ × ℚ // ProbeInput x.2.1 x.2.2.1 x.2.2.2}
  obtain ⟨hp, input⟩ := Common.poly_told (u := fun i : ι => i.2.1.1) (x := fun i => (i.2.1.2.1, i.2.1.2.2.1))
  obtain ⟨k, hk, le⟩ := exists_pbd_index (S := fun _ => coinSig) (ans := fun _ => ⊤) hp input.fst input.snd (·.2.2)
  have size (i : ι) : (Common.told (fun i : ι => i.2.1.1) fun i => (i.2.1.2.1, i.2.1.2.2.1)).sz i =
      i.2.1.1 + leafCount i.2.1.2.1 + leafCount i.2.1.2.2.1 + 1 := by
    change (BinaryTree.ofUnary i.2.1.1).size + (leafCount i.2.1.2.1 + leafCount i.2.1.2.2.1) = _
    rw [BinaryTree.size_ofUnary]
    omega
  obtain ⟨c, pow⟩ := hk.exists_le_pow fun i => by
    have : 0 < leafCount i.2.1.2.1 := BinaryTree.size_pos _
    rw [size]
    omega
  have top : anyBits (S := coinSig) ⊤ = ⊤ := funext fun | .inl _ | .inr _ => rfl
  refine ⟨inferInstance, inferInstance, c, fun n p B s σ h U out ne => ?_⟩
  have bound := size ⟨n, (p, B, s, σ), h⟩ ▸ pow ⟨n, (p, B, s, σ), h⟩
  obtain ⟨log, entries⟩ := le ⟨n, (p, B, s, σ), h⟩ U (top ▸ out) ne
  exact ⟨log.trans (mod_cast bound), fun _ drawn H e i j => (entries H (top ▸ e ▸ drawn) i j).trans bound⟩

/-! ## Appendix A.3: the entries of valid answers -/

/-- The entries of the vectors of `ℒ` and of `ℒ^*` are integer multiples of `1 / det ℒ`. -/
theorem exists_eq_div_det (hH : H.det ≠ 0) {x : Vec (Fin n)} (hx : x ∈ latI H ∨ x ∈ dual (latI H)) (i) :
    ∃ z : ℤ, x i = z / H.det := by
  have ne : (H.det : ℝ) ≠ 0 := mod_cast hH
  obtain hx | hx := hx
  · obtain ⟨z, hz⟩ := latI_le_intLat H hx i
    exact ⟨z * H.det, by simp [hz, ne]⟩
  · have multiple : latM ((H.det : ℝ) • (1 : RMat n)) ≤ latI H :=
      latM_le_iff.2 ⟨H.adjugate, by
        rw [← Matrix.map_mul, mul_adjugate, smul_one_eq_diagonal, smul_one_eq_diagonal]
        exact (diagonal_map Int.cast_zero).symm⟩
    obtain ⟨z, hz⟩ := (mem_dual.1 hx).2 _ (multiple (col_mem_latM _ i))
    refine ⟨z, ?_⟩
    rw [eq_div_iff ne, ← hz]
    simp [PiLp.inner_apply, Matrix.one_apply, mul_comm]

/-- PAPER. P02 Appendix A.3: the entries of a solution of `HSVP^±_g` for `ℒ`, and of the `n + 1` vectors of a bounded
pair, are integer multiples of `1 / det ℒ`; through the dual oracle, `ℒ` is `A ℒ^*`. -/
theorem exists_eq_div_det_of_valid (hH : H.det ≠ 0) :
    (∀ u b, (HermiteSVPOrDual n g).IsSolution (ratM H) (u, b) → ∀ i, ∃ z : ℤ, u i = z / H.det) ∧
      ∀ a, (PrimalDualPair n g g').IsSolution (ratM H) a →
        ∀ (j : Fin (n + 1)) i, ∃ z : ℤ, (Fin.cons a.1 a.2 : _ → QVec n) j i = z / H.det := by
  have rational {u : QVec n} (hu : toSpace u ∈ Common.latticeOf (ratM H) ∨
      toSpace u ∈ dual (Common.latticeOf (ratM H)))
      (i) :
      ∃ z : ℤ, u i = z / H.det :=
    (exists_eq_div_det hH (lat_ratM H ▸ hu) i).imp fun z hz => Rat.cast_injective (α := ℝ) (by simpa using hz)
  refine ⟨fun u b hu => rational ?_, fun a ha j => j.cases (rational (.inl ha.1.1)) fun j => ?_⟩
  · cases b
    exacts [.inl hu.1, .inr hu.1]
  · exact rational (.inr (ha.2.2 j).1)

end QL.P02.Rand
