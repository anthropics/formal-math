/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P02.Probe.Law
public import QL.P02.Probe.Coset
import QL.P02.Haar.Hom
import QL.P02.Probe.Walk
import QL.P02.Background.Basic
import QL.Num.Logs.Basic
import QL.Prob.Measure.Bounded

/-! # Paper 2, Proposition 14.7: properties of the query procedure -/

public section

namespace QL.P02.Rand

open Euclid InnerProductSpace Real Submodule Matrix End
open scoped Matrix.Norms.L2Operator Pointwise

variable {n : ℕ} {B : QMat n} {s : ℚ} {σ g e β : ℝ} {valid : IMat n → PMF (Option (QVec n))} {E : Set (IMat n)}
  {M'' : Submodule ℤ (Vec (Fin n))} {H : IMat n} {x v : Vec (Fin n)}

/-! ## The structure of a run -/

/-- The oracle receives only the query. -/
theorem course_exact (first : PMF (QMat n)) : course (exact n) first valid B s = first.bind fun U₁ =>
    ((toQuery (exact n) B s U₁).bind (orFail fun q => (valid q.1).map fun u => some (q.1, q.2, u))).map (U₁, ·) := by
  simp only [course, exact_draw]
  rfl

theorem probe_exact (first : PMF (QMat n)) :
    probe (exact n) first valid B s = (course (exact n) first valid B s).map Run.out := by
  simp only [probe, exact_step, pure_bind]
  rfl

open Classical in
/-- The function `g` of the answer, on the event that the query is `H` and `(U₁, Ũ) ∈ A`. -/
@[expose] noncomputable def atQuery (H : IMat n) (A : Set (QMat n × QMat n)) (g : Option (QVec n) → ℝ)
    (r : Run n) : ℝ :=
  r.2.elim 0 fun q => if q.1 = H ∧ (r.1, q.2.1) ∈ A then g q.2.2 else 0

section
variable {A : Set (QMat n × QMat n)}

theorem bdd_atQuery {g : Option (QVec n) → ℝ} (hg : PMF.Bdd g) : PMF.Bdd (atQuery H A g) := by
  obtain ⟨C, hC⟩ := hg
  refine ⟨C, fun ⟨_, o⟩ => ?_⟩
  have nonneg := (abs_nonneg _).trans (hC none)
  cases o <;> simp only [atQuery, Option.elim]
  · simpa
  · split_ifs
    exacts [hC _, by simpa]

private theorem ex_atQuery {g : Option (QVec n) → ℝ} (hg : PMF.Bdd g) :
    (probeLaw valid B s σ).expectation (atQuery H A g) =
    ((noiseLaw n s σ).expectation fun U₁ => (toQuery (exact n) B s U₁).prob {o | ∃ U, o = some (H, U) ∧ (U₁, U) ∈ A}) *
      (valid H).expectation g := by
  classical
  have bounded := bdd_atQuery (H := H) (A := A) hg
  rw [probeLaw, course_exact, bounded.hasEx.ex_bind, ← PMF.ex_mul_const]
  refine PMF.ex_congr fun U₁ _ => (PMF.ex_map_eq ..).trans ((bounded.comp _).hasEx.ex_bind.trans ?_)
  rw [← PMF.ex_indicator_const]
  refine PMF.ex_congr ?_
  rintro (_ | ⟨H', U⟩) -
  · exact (PMF.ex_pure ..).trans (by simp [atQuery])
  · refine (PMF.ex_map_eq ..).trans ?_
    by_cases event : H' = H ∧ (U₁, U) ∈ A
    · simp [atQuery, event]
    · simp only [atQuery, Option.elim, event, ite_false, PMF.ex_const]
      exact (Set.indicator_of_notMem (by simpa using event) _).symm

private theorem atQuery_indicator (X : Set (Option (QVec n))) : atQuery H A (X.indicator 1) =
    {r : Run n | ∃ U o, r.2 = some (H, U, o) ∧ (r.1, U) ∈ A ∧ o ∈ X}.indicator 1 := by
  classical
  ext ⟨U₁, _ | ⟨H', U, o⟩⟩ <;> simp [atQuery, Set.indicator_apply, ite_and]

/-- The probability that the query is `H` and `(U₁, Ũ) ∈ A` is determined by steps 1 to 4. -/
theorem pr_query : (probeLaw valid B s σ).prob {r | ∃ U o, r.2 = some (H, U, o) ∧ (r.1, U) ∈ A} =
    (noiseLaw n s σ).expectation fun U₁ =>
      (toQuery (exact n) B s U₁).prob {o | ∃ U, o = some (H, U) ∧ (U₁, U) ∈ A} := by
  have whole := ex_atQuery (valid := valid) (B := B) (s := s) (σ := σ) (H := H) (A := A) (.indicator_one .univ)
  simpa only [atQuery_indicator, PMF.ex_indicator_one, PMF.pr_univ, mul_one, Set.mem_univ, and_true] using whole

/-- The independence in (14.3), for expectations. -/
theorem ex_blind {g : Option (QVec n) → ℝ} (hg : PMF.Bdd g) : (probeLaw valid B s σ).expectation (atQuery H A g) =
    (probeLaw valid B s σ).prob {r | ∃ U o, r.2 = some (H, U, o) ∧ (r.1, U) ∈ A} * (valid H).expectation g := by
  rw [ex_atQuery hg, pr_query]

/-- PAPER. P02 (14.3). Given that step 5 is reached with the query `ℒ`, the outcome `o` of the test (`ψ` and, if
`ψ = 1`, the vector `u = y/S`) is independent of `(U₁, Ũ)`, and `ψ = 1` has probability `p(ℒ)`. -/
theorem pr_blind (valid : IMat n → PMF (Option (QVec n))) (B : QMat n) (s : ℚ) (σ : ℝ) (H : IMat n)
    (A : Set (QMat n × QMat n)) :
    (∀ X, (probeLaw valid B s σ).prob {r | ∃ U o, r.2 = some (H, U, o) ∧ (r.1, U) ∈ A ∧ o ∈ X} =
      (probeLaw valid B s σ).prob {r | ∃ U o, r.2 = some (H, U, o) ∧ (r.1, U) ∈ A} * (valid H).prob X) ∧
    (probeLaw valid B s σ).prob {r | ∃ U o, r.2 = some (H, U, o) ∧ (r.1, U) ∈ A ∧ o ≠ none} =
      (probeLaw valid B s σ).prob {r | ∃ U o, r.2 = some (H, U, o) ∧ (r.1, U) ∈ A} * pValid valid H := by
  have product (X : Set (Option (QVec n))) := ex_blind (valid := valid) (B := B) (s := s) (σ := σ) (H := H) (A := A)
    (.indicator_one X)
  simp only [atQuery_indicator, PMF.ex_indicator_one] at product
  exact ⟨product, product {o | o ≠ none}⟩

end

/-- The probability of `ψ_ℰ = 1`, given the outcome of steps 2 to 4. -/
@[expose] noncomputable def pAfter (valid : IMat n → PMF (Option (QVec n))) (E : Set (IMat n)) :
    Option (IMat n × QMat n) → ℝ
  | none => 0
  | some q => E.indicator (pValid valid) q.1

/-- The probability of `ψ_ℰ = 1`, given `U₁`. -/
@[expose] noncomputable def pGiven (valid : IMat n → PMF (Option (QVec n))) (B : QMat n) (s : ℚ) (E : Set (IMat n))
    (U₁ : QMat n) : ℝ :=
  (toQuery (exact n) B s U₁).expectation (pAfter valid E)

theorem pValid_mem (H : IMat n) : pValid valid H ∈ Set.Icc 0 1 := PMF.pr_mem_Icc ..

theorem pAfter_mem : ∀ o, pAfter valid E o ∈ Set.Icc 0 1
  | none => by simp [pAfter]
  | some q => by by_cases h : q.1 ∈ E <;> simp [pAfter, h, (pValid_mem _).1, (pValid_mem _).2]

theorem pr_answer (U₁ : QMat n) : ∀ o, (orFail (answer valid) o).prob {x | Run.In (U₁, x) E} = pAfter valid E o
  | none => PMF.pr_eq_zero fun o ho => by simp [(PMF.mem_support_pure_iff ..).1 ho, Run.In]
  | some q => by
    refine (PMF.pr_map ..).trans ?_
    by_cases h : q.1 ∈ E
    · rw [pAfter, Set.indicator_of_mem h, pValid]
      congr 1
      ext (_ | u) <;> simp [Run.In, h]
    · rw [pAfter, Set.indicator_of_notMem h]
      exact PMF.pr_eq_zero (by rintro (_ | u) <;> simp [Run.In, h])

theorem pr_given (U₁ : QMat n) :
    ((toQuery (exact n) B s U₁).bind (orFail (answer valid))).prob {x | Run.In (U₁, x) E} = pGiven valid B s E U₁ := by
  simp only [PMF.pr_bind, pr_answer, pGiven]

theorem pGiven_mem (U₁ : QMat n) : pGiven valid B s E U₁ ∈ Set.Icc 0 1 := PMF.ex_mem_Icc _ pAfter_mem

theorem probeLaw_map_fst (valid : IMat n → PMF (Option (QVec n))) (B : QMat n) (s : ℚ) (σ : ℝ) :
    (probeLaw valid B s σ).map Prod.fst = noiseLaw n s σ := by
  rw [probeLaw, course_exact, PMF.map_bind]
  refine (congrArg _ (funext fun U₁ => ?_)).trans (PMF.bind_pure _)
  exact (PMF.map_comp ..).trans (PMF.map_const _ U₁)

theorem hasEx_fst {f : QMat n → ℝ} (hf : (noiseLaw n s σ).HasEx f) : (probeLaw valid B s σ).HasEx fun r => f r.1 := by
  rwa [← probeLaw_map_fst valid B, PMF.HasEx.map_iff] at hf

/-- A function of `U₁` on the event `ψ_ℰ = 1`. -/
theorem ex_indicator_in {f : QMat n → ℝ} (hf : (noiseLaw n s σ).HasEx f) :
    (probeLaw valid B s σ).expectation ({r : Run n | r.In E}.indicator fun r => f r.1) =
      (noiseLaw n s σ).expectation fun U => pGiven valid B s E U * f U := by
  rw [probeLaw, course_exact]
  simpa only [Set.mem_ofPred_eq, pr_given] using! (noiseLaw n s σ).ex_bind_fst
    (fun U₁ => (toQuery (exact n) B s U₁).bind (orFail (answer valid))) {r : Run n | r.In E} hf

theorem map_exMat_in (L : RMat n →ₗ[ℝ] ℝ) {F : QMat n → RMat n} (hF : ∀ i j, (noiseLaw n s σ).HasEx fun U => F U i j) :
    L (exMat (probeLaw valid B s σ) ({r : Run n | r.In E}.indicator fun r => F r.1)) =
      (noiseLaw n s σ).expectation fun U => pGiven valid B s E U * L (F U) := by
  have entry (i j) : (probeLaw valid B s σ).HasEx fun r => {r : Run n | r.In E}.indicator (fun r => F r.1) r i j := by
    refine (hasEx_fst (hF i j)).abs.of_le fun r _ => ?_
    by_cases hr : r ∈ {r : Run n | r.In E}
    · rw [Set.indicator_of_mem hr]
    · simp [Set.indicator_of_notMem hr]
  rw [(map_exMat L entry).2, ← ex_indicator_in (map_exMat L hF).1]
  exact congrArg _ (Set.indicator_comp_of_zero L.map_zero).symm

theorem fIn_eq (σ : ℝ) : fIn valid B s E σ = (noiseLaw n s σ).expectation (pGiven valid B s E) := by
  simpa [PMF.ex_indicator_const] using! ex_indicator_in (valid := valid) (B := B) (E := E) (.const 1)

/-! ## Part (a) -/

theorem finite_nearIn {Λ : Submodule ℤ (MS n)} (h : IsDiscreteLattice Λ) :
    {U : RMat n | ofMat U ∈ Λ ∧ ‖U - 1‖ ≤ 0.9}.Finite := by
  refine ((h.finite_norm_le (√n * 0.9 + ‖ofMat (1 : RMat n)‖)).preimage ofMat_injective.injOn).subset
    fun U hU => ⟨hU.1, ?_⟩
  grw [← sub_add_cancel U 1, ofMat_add, norm_add_le, norm_ofMat, frob_le_opNorm, hU.2]

private theorem tsum_le_tsum_nearIn {Λ : Submodule ℤ (MS n)} (h : IsDiscreteLattice Λ) {r : ℝ} (hr : 0 < r) :
    ∑' Z : Λ, {Z : MS n | 0.9 ≤ ‖Z.mat‖}ᶜ.indicator (gaussianWeight r) (Z.1 + -ofMat 1) ≤
      ∑' U : NearIn Λ, gaussianWeight r (ofMat (U.1 - 1)) := by
  have all := summable_rho h hr (-ofMat 1)
  let point (U : NearIn Λ) : Λ := ⟨ofMat U, U.2.1⟩
  have inj : point.Injective := fun U V e => Subtype.ext (congrArg (fun Z : Λ => Z.1.mat) e)
  have value (U : NearIn Λ) : gaussianWeight r ((point U).1 + -ofMat 1) = gaussianWeight r (ofMat (U.1 - 1)) := by
    rw [ofMat_sub, sub_eq_add_neg]
  set T := {Z : MS n | 0.9 ≤ ‖Z.mat‖}
  rw [← inj.tsum_eq]
  · refine ((all.indicator {Z | Z.1 + -ofMat 1 ∈ Tᶜ}).comp_injective inj).tsum_le_tsum (fun U => ?_)
      ((all.comp_injective inj).congr value)
    exact (Set.indicator_le_self' (fun _ _ => (gaussianWeight_pos ..).le) _).trans_eq (value U)
  · intro Z hZ
    have near : ¬0.9 ≤ ‖(Z.1 + -ofMat 1).mat‖ := Set.mem_of_indicator_ne_zero (s := Tᶜ) hZ
    exact ⟨⟨Z.1.mat, Z.2, by rw [sub_eq_add_neg]; exact (not_le.1 near).le⟩, rfl⟩

private theorem tsum_nearIn_le {Λ : Submodule ℤ (MS n)} (h : IsDiscreteLattice Λ) {r : ℝ} (hr : 0 < r) :
    ∑' U : NearIn Λ, gaussianWeight r (ofMat (U.1 - 1)) ≤ rhoCoset r Λ (-ofMat 1) := by
  let point (U : NearIn Λ) : Λ := ⟨ofMat U, U.2.1⟩
  have inj : point.Injective := fun U V e => Subtype.ext (congrArg (fun Z : Λ => Z.1.mat) e)
  refine le_of_eq_of_le (tsum_congr fun U => ?_)
    (tsum_comp_le_tsum_of_inj (summable_rho h hr (-ofMat 1)) (fun _ => (gaussianWeight_pos ..).le) inj)
  rw [ofMat_sub, sub_eq_add_neg]
  rfl

section
variable (hn : nZero ≤ n) {Λ : Submodule ℤ (MS n)} (h : IsDiscreteLattice Λ) (rank : latticeRank Λ = n ^ 2)
  (span : linearSpan Λ = ⊤) (flat : gaussianMass 1 ((dual ((rW n)⁻¹ • Λ) : Set (MS n)) \ {0}) ≤ 10⁻¹ ^ 3)
include hn h rank span flat

omit rank in
/-- The masses of `𝒩 = r⁻¹ Λ` and its translates lie in `[0.999, 1.001] / det 𝒩`; here in the scale of `Λ`. -/
private theorem mass_mem (c : MS n) : rhoCoset (rW n) Λ c ∈
    Set.Icc (rW n ^ latticeRank Λ / covolume Λ * 0.999) (rW n ^ latticeRank Λ / covolume Λ * 1.001) := by
  have hr := rW_pos (one_le_of_large hn)
  rw [gaussianMass_dual_inv_smul hr, one_div] at flat
  convert rhoCoset_mem h hr (span ▸ mem_top : c ∈ linearSpan Λ) flat using 2 <;> norm_num

/-- The product of `det Hom(Y, Γ)` and the inner sum is at least `0.998`. -/
theorem le_covol_mul_tsum : 0.998 ≤ covolume Λ * ∑' U : NearIn Λ, phi U.1 := by
  have hr := rW_pos (one_le_of_large hn)
  have large := large_real hn
  have shifted := (mass_mem hn h span flat (-ofMat 1)).1
  have centered := (rhoCoset_zero (rW n) Λ).ge.trans (mass_mem hn h span flat 0).2
  let T := {Z : MS n | 0.9 ≤ ‖Z.mat‖}
  have far : ∑' Z : Λ, T.indicator (gaussianWeight (rW n)) (Z.1 + -ofMat 1) ≤
      exp (-(50 * n)) * gaussianMass (rW n) (Λ : Set (MS n)) :=
    (mass_opNorm_le hr (by norm_num) h _).trans
      (mul_le_mul_of_nonneg_right (opTail_le_exp (by logs [rW])) (by positivity))
  have split : rhoCoset (rW n) Λ (-ofMat 1) = ∑' Z : Λ, T.indicator (gaussianWeight (rW n)) (Z.1 + -ofMat 1) +
      ∑' Z : Λ, Tᶜ.indicator (gaussianWeight (rW n)) (Z.1 + -ofMat 1) := by
    rw [← (summable_indicator_gaussianWeight h hr _ _).tsum_add (summable_indicator_gaussianWeight h hr _ _)]
    exact tsum_congr fun y => (Set.indicator_self_add_compl_apply ..).symm
  have inside : rW n ^ latticeRank Λ / covolume Λ * 0.998 ≤ ∑' U : NearIn Λ,
      gaussianWeight (rW n) (ofMat (U.1 - 1)) := by
    grw [centered, exp_le_of_large hn (x := -(50 * n)) (by linarith)] at far
    refine le_trans (?_ : _ ≤ ∑' Z : Λ, Tᶜ.indicator (gaussianWeight (rW n)) (Z.1 + -ofMat 1))
      (tsum_le_tsum_nearIn h hr)
    linarith [(by positivity : 0 < rW n ^ latticeRank Λ / covolume Λ)]
  simp only [phi, tsum_mul_left]
  calc (0.998 : ℝ) = covolume Λ * ((rW n)⁻¹ ^ n ^ 2 * (rW n ^ latticeRank Λ / covolume Λ * 0.998)) := by
        rw [rank, inv_pow]
        field_simp
    _ ≤ _ := by gcongr

/-- This product is at most `1.001`. -/
theorem covol_mul_tsum_le : covolume Λ * ∑' U : NearIn Λ, phi U.1 ≤ 1.001 := by
  have hr := rW_pos (one_le_of_large hn)
  simp only [phi, tsum_mul_left]
  grw [tsum_nearIn_le h hr, (mass_mem hn h span flat _).2, rank, inv_pow]
  exact le_of_eq (by field_simp)

end

/-- PAPER. P02 Section 12.2, «The query procedure»: by (13.1), `σ⁻¹ M ⊗ S⁻¹ ℒ` is the lattice of the matrices that map
`S ℒ^*` into `σ⁻¹ M`. -/
theorem homLat_scale {H : IMat n} (hH : H.det ≠ 0) (M : Submodule ℤ (Vec (Fin n))) :
    homLat (yLat H) (σ⁻¹ • M) = σ⁻¹ • latTensor M ((dilation n : ℝ)⁻¹ • latI H) := by
  rw [homLat_eq_latTensor (full_yLat hH), dual_yLat hH, latTensor, tensorBy_smul_left]

theorem ProbeInput.isLat_homLat (h : ProbeInput B s σ) (hH : Eligible H) :
    IsDiscreteLattice (homLat (yLat H) (σ⁻¹ • Common.latticeOf B)) :=
  (homLat_eq (full_yLat hH.hnf.det_ne_zero) ((full_ratLat h.det_ne).smul (inv_ne_zero h.sigma_pos.ne'))).2.1

/-- The nonzero points of the dual of `𝒩 = r⁻¹ Hom(Y, Γ)` have mass at most `10⁻³`. -/
theorem ProbeInput.flat_homLat (h : ProbeInput B s σ) (hH : Eligible H)
    (le : smoothingParameter (10⁻¹ ^ 3) (latTensor (Common.latticeOf B) ((dilation n : ℝ)⁻¹ • latI H)) ≤
    rW n * σ / √2) :
    gaussianMass 1 ((dual ((rW n)⁻¹ • homLat (yLat H) (σ⁻¹ • Common.latticeOf B)) : Set (MS n)) \ {0}) ≤ 10⁻¹ ^ 3 := by
  have full := full_ratLat h.det_ne
  have hY := full_yLat hH.hnf.det_ne_zero
  rw [homLat_eq_latTensor hY, latTensor, tensorBy_smul_left, smul_smul, ← mul_inv]
  exact (gaussianMass_subset_mono_width ((isLat_latTensor full.isLattice hY.dual.isLattice).1.smul _).isLat_dual one_pos
    (one_le_sqrt.2 one_le_two) Set.sdiff_subset).trans ((smoothing_le_iff h.one_le full.isLattice
      (full.ne_bot_fin h.one_le) hY h.sigma_pos (by norm_num)).1 (dual_yLat hH.hnf.det_ne_zero ▸ le))

/-- Theorem 14.4 as a statement on weights `ϖ`. -/
theorem exists_weight (h : ProbeInput B s σ) (hH : Eligible H) :
    ∃ κ, κ = cW n / 4 * (WnZ n).real H * covolume (homLat (yLat H) (σ⁻¹ • Common.latticeOf B)) ∧ 0 < κ ∧
      ∀ U : NearIn (homLat (yLat H) (σ⁻¹ • Common.latticeOf B)),
        |reach B s σ H (σ • U.1) / κ / phi U.1 - 1| ≤ 2⁻¹ ^ (9 * n) := by
  have vol := (h.isLat_homLat hH).covol_pos
  have weight : 0 < (WnZ n).real H := PMF.real_pos ((mem_support_WnZ h.one_le).2 ⟨hH.hnf, hH.range⟩)
  have const := cW_pos h.one_le
  refine ⟨_, rfl, by positivity, fun ⟨U, hU⟩ => ?_⟩
  obtain ⟨θ, small, law⟩ := reach_eq h hH hU.1 hU.2
  rw [law]
  convert small using 2
  generalize covolume (homLat (yLat H) (σ⁻¹ • Common.latticeOf B)) = c at vol
  field

/-- The product of `det Hom(Y, Γ)` and the inner sum. -/
noncomputable abbrev innerMass (B : QMat n) (σ : ℝ) (H : IMat n) : ℝ :=
  covolume (homLat (yLat H) (σ⁻¹ • Common.latticeOf B)) * ∑' U : NearIn (homLat (yLat H) (σ⁻¹ • Common.latticeOf B)),
    phi U.1

theorem le_innerMass (h : ProbeInput B s σ) (hH : Eligible H)
    (le : smoothingParameter (10⁻¹ ^ 3) (latTensor (Common.latticeOf B) ((dilation n : ℝ)⁻¹ • latI H)) ≤
    rW n * σ / √2) :
    0.998 ≤ innerMass B σ H :=
  have ⟨_, lattice, rank, span, _⟩ :=
    homLat_eq (full_yLat hH.hnf.det_ne_zero) ((full_ratLat h.det_ne).smul (inv_ne_zero h.sigma_pos.ne'))
  le_covol_mul_tsum h.large lattice rank span (h.flat_homLat hH le)

/-- The factors in part (a), as `c_𝒲/4 ≥ 0.1725`. -/
private theorem le_factor (hn : nZero ≤ n) : 0.17 ≤ (1 - 2⁻¹ ^ (9 * n)) * (cW n / 4) * 0.998 := by
  have tiny : (2⁻¹ : ℝ) ^ (9 * n) ≤ 10⁻¹ ^ 30 := inv_pow_le_of_large hn (by omega)
  have quarter : 0.1725 ≤ cW n / 4 := by linarith [(cW_mem hn).2.1]
  grw [tiny, ← quarter]
  all_goals norm_num

/-- A lower bound for the probability that step 5 is reached with the query `ℒ`. -/
private theorem mul_le_pr_query (h : ProbeInput B s σ) (hH : Eligible H) :
    (1 - 2⁻¹ ^ (9 * n)) * (cW n / 4) * ((WnZ n).real H * innerMass B σ H) ≤
      ((noiseLaw n s σ).bind (toQuery (exact n) B s)).prob {o | ∃ U, o = some (H, U)} := by
  have hσ := h.sigma_pos
  obtain ⟨κ, eκ, hκ, weight⟩ := exists_weight h hH
  unfold innerMass
  set Λ := homLat (yLat H) (σ⁻¹ • Common.latticeOf B)
  have disjoint :
      Pairwise (Function.onFun Disjoint fun U : NearIn Λ => {o | ∃ V, o = some (H, V) ∧ matR V = σ • U.1}) :=
    fun U U' ne => Set.disjoint_left.2 <| by
      rintro _ ⟨V, rfl, e⟩ ⟨_, ⟨⟩, e'⟩
      exact ne (Subtype.ext (smul_right_injective _ hσ.ne' (e.symm.trans e')))
  have factor : (0 : ℝ) ≤ 1 - 2⁻¹ ^ (9 * n) := sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
  have each (U : NearIn Λ) : (1 - 2⁻¹ ^ (9 * n)) * κ * phi U.1 ≤ reach B s σ H (σ • U.1) := by
    rw [← le_div_iff₀ (phi_pos h.one_le _), ← le_div_iff₀ hκ, div_right_comm]
    linarith [neg_le_of_abs_le (weight U)]
  calc _ = ∑' U : NearIn Λ, (1 - 2⁻¹ ^ (9 * n)) * κ * phi U.1 := by
        rw [tsum_mul_left, eκ]
        ring
    _ ≤ _ := by
        rw [← PMF.ex_indicator_one]
        exact PMF.tsum_le_ex _ disjoint (fun _ => zero_le_one) (Set.indicator_one_mem_Icc _)
          (by rintro U _ ⟨V, rfl, -⟩; simp)
          fun U => ⟨by positivity, (each U).trans_eq (mul_one _).symm⟩

theorem le_pr_query (h : ProbeInput B s σ) (hH : Eligible H)
    (le : smoothingParameter (10⁻¹ ^ 3) (latTensor (Common.latticeOf B) ((dilation n : ℝ)⁻¹ • latI H)) ≤
    rW n * σ / √2) :
    0.17 * (WnZ n).real H ≤ ((noiseLaw n s σ).bind (toQuery (exact n) B s)).prob {o | ∃ U, o = some (H, U)} := by
  have weight := (WnZ n).real_nonneg H
  have const := cW_pos h.one_le
  have factor : (0 : ℝ) ≤ 1 - 2⁻¹ ^ (9 * n) := sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
  grw [← mul_le_pr_query h hH, ← le_innerMass h hH le, le_factor h.large]
  exact le_of_eq (by ring)

/-- PAPER. P02 Proposition 14.7 (a). -/
theorem le_fIn (h : ProbeInput B s σ) (hE : ∀ H ∈ E, Eligible H)
    (le : etaOn (10⁻¹ ^ 3) (Common.latticeOf B) E ≤ rW n * σ / √2) :
    0.17 * ∑' H : E, (WnZ n).real H * pValid valid H ≤ fIn valid B s E σ := by
  rw [etaOn_le_iff hE (by positivity)] at le
  let event (H : E) : Set (Run n) := {r | ∃ U o, r.2 = some (H.1, U, o) ∧ (r.1, U) ∈ Set.univ ∧ o ≠ none}
  have disjoint : Pairwise (Function.onFun Disjoint event) := fun H H' ne => Set.disjoint_left.2 <| by
    rintro r ⟨_, _, e, -⟩ ⟨_, _, e', -⟩
    exact ne (Subtype.ext (congrArg Prod.fst (Option.some.inj (e.symm.trans e'))))
  have inside (H : E) (r) (hr : r ∈ event H) : r.In E := by
    obtain ⟨U, _ | u, e, -, ne⟩ := hr
    exacts [(ne rfl).elim, ⟨H, U, u, e, H.2⟩]
  have := ((finite_eligible n).subset hE).to_subtype
  have const := cW_pos h.one_le
  have factor : (0 : ℝ) ≤ 1 - 2⁻¹ ^ (9 * n) := sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
  have weight (H : E) : 0 ≤ pValid valid H * (WnZ n).real H := mul_nonneg (pValid_mem _).1 (PMF.real_nonneg ..)
  have mass (H : E) : 0.998 ≤ innerMass B σ H := le_innerMass h (hE H H.2) (le H H.2)
  have each (H : E) : (1 - 2⁻¹ ^ (9 * n)) * (cW n / 4) * (pValid valid H * (WnZ n).real H * innerMass B σ H) ≤
      (probeLaw valid B s σ).prob (event H) := by
    have query := mul_le_pr_query h (hE H H.2)
    rw [PMF.pr_bind] at query
    rw [(pr_blind ..).2, pr_query]
    simp only [Set.mem_univ, and_true]
    exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right query (pValid_mem _).1)
  have display : (1 - 2⁻¹ ^ (9 * n)) * (cW n / 4) * ∑' H : E, pValid valid H * (WnZ n).real H * innerMass B σ H ≤
      fIn valid B s E σ := by
    rw [fIn, ← PMF.ex_indicator_one, ← tsum_mul_left]
    exact PMF.tsum_le_ex _ disjoint (fun _ => zero_le_one) (Set.indicator_one_mem_Icc _)
      (fun H r hr => by simp [inside H r hr]) fun H => ⟨mul_nonneg (by positivity)
        (mul_nonneg (weight H) (le_trans (by norm_num) (mass H))), (each H).trans_eq (mul_one _).symm⟩
  refine le_trans ?_ display
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine Summable.of_finite.tsum_le_tsum (fun H => ?_) .of_finite
  have := weight H
  grw [mul_comm (PMF.real ..), ← mass H, le_factor h.large]
  exact le_of_eq (by ring)

/-! ## Part (b) -/

/-- The probability of `ψ_ℰ = 1`, given `U₁`, as a function on the space of matrices; it does not depend on `σ`. -/
private theorem exists_given (valid : IMat n → PMF (Option (QVec n))) (B : QMat n) (s : ℚ) (E : Set (IMat n)) :
    ∃ Φ : MS n → ℝ, (∀ y, Φ y ∈ Set.Icc 0 1) ∧ ∀ U, pGiven valid B s E U = Φ (toMS U) := by
  refine ⟨toMS.extend (pGiven valid B s E) 0, fun y => ?_, fun U => (toMS_injective.extend_apply ..).symm⟩
  by_cases h : ∃ U : QMat n, toMS U = y
  · obtain ⟨U, rfl⟩ := h
    exact (toMS_injective.extend_apply ..).symm ▸ pGiven_mem U
  · simp [Function.extend_apply' _ _ _ h]

theorem continuousOn_gIn (hn : 1 ≤ n) (hs : 0 < s) (i j : Fin n) :
    ContinuousOn (fun σ => gIn valid B s E σ i j) (Set.Ioi 0) := by
  obtain ⟨Φ, h01, given⟩ := exists_given valid B s E
  refine (continuousOn_noise_ex hn hs (k := fun σ y => Φ y * score (σ⁻¹ • y.mat) i j)
    (fun y => continuousOn_const.mul (continuousOn_score y i j)) fun a ha => ?_).congr fun σ hσ => ?_
  · obtain ⟨g, mild, le⟩ := exists_mild_score (n := n) ha
    refine ⟨g, mild, fun σ hσ y => ?_⟩
    grw [abs_mul, abs_of_nonneg (h01 y).1, (h01 y).2, one_mul, abs_le_frob, le σ hσ]
  · simp only [← given]
    exact map_exMat_in (entryLinearMap ℝ ℝ i j) (hasEx_score hn hs hσ)

/-- PAPER. P02 Proposition 14.7 (b). -/
theorem deriv_fIn (hn : nZero ≤ n) (hB : B.det ≠ 0) (hs : 0 < s) :
    let I : Set ℝ := Set.Icc s (2 ^ (2 * n) * s)
    ContDiffOn ℝ 1 (fIn valid B s E) I ∧
      ∀ σ ∈ I, |σ * derivWithin (fIn valid B s E) I σ - (gIn valid B s E σ).trace| ≤ exp (-3 ^ n) := by
  intro I
  have one := one_le_of_large hn
  have input {σ} (hσ : σ ∈ I) : ProbeInput B s σ := ⟨hn, hB, hs, hσ.1, hσ.2⟩
  have unique : UniqueDiffOn ℝ I :=
    uniqueDiffOn_Icc (lt_mul_left (by positivity) (one_lt_pow₀ one_lt_two (by omega)))
  obtain ⟨Φ, h01, given⟩ := exists_given valid B s E
  obtain ⟨F', cont, h⟩ := hasDerivAt_noise_ex one hs h01
  simp only [← given, ← fIn_eq] at h
  have within {σ} (hσ : σ ∈ I) : derivWithin (fIn valid B s E) I σ = F' σ :=
    (h σ (input hσ).sigma_pos).1.hasDerivWithinAt.derivWithin (unique σ hσ)
  refine ⟨?_, fun σ hσ => ?_⟩
  · rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_derivWithin unique]
    exact ⟨fun σ hσ => (h σ (input hσ).sigma_pos).1.differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.2 ((cont.mono fun σ hσ => (input hσ).sigma_pos).congr fun σ => within)⟩
  · have trace :
        (gIn valid B s E σ).trace = (noiseLaw n s σ).expectation fun U => pGiven valid B s E U * (scoreAt σ U).trace :=
      map_exMat_in (traceLinearMap _ ℝ ℝ) (hasEx_score one hs (input hσ).sigma_pos)
    have formula : σ * derivWithin (fIn valid B s E) I σ =
        (gIn valid B s E σ).trace - fIn valid B s E σ * (noiseLaw n s σ).expectation fun U => (scoreAt σ U).trace := by
      rw [within hσ, (h σ (input hσ).sigma_pos).2, trace]
    grw [formula, sub_sub_cancel_left, abs_neg, abs_mul, fIn, PMF.abs_pr_le_one, one_mul, (ex_score (input hσ)).2.2.2]

/-! ## The events `𝒢` and `𝒢'` -/

/-- The matrices `U ∈ Hom(Y, Γ)` that lie in `𝒦°` for a coset `𝒦` as in Lemma 14.6 (the event `𝒢'`). -/
@[expose] def goodSet (B : QMat n) (σ : ℝ) (M'' : Submodule ℤ (Vec (Fin n))) (H : IMat n) : Set (RMat n) :=
  {U | ofMat U ∈ homLat (yLat H) (σ⁻¹ • Common.latticeOf B) ∧ CosetOk M'' U ∧ ‖U - 1‖ ≤ 0.9}

/-- The event `𝒢'`. -/
@[expose] def Run.OnCoset (r : Run n) (B : QMat n) (σ : ℝ) (M'' : Submodule ℤ (Vec (Fin n))) : Prop :=
  ∃ H U o, r.2 = some (H, U, o) ∧ σ⁻¹ • matR U ∈ goodSet B σ M'' H

theorem smul_mem_homLat {Y Γ : Submodule ℤ (Vec (Fin n))} {Z : MS n} (h : Z ∈ homLat Y Γ) :
    σ⁻¹ • Z ∈ homLat Y (σ⁻¹ • Γ) := fun y hy =>
  ⟨_, h y hy, (evalAt.map_smul₂ _ Z y).symm⟩

theorem finite_goodSet (h : ProbeInput B s σ) (hH : Eligible H) : (goodSet B σ M'' H).Finite :=
  (finite_nearIn (h.isLat_homLat hH)).subset fun _ hU => ⟨hU.1, hU.2.2⟩

/-- If step 5 is reached and `𝒢` occurs, then `‖U - Id‖ ≤ 1/2` and `𝒢'` occurs. -/
theorem Good.mem_goodSet (h : ProbeInput B s σ) {r : Run n} (hr : r ∈ (probeLaw valid B s σ).support)
    (good : Good s σ r) {U u} (e : r.2 = some (H, U, u)) : frob (σ⁻¹ • matR U - σ⁻¹ • matR r.1) ≤ n * 2⁻¹ ^ (9 * n) ∧
      ‖σ⁻¹ • matR U - 1‖ ≤ 1 / 2 ∧ σ⁻¹ • matR U ∈ goodSet B σ M'' H := by
  have hσ := h.sigma_pos
  have first : ‖σ⁻¹ • matR r.1 - 1‖ ≤ 0.4 := good.1
  have second : frob (matR U - matR r.1) ≤ n * sZero n s := good.2 U (by rw [e]; rfl)
  have close : frob (σ⁻¹ • matR U - σ⁻¹ • matR r.1) ≤ n * 2⁻¹ ^ (9 * n) := by
    grw [← smul_sub, frob_smul, abs_of_pos (inv_pos.2 hσ), second, h.sZero_le]
    exact le_of_eq (by field_simp)
  have small : 10 * n * (2 : ℝ)⁻¹ ^ (9 * n) ≤ 1 := by logs
  have near : ‖σ⁻¹ • matR U - 1‖ ≤ 1 / 2 := by
    grw [← sub_add_sub_cancel _ (σ⁻¹ • matR r.1), norm_add_le, l2_opNorm_le_frob, close, first]
    linarith
  have hom : ofMat (σ⁻¹ • matR U) ∈ homLat (yLat H) (σ⁻¹ • Common.latticeOf B) := by
    rw [ofMat_smul]
    exact smul_mem_homLat ((course_support h.one_le h.det_ne h.pos hr).2 _ e).1.mem
  have ok : CosetOk M'' (σ⁻¹ • matR U) :=
    cosetOk_iff.2 fun y => by grw [norm_starProjection_apply_le, norm_lin_le, near]
  exact ⟨close, near, hom, ok, near.trans (by norm_num)⟩

/-- The probability that `ψ_ℰ = 1` and `𝒢'` does not occur is at most `e^(-20n)`. -/
private theorem pr_not_onCoset (h : ProbeInput B s σ) :
    (probeLaw valid B s σ).prob {r | r.In E ∧ ¬r.OnCoset B σ M''} ≤ exp (-20 * n) := by
  refine (PMF.pr_le_of_support ?_).trans (pr_not_good (valid := valid) h)
  rintro r hr ⟨⟨H, U, u, e, -⟩, off⟩ good
  exact off ⟨H, U, _, e, (good.mem_goodSet h hr e).2.2⟩

/-- The first claim of part (d): if `ψ = 1` and `𝒢` occurs, then `‖w̄‖ ≤ 1.5 σ ‖y‖ ≤ 2 g σ`. -/
private theorem pr_long_le (h : ProbeInput B s σ) (hg : 0 < g) (hv : ValidOk g valid) :
    (probeLaw valid B s σ).prob {r | ∃ w, r.vec = some w ∧ 2 * g * σ < ‖toSpace w‖} ≤ exp (-20 * n) := by
  refine (PMF.pr_le_of_support ?_).trans (pr_not_good (valid := valid) h)
  rintro r hr ⟨w, hw, long⟩ good
  obtain ⟨⟨H, U, o⟩, e, hw⟩ := Option.bind_eq_some_iff.1 hw
  obtain ⟨u, rfl, rfl⟩ := Option.map_eq_some_iff.1 hw
  have hσ := h.sigma_pos
  obtain ⟨reached, answer⟩ := (course_support h.one_le h.det_ne h.pos hr).2 _ e
  obtain ⟨-, -, inner, outer⟩ := (hv H reached.eligible _ answer u rfl).short hg h.large reached.eligible
  obtain ⟨-, near, -⟩ := good.mem_goodSet (M'' := ⊥) h hr e
  have image : toSpace ((dilation n : ℚ) • U *ᵥ u) = σ • lin (σ⁻¹ • matR U) (toSpace ((dilation n : ℚ) • u)) := by
    rw [← mulVec_smul, vecR_mulVec, lin, lin, toEuclideanLin.map_smul, LinearMap.smul_apply, smul_inv_smul₀ hσ.ne']
  have short : ‖toSpace ((dilation n : ℚ) • U *ᵥ u)‖ ≤ 1.5 * σ * ‖toSpace ((dilation n : ℚ) • u)‖ := by
    grw [image, norm_smul, norm_of_nonneg hσ.le, norm_lin_le, norm_le_of_near_one near]
    exact le_of_eq (by ring)
  nlinarith [mul_le_mul_of_nonneg_left (inner.trans outer) hσ.le, mul_pos hg hσ]

/-! ## Summation over the cosets `𝒦` -/

section
variable (h : ProbeInput B s σ) (hH : Eligible H) (sub : M'' ≤ Common.latticeOf B)
include h hH sub

/-- The coset of `U₀` lies in `Hom(Y, Γ)`, and the hypothesis of Lemma 14.6 does not depend on its member. -/
theorem cosetOf_subset {U₀ U : RMat n} (h₀ : U₀ ∈ goodSet B σ M'' H) (hU : U ∈ cosetOf σ M'' (yLat H) U₀) :
    ofMat U ∈ homLat (yLat H) (σ⁻¹ • Common.latticeOf B) ∧ CosetOk M'' U := by
  obtain ⟨Z, hZ, e⟩ := hU
  have dual := (full_yLat hH.hnf.det_ne_zero).dual
  have shift : ofMat U = ofMat U₀ + σ⁻¹ • Z := by
    rw [← sub_eq_iff_eq_add', ← ofMat_sub, ← e]
    rfl
  have along : Z ∈ subTensor (linearSpan M'') (Fin n) :=
    (isLat_latTensor ((full_ratLat h.det_ne).isLattice.mono sub) dual.isLattice).2.2 dual.top ▸ subset_span hZ
  refine ⟨shift ▸ add_mem h₀.1 (smul_mem_homLat (latTensor_le_homLat sub hZ)), cosetOk_iff.2 fun y => ?_⟩
  have split : lin (U - 1) y = lin (U₀ - 1) y + σ⁻¹ • evalAt Z y := by
    rw [← evalAt_ofMat, ← evalAt_ofMat, ← LinearMap.map_smul₂, ← LinearMap.map_add₂, ofMat_sub, ofMat_sub, shift,
      add_sub_right_comm]
  rw [split, map_add, starProjection_orthogonal_apply_eq_zero (smul_mem _ _ (evalAt_mem along y)), add_zero]
  exact cosetOk_iff.1 h₀.2.1 y

theorem cosetNear_subset {U₀ : RMat n} (h₀ : U₀ ∈ goodSet B σ M'' H) :
    cosetNear σ M'' (yLat H) U₀ ⊆ goodSet B σ M'' H := fun _ hU =>
  ⟨(cosetOf_subset h hH sub h₀ hU.1).1, (cosetOf_subset h hH sub h₀ hU.1).2, hU.2⟩

/-- Summation over the cosets. -/
theorem tsum_goodSet_le {a b : RMat n → ℝ} (le : ∀ U₀ ∈ goodSet B σ M'' H,
    ∑' U : cosetNear σ M'' (yLat H) U₀, a U ≤ ∑' U : cosetNear σ M'' (yLat H) U₀, b U) :
    ∑' U : goodSet B σ M'' H, a U ≤ ∑' U : goodSet B σ M'' H, b U := by
  classical
  obtain ⟨T, hT⟩ := (finite_goodSet (M'' := M'') h hH).exists_finset_coe
  let coset (U : RMat n) := (σ⁻¹ • latTensor M'' (dual (yLat H))).mkQ (ofMat U)
  have fiber (U₀) (h₀ : U₀ ∈ goodSet B σ M'' H) : cosetNear σ M'' (yLat H) U₀ = (T.filter (coset · = coset U₀) :) := by
    ext U
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, ← Finset.mem_coe, hT, coset, mkQ_apply, Submodule.Quotient.eq,
      ← ofMat_sub]
    exact ⟨fun hU => ⟨cosetNear_subset h hH sub h₀ hU, hU.1⟩, fun hU => ⟨hU.2, hU.1.2.2⟩⟩
  rw [← hT, Finset.tsum_subtype', Finset.tsum_subtype',
    ← Finset.sum_fiberwise_of_maps_to (f := a) fun U hU => Finset.mem_image_of_mem coset hU,
    ← Finset.sum_fiberwise_of_maps_to (f := b) fun U hU => Finset.mem_image_of_mem coset hU]
  refine Finset.sum_le_sum (Finset.forall_mem_image.2 fun U₀ h₀ => ?_)
  have h₀ : U₀ ∈ goodSet B σ M'' H := hT ▸ h₀
  have bound := le U₀ h₀
  rwa [fiber U₀ h₀, Finset.tsum_subtype', Finset.tsum_subtype'] at bound

variable (h0 : M'' ≠ ⊥) (he : 0 < e) (he' : e ≤ 10⁻¹ ^ 3)
  (le : smoothingParameter e (latTensor M'' ((dilation n : ℝ)⁻¹ • latI H)) ≤ rW n * σ / √2)
include h0 he he' le

theorem cosetInput {U₀ : RMat n} (h₀ : U₀ ∈ goodSet B σ M'' H) :
    CosetInput (Common.latticeOf B) M'' (yLat H) σ e U₀ where
  large := h.large
  whole := full_ratLat h.det_ne
  full := full_yLat hH.hnf.det_ne_zero
  sub := sub
  ne_bot := h0
  pos := h.sigma_pos
  error_pos := he
  error_le := he'
  smooth := dual_yLat hH.hnf.det_ne_zero ▸ le
  hom _ hU := (cosetOf_subset h hH sub h₀ hU).1
  ok := h₀.2.1

theorem tsum_avoid_le {V' : Submodule ℝ (Vec (Fin n))} (hV : ¬∀ x ∈ M'', x ∈ V') {y : Vec (Fin n)} (hy : y ≠ 0) :
    ∑' U : goodSet B σ M'' H, reach B s σ H (σ • U.1) * {U | lin U y ∈ V'}.indicator 1 U.1 ≤
      ∑' U : goodSet B σ M'' H, reach B s σ H (σ • U.1) * 0.73 := by
  obtain ⟨κ, -, hκ, weight⟩ := exists_weight h hH
  refine tsum_goodSet_le h hH sub (a := fun U => reach B s σ H (σ • U) * {U | lin U y ∈ V'}.indicator 1 U)
    (b := fun U => reach B s σ H (σ • U) * 0.73) fun U₀ h₀ => ?_
  have avoid := coset_avoid (cosetInput h hH sub h0 he he' le h₀) (w := fun U => reach B s σ H (σ • U) / κ)
    (fun U hU => weight ⟨U, (cosetNear_subset h hH sub h₀ hU).1, hU.2⟩) hV hy
  rw [tsum_div_const, ← mul_div_assoc, le_div_iff₀ hκ, ← tsum_mul_right, mul_comm 0.73, ← tsum_mul_right] at avoid
  refine le_trans (le_of_eq (tsum_congr fun U => ?_)) avoid
  by_cases hU : lin U.1 y ∈ V' <;> simp [hU, hκ.ne']

theorem tsum_score_le (mem : x ∈ linearSpan M'') (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) :
    ∑' U : goodSet B σ M'' H, reach B s σ H (σ • U.1) * ⟪lin (score U.1)ᵀ x, v⟫_ℝ ≤
      ∑' U : goodSet B σ M'' H, reach B s σ H (σ • U.1) * (110 * n * e + exp (-5 * n)) := by
  obtain ⟨κ, -, hκ, weight⟩ := exists_weight h hH
  refine tsum_goodSet_le h hH sub (a := fun U => reach B s σ H (σ • U) * ⟪lin (score U)ᵀ x, v⟫_ℝ)
    (b := fun U => reach B s σ H (σ • U) * (110 * n * e + exp (-5 * n))) fun U₀ h₀ => ?_
  have input := cosetInput h hH sub h0 he he' le h₀
  have := input.finite_cosetNear.fintype
  have score := coset_score input (w := fun U => reach B s σ H (σ • U) / κ)
    (fun U hU => weight ⟨U, (cosetNear_subset h hH sub h₀ hU).1, hU.2⟩) mem hx
  have bound := (real_inner_le_norm _ v).trans (mul_le_mul_of_nonneg_right score (norm_nonneg v))
  rw [hv, mul_one, tsum_div_const, ← mul_div_assoc, le_div_iff₀ hκ, mul_comm (_ + _), ← tsum_mul_right] at bound
  refine le_trans (le_of_eq ?_) bound
  simp only [tsum_fintype, sum_inner, real_inner_smul_left, Finset.sum_mul]
  exact Finset.sum_congr rfl fun U _ => by field_simp

end

/-! ## Conditioning on the query and the answer -/

open Classical in
/-- The function `ψ_ℰ 1_𝒢' a(ℒ, U, u)` of a run. -/
@[expose] noncomputable def onGood (B : QMat n) (σ : ℝ) (M'' : Submodule ℤ (Vec (Fin n))) (E : Set (IMat n))
    (a : IMat n → RMat n → QVec n → ℝ) (r : Run n) : ℝ :=
  r.2.elim 0 fun q => q.2.2.elim 0 fun u =>
    if q.1 ∈ E ∧ σ⁻¹ • matR q.2.1 ∈ goodSet B σ M'' q.1 then a q.1 (σ⁻¹ • matR q.2.1) u else 0

section
variable {a : IMat n → RMat n → QVec n → ℝ} {C : ℝ}

theorem onGood_mem {c : ℝ} (zero : 0 ∈ Set.Icc c C) (ha : ∀ H, ∀ U ∈ goodSet B σ M'' H, ∀ u, a H U u ∈ Set.Icc c C)
    (r : Run n) : onGood B σ M'' E a r ∈ Set.Icc c C := by
  rcases r with ⟨_, _ | ⟨H, U, _ | u⟩⟩ <;> simp only [onGood, Option.elim, zero]
  split_ifs with good
  exacts [ha _ _ good.2 _, zero]

private theorem bdd_elim (hC : 0 ≤ C) {f : QVec n → ℝ} (hf : ∀ u, f u ∈ Set.Icc (-C) C) :
    PMF.Bdd fun o : Option (QVec n) => o.elim 0 f :=
  .of_mem_Icc (c := -C) (d := C) fun | none => by simpa | some u => hf u

theorem onGood_of_not {r : Run n} (hr : ¬(r.In E ∧ r.OnCoset B σ M'')) : onGood B σ M'' E a r = 0 := by
  rcases r with ⟨_, _ | ⟨H, U, _ | u⟩⟩ <;> simp only [onGood, Option.elim]
  exact ite_eq_right fun good => hr ⟨⟨H, U, u, rfl, good.1⟩, H, U, _, rfl, good.2⟩

theorem onGood_eq {r : Run n} {U u} (e : r.2 = some (H, U, some u)) (hH : H ∈ E)
    (good : σ⁻¹ • matR U ∈ goodSet B σ M'' H) : onGood B σ M'' E a r = a H (σ⁻¹ • matR U) u := by
  simp only [onGood, e, Option.elim]
  exact ite_eq_left ⟨hH, good⟩

/-- The event `ψ_ℰ = 1`, `𝒢'` is split according to the query and `Ũ`. -/
private theorem onGood_eq_sum (hσ : 0 < σ) [Fintype E] [∀ H : E, Fintype (goodSet B σ M'' H)] (r : Run n) :
    onGood B σ M'' E a r = ∑ H : E, ∑ U : goodSet B σ M'' H,
      atQuery H {x | matR x.2 = σ • U.1} (·.elim 0 (a H U)) r := by
  classical
  obtain ⟨U₁, _ | ⟨H, V, o⟩⟩ := r
  · simp [onGood, atQuery]
  have mem (H' : IMat n) (U : RMat n) : H = H' ∧ matR V = σ • U ↔ H' = H ∧ U = σ⁻¹ • matR V := by
    simp [eq_inv_smul_iff₀ hσ.ne', eq_comm]
  simp only [atQuery, Option.elim_some, Set.mem_ofPred_eq, mem]
  simp only [ite_and]
  by_cases good : H ∈ E ∧ σ⁻¹ • matR V ∈ goodSet B σ M'' H
  · rw [Finset.sum_eq_single_of_mem ⟨H, good.1⟩ (Finset.mem_univ _) fun H' _ ne => by simp [Subtype.coe_ne_coe.2 ne],
      Finset.sum_eq_single_of_mem ⟨_, good.2⟩ (Finset.mem_univ _) fun U _ ne => by simp [Subtype.coe_ne_coe.2 ne]]
    cases o <;> simp [onGood, good]
  · rw [Finset.sum_eq_zero fun H' _ => Finset.sum_eq_zero fun U _ => ?_]
    · cases o <;> simp only [onGood, Option.elim, good, ite_false]
    · split_ifs with same scaled
      exacts [(good (same ▸ ⟨H'.2, scaled ▸ U.2⟩)).elim, rfl, rfl]

variable (h : ProbeInput B s σ) (hE : ∀ H ∈ E, Eligible H)
include h hE

/-- Conditioning on the query, the event `ψ = 1` and the vector `y`, by (14.3). -/
theorem ex_onGood (hC : 0 ≤ C) (ha : ∀ H, ∀ U ∈ goodSet B σ M'' H, ∀ u, a H U u ∈ Set.Icc (-C) C) :
    (probeLaw valid B s σ).expectation (onGood B σ M'' E a) = ∑' H : E, (valid H).expectation fun o =>
      o.elim 0 fun u => ∑' U : goodSet B σ M'' H, reach B s σ H (σ • U.1) * a H U u := by
  have := ((finite_eligible n).subset hE).fintype
  have (H : E) := (finite_goodSet (M'' := M'') h (hE H H.2)).fintype
  have bounded (H : E) (U : goodSet B σ M'' H) := bdd_elim hC (ha _ _ U.2)
  have reached (H : IMat n) (V : RMat n) : (probeLaw valid B s σ).prob
      {r | ∃ U o, r.2 = some (H, U, o) ∧ (r.1, U) ∈ {x : QMat n × QMat n | matR x.2 = V}} = reach B s σ H V := by
    rw [pr_query, reach, PMF.pr_bind]
    rfl
  simp only [funext (onGood_eq_sum h.sigma_pos), tsum_fintype]
  rw [PMF.HasEx.ex_sum fun H _ => (PMF.Bdd.sum fun U _ => bdd_atQuery (bounded H U)).hasEx]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [PMF.HasEx.ex_sum fun U _ => (bdd_atQuery (bounded H U)).hasEx]
  simp only [ex_blind (bounded H _), reached, ← PMF.ex_const_mul]
  rw [← PMF.HasEx.ex_sum fun U _ => ((PMF.Bdd.const _).mul (bounded H U)).hasEx]
  exact PMF.ex_congr (by rintro (_ | u) - <;> simp)

theorem ex_onGood_le (hC : 0 ≤ C) (hβ : 0 ≤ β) (ha : ∀ H, ∀ U ∈ goodSet B σ M'' H, ∀ u, a H U u ∈ Set.Icc (-C) C)
    (le : ∀ H ∈ E, ∀ u, some u ∈ (valid H).support → ∑' U : goodSet B σ M'' H, reach B s σ H (σ • U.1) * a H U u ≤
      ∑' U : goodSet B σ M'' H, reach B s σ H (σ • U.1) * β) :
    (probeLaw valid B s σ).expectation (onGood B σ M'' E a) ≤
      β * (probeLaw valid B s σ).prob {r | r.In E ∧ r.OnCoset B σ M''} := by
  have := ((finite_eligible n).subset hE).to_subtype
  have const : ∀ H, ∀ U ∈ goodSet B σ M'' H, ∀ _ : QVec n, β ∈ Set.Icc (-β) β := fun _ _ _ _ => ⟨by linarith, le_rfl⟩
  have bounded {a : IMat n → RMat n → QVec n → ℝ} {C : ℝ} (hC : 0 ≤ C)
      (ha : ∀ H, ∀ U ∈ goodSet B σ M'' H, ∀ u, a H U u ∈ Set.Icc (-C) C) (H : E) :
      (valid H).HasEx fun o => o.elim 0 fun u => ∑' U : goodSet B σ M'' H, reach B s σ H (σ • U.1) * a H U u := by
    have := (finite_goodSet (M'' := M'') h (hE H H.2)).fintype
    convert (PMF.Bdd.sum (s := .univ) fun (U : goodSet B σ M'' H) _ =>
      (PMF.Bdd.const (reach B s σ H (σ • U.1))).mul (bdd_elim hC (ha _ _ U.2))).hasEx with o
    cases o <;> simp
  calc (probeLaw valid B s σ).expectation (onGood B σ M'' E a)
      ≤ (probeLaw valid B s σ).expectation (onGood B σ M'' E fun _ _ _ => β) := by
        rw [ex_onGood h hE hC ha, ex_onGood h hE hβ const]
        refine Summable.of_finite.tsum_le_tsum (fun H => ?_) .of_finite
        exact PMF.ex_le_ex (fun | none, _ => le_rfl | some u, hu => le H H.2 u hu) (bounded hC ha H)
          (bounded hβ const H)
    _ ≤ _ :=
        have range := onGood_mem (E := E) (by simpa) const
        PMF.ex_le_mul_pr (fun r _ _ => (range r).2) fun _ _ hr => (onGood_of_not hr).le

end

/-! ## Parts (d) and (c) -/

/-- The second claim of part (d): by Lemma 14.6 (a) on `𝒢'`; outside, by Lemma 14.2 (b). -/
private theorem pr_mem_le (h : ProbeInput B s σ) (hv : ValidOk g valid) (hE : ∀ H ∈ E, Eligible H)
    (sub : M'' ≤ Common.latticeOf B) (h0 : M'' ≠ ⊥) (le : etaOn (10⁻¹ ^ 3) M'' E ≤ rW n * σ / √2)
    {V' : Submodule ℝ (Vec (Fin n))} (hV : ¬∀ x ∈ M'', x ∈ V') :
    (probeLaw valid B s σ).prob {r | r.In E ∧ ∃ w, r.vec = some w ∧ toSpace w ∈ V'} ≤
      0.73 * fIn valid B s E σ + exp (-20 * n) := by
  rw [etaOn_le_iff hE (by positivity)] at le
  let a (_ : IMat n) (U : RMat n) (u : QVec n) : ℝ := {U | lin U (toSpace ((dilation n : ℚ) • u)) ∈ V'}.indicator 1 U
  have unit (H U u) : a H U u ∈ Set.Icc 0 1 := Set.indicator_one_mem_Icc ..
  have range := onGood_mem (B := B) (σ := σ) (M'' := M'') (E := E) (by simp) fun H U _ => unit H U
  have summed : (probeLaw valid B s σ).expectation (onGood B σ M'' E a) ≤
      0.73 * (probeLaw valid B s σ).prob {r | r.In E ∧ r.OnCoset B σ M''} := by
    refine ex_onGood_le h hE zero_le_one (by norm_num) (fun H U _ u => Set.Icc_subset_Icc_left (by simp) (unit H U u))
      fun H hH u hu => tsum_avoid_le h (hE H hH) sub h0 (by norm_num) le_rfl (le H hH) hV ?_
    rw [toSpace_smul]
    exact smul_ne_zero (by positivity) fun e =>
      (hv H (hE H hH) _ hu u rfl).2.1 (toSpace_injective (e.trans (map_zero toSpace).symm))
  have onEvent :
      (probeLaw valid B s σ).prob {r | (r.In E ∧ ∃ w, r.vec = some w ∧ toSpace w ∈ V') ∧ r.OnCoset B σ M''} ≤
      0.73 * (probeLaw valid B s σ).prob {r | r.In E ∧ r.OnCoset B σ M''} := by
    rw [← PMF.ex_indicator_one]
    refine (PMF.ex_le_ex (fun r _ => Set.indicator_apply_le' ?_ fun _ => (range r).1) (by bdd)
      (PMF.Bdd.of_mem_Icc range).hasEx).trans summed
    rintro ⟨⟨⟨H, U, u, e, hH⟩, w, hw, mem⟩, _, _, _, e', good⟩
    cases e.symm.trans e'
    simp only [Run.vec, e, Option.bind_some, Option.map_some, Option.some.injEq] at hw
    have image : lin (σ⁻¹ • matR U) (toSpace ((dilation n : ℚ) • u)) ∈ V' := by
      rw [lin, map_smul, LinearMap.smul_apply, ← vecR_mulVec, mulVec_smul, hw]
      exact smul_mem _ _ mem
    rw [onGood_eq e hH good]
    exact (Set.indicator_of_mem (s := {U | lin U (toSpace ((dilation n : ℚ) • u)) ∈ V'}) image (1 : RMat n → ℝ)).ge
  have part : (probeLaw valid B s σ).prob {r | r.In E ∧ r.OnCoset B σ M''} ≤ fIn valid B s E σ :=
    PMF.pr_mono _ fun _ => And.left
  grw [← part, ← onEvent, ← pr_not_onCoset (valid := valid) (E := E) (M'' := M'') h, ← PMF.pr_union_le]
  exact PMF.pr_mono _ fun r hr => (em (r.OnCoset B σ M'')).imp (⟨hr, ·⟩) (⟨hr.1, ·⟩)

/-- PAPER. P02 Proposition 14.7 (d). -/
theorem nondegenerate (h : ProbeInput B s σ) (hg : 0 < g) (hv : ValidOk g valid) (hE : ∀ H ∈ E, Eligible H)
    (sub : M'' ≤ Common.latticeOf B) (h0 : M'' ≠ ⊥) :
    (probeLaw valid B s σ).prob {r | ∃ w, r.vec = some w ∧ 2 * g * σ < ‖toSpace w‖} ≤ exp (-20 * n) ∧
    (etaOn (10⁻¹ ^ 3) M'' E ≤ rW n * σ / √2 → ∀ V' : Submodule ℝ (Vec (Fin n)), (¬∀ x ∈ M'', x ∈ V') →
      (probeLaw valid B s σ).prob {r | r.In E ∧ ∃ w, r.vec = some w ∧ toSpace w ∈ V'} ≤
        0.73 * fIn valid B s E σ + exp (-20 * n)) :=
  ⟨pr_long_le h hg hv, fun le _ => pr_mem_le h hv hE sub h0 le⟩

/-- The comparison of `Ξ(U)` with `Ξ₁`: `‖Ξ(U) - Ξ₁‖_F ≤ 2π/r² ‖U - U₁/σ‖_F (‖U‖ + ‖U₁/σ - Id‖)`; the variable `U₁`
stands for `U₁/σ`. -/
theorem frob_score_sub_le_mul (U U₁ : RMat n) :
    frob (score U - score U₁) ≤ 2 * π / rW n ^ 2 * (frob (U - U₁) * (‖U‖ + ‖U₁ - 1‖)) := by
  have e : score U - score U₁ = (2 * π / rW n ^ 2) • ((U * (U - U₁)ᵀ)ᵀ + (U₁ - 1) * (U - U₁)ᵀ) := by
    rw [score, score, sub_sub_sub_cancel_right, ← smul_sub, transpose_mul, transpose_transpose, transpose_sub]
    congr 1
    noncomm_ring
  grw [e, frob_smul, abs_of_nonneg (by positivity), frob_add_le, frob_transpose, frob_mul_le, frob_mul_le,
    frob_transpose]
  exact le_of_eq (by ring)

theorem scoreAt_eq_score (σ : ℝ) (U : QMat n) : scoreAt σ U = score (σ⁻¹ • matR U) := rfl

/-- `‖Ξ(U) - Ξ₁‖_F ≤ 2^(-8n)` on `𝒢`; again `U₁` stands for `U₁/σ`. -/
theorem frob_score_sub_le (hn : nZero ≤ n) {U U₁ : RMat n} (close : frob (U - U₁) ≤ n * 2⁻¹ ^ (9 * n))
    (near : ‖U - 1‖ ≤ 1 / 2) (near₁ : ‖U₁ - 1‖ ≤ 0.4) : frob (score U - score U₁) ≤ 2⁻¹ ^ (8 * n) := by
  grw [frob_score_sub_le_mul U U₁, close, norm_le_of_near_one near, near₁, rW_sq]
  logs [large_real hn]

/-- These errors and `e^(-5n)` add up to at most `e^(-4n)`. -/
private theorem errors_le (hn : nZero ≤ n) : exp (-5 * n : ℝ) + (2⁻¹ ^ (8 * n) + (1200 * n * exp (-20 * n : ℝ) +
    142 * n ^ 2 * exp (-10 * n : ℝ))) ≤ exp (-4 * n : ℝ) := by
  have large := large_real hn
  logs

section
variable (h : ProbeInput B s σ) (hx : ‖x‖ = 1) (hv : ‖v‖ = 1)
include h hx hv

/-- Outside `𝒢`: `E[ψ_ℰ (1 - 1_𝒢) Ξ₁]` has norm at most `e^(-10n) C n²` (`x`, `v` are any unit vectors), by the
Cauchy-Schwarz inequality and Lemma 14.2 (c). -/
private theorem abs_ex_not_good_le :
    |(probeLaw valid B s σ).expectation ({r | ¬Good s σ r}.indicator
      ({r : Run n | r.In E}.indicator fun r => ⟪lin (scoreAt σ r.1)ᵀ x, v⟫_ℝ))| ≤ 142 * n ^ 2 * exp (-10 * n) := by
  obtain ⟨summable, moment, -⟩ := ex_score h
  rw [← probeLaw_map_fst valid B, PMF.ex_map_eq] at moment
  refine abs_ex_indicator_le (hasEx_fst summable) (fun r _ => ?_) (by positivity) (by positivity) (moment.trans ?_)
    ((pr_not_good h).trans_eq ?_)
  · by_cases hr : r ∈ {r : Run n | r.In E}
    · grw [Set.indicator_of_mem hr, ← sq_abs, abs_inner_lin_le _ hx hv, l2_opNorm_le_frob]
    · simp [Set.indicator_of_notMem hr]
  · rw [cScore]
    push_cast
    nlinarith [pow_nonneg (n.cast_nonneg (α := ℝ)) 4]
  · rw [← exp_nat_mul]
    exact congrArg exp (by push_cast; ring)

/-- The comparison of `ψ_ℰ Ξ₁` with `ψ_ℰ 1_𝒢' Ξ(U)` on `𝒢`. -/
private theorem indicator_score_le {r : Run n} (hr : r ∈ (probeLaw valid B s σ).support) (good : Good s σ r) :
    {r : Run n | r.In E}.indicator (fun r => ⟪lin (scoreAt σ r.1)ᵀ x, v⟫_ℝ) r ≤
      onGood B σ M'' E (fun _ U _ => ⟪lin (score U)ᵀ x, v⟫_ℝ) r + 2⁻¹ ^ (8 * n) := by
  refine Set.indicator_apply_le' (fun ⟨H, U, u, e, hH⟩ => ?_) fun out => by
    rw [onGood_of_not (mt And.left out)]
    positivity
  obtain ⟨close, near, mem⟩ := good.mem_goodSet (M'' := M'') h hr e
  have diff :=
    (abs_inner_lin_le _ hx hv).trans ((l2_opNorm_le_frob _).trans (frob_score_sub_le h.large close near good.1))
  simp only [transpose_sub, map_sub, LinearMap.sub_apply, inner_sub_left] at diff
  rw [onGood_eq e hH mem, scoreAt_eq_score]
  linarith [neg_le_of_abs_le diff]

/-- The same in the mean; outside `𝒢` we have `‖1_𝒢' Ξ(U)‖ ≤ C n`. -/
private theorem ex_good_le
    (hasEx : (probeLaw valid B s σ).HasEx ({r : Run n | r.In E}.indicator fun r => ⟪lin (scoreAt σ r.1)ᵀ x, v⟫_ℝ)) :
    (probeLaw valid B s σ).expectation ({r | ¬Good s σ r}ᶜ.indicator
      ({r : Run n | r.In E}.indicator fun r => ⟪lin (scoreAt σ r.1)ᵀ x, v⟫_ℝ)) ≤
      (probeLaw valid B s σ).expectation (onGood B σ M'' E fun _ U _ => ⟪lin (score U)ᵀ x, v⟫_ℝ) + 2⁻¹ ^ (8 * n) +
        1200 * n * exp (-20 * n) := by
  have range (r) : onGood B σ M'' E (fun _ U _ => ⟪lin (score U)ᵀ x, v⟫_ℝ) r ∈ Set.Icc (-(1200 * n : ℝ)) (1200 * n) :=
    onGood_mem (by simp) (fun _ U hU _ => abs_le.1 (abs_inner_score_le hU.2.2 hx hv)) r
  have bounded := (PMF.Bdd.of_mem_Icc range).hasEx (μ := probeLaw valid B s σ)
  grw [← pr_not_good (valid := valid) h, ← (probeLaw valid B s σ).ex_const (2⁻¹ ^ (8 * n)), ← bounded.ex_add (.const _)]
  refine PMF.ex_le_ex_add_mul_pr (fun r _ bad => ?_) (fun r hr good => ?_) (hasEx.indicator _) (bounded.add (.const _))
  · rw [Set.indicator_of_notMem (not_not.2 bad)]
    linarith [(range r).1, pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) (8 * n)]
  · rw [Set.indicator_of_mem good]
    exact indicator_score_le h hx hv hr (not_not.1 good)

end

/-- `A ↦ ⟨Aᵀ x, v⟩` -/
private noncomputable def pairing (x v : Vec (Fin n)) : RMat n →ₗ[ℝ] ℝ where
  toFun A := ⟪lin Aᵀ x, v⟫_ℝ
  map_add' A A' := by simp only [transpose_add, map_add, LinearMap.add_apply, inner_add_left]
  map_smul' c A := by
    simp only [transpose_smul, map_smul, LinearMap.smul_apply, real_inner_smul_left, RingHom.id_apply, smul_eq_mul]

/-- PAPER. P02 Proposition 14.7 (c). -/
theorem norm_gIn_le (h : ProbeInput B s σ) (hE : ∀ H ∈ E, Eligible H) (sub : M'' ≤ Common.latticeOf B) (h0 : M'' ≠ ⊥)
    (he : 0 < e) (he' : e ≤ 10⁻¹ ^ 3) (le : etaOn e M'' E ≤ rW n * σ / √2) {w} (hw : w ∈ linearSpan M'') :
    ‖lin (gIn valid B s E σ)ᵀ w‖ ≤ (110 * n * e + exp (-4 * n)) * ‖w‖ := by
  have hσ := h.sigma_pos
  have hn := h.one_le
  refine norm_map_le_of_inner _ (by positivity) (fun x mem hx v hv => ?_) hw
  rw [etaOn_le_iff hE (by positivity)] at le
  have first : (noiseLaw n s σ).HasEx fun U => ⟪lin (scoreAt σ U)ᵀ x, v⟫_ℝ :=
    (map_exMat (pairing x v) (hasEx_score hn h.pos hσ)).1
  have hasEx := (hasEx_fst (valid := valid) (B := B) first).indicator {r : Run n | r.In E}
  have mean : ⟪lin (gIn valid B s E σ)ᵀ x, v⟫_ℝ =
      (probeLaw valid B s σ).expectation ({r : Run n | r.In E}.indicator fun r => ⟪lin (scoreAt σ r.1)ᵀ x, v⟫_ℝ) :=
    (map_exMat_in (pairing x v) (hasEx_score hn h.pos hσ)).trans (ex_indicator_in first).symm
  have onEvent : (probeLaw valid B s σ).expectation (onGood B σ M'' E fun _ U _ => ⟪lin (score U)ᵀ x, v⟫_ℝ) ≤
      110 * n * e + exp (-5 * n) :=
    (ex_onGood_le h hE (by positivity) (by positivity) (fun _ U hU _ => abs_le.1 (abs_inner_score_le hU.2.2 hx hv))
      fun H hH u _ => tsum_score_le h (hE H hH) sub h0 he he' (le H hH) mem hx hv).trans
        (mul_le_of_le_one_right (by positivity) (PMF.pr_le_one ..))
  grw [mean, ← hasEx.ex_indicator_add_compl {r | ¬Good s σ r}, le_of_abs_le (abs_ex_not_good_le h hx hv),
    ex_good_le (M'' := M'') h hx hv hasEx, onEvent]
  linarith [errors_le h.large]

end QL.P02.Rand
