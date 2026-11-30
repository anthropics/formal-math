/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.Explore.Estimate
import QL.Cited.BLPRS13.Exact
import QL.P04.Hybrid.Haar
import QL.Text.Alg.Law.Chance
import QL.P04.Prelim.Lattice
import QL.P04.Prelim.Wishart
import QL.Prob.Measure.Bounded
import QL.Data.Matrix.Basic
import QL.Analysis.Matrix.Functions
import QL.Lattice.Euclid.Flag.Basic
import QL.LinAlg.Matrix.Inverse

/-! # Paper 4: Fact 2.2, the exact sampler of [BLPRS13, Section 5], and the estimates that are made with it -/

public section

namespace QL

namespace P04

open MeasureTheory Matrix Real

variable {k n : ℕ}

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {b : Fin k → E}

private theorem map_formLaw (hb : LinearIndependent ℝ b) : (formLaw (gram ℝ b) 0).map (fun z => ∑ i, z i • b i) =
    (latticeGaussian (.span ℤ (Set.range b)) 1 0).map Subtype.val := by
  simpa [formLaw, quad_gram, Int.cast_smul_eq_zsmul, QL.cosetLaw] using Klein.map_gaussianLaw hb one_pos 0

/-- P04 Fact 2.2 is [BLPRS13, Lemma 2.3] for `r = 1`, `c = 0`; in trusted words: `factSampler`. For Turing machines see
`sampleZ` and `klein` (Appendix A.4). -/
private theorem fact_sampler_exact (hb : LinearIndependent ℝ b)
    (h : ∀ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ 1 / √(log (2 * k + 4) / π)) :
    BLPRS.Exact.Runs n (BLPRS.Exact.sample b 1 0) ((latticeGaussian (.span ℤ (Set.range b)) 1 0).map Subtype.val)
    (20000 * (k + 1) ^ 2 * (n + 1)) := by
  have pos : 0 < √(log (2 * k + 4) / π) := sqrt_pos.2 (div_pos (log_pos (by linarith [k.cast_nonneg (α := ℝ)])) pi_pos)
  refine (BLPRS.Exact.sample_spec ⟨hb, rfl⟩ (zero_mem _) one_pos
    ((le_div_iff₀ pos).1 (Euclid.maxGramSchmidtNorm_le (by positivity) h))).mono ?_ le_rfl
  simp [QL.cosetLaw, spannedLattice]

end

/-- PAPER. P04 Fact 2.2, for vectors with `n` coordinates; the algorithm computes with real numbers, and the bound is
for the expected number of its draws, operations and rounds. -/
theorem factSampler {b : Fin k → EuclideanSpace ℝ (Fin n)} (hb : LinearIndependent ℝ b)
    (h : ∀ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ 1 / √(log (2 * k + 4) / π)) :
    (BLPRS.Exact.sample b 1 0).Distributed (.fresh BLPRS.Exact.answer)
      ((latticeGaussian (.span ℤ (Set.range b)) 1 0).map Subtype.val) ∧
    BLPRS.Exact.Takes n (BLPRS.Exact.sample b 1 0) (20000 * (k + 1) ^ 2 * (n + 1)) :=
  ⟨(fact_sampler_exact (n := n) hb h).1.distributed, (fact_sampler_exact hb h).takes⟩

open scoped MatrixOrder

namespace Par

variable {P : Par} {O : Oracle P.Query} {r : ℕ} {F : Fam P.n (Fin r)} {H Ω : Matrix (Fin r) (Fin r) ℝ}

/-- By Lemma 5.2, the hypothesis of Fact 2.2 holds; so `y'` has the distribution `D_(𝒦',Ω')`. -/
private theorem Ok.runs_lowerText (hP : P.Ok) (hF : F.Valid P.k) {t} (ht : F.lev t = P.k) (hH : H.PosDef)
    (ha : P.Adm F H) (hΩ : P.Kept F H Ω) :
    BLPRS.Exact.Runs (F.order P.k).length (F.lowerText P.k Ω) ((formLaw (F.lowerInv P.k Ω) 0).map fun z l => (z l : ℝ))
      (20000 * (P.k * P.n + 1) ^ 3) := by
  let R := CFC.sqrt (F.lowerInv P.k Ω)
  have rank : (F.order P.k).length ≤ P.k * P.n := by
    simpa using (Fintype.card_of_bijective (hF.bijective_order ht)).trans_le hF.card_le
  have hG : (F.lowerInv P.k Ω).PosDef := Fam.posDef_lowerInv hΩ.1
  have g : gram ℝ (fun l => WithLp.toLp 2 (R l)) = F.lowerInv P.k Ω :=
    (gram_rows R).trans hG.posSemidef.sqrt_mul_transpose
  have hb : LinearIndependent ℝ fun l => WithLp.toLp 2 (R l) := posDef_gram_iff_linearIndependent.1 (g ▸ hG)
  have sampler := fact_sampler_exact (n := (F.order P.k).length) hb fun l => by
    refine le_trans ?_ ((sqrt_gsSq_lowerInv_le hP hF hH ha hΩ l).trans (hP.log_le.2 _ rank))
    exact le_sqrt_of_sq_le (by rw [← gsSq_gram, g])
  refine (sampler.map _).mono ?_ (by rw [mul_assoc, ← pow_succ]; gcongr)
  have back (z : Fin (F.order P.k).length → ℤ) : (∑ l, z l • WithLp.toLp 2 (R l)).ofLp ᵥ* R⁻¹ = fun l => (z l : ℝ) := by
    have : (∑ l, z l • WithLp.toLp 2 (R l)).ofLp = (fun l => (z l : ℝ)) ᵥ* R := by
      ext a
      simp [vecMul, dotProduct]
    rw [this, vecMul_inv_cancel _ hG.isUnit_det_sqrt]
  rw [← map_formLaw hb, PMF.map_comp, g]
  exact congrArg (PMF.map · _) (funext back)

/-- Given `y'`, the entry `y_k` is Gaussian; so the vector that is drawn has the distribution `D_(𝒦_(≥j),Ω)`. -/
private theorem Ok.drawn_eq (hP : P.Ok) (hF : F.Valid P.k) {t} (ht : F.lev t = P.k) (hH : H.PosDef) (ha : P.Adm F H)
    (hΩ : P.Kept F H Ω) : F.drawn P.k Ω = dgauss {a | F.lev a = P.k} Ω := by
  let σ := Equiv.ofBijective _ (hF.bijective_order ht)
  let Ω' := Ω.submatrix σ σ
  have hΩ' : Ω'.PosDef := hΩ.1.submatrix σ.injective
  have levels : σ.symm ⁻¹' Set.range Sum.inr = {a | F.lev a = P.k} := by
    ext a
    obtain ⟨l | l, rfl⟩ := σ.surjective a
    · have lower : F.lev (σ (.inl l)) ≠ P.k := (Fam.mem_order.1 (List.get_mem _ l)).ne
      simpa using lower
    · have top : F.lev (σ (.inr l)) = P.k := ht
      simpa using top
  obtain ⟨parameter : schurComplement Ω' () () = _, mean : ∀ y, (y ᵥ* regr Ω') () = _⟩ := hF.last_given ht hΩ.1
  have reindexed := dgauss_reindex (Set.range Sum.inr) Ω' σ.symm
  rw [levels, submatrix_submatrix, σ.self_comp_symm, submatrix_id_id, Par.dgauss_last hΩ', parameter,
    ← mul_one √(Ω⁻¹ t t)⁻¹, ← realGaussian_map_const_mul, ← Measure.map_id (μ := PMF.toMeasure _),
    Measure.map_prod_map _ _ measurable_id (by fun_prop)] at reindexed
  have countable {φ : (Fin (F.order P.k).length → ℤ) × ℝ → Fin (F.order P.k).length ⊕ Unit → ℝ}
      (each : ∀ z l, Measurable fun e => φ (z, e) l) : Measurable φ :=
    measurable_from_prod_countable_right fun z => .of_eval (each z)
  rw [← reindexed, Fam.drawn, (hP.runs_lowerText hF ht hH ha hΩ).outcome, ← PMF.toMeasure_map _ _ .of_discrete,
    ← Measure.map_id (μ := Common.realGaussian 1), Measure.map_prod_map _ _ .of_discrete measurable_id, Measure.map_id,
    Measure.map_map (.of_eval fun b => by split <;> fun_prop) (Measurable.of_discrete.prodMap measurable_id),
    Measure.map_map (countable fun z => by rintro (l | l) <;> dsimp only [Sum.elim] <;> fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (countable fun z => by rintro (l | l) <;> simp; fun_prop)]
  refine congrArg (Measure.map · _) (funext fun p => funext fun b => ?_)
  obtain ⟨l | l, rfl⟩ := σ.surjective b
  · have index : (F.order P.k).idxOf (σ (.inl l)) = l := Fam.nodup_order.idxOf_getElem ..
    simp [index]
  · have absent : ¬(F.order P.k).idxOf (σ (.inr l)) < (F.order P.k).length :=
      fun h => (Fam.mem_order.1 (List.idxOf_lt_length_iff.1 h)).ne ht
    simp [absent, mean]
    rfl

/-- PAPER. The text after P04 Definition 5.3, for bases as in Definition 5.1 and `Ω` not rejected: the samples that are
drawn have the distribution `ℛ_j(𝚲, Ω)`, and `y'` takes expected polynomial time. -/
theorem Ok.samples_drawn (hP : P.Ok) (hF : F.Valid P.k) (top : ∃ t, F.lev t = P.k) (hH : H.PosDef) (ha : P.Adm F H)
    (hΩ : P.Kept F H Ω) : (F.drawn P.k Ω).bind (F.given P.k P.q) = hybrid P.k P.q F Ω ∧
      BLPRS.Exact.Takes (F.order P.k).length (F.lowerText P.k Ω) (20000 * (P.k * P.n + 1) ^ 3) :=
  have ⟨_, ht⟩ := top
  ⟨by rw [hP.drawn_eq hF ht hH ha hΩ, hybrid_eq], (hP.runs_lowerText hF ht hH ha hΩ).takes⟩

/-- (5.1), for samples with the distribution `ℛ_j(𝚲, Ω)`. -/
private theorem Ok.fraction_far (hP : P.Ok) (hF : F.Valid P.k) (hH : H.PosDef) :
    (fraction (2 ^ (3 * P.lg)) (P.repetition O F H (hybrid P.k P.q F))).prob
      {y | ¬|y - P.accept O F H| ≤ 2 * P.eps} ≤ 2 * exp (-2 / P.eps) := by
  refine fraction_near (Measure.integral_mem_Icc _ fun Ω => ?_) (repetition_near hP hF hH)
  split
  exacts [acc_hybrid_mem .., by simp]

/-- PAPER. P04 (5.1). -/
theorem eq_measure (hP : P.Ok) (hF : F.Valid P.k) (top : ∃ t, F.lev t = P.k) (hH : H.PosDef) (ha : P.Adm F H) :
    (P.estLaw O F H).prob {y | ¬|y - P.accept O F H| ≤ 2 * P.eps} ≤ 2 * exp (-2 / P.eps) := by
  have drawn : (P.repetition O F H fun Ω => (F.drawn P.k Ω).bind (F.given P.k P.q)) =
      P.repetition O F H (hybrid P.k P.q F) := by
    classical
    exact integral_congr_ae <| .of_forall fun Ω => ite_congr rfl
      (fun kept => congrArg _ (hP.samples_drawn hF top hH ha kept).1) fun _ => rfl
  rw [estLaw, drawn]
  exact hP.fraction_far hF hH

private theorem mem_of_fraction {N : ℕ} {x : ℝ} {a : ℚ} (ha : fraction N x a ≠ 0) : 0 ≤ a ∧ a ≤ 1 := by
  obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
  exact ⟨by positivity, div_le_one_of_le₀
    (Nat.cast_le.2 (List.count_le_length.trans_eq (PMF.length_of_mem_support_samples hl))) (by positivity)⟩

/-- The estimates of Definition 5.3 satisfy (5.1). -/
theorem Ok.estimateLaw_mem (hP : P.Ok) (x : Scale ℝ P.n) : P.estimateLaw O x ∈ (P.estTask O).laws x := fun v =>
  have ⟨_, _, hF⟩ := v.fam
  ⟨fun _ => mem_of_fraction, (hP.fraction_far hF.toValid v.posDef).trans two_mul_exp_le⟩

/-- So do those whose samples are drawn by the algorithm of Fact 2.2. -/
theorem Ok.drawnLaw_mem (hP : P.Ok) (x : Scale ℝ P.n) : P.drawnLaw O x ∈ (P.estTask O).laws x := fun v =>
  have ⟨_, le, hF⟩ := v.fam
  ⟨fun _ => mem_of_fraction, (eq_measure hP hF.toValid (hF.onto _ le le_rfl) v.posDef v.adm).trans two_mul_exp_le⟩

end Par

end P04

end QL
