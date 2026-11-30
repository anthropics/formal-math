/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Weight.Singular
public import QL.Lattice.Gauss.Op.Basic
public import QL.Lattice.Euclid.Section
import QL.Analysis.Metric.Semicontinuous
import QL.Lattice.Euclid.Short.Minima
import QL.Lattice.Gauss.Mass.Coset

/-! # The potential `log ρ_A(L) / tr A` attains its maximum

[LRR26, proof of Lemma 3.4], the lower bound for (3.7) and Claim I. The lattice has any rank. Where the source applies
Fatou's lemma, the series is cut off at a small tail of its majorant (`upperSemicontinuousOn_tsum`). -/

public section

namespace QL.ReverseMinkowski

open Real Operator Euclid Set Filter Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {L : Submodule ℤ V} {U : Submodule ℝ V} {A : Op V} {t : ℝ}

/-- `Φ_L(A) = log ρ_A(L) / tr A` -/
@[expose] noncomputable def potential (L : Submodule ℤ V) (A : Op V) : ℝ := log (∑' v : L, rhoSing A v) / tr A

/-- The weight of an operator with the image `U` lives on `L ∩ U`. -/
theorem potential_extend {Z : Op U} (hZ : IsPositiveDefinite Z) :
    potential L (extend U Z) = log (rhoOpCoset Z (cut U L) 0) / tr Z := by
  have injective : Function.Injective fun v : cut U L => (⟨v.1, v.2⟩ : L) :=
    fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun v : L => (v : V)) e))
  have support : Function.support (fun v : L => rhoSing (extend U Z) v) ⊆ range fun v : cut U L => (⟨v.1, v.2⟩ : L) :=
    fun v hv => ⟨⟨⟨v, by_contra fun out => hv (rhoSing_extend_of_notMem Z out)⟩, v.2⟩, rfl⟩
  rw [potential, tr_extend, ← injective.tsum_eq support]
  simp only [rhoOpCoset, rhoSing_extend_of_mem hZ, add_zero]

/-! ## The lower bound -/

/-- The test operator is `e` times the projection onto the span of `L`; the bound is [LRR26, Lemma 2.5]. -/
private theorem exists_le_potential (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) (dense : covolume L ≤ 1) :
    ∃ A : Op V, 0 ≤ A ∧ A ≠ 0 ∧ 1 / (2 * exp 1) ≤ potential L A := by
  have width : 0 < exp (1 / 2) := exp_pos _
  have pos : IsPositiveDefinite (exp (1 / 2) ^ 2 • (1 : Op (linearSpan L))) := pos_sq_smul_one width.ne'
  have rank_pos : (0 : ℝ) < latticeRank L := mod_cast h.one_le_rk_iff.2 h0
  have trace : tr (exp (1 / 2) ^ 2 • (1 : Op (linearSpan L))) = exp 1 * latticeRank L := by
    rw [map_smul, ← exp_nat_mul, h.rk_eq_finrank_linearSpan, tr_eq]
    norm_num
  have mass : exp (latticeRank L / 2) ≤ rhoOpCoset (exp (1 / 2) ^ 2 • 1) (cut (linearSpan L) L) 0 :=
    calc exp (latticeRank L / 2) = exp (1 / 2) ^ latticeRank L := by rw [← exp_nat_mul, mul_one_div]
      _ ≤ exp (1 / 2) ^ latticeRank L / covolume L := le_div_self (by positivity) h.covol_pos dense
      _ ≤ gaussianMass (exp (1 / 2)) (L : Set V) := (rhoSet_mul_le h width le_rfl).1
      _ = _ := by
        rw [rhoOpCoset_smul_one width.ne', rhoCoset_zero]
        exact (tsum_cut le_rfl (gaussianWeight _)).symm
  refine ⟨extend _ (exp (1 / 2) ^ 2 • 1), extend_nonneg pos.nonneg, fun zero => ?_, ?_⟩
  · rw [← tr_extend, zero, map_zero] at trace
    exact (mul_pos (exp_pos 1) rank_pos).ne trace
  · rw [potential_extend pos, trace, le_div_iff₀ (by positivity), le_log_iff_exp_le ((exp_pos _).trans_le mass)]
    exact le_of_eq_of_le (congrArg exp (by field)) mass

/-! ## Comparison with spherical Gaussians -/

private theorem summable_rhoSing (h : IsDiscreteLattice L) (ht : 0 < t) (le : A ≤ t • (1 : Op V)) :
    Summable fun v : L => rhoSing A v :=
  (summable_gaussianWeight_subset h (sqrt_pos.2 ht) subset_rfl).of_nonneg_of_le (fun _ => rhoSing_nonneg ..)
    fun _ => rhoSing_le_gaussianWeight ht le _

/-- The term of the origin is `1`. -/
private theorem one_le_tsum_rhoSing (h : IsDiscreteLattice L) (ht : 0 < t) (hA : A ∈ Icc 0 (t • (1 : Op V))) :
    1 ≤ ∑' v : L, rhoSing A v :=
  (rhoSing_zero hA.1).ge.trans ((summable_rhoSing h ht hA.2).le_tsum 0 fun _ _ => rhoSing_nonneg ..)

/-- The potential is bounded in terms of the trace `t`, because `A ⪯ t Id`. -/
private theorem potential_le (h : IsDiscreteLattice L) (hA : 0 ≤ A) (h0 : A ≠ 0) :
    potential L A ≤ log (gaussianMass √(tr A) (L : Set V)) / tr A := by
  have pos := tr_pos hA h0
  have below := le_tr_smul_one hA
  have mass_le : ∑' v : L, rhoSing A v ≤ gaussianMass √(tr A) (L : Set V) :=
    (summable_rhoSing h pos below).tsum_le_tsum (fun _ => rhoSing_le_gaussianWeight pos below _)
      (summable_gaussianWeight_subset h (sqrt_pos.2 pos) subset_rfl)
  exact div_le_div_of_nonneg_right
    (log_le_log (one_pos.trans_le (one_le_tsum_rhoSing h pos ⟨hA, below⟩)) mass_le) pos.le

/-- Small traces: the nonzero points have a mass of the order `exp(-π m² / t)` for the least norm `m`. -/
private theorem tendsto_nhdsGT_zero (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) :
    Tendsto (fun t => log (gaussianMass √t (L : Set V)) / t) (𝓝[>] 0) (𝓝 0) := by
  set m := successiveMinimum L 1
  have m_pos : 0 < m := lam_one_pos h h0
  set C := exp (π * m ^ 2) * gaussianMass 1 ((L : Set V) \ {0}) / (π * m ^ 2)
  have decay : Tendsto (fun t => C * ((π * m ^ 2 * t⁻¹) ^ 1 * exp (-(π * m ^ 2 * t⁻¹)))) (𝓝[>] 0) (𝓝 (C * 0)) :=
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity))).const_mul C
  rw [mul_zero] at decay
  refine squeeze_zero' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => ?_) ?_ decay
  · exact div_nonneg (log_nonneg (one_le_gaussianMass h (sqrt_pos.2 ht))) ht.le
  filter_upwards [Ioc_mem_nhdsGT one_pos] with t ⟨ht, small⟩
  have width := sqrt_pos.2 ht
  calc log (gaussianMass √t (L : Set V)) / t ≤ gaussianMass √t ((L : Set V) \ {0}) / t := by
        rw [gaussianMass_diff_zero h width]
        gcongr
        exact log_le_sub_one_of_pos (gaussianMass_pos h width)
    _ ≤ exp (-π * (m ^ 2 / √t ^ 2 - m ^ 2 / 1 ^ 2)) * gaussianMass 1 ((L : Set V) \ {0}) / t := by
        gcongr
        exact gaussianMass_le_exp_mul h width (sqrt_le_one.2 small) sdiff_subset m_pos.le
          fun y hy => lam_one_le hy.1 hy.2
    _ = C * ((π * m ^ 2 * t⁻¹) ^ 1 * exp (-(π * m ^ 2 * t⁻¹))) := by
        rw [sq_sqrt ht.le, show -π * (m ^ 2 / t - m ^ 2 / 1 ^ 2) = π * m ^ 2 + -(π * m ^ 2 * t⁻¹) by ring, exp_add]
        unfold C
        field

/-- Large traces: the mass grows like `t^{n/2}` by [LRR26, Lemma 2.5]. -/
private theorem tendsto_atTop_zero (h : IsDiscreteLattice L) :
    Tendsto (fun t => log (gaussianMass √t (L : Set V)) / t) atTop (𝓝 0) := by
  have decay : Tendsto (fun t : ℝ => latticeRank L / 2 * (log t / t) + log (gaussianMass 1 (L : Set V)) / t) atTop
      (𝓝 (latticeRank L / 2 * 0 + 0)) :=
    (isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul _).add (tendsto_id.const_div_atTop _)
  rw [mul_zero, add_zero] at decay
  refine squeeze_zero' ((eventually_gt_atTop 0).mono fun t ht => ?_) ?_ decay
  · exact div_nonneg (log_nonneg (one_le_gaussianMass h (sqrt_pos.2 ht))) ht.le
  filter_upwards [eventually_ge_atTop 1] with t large
  have ht : 0 < t := one_pos.trans_le large
  have mass_le : gaussianMass √t (L : Set V) ≤ √t ^ latticeRank L * gaussianMass 1 (L : Set V) := by
    simpa using (rhoSet_mul_le h one_pos (one_le_sqrt.2 large)).2
  calc log (gaussianMass √t (L : Set V)) / t ≤ log (√t ^ latticeRank L * gaussianMass 1 (L : Set V)) / t := by
        gcongr
    _ = _ := by
        rw [log_mul (by positivity) (gaussianMass_pos h one_pos).ne', log_pow, log_sqrt ht.le]
        ring

/-- Only traces in a compact interval of positive numbers give a potential of at least `c`. -/
private theorem exists_tr_mem_Icc (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) {c : ℝ} (hc : 0 < c) :
    ∃ l > 0, ∃ u > 0, ∀ A : Op V, 0 ≤ A → A ≠ 0 → c ≤ potential L A → tr A ∈ Icc l u := by
  obtain ⟨l, l_pos, small⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 ((tendsto_nhdsGT_zero h h0).eventually (gt_mem_nhds hc))
  obtain ⟨u, large⟩ := eventually_atTop.1 ((tendsto_atTop_zero h).eventually (gt_mem_nhds hc))
  refine ⟨l, l_pos, max u 1, by positivity, fun A hA ne le => ?_⟩
  have bound := (le.trans (potential_le h hA ne)).not_gt
  exact ⟨not_lt.1 fun lt => bound (small ⟨tr_pos hA ne, lt⟩),
    le_max_of_le_left (not_lt.1 fun lt => bound (large _ lt.le))⟩

/-! ## The maximum -/

/-- `Φ_L(B) < y` says that the upper semicontinuous function `ρ_B(L) - exp(y tr B)` is negative. -/
private theorem upperSemicontinuousOn_potential (h : IsDiscreteLattice L) (ht : 0 < t) :
    UpperSemicontinuousOn (potential L) (Icc 0 (t • 1) \ {0}) := by
  have mass : UpperSemicontinuousOn (fun A : Op V => ∑' v : L, rhoSing A v) (Icc 0 (t • 1) \ {0}) :=
    upperSemicontinuousOn_tsum (fun _ => (upperSemicontinuous_rhoSing _).upperSemicontinuousOn _)
      (summable_gaussianWeight_subset h (sqrt_pos.2 ht) subset_rfl) (fun _ _ _ => rhoSing_nonneg ..)
      fun _ _ hA => rhoSing_le_gaussianWeight ht hA.1.2 _
  have lt_iff {B : Op V} (hB : B ∈ Icc 0 (t • (1 : Op V)) \ {0}) (y : ℝ) :
      potential L B < y ↔ ∑' v : L, rhoSing B v + -exp (y * tr B) < 0 := by
    rw [potential, div_lt_iff₀ (tr_pos hB.1.1 hB.2),
      log_lt_iff_lt_exp (one_pos.trans_le (one_le_tsum_rhoSing h ht hB.1)), add_neg_lt_iff_lt_add, zero_add]
  intro A hA y hy
  have continuous : Continuous fun B : Op V => -exp (y * tr B) := by fun_prop
  filter_upwards [(mass.add (continuous.upperSemicontinuous.upperSemicontinuousOn _)) A hA 0 ((lt_iff hA y).1 hy),
    self_mem_nhdsWithin] with B near hB using (lt_iff hB y).2 near

/-- The maximum (3.7) is attained and is at least `1/(2e)`. -/
theorem exists_isMaxOn_potential (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) (dense : covolume L ≤ 1) :
    ∃ A : Op V, 0 ≤ A ∧ A ≠ 0 ∧ 1 / (2 * exp 1) ≤ potential L A ∧
      ∀ B : Op V, 0 ≤ B → B ≠ 0 → potential L B ≤ potential L A := by
  obtain ⟨l, l_pos, u, u_pos, trace⟩ := exists_tr_mem_Icc h h0 (c := 1 / (2 * exp 1)) (by positivity)
  let K : Set (Op V) := Icc 0 (u • 1) ∩ {A | l ≤ tr A}
  have compact : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const tr.continuous)
  have nonzero : K ⊆ Icc 0 (u • 1) \ {0} := fun A hA => ⟨hA.1, fun zero => by
    simpa [mem_singleton_iff.1 zero, l_pos.not_ge] using hA.2⟩
  have mem {B : Op V} (hB : 0 ≤ B) (ne : B ≠ 0) (le : 1 / (2 * exp 1) ≤ potential L B) : B ∈ K :=
    have ⟨lower, upper⟩ := trace B hB ne le
    ⟨⟨hB, (le_tr_smul_one hB).trans (smul_le_smul_of_nonneg_right upper pos_one.nonneg)⟩, lower⟩
  obtain ⟨A₀, hA₀, ne₀, test⟩ := exists_le_potential h h0 dense
  obtain ⟨A, hA, max⟩ :=
    ((upperSemicontinuousOn_potential h u_pos).mono nonzero).exists_isMaxOn ⟨A₀, mem hA₀ ne₀ test⟩ compact
  have lower : 1 / (2 * exp 1) ≤ potential L A := test.trans (max (mem hA₀ ne₀ test))
  refine ⟨A, hA.1.1, (nonzero hA).2, lower, fun B hB ne => ?_⟩
  rcases le_total (1 / (2 * exp 1)) (potential L B) with le | le
  exacts [max (mem hB ne le), le.trans lower]

end QL.ReverseMinkowski
