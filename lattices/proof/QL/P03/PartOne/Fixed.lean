/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P03.PartOne.Bridge
public import QL.P02.Haar.Hermite
public import QLStatement.P03.Text.One.Fixed
import QL.Prob.Test.Planted
import QL.Text.Party.Near
import QL.Prob.Uniform.Measure
import Mathlib.Data.Int.CardIntervalMod
public import QLStatement.P03.Text.One.Reduction
import QL.Algo.Lattice.Qary
import QL.Num.Logs.Basic
import QL.Analysis.Measure.Integrable
import QL.LinAlg.Integer.Codes
import QL.Prob.Uniform.Group
import QL.Gauss.Int.Floor
import QL.Prob.Measure.Interval
import QL.LinAlg.Matrix.Inverse
import QL.Gauss.Int.Circle
public import QL.Prob.Distance.Rules
public import PaperDetails.P03.Acceptance

/-! # Paper 3, proof of Corollary 5.2: the distinguisher and its advantage -/

public section

namespace QL.P03

open MeasureTheory Matrix Real
open Euclid (integerPoint)
open P02 (Vec)

variable {m n : ℕ}

/-- The `q`-ary lattice `A ℤ^n + q ℤ^m`. -/
@[expose] def qary (q : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) : Submodule ℤ (Fin m → ℤ) :=
  rowSpan (fromRows Aᵀ ((q : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)))

/-- `[B y + A s]` -/
@[expose] def feedAt (q g : ℕ) (B : RatMatrix m m) (A : Matrix (Fin m) (Fin n) ℤ) {p : ℕ}
    (y : Fin m → ZMod (2 ^ p)) (s : Fin n → ZMod q) : Fin m → ZMod (g * q) :=
  bracket g q (B *ᵥ fracVec y + fun i => ((A *ᵥ fun k => ((s k).val : ℤ)) i : ℚ))

/-- The distinguisher `𝒟`: it draws `s` and runs `𝒟₀` on `[B y + A s]`. -/
@[expose]
noncomputable def wrap (q g : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (p j : ℕ) (acc : (Fin m → ZMod (g * q)) → PMF Bool)
    (y : Grid p m) : PMF Bool :=
  (uniformLaw (Fin (n * j) → Bool)).bind fun ω =>
    acc (feedAt q g (qBasisQ q A) (reduceMod q A) y (vecOfBits n j q ω))

/-- The same with a uniform `s`. -/
@[expose] noncomputable def wrapIdeal (q g : ℕ) [NeZero q] (A : Matrix (Fin m) (Fin n) ℤ) (p : ℕ)
    (acc : (Fin m → ZMod (g * q)) → PMF Bool) (y : Grid p m) : PMF Bool :=
  (uniformLaw (Fin n → ZMod q)).bind fun s => acc (feedAt q g (qBasisQ q A) A y s)

variable {q g p j : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {α2 δ : ℚ}

/-! ## The lattice -/

theorem mem_qary {x : Fin m → ℤ} : x ∈ qary q A ↔ ∃ (s : Fin n → ℤ) (t : Fin m → ℤ), x = A *ᵥ s + (q : ℤ) • t := by
  rw [qary, Matrix.mem_span_row]
  refine ⟨fun ⟨z, h⟩ => ⟨z ∘ .inl, z ∘ .inr, ?_⟩, fun ⟨s, t, h⟩ => ⟨Sum.elim s t, ?_⟩⟩
  · rw [← h, vecMul_fromRows, vecMul_transpose, vecMul_smul, vecMul_one]
  · rw [h, sumElim_vecMul_fromRows, vecMul_transpose, vecMul_smul, vecMul_one]

private theorem smul_mem_qary (z : Fin m → ℤ) : (q : ℤ) • z ∈ qary q A := mem_qary.2 ⟨0, z, by simp⟩

/-- The printed form of `B`, read in the row convention of `IsHNF`: rows and columns are numbered backward. -/
private theorem isQaryBasis_iff {B : Matrix (Fin m) (Fin m) ℤ} : IsQaryBasis q A B ↔
    IsHNF (rowForm B) ∧ rowSpan (rowForm B) = qary q (A.submatrix Fin.rev id) := by
  have back (f : (Fin m → ℤ) → Prop) : (∀ x, f x) ↔ ∀ x, f (x ∘ Fin.rev) :=
    (Equiv.arrowCongr Fin.revPerm (.refl ℤ)).surjective.forall
  have back' (f : (Fin m → ℤ) → Prop) : (∃ x, f x) ↔ ∃ x, f (x ∘ Fin.rev) :=
    (Equiv.arrowCongr Fin.revPerm (.refl ℤ)).surjective.exists
  have flip (x y : Fin m → ℤ) : x ∘ Fin.rev = y ↔ x = y ∘ Fin.rev :=
    ⟨fun h => by simp [← h, Function.comp_def], fun h => by simp [h, Function.comp_def]⟩
  refine and_congr isHNF_rowForm.symm ?_
  rw [Submodule.ext_iff, back]
  refine forall_congr' fun x => iff_congr ?_ ?_
  · rw [Matrix.mem_span_row, back']
    refine exists_congr fun z => ?_
    rw [flip, eq_comm, rowForm, vecMul_transpose]
    exact iff_of_eq (congrArg (· = x) (submatrix_mulVec_equiv B z Fin.rev Fin.revPerm).symm)
  · rw [mem_qary]
    refine exists_congr fun s => (back' _).trans (exists_congr fun t => ?_)
    rw [flip]
    refine iff_of_eq (congrArg (x = ·) (funext fun i => ?_))
    simp [mulVec]

private theorem hnf_qary (hq : 1 ≤ q) : IsHNF (hnfBasis m (qary q A)) ∧ rowSpan (hnfBasis m (qary q A)) = qary q A :=
  hnfBasis_spec_of_smul_mem (by omega) smul_mem_qary

theorem isQaryBasis_qBasis (hq : 1 ≤ q) : IsQaryBasis q A (qBasis q A) :=
  Classical.epsilon_spec ⟨rowForm (hnfBasis m _), isQaryBasis_iff.2 (by rw [rowForm_rowForm]; exact hnf_qary hq)⟩

/-- The Hermite normal form is unique, so that it is the one that is computed on rows. -/
theorem qBasis_eq (hq : 1 ≤ q) : qBasis q A = rowForm (hnfBasis m (qary q (A.submatrix Fin.rev id))) := by
  obtain ⟨hnf, lattice⟩ := isQaryBasis_iff.1 (isQaryBasis_qBasis (A := A) hq)
  rw [← lattice, hnf.hnfBasis_rowSpan, rowForm_rowForm]

theorem mem_qary_iff_qBasis (hq : 1 ≤ q) {x : Fin m → ℤ} : x ∈ qary q A ↔ ∃ z, x = qBasis q A *ᵥ z :=
  mem_qary.trans ((isQaryBasis_qBasis hq).2 x).symm

theorem isUnit_det_qBasisQ (hq : 1 ≤ q) : IsUnit (qBasisQ q A).det := by
  rw [isUnit_iff_ne_zero, ← Int.cast_det]
  exact_mod_cast (isQaryBasis_qBasis hq).1.det_ne_zero

/-- Proof of Corollary 5.2: the entries of `B` are integers between `0` and `q`. -/
theorem qBasis_mem (hq : 1 ≤ q) (i k) : 0 ≤ qBasis q A i k ∧ qBasis q A i k ≤ q := by
  obtain ⟨hnf, lattice⟩ := hnf_qary (A := A.submatrix Fin.rev id) hq
  rw [qBasis_eq hq]
  exact hnf.entry_mem (by omega) (fun z => lattice.ge (smul_mem_qary z)) k.rev i.rev

/-- The reduction of `A` modulo `q` does not change `[B y + A s]`. -/
theorem feedAt_reduceMod (B : RatMatrix m m) (y : Grid p m) (s : Fin n → ZMod q) :
    feedAt q g B (reduceMod q A) y s = feedAt q g B A y s := by
  funext i
  have split (v : Fin n → ℤ) : (A *ᵥ v) i = (reduceMod q A *ᵥ v) i + q * (A.map (· / q) *ᵥ v) i := by
    simp only [mulVec, dotProduct, reduceMod, map_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_assoc,
      ← add_mul, Int.emod_add_mul_ediv]
  have shift (x : ℚ) (u : ℤ) : g * (x + (q * u : ℤ)) = g * x + ((g * q : ℕ) * u : ℤ) := by push_cast; ring
  simp only [feedAt, bracket, Pi.add_apply]
  rw [split, Int.cast_add, ← add_assoc, shift, round_add_intCast, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]

/-- `B` over `ℝ`. -/
private noncomputable abbrev qBasisR (q : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin m) ℝ :=
  (qBasisQ q A).map (↑)

/-- The lattice `q ℤ^m`. -/
private noncomputable abbrev qZ (m q : ℕ) : Submodule ℤ (Vec (Fin m)) :=
  latM ((q : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))

private theorem mem_latM_qBasisR (hq : 1 ≤ q) {y : Vec (Fin m)} :
    y ∈ latM (qBasisR q A) ↔ ∃ x ∈ qary q A, y = integerPoint x := by
  have cast (z : Fin m → ℤ) : (qBasisR q A *ᵥ fun j => (z j : ℝ)) = (integerPoint (qBasis q A *ᵥ z)).ofLp := by
    ext i
    simp [integerPoint, mulVec, dotProduct]
  simp only [mem_latM_iff_mulVec, mem_qary_iff_qBasis hq, cast]
  exact ⟨fun ⟨z, h⟩ => ⟨_, ⟨z, rfl⟩, WithLp.ofLp_injective 2 h⟩, fun ⟨_, ⟨z, rfl⟩, h⟩ => ⟨z, congrArg _ h⟩⟩

private theorem mem_qZ {y : Vec (Fin m)} : y ∈ qZ m q ↔ ∃ t, y = integerPoint ((q : ℤ) • t) := by
  refine mem_latM_iff_mulVec.trans (exists_congr fun t => ?_)
  simp [integerPoint, smul_mulVec, ← WithLp.ofLp_injective 2 |>.eq_iff, funext_iff]

private theorem isUnit_det_qBasisR (hq : 1 ≤ q) : IsUnit (qBasisR q A).det :=
  isUnit_det_map (Rat.castHom ℝ) (isUnit_det_qBasisQ hq)

private theorem spans_qZ (hq : 1 ≤ q) : IsFullRankLattice (qZ m q) := isFullRankLattice_latM (by simp; omega)

/-- PAPER. P03 Section 5.1: the dual of `A ℤ^n + q ℤ^m` is `q⁻¹ Λ^⊥(Aᵀ)`. -/
theorem mem_dual_qary (hq : 1 ≤ q) {w : EuclideanSpace ℝ (Fin m)} : w ∈ Euclid.dual (Common.latticeOf (qBasisQ q A)) ↔
    ∃ x : Fin m → ℤ, (∀ k, (q : ℤ) ∣ (Aᵀ *ᵥ x) k) ∧ ∀ i, w i = x i / q := by
  have : NeZero q := ⟨by omega⟩
  have lattice : Common.latticeOf (qBasisQ q A) = Common.qspan (A.map (Int.cast : ℤ → ZMod q))ᵀ :=
    Submodule.ext fun _ =>
    (mem_latM_qBasisR hq).trans (exists_congr fun _ =>
      and_congr (mem_qary.trans (Codes.mem_preimage_range A).symm) eq_comm)
  rw [lattice]
  refine (Common.mem_dual_qspan.trans Common.mem_qperp).trans (exists_congr fun x => and_congr ?_ ?_)
  · simp [funext_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd, mulVec, dotProduct]
  · simp [eq_div_iff (NeZero.ne (q : ℝ)), mul_comm]

/-- Proof of Corollary 5.2: `x = q d` for a short dual vector `d`. -/
theorem ShortDual.scaleUp (hq : 1 ≤ q) {r : ℝ} {d : RatVector m} (h : ShortDual (qBasisQ q A) r d) :
    ShortKernel q A (q * r) (scaleUp q d) := by
  obtain ⟨mem, ne, short⟩ := h
  obtain ⟨x, dvd, coord⟩ := (mem_dual_qary hq).1 mem
  have q_pos : (0 : ℝ) < q := by positivity
  have coordQ (i) : d i = x i / q := Rat.cast_injective (α := ℝ) (by push_cast; exact coord i)
  obtain rfl : P03.scaleUp q d = x := funext fun i => by
    rw [P03.scaleUp, coordQ, mul_div_cancel₀ _ (by positivity), Rat.num_intCast]
  have norm_eq : √(∑ i, P03.scaleUp q d i ^ 2 : ℤ) = q * ‖toSpace d‖ := by
    rw [EuclideanSpace.norm_eq, ← sqrt_sq q_pos.le, ← sqrt_mul (sq_nonneg _), Finset.mul_sum]
    push_cast
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [coord, norm_eq_abs, sq_abs]
    field_simp
  refine ⟨fun zero => ne (funext fun i => ?_), dvd, norm_eq.trans_le (by gcongr)⟩
  simp [coordQ i, zero]

/-! ## The parameters and the vector `s` -/

/-- Proof of Corollary 5.2: `p` is the least integer with `2^p ≥ 4 g m² (2q + 1/α) / δ`. -/
theorem fixP_spec (m q g : ℕ) (α2 δ : ℚ) :
    IsLeast {p : ℕ | 4 * g * m ^ 2 * (2 * q + 1 / √(α2 : ℝ)) / δ ≤ 2 ^ p} (fixP m q g α2 δ) := by
  obtain ⟨p, large⟩ := pow_unbounded_of_one_lt (4 * g * m ^ 2 * (2 * q + 1 / √(α2 : ℝ)) / δ) one_lt_two
  exact ⟨Nat.sInf_mem ⟨p, large.le⟩, fun _ => Nat.sInf_le⟩

/-- Proof of Corollary 5.2: `j` is the least integer with `2^j ≥ 8 n q / δ`. -/
theorem fixJ_spec : IsLeast {j : ℕ | 8 * n * q / δ ≤ 2 ^ j} (fixJ n q δ) :=
  ⟨le_two_pow_ceilLog (8 * n * q / δ), fun _ h => ceilLog_le_iff.2 h⟩

/-- A uniform integer in `[0, N)`, reduced modulo `q`. -/
private theorem tv_mod_le [NeZero q] (N : ℕ) [NeZero N] :
    ((uniformLaw (Fin N)).map fun k => (k.val : ZMod q)).totalVariation (uniformLaw _) ≤ q / N := by
  have reduced := (PMF.tv_map_le _ _ ((↑) : ℕ → ZMod q)).trans (tv_map_mod (NeZero.pos q) (NeZero.pos N))
  simpa [map_uniformBelow_zmod, uniformBelow_eq N, PMF.map_comp, Function.comp_def] using reduced

/-- The vector `s` that `𝒟` draws is within `n q 2^(-j)` of a uniform vector. -/
theorem tv_seed_le [NeZero q] :
    ((uniformLaw (Fin (n * j) → Bool)).map (vecOfBits n j q)).totalVariation (uniformLaw _) ≤
      n * q / 2 ^ j := by
  have number : Function.Bijective fun b : Fin j → Bool => (⟨_, Nat.ofBits_lt_two_pow b⟩ : Fin (2 ^ j)) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun b b' e => funext fun t => ?_, by simp⟩
    simpa [Nat.testBit_ofBits_lt _ _ t.2] using congrArg (·.1.testBit t) e
  have blocks : Function.Bijective fun (ω : Fin (n * j) → Bool) i t => ω (finProdFinEquiv (i, t)) :=
    ((finProdFinEquiv.symm.arrowCongr (.refl Bool)).trans (Equiv.curry ..)).bijective
  have law : (uniformLaw (Fin (n * j) → Bool)).map (vecOfBits n j q) =
      .pi fun _ => (uniformLaw (Fin (2 ^ j))).map fun k => (k.val : ZMod q) := by
    simp only [← PMF.map_uniform_of_bijective number, PMF.map_comp, ← PMF.map_pi]
    rw [PMF.pi_uniform, ← PMF.map_uniform_of_bijective blocks, PMF.map_comp]
    rfl
  rw [law, show uniformLaw (Fin n → ZMod q) = _ from PMF.pi_uniform.symm]
  simpa [mul_div_assoc] using PMF.tv_pi_le_card_mul fun _ : Fin n => tv_mod_le (q := q) (2 ^ j)

private theorem tv_wrapIdeal_le [NeZero q] {acc : (Fin m → ZMod (g * q)) → PMF Bool} (y : Grid p m) :
    (wrapIdeal q g A p acc y).totalVariation (wrap q g A p j acc y) ≤ n * q / 2 ^ j := by
  have := PMF.tv_bind_left ((uniformLaw (Fin (n * j) → Bool)).map (vecOfBits n j q)) (uniformLaw _)
    fun s => acc (feedAt q g (qBasisQ q A) A y s)
  rw [PMF.bind_map, PMF.tv_comm] at this
  simp only [wrap, feedAt_reduceMod]
  exact this.trans tv_seed_le

/-! ## Means over `s` -/

/-- The point `A s`. -/
private noncomputable def offset (A : Matrix (Fin m) (Fin n) ℤ) (s : Fin n → ZMod q) : Vec (Fin m) :=
  integerPoint (A *ᵥ fun k => (s k).val)

/-- The mean of `φ(z + A s)` for a uniform `s`. -/
private noncomputable def avg (q : ℕ) [NeZero q] (A : Matrix (Fin m) (Fin n) ℤ) (φ : Vec (Fin m) → ℝ)
    (z : Vec (Fin m)) : ℝ := (uniformLaw (Fin n → ZMod q)).expectation fun s => φ (z + offset A s)

section
variable {φ : Vec (Fin m) → ℝ} [NeZero q]

private theorem offset_add (s : Fin n → ZMod q) (s₀ : Fin n → ℤ) :
    ∃ u, offset A s + integerPoint (A *ᵥ s₀) = offset A (s + fun k => (s₀ k : ZMod q)) +
      integerPoint ((q : ℤ) • u) := by
  choose u hu using fun k => (ZMod.intCast_eq_intCast_iff_dvd_sub (s k + s₀ k).val ((s k).val + s₀ k) q).1 (by simp)
  have lift : (fun k => ((s k).val : ℤ)) + s₀ = (fun k => ((s k + s₀ k).val : ℤ)) + (q : ℤ) • u :=
    funext fun k => sub_eq_iff_eq_add'.1 (hu k)
  refine ⟨A *ᵥ u, ?_⟩
  rw [offset, offset, ← map_add integerPoint, ← map_add integerPoint, ← mulVec_add, lift, mulVec_add, mulVec_smul]
  rfl

omit [NeZero q] in
/-- The class modulo `q ℤ^m`. -/
private noncomputable abbrev classOf (q : ℕ) (z : Vec (Fin m)) : Euclid.Torus (qZ m q) := z

/-- `A s` is uniform in `L / q ℤ^m`: the law of its class does not change when a vector of `L` is added. -/
private theorem map_offset_add {y} (hy : y ∈ latM (qBasisR q A)) :
    (uniformLaw (Fin n → ZMod q)).map (fun s => classOf q (y + offset A s)) =
      (uniformLaw (Fin n → ZMod q)).map fun s => classOf q (offset A s) := by
  obtain ⟨_, hx, rfl⟩ := (mem_latM_qBasisR NeZero.one_le).1 hy
  obtain ⟨s₀, t, rfl⟩ := mem_qary.1 hx
  have shift (s) : classOf q (integerPoint (A *ᵥ s₀ + (q : ℤ) • t) + offset A s) =
      classOf q (offset A (s + fun k => (s₀ k : ZMod q))) := by
    obtain ⟨u, hu⟩ := offset_add (A := A) s s₀
    rw [map_add integerPoint, add_right_comm, add_comm _ (offset A s), hu, add_assoc]
    exact QuotientAddGroup.mk_add_of_mem _ (add_mem (mem_qZ.2 ⟨u, rfl⟩) (mem_qZ.2 ⟨t, rfl⟩))
  have invariant := PMF.map_add_right_uniform fun k => (s₀ k : ZMod q)
  rw [funext shift]
  simpa only [PMF.map_comp, Function.comp_def] using congrArg (PMF.map fun s => classOf q (offset A s)) invariant

/-- So the mean depends only on the coset `z + L`. -/
private theorem isAcceptOn_avg (h : IsAcceptOn (qZ m q) φ) : IsAcceptOn (latM (qBasisR q A)) (avg q A φ) := by
  have mem (z) : avg q A φ z ∈ Set.Icc 0 1 := PMF.ex_mem_Icc _ fun _ => ⟨h.nonneg _, h.le_one _⟩
  refine ⟨⟨?_, fun z => (mem z).1, fun z => (mem z).2⟩, fun y hy z => ?_⟩
  · have := h.measurable
    unfold avg
    simp only [PMF.ex_fintype]
    fun_prop
  have classes (w) : φ (z + w) = φ (z + (classOf q w).out) := by
    obtain ⟨u, hu⟩ := QuotientAddGroup.mk_out_eq_add (qZ m q).toAddSubgroup w
    rw [show (classOf q w).out = _ from hu, ← add_assoc, h.per _ u.2]
  have mean (v : (Fin n → ZMod q) → Vec (Fin m)) : (uniformLaw _).expectation (fun s => φ (z + v s)) =
      ((uniformLaw _).map fun s => classOf q (v s)).expectation fun c => φ (z + c.out) := by
    rw [PMF.ex_map_eq]
    exact congrArg _ (funext fun s => classes (v s))
  simp only [avg, add_assoc]
  rw [mean, mean, map_offset_add hy]

private theorem integral_avg (h : IsAcceptanceFunction φ) (μ : Measure (Vec (Fin m))) [IsFiniteMeasure μ] :
    ∫ z, avg q A φ z ∂μ = (uniformLaw (Fin n → ZMod q)).expectation fun s => ∫ z, φ (z + offset A s) ∂μ := by
  simp only [avg, PMF.ex_fintype, ← integral_const_mul]
  exact integral_finsetSum _ fun s _ => (h.comp (measurable_add_const _)).integrable.const_mul _

/-- For uniform `z` the point `z + A s` is uniform modulo `q ℤ^m`. -/
private theorem integral_avg_unif (h : IsAcceptOn (qZ m q) φ) :
    ∫ z, avg q A φ z ∂unif (latM (qBasisR q A)) = ∫ z, φ z ∂unif (qZ m q) := by
  have hq : 1 ≤ q := NeZero.one_le
  have := (spans_qZ (m := m) hq).isProbabilityMeasure_unif
  have sub : qZ m q ≤ latM (qBasisR q A) := fun y hy => by
    obtain ⟨t, rfl⟩ := mem_qZ.1 hy
    exact (mem_latM_qBasisR hq).2 ⟨_, smul_mem_qary t, rfl⟩
  have sublattice : ∫ z, avg q A φ z ∂unif (latM (qBasisR q A)) = ∫ z, avg q A φ z ∂unif (qZ m q) :=
    (spans_qZ hq).mean_comp (.refl ℝ _) sub (isAcceptOn_avg h) (isFullRankLattice_latM (isUnit_det_qBasisR hq).ne_zero)
  rw [sublattice, integral_avg h.toIsAcceptanceFunction]
  simp only [(spans_qZ hq).integral_shift h.measurable h.per, PMF.ex_const]

/-- The coordinates of a point that is uniform modulo `q ℤ^m` have the density `1` modulo `1`. -/
private theorem densityMod_unif (i : Fin m) : DensityMod (unif (qZ m q)) (· i) 1 := by
  obtain ⟨b, lat_b, coord⟩ := exists_basis_latM (B := (q : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) (by simp [NeZero.ne q])
  have cell := map_unif_eq_cube b (g := fun z => ((z i : ℝ) : UnitAddCircle))
    (AddCircle.measurable_mk'.comp (by fun_prop)) fun y hy x => by
      obtain ⟨t, rfl⟩ := mem_qZ.1 (lat_b ▸ hy)
      exact (AddCircle.coe_add ..).trans
        (add_eq_left.2 ((AddCircle.coe_eq_zero_iff 1).2 ⟨q * t i, by simp [integerPoint]⟩))
  simp only [coord, lat_b, cube_eq_pi] at cell
  have scaled := (densityMod_int_mul (m := q) (mod_cast NeZero.ne q)).comp
    (measurePreserving_eval (fun _ : Fin m => volume.restrict (Set.Ico (0 : ℝ) 1)) i)
  refine ⟨by fun_prop, fun S hS => ?_⟩
  rw [← Measure.map_apply (by fun_prop) hS, cell, Measure.map_apply (by fun_prop) hS]
  simpa [smul_mulVec] using scaled.le S hS

end

/-! ## Rounding -/

/-- `ι = m q 2^(-p-1)` -/
@[expose] noncomputable def iota (m q p : ℕ) : ℝ := m * q / 2 ^ (p + 1)

/-- The points with a coordinate within `ι` of `g⁻¹(ℤ + 1/2)`. -/
private def bad (m g : ℕ) (ι : ℝ) : Set (Vec (Fin m)) := ⋃ i, (· i) ⁻¹' ((↑) ⁻¹' Common.cellEdge g (1 / 2) ι)

variable {ι : ℝ} {f : (Fin m → ZMod (g * q)) → ℝ}

private theorem real_mem {acc : (Fin m → ZMod (g * q)) → PMF Bool} (y) : (acc y).real true ∈ Set.Icc 0 1 :=
  ⟨PMF.real_nonneg .., PMF.real_le_one ..⟩

private theorem measurable_bracket : Measurable fun z : Vec (Fin m) => bracket g q z.ofLp :=
  .of_eval fun i => (measurable_of_countable (Int.cast : ℤ → ZMod (g * q))).comp
    (Real.measurable_round.comp (f := fun z : Vec (Fin m) => g * z i) (by fun_prop))

private theorem measurableSet_bad : MeasurableSet (bad m g ι) :=
  .iUnion fun i => (Common.measurableSet_cellEdge.preimage (by fun_prop)).preimage (by fun_prop)

/-- The union bound over the coordinates. -/
private theorem integral_bad_le [NeZero g] {μ : Measure (Vec (Fin m))} [IsProbabilityMeasure μ] {c : ℝ} (hι : 0 ≤ ι)
    (h : ∀ i, DensityMod μ (· i) c) : ∫ z, (bad m g ι).indicator 1 z ∂μ ≤ 2 * g * m * ι * c := by
  rw [integral_indicator_one measurableSet_bad]
  exact (DensityMod.real_iUnion_cellEdge_le h _ hι).trans_eq (by simp; ring)

/-- Each coordinate of `z + x` is normal, and the density of its reduction modulo `1` is at most `1 + 1/τ`. -/
private theorem densityMod_gauss {τ : ℝ} (hτ : 0 < τ) (x : Vec (Fin m)) (i : Fin m) :
    DensityMod ((gaussianMeasure (Vec (Fin m)) τ).map (· + x)) (· i) (1 + 1 / τ) := by
  refine .map ⟨by fun_prop, rfl⟩ (by fun_prop) ?_
  simpa [EuclideanSpace.inner_single_left, add_comm] using
    (Common.densityMod_inner (s := τ) (v := EuclideanSpace.single i (1 : ℝ)) (by simpa)).const_add (x i)

/-- `B y ∈ z + B v + L`, and the entries of `B v` are at most `ι`. -/
private theorem exists_rep (hq : 1 ≤ q) (p : ℕ) (z : Vec (Fin m)) : ∃ w : Vec (Fin m), (∀ i, |w i| ≤ iota m q p) ∧
    ∃ l ∈ latM (qBasisR q A), (fun i => ((qBasisQ q A *ᵥ fracVec (roundP p ((qBasisR q A)⁻¹ *ᵥ z.ofLp))) i : ℝ)) =
      (z + w + l).ofLp := by
  set x := (qBasisR q A)⁻¹ *ᵥ z.ofLp with hx
  have z_eq : z.ofLp = qBasisR q A *ᵥ x := by
    rw [hx, mulVec_inv_cancel _ (isUnit_det_qBasisR hq)]
  choose k hk using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub (round (2 ^ p * x i)) (roundP p x i).val (2 ^ p)).1
    (by simp [roundP])
  set v : Fin m → ℝ := fun i => round (2 ^ p * x i) / 2 ^ p - x i with hv
  have small (i) : |v i| ≤ 1 / 2 ^ (p + 1) := by
    rw [show v i = -(2 ^ p * x i - round (2 ^ p * x i)) / 2 ^ p by simp [hv, field]]
    logs [abs_sub_round (2 ^ p * x i)]
  have entry (i j) : |qBasisR q A i j| ≤ q := by
    have ⟨nonneg, le⟩ := qBasis_mem (A := A) hq i j
    simpa using (mod_cast (abs_of_nonneg nonneg).trans_le le : |(qBasis q A i j : ℝ)| ≤ q)
  have rep (j) : (fracVec (roundP p x) j : ℝ) = x j + v j + k j := by
    have : ((roundP p x j).val : ℝ) - round (2 ^ p * x j) = 2 ^ p * k j := mod_cast hk j
    simp [fracVec, hv, sub_eq_iff_eq_add'.1 this, field, -ZMod.natCast_val]
  refine ⟨WithLp.toLp 2 (qBasisR q A *ᵥ v), fun i => ?_, WithLp.toLp 2 (qBasisR q A *ᵥ fun i => k i),
    mem_latM_iff_mulVec.2 ⟨k, rfl⟩, ?_⟩
  · calc _ ≤ (∑ j, |qBasisR q A i j|) * (1 / 2 ^ (p + 1)) := abs_dotProduct_le _ small
      _ ≤ (∑ _ : Fin m, (q : ℝ)) * (1 / 2 ^ (p + 1)) := by gcongr; exact entry ..
      _ = _ := by simp [iota, div_eq_mul_inv]
  · simp only [WithLp.ofLp_add, z_eq, ← mulVec_add]
    ext i
    simp [mulVec, dotProduct, rep]

variable [NeZero g]

private theorem bracket_add (z : Vec (Fin m)) (x : Fin m → ℤ) :
    bracket g q (z + (g : ℝ)⁻¹ • integerPoint x).ofLp = bracket g q z.ofLp + fun i => (x i : ZMod (g * q)) := by
  ext i
  simp [bracket, integerPoint, mul_add, NeZero.ne g]

private theorem bracket_add_integerPoint (z : Vec (Fin m)) (x : Fin m → ℤ) :
    bracket g q (z + integerPoint x).ofLp = bracket g q z.ofLp + fun i => ((g * x i : ℤ) : ZMod (g * q)) := by
  rw [← bracket_add]
  congr 3
  ext i
  simp [integerPoint, NeZero.ne g]

private theorem periodic_bracket : Euclid.Periodic (qZ m q) fun z => bracket g q z.ofLp := fun y hy z => by
  obtain ⟨t, rfl⟩ := mem_qZ.1 hy
  ext i
  simp only [bracket_add_integerPoint]
  rw [Pi.add_apply, add_eq_left, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨t i, by simp [mul_assoc]⟩

omit [NeZero g] in
private theorem isAcceptOn_bad : IsAcceptOn (qZ m q) ((bad m g ι).indicator 1) := by
  refine isAcceptOn_indicator measurableSet_bad fun y hy z => ?_
  obtain ⟨t, rfl⟩ := mem_qZ.1 hy
  simp [bad, integerPoint, (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨_, zsmul_one _⟩]

omit [NeZero g] in
/-- `[x + w] = [x]` unless some coordinate of `x` lies within `ι` of `g⁻¹(ℤ + 1/2)`. -/
private theorem abs_bracket_sub_le (hf : ∀ y, f y ∈ Set.Icc 0 1) {w : Vec (Fin m)} (hw : ∀ i, |w i| ≤ ι)
    (x : Vec (Fin m)) : |f (bracket g q (x + w).ofLp) - f (bracket g q x.ofLp)| ≤ (bad m g ι).indicator 1 x := by
  by_cases h : x ∈ bad m g ι
  · rw [Set.indicator_of_mem h, Pi.one_apply, ← sub_zero 1]
    exact abs_sub_le_of_le_of_le (hf _).1 (hf _).2 (hf _).1 (hf _).2
  · have same : bracket g q (x + w).ofLp = bracket g q x.ofLp := funext fun i => congrArg _
      (Common.round_eq_of_notMem_cellEdge (fun near => h (Set.mem_iUnion.2 ⟨i, near⟩)) (by simpa using hw i))
    rw [same, sub_self, abs_zero, Set.indicator_of_notMem h]

variable [NeZero q]

private theorem isAcceptOn_bracket (hf : ∀ y, f y ∈ Set.Icc 0 1) :
    IsAcceptOn (qZ m q) fun z => f (bracket g q z.ofLp) :=
  ⟨⟨(measurable_of_finite f).comp measurable_bracket, fun _ => (hf _).1, fun _ => (hf _).2⟩,
    fun y hy z => congrArg f (periodic_bracket y hy z)⟩

/-! ## The case of a uniform `s` -/

/-- The acceptance probabilities of `𝒟` with a uniform `s` and of `𝒟₀` at `[z + A s]`, for any law of `z`. -/
private theorem abs_integral_sub_le (hf : ∀ y, f y ∈ Set.Icc 0 1) (μ : Measure (Vec (Fin m))) [IsProbabilityMeasure μ] :
    |∫ z, accFn (qBasisR q A) p (fun y => (uniformLaw _).expectation fun s => f (feedAt q g (qBasisQ q A) A y s))
    z
      ∂μ -
      ∫ z, avg q A (fun z => f (bracket g q z.ofLp)) z ∂μ| ≤
        ∫ z, avg q A ((bad m g (iota m q p)).indicator 1) z ∂μ := by
  have exact := isAcceptOn_avg (A := A) (isAcceptOn_bracket hf)
  have near := isAcceptOn_avg (A := A) (isAcceptOn_bad (q := q) (g := g) (ι := iota m q p))
  have grid :=
    isAcceptOn_accFn (p := p)
      (acc := fun y => (uniformLaw _).expectation fun s => f (feedAt q g (qBasisQ q A) A y s))
    (isUnit_det_qBasisR (A := A) (NeZero.one_le (n := q))) fun y => PMF.ex_mem_Icc _ fun _ => hf _
  rw [← integral_sub grid.integrable exact.integrable]
  refine abs_integral_le_integral_abs.trans (integral_mono (grid.integrable.sub exact.integrable).abs
    near.integrable fun z => ?_)
  obtain ⟨w, small, l, hl, rep⟩ := exists_rep (A := A) (NeZero.one_le (n := q)) p z
  have feed (s) :
      feedAt q g (qBasisQ q A) A (roundP p ((qBasisR q A)⁻¹ *ᵥ z.ofLp)) s =
        bracket g q (z + w + l + offset A s).ofLp := by
    ext i
    rw [WithLp.ofLp_add, ← rep]
    simp [feedAt, bracket, ← Rat.round_cast (α := ℝ), offset, integerPoint]
  have coset :
      accFn (qBasisR q A) p (fun y => (uniformLaw _).expectation fun s => f (feedAt q g (qBasisQ q A) A y s)) z =
      avg q A (fun z => f (bracket g q z.ofLp)) (z + w) := by
    rw [← exact.per l hl]
    simp only [accFn, avg, feed]
  simp only [coset, avg]
  rw [← PMF.HasEx.ex_sub]
  refine PMF.abs_ex_le_ex fun s _ => ?_
  rw [add_right_comm]
  exact abs_bracket_sub_le hf small _

/-- For Gaussian `z` the point `[z + A s]` is `A s + e'`. -/
private theorem map_bracket_gauss (α : ℝ) (s : Fin n → ZMod q) :
    (gaussianMeasure (Vec (Fin m)) (α * q)).map (fun z => bracket g q (z + offset A s).ofLp) =
      (roundedAt q g α A s).toMeasure := by
  rw [gaussianMeasure_eq_pi, roundedAt, ← PMF.toMeasure_map _ _ (measurable_of_countable _),
    Common.toMeasure_pi_floorLaw_mul (fun _ => g) fun _ => α * q,
    Measure.map_map (measurable_bracket.fun_comp (measurable_add_const _)) (by fun_prop),
    Measure.map_map (measurable_of_countable _) (.of_eval fun i => .floor (by fun_prop))]
  congr 1 with z i
  simp only [Function.comp, offset, bracket_add_integerPoint, Pi.add_apply]
  simp [bracket, round_eq, add_comm]

/-- A point that is uniform modulo `q ℤ^m` is rounded to a uniform point. -/
private theorem map_bracket_uniformLaw :
    (unif (qZ m q)).map (fun z => bracket g q z.ofLp) = (uniformLaw _).toMeasure := by
  rw [toMeasure_uniform]
  refine (spans_qZ NeZero.one_le).map_unif_eq_uniformOn measurable_bracket periodic_bracket fun k =>
    ⟨(g : ℝ)⁻¹ • integerPoint fun i => (k i).val, fun z => ?_⟩
  simp only [bracket_add, Int.cast_natCast, ZMod.natCast_zmod_val]

variable {acc : (Fin m → ZMod (g * q)) → PMF Bool} {α : ℝ}

/-- The case of a uniform `s`, Gaussian `z` of width `τ = α q`. -/
theorem wrapIdeal_gauss (hα : 0 < α) :
    |Cryptography.acceptProbability ((noiseOnGrid (qBasisQ q A) p (α * q)).bind (wrapIdeal q g A p acc)) -
      Cryptography.acceptProbability ((rounded q g α A).bind acc)| ≤ 2 * g * m * iota m q p * (1 + 1 / (α * q)) := by
  have τ_pos : 0 < α * q := mul_pos hα (mod_cast NeZero.pos q)
  have near := abs_integral_sub_le (A := A) (p := p) (real_mem (acc := acc)) (gaussianMeasure _ (α * q))
  rw [integral_avg (isAcceptOn_bracket real_mem).toIsAcceptanceFunction,
    integral_avg (isAcceptOn_bad (q := q)).toIsAcceptanceFunction] at near
  rw [acc_eq_ex, acc_eq_ex, ex_noiseOnGrid, rounded, PMF.HasEx.ex_bind]
  simp only [wrapIdeal, PMF.real_bind, ← PMF.integral_comp_eq_ex (measurable_bracket.fun_comp (measurable_add_const _))
    (map_bracket_gauss α _)]
  refine near.trans (PMF.ex_le fun s _ => ?_)
  rw [← integral_map (measurable_add_const _).aemeasurable (isAcceptOn_bad (q := q)).measurable.aestronglyMeasurable]
  exact integral_bad_le (by unfold iota; positivity) (densityMod_gauss τ_pos _)

/-- The case of a uniform `s`, uniform `z`. -/
theorem wrapIdeal_uniformLaw :
    |Cryptography.acceptProbability ((uniformLaw _).bind (wrapIdeal q g A p acc)) -
      Cryptography.acceptProbability ((uniformLaw _).bind acc)| ≤
      2 * g * m * iota m q p := by
  have unit := isUnit_det_qBasisR (A := A) (NeZero.one_le (n := q))
  have := (isFullRankLattice_latM unit.ne_zero).isProbabilityMeasure_unif
  have := (spans_qZ (m := m) (NeZero.one_le (n := q))).isProbabilityMeasure_unif
  have near := abs_integral_sub_le (A := A) (p := p) (real_mem (acc := acc)) (unif (latM (qBasisR q A)))
  rw [integral_avg_unif (isAcceptOn_bracket real_mem), integral_avg_unif isAcceptOn_bad] at near
  rw [acc_eq_ex, acc_eq_ex, ← PMF.integral_comp_eq_ex measurable_bracket map_bracket_uniformLaw,
    ← PMF.integral_comp_eq_ex
    (measurable_roundP.fun_comp (by fun_prop)) ((map_unif_roundP unit).trans toMeasure_uniform.symm)]
  simp only [wrapIdeal, PMF.real_bind]
  exact near.trans ((integral_bad_le (by unfold iota; positivity) densityMod_unif).trans_eq (mul_one _))

/-- The advantage of `𝒟` at width `τ = α q` is at least `δ/2`. -/
theorem half_le_advantage (hm : 1 ≤ m) (hα : 0 < α2) (hδ : 0 < δ)
    (h : (δ : ℝ) ≤ Cryptography.testAdvantage acc (rounded q g √α2 A) (uniformLaw _)) :
    (δ : ℝ) / 2 ≤ advantage (qBasisQ q A) (fixP m q g α2 δ) (√α2 * q) (wrap q g A _ (fixJ n q δ) acc) := by
  have δ_pos : (0 : ℝ) < δ := mod_cast hδ
  have α_pos : 0 < √(α2 : ℝ) := sqrt_pos.2 (mod_cast hα)
  have p_large := (fixP_spec m q g α2 δ).1
  have j_large : (8 * n * q / δ : ℝ) ≤ 2 ^ fixJ n q δ := mod_cast (fixJ_spec (n := n) (q := q) (δ := δ)).1
  set p := fixP m q g α2 δ
  set j := fixJ n q δ
  have seed_err : (n * q / 2 ^ j : ℝ) ≤ δ / 8 := by logs
  have round_err : (2 * g * m * iota m q p * (2 + 1 / (√α2 * q)) : ℝ) ≤ δ / 4 :=
    calc _ = 4 * g * m ^ 2 * (2 * q + 1 / √(α2 : ℝ)) / δ * δ / (4 * 2 ^ p) := by unfold iota; field
      _ ≤ _ := by logs [show _ ≤ (2 : ℝ) ^ p from p_large]
  have gauss := abs_le.1 (wrapIdeal_gauss (A := A) (p := p) (acc := acc) α_pos)
  have unif := abs_le.1 (wrapIdeal_uniformLaw (A := A) (p := p) (acc := acc))
  have ideal : δ - 2 * g * m * iota m q p * (2 + 1 / (√α2 * q)) ≤
      advantage (qBasisQ q A) p (√α2 * q) (wrapIdeal q g A p acc) := by
    rw [Cryptography.testAdvantage, Cryptography.signedAdvantage, le_abs] at h
    rw [advantage, Cryptography.testAdvantage, Cryptography.signedAdvantage, le_abs]
    exact h.imp (fun h => by linarith) fun h => by linarith
  have drawn := Cryptography.adv_le_add
    (fun x => (PMF.tv_comm ..).trans_le (tv_wrapIdeal_le (A := A) (j := j) (acc := acc) x))
    (noiseOnGrid (qBasisQ q A) p (√α2 * q)) (uniformLaw _)
  calc (δ : ℝ) / 2 ≤ δ - 2 * g * m * iota m q p * (2 + 1 / (√α2 * q)) - δ / 4 := by linarith
    _ ≤ _ := by unfold advantage at ideal ⊢; linarith

end QL.P03
