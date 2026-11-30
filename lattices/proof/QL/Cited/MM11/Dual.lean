/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.LWE.MM11
public import QL.Text.Alg.Loops.Close
public import QL.Run.Texts.Draw
public import QL.Prob.Uniform.Matrix
import QL.LinAlg.Finite.FullRank
import QL.Data.ZModule.Subgroup
import QL.Num.Special.Exp
import QL.Num.Series.EulerFunction
import QL.LinAlg.Field.Rank
public import QL.Prob.Sampling.Reject
public import QL.Text.Alg.Cost.Spaced
public import QL.Text.Alg.Value.Det
public import QL.LinAlg.Echelon.Elimination
import QL.LinAlg.Field.RowOperations

/-! # [MM11] Lemmas 4.8 and 4.9: the duality between LWE and knapsacks over `ℤ_q^k` -/

public section

namespace QL.MM11

open Common Alg PMF Finset Matrix

variable {q n m k a b p : ℕ} [Fact q.Prime]

/-- A method for kernels. -/
instance kernels (q : ℕ) [Fact q.Prime] (k a b : ℕ) : (kernelTask q k a b).Method :=
  ⟨fun A => Echelon.kerRows k Aᵀ, fun A ⟨size, indep⟩ =>
    have ⟨rows, span⟩ := Echelon.kerRows_spec (h := k) (A := Aᵀ)
      (by rwa [rank_eq_card_iff_row.2 indep, Fintype.card_fin])
    ⟨rows, Matrix.ext fun i j => (dotProduct_comm ..).trans
      (congrFun (span.le (Submodule.subset_span ⟨i, rfl⟩)) j)⟩⟩

/-! ## Nonsingular matrices -/

variable (q) in
/-- The unimodular matrices. -/
@[expose] def units (k : ℕ) : Finset (Matrix (Fin k) (Fin k) (ZMod q)) := {U | U.det ≠ 0}

variable (q) in
open Classical in
/-- The matrices whose columns generate `ℤ_q^k`. -/
@[expose]
noncomputable def onto (k a : ℕ) : Finset (Matrix (Fin k) (Fin a) (ZMod q)) := {G | LinearIndependent (ZMod q) G.row}

/-- Those with `G A = 0`. -/
@[expose] noncomputable def annihilators (k : ℕ) (A : Matrix (Fin a) (Fin b) (ZMod q)) :
    Finset (Matrix (Fin k) (Fin a) (ZMod q)) := (onto q k a).filter (· * A = 0)

theorem mem_onto {G : Matrix (Fin k) (Fin a) (ZMod q)} : G ∈ onto q k a ↔ LinearIndependent (ZMod q) G.row := by
  simp [onto]

theorem mem_annihilators {A : Matrix (Fin a) (Fin b) (ZMod q)} {G} :
    G ∈ annihilators k A ↔ (kernelTask q k a b).IsSolution A G := by
  simp [annihilators, mem_onto, kernelTask]

private theorem units_nonempty : (units q k).Nonempty := ⟨1, by simp [units]⟩

/-- The bound `q^(-j) / (q - 1)` for the share of the singular matrices with `j` more columns than rows. -/
@[expose] noncomputable def singular (q j : ℕ) : ℝ := ((q : ℝ) ^ j)⁻¹ * (q - 1 : ℝ)⁻¹

/-- [MM11] Lemma 4.8, proof: a random matrix is rarely singular (printed with the weaker bound `q^(1 - j)`). -/
theorem pr_singular_le (size : k + b = a) :
    (uniformLaw (Matrix (Fin k) (Fin a) (ZMod q))).prob {G | LinearIndependent (ZMod q) G.row}ᶜ ≤ singular q b := by
  have share := Matrix.one_sub_le_card_rank_div (ZMod q) (r := k) (n := a) (by omega)
  rw [Nat.card_zmod, show a - k = b by omega] at share
  simp only [pr_compl, PMF.pr_uniform_natCard, singular, ← rank_eq_card_iff_row, Fintype.card_fin]
  exact sub_le_comm.1 share

private theorem onto_nonempty (size : k + b = a) : (onto q k a).Nonempty :=
  ⟨(1 : Matrix (Fin a) (Fin a) (ZMod q)).submatrix (Fin.castLE (by omega)) id, mem_onto.2
    ((linearIndependent_rows_iff_isUnit.2 isUnit_one).comp _ (Fin.castLE_injective _))⟩

private theorem tv_onto_le (size : k + b = a) :
    (uniformOnSet (onto q k a)).totalVariation (uniformLaw _) ≤ singular q b := by
  classical
  have ne := onto_nonempty (q := q) size
  have card_pos : (0 : ℝ) < #(onto q k a) := mod_cast ne.card_pos
  refine (tv_le_of_real_le fun G => ?_).trans' (tv_comm ..).le
  have share := pr_singular_le (q := q) size
  rw [pr_compl, pr_uniform] at share
  rw [PMF.real_uniform, real, uniformOnSet_apply ne]
  split_ifs
  · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, ← div_eq_mul_inv, div_le_iff₀ card_pos, inv_mul_eq_div]
    convert sub_le_comm.1 share using 3
    simp [onto]
  · simp

private theorem span_eq_ker {A : Matrix (Fin a) (Fin b) (ZMod q)} {G} (inst : (kernelTask q k a b).IsInstance A)
    (sol : (kernelTask q k a b).IsSolution A G) :
    Submodule.span (ZMod q) (Set.range G) = LinearMap.ker Aᵀ.mulVecLin := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)) ?_
  · exact funext fun j => (dotProduct_comm ..).trans (congrFun (congrFun sol.2 i) j)
  · have rank := Aᵀ.finrank_ker_add_rank
    simp only [rank_eq_card_iff_row.2 (show LinearIndependent _ Aᵀ.row from inst.2), Fintype.card_fin] at rank
    exact (finrank_span_eq_card sol.1).trans ((Fintype.card_fin k).trans (by linarith [inst.1]))

/-- The generators of the vectors `g` with `g A = 0` differ by unimodular factors. -/
private theorem bijOn_mul {A : Matrix (Fin a) (Fin b) (ZMod q)} {G} (inst : (kernelTask q k a b).IsInstance A)
    (sol : (kernelTask q k a b).IsSolution A G) :
    Set.BijOn (fun U : Matrix (Fin k) (Fin k) (ZMod q) => U * G) (units q k) (annihilators k A) := by
  obtain ⟨R, hR⟩ := exists_mul_eq_one_of_row sol.1
  refine ⟨fun U hU => mem_annihilators.2 ⟨?_, by rw [Matrix.mul_assoc, sol.2, Matrix.mul_zero]⟩,
    fun U _ U' _ same => ?_, fun G' hG' => ?_⟩
  · have unit : IsUnit U.det := isUnit_iff_ne_zero.2 (mem_filter.1 hU).2
    rw [← rank_eq_card_iff_row, rank_mul_eq_right_of_isUnit_det _ _ unit, rank_eq_card_iff_row]
    exact sol.1
  · simpa [Matrix.mul_assoc, hR] using congrArg (· * R) same
  · obtain ⟨U, rfl⟩ := rowEquivalent_of_span_eq
      ((span_eq_ker inst (mem_annihilators.1 hG')).trans (span_eq_ker inst sol).symm)
    exact ⟨U, mem_filter.2 ⟨mem_univ _, U.det_ne_zero⟩, rfl⟩

/-- The rows of `G` generate the vectors `g` with `g A = 0`. -/
private theorem exists_mulVec_eq {A : Matrix (Fin a) (Fin b) (ZMod q)} {G} (inst : (kernelTask q k a b).IsInstance A)
    (sol : (kernelTask q k a b).IsSolution A G) {v} (hv : Aᵀ *ᵥ v = 0) : ∃ t, Gᵀ *ᵥ t = v := by
  have mem : v ∈ Submodule.span (ZMod q) (Set.range G) := span_eq_ker inst sol ▸ hv
  simpa [mulVec_transpose, vecMul_eq_sum] using (Submodule.mem_span_range_iff_exists_fun _).1 mem

private theorem card_annihilators (size : k + b = a) {B : Matrix (Fin b) (Fin a) (ZMod q)} (hB : B ∈ onto q b a) :
    #(annihilators k Bᵀ) = #(units q k) :=
  have inst : (kernelTask q k a b).IsInstance Bᵀ := ⟨size, mem_onto.1 hB⟩
  (card_nbij _ (bijOn_mul inst ((kernels q k a b).spec _ inst)).mapsTo
    (bijOn_mul inst ((kernels q k a b).spec _ inst)).injOn (bijOn_mul inst ((kernels q k a b).spec _ inst)).surjOn).symm

variable (q) in
/-- The pairs `(Aᵀ, G)` of nonsingular matrices with `G A = 0`. -/
private noncomputable def pairs (a b k : ℕ) :
    Finset (Matrix (Fin b) (Fin a) (ZMod q) × Matrix (Fin k) (Fin a) (ZMod q)) :=
  (onto q b a ×ˢ onto q k a).filter fun z => z.2 * z.1ᵀ = 0

private theorem swap_mem_pairs {z} (h : z ∈ pairs q a b k) : z.swap ∈ pairs q a k b := by
  simp only [pairs, mem_filter, mem_product] at h ⊢
  exact ⟨h.1.symm, by simpa using congrArg transpose h.2⟩

private theorem bind_eq_pairs (size : k + b = a) :
    ((uniformOnSet (onto q b a)).bind fun B => (uniformOnSet (annihilators k Bᵀ)).map (B, ·)) =
      uniformOnSet (pairs q a b k) :=
  bind_uniformOnSet (onto_nonempty ((add_comm ..).trans size)) _ units_nonempty.card_pos fun _ => card_annihilators size

/-- If `A` is chosen at random among all nonsingular matrices, then so is `G`. -/
private theorem bind_annihilators (size : k + b = a) :
    ((uniformOnSet (onto q b a)).bind fun B => uniformOnSet (annihilators k Bᵀ)) = uniformOnSet (onto q k a) := by
  have size' : b + k = a := (add_comm ..).trans size
  obtain ⟨B, hB⟩ := onto_nonempty (q := q) size'
  obtain ⟨G, hG⟩ := card_pos.1 ((card_annihilators size hB).symm ▸ units_nonempty.card_pos)
  have ne : (pairs q a b k).Nonempty := ⟨(B, G), by simpa [pairs, hB, annihilators] using hG⟩
  have swapped := map_uniformOnSet_of_bijOn (t := pairs q a k b) (f := Prod.swap) ne
    ⟨fun _ => swap_mem_pairs, Prod.swap_injective.injOn, fun z hz => ⟨z.swap, swap_mem_pairs hz, rfl⟩⟩
  rw [← bind_eq_pairs size, ← bind_eq_pairs size'] at swapped
  simpa [pmf] using congrArg (PMF.map Prod.fst) swapped

/-- The law of `dual`, for exact uniform choices. -/
@[expose]
noncomputable def dualLaw [Kernels q] (k : ℕ) (A : Matrix (Fin a) (Fin b) (ZMod q)) :
    PMF (Matrix (Fin k) (Fin a) (ZMod q)) :=
  (uniformOnSet (units q k)).map (· * (kernelTask q k a b).run A)

/-- For a uniform matrix `A`, the matrix `G` is nearly uniform; what follows may use `G A = 0`. -/
theorem tv_dualLaw_le [Kernels q] {γ : Type} (size : k + b = a) {F : Matrix (Fin a) (Fin b) (ZMod q) → _ → PMF γ}
    {F' : _ → PMF γ} (same : ∀ A G, (kernelTask q k a b).IsInstance A → (kernelTask q k a b).IsSolution A G →
      F A G = F' G) :
    ((uniformLaw _).bind fun A => (dualLaw k A).bind (F A)).totalVariation ((uniformLaw _).bind F') ≤
      singular q k + singular q b := by
  have size' : b + k = a := (add_comm ..).trans size
  have nonsingular : ((uniformOnSet (onto q b a)).bind fun B => (dualLaw k Bᵀ).bind (F Bᵀ)) =
      (uniformOnSet (onto q k a)).bind F' := by
    same_draws [← bind_annihilators size] with B
    have inst : (kernelTask q k a b).IsInstance Bᵀ :=
      ⟨size, mem_onto.1 ((mem_support_uniformOnSet (onto_nonempty size')).1 hB)⟩
    have bij := bijOn_mul inst (Search.Method.spec _ inst)
    rw [dualLaw, Search.run, map_uniformOnSet_of_bijOn units_nonempty bij]
    exact bind_congr_support fun G hG => same _ _ inst (mem_annihilators.1
      ((mem_support_uniformOnSet ⟨_, bij.mapsTo units_nonempty.choose_spec⟩).1 hG))
  rw [← uniformLaw_map_transpose, bind_map']
  refine (tv_triangle _ ((uniformOnSet (onto q k a)).bind F') _).trans (add_le_add ?_ ?_)
  · exact nonsingular ▸ (tv_bind_left ..).trans ((tv_comm ..).trans_le (tv_onto_le size'))
  · exact (tv_bind_left ..).trans (tv_onto_le size)

/-! ## The two lemmas, for exact uniform choices -/

/-- The law of `toKnapsack`. -/
@[expose] noncomputable def toKnapsackLaw [Kernels q] (k : ℕ) (x : Samples (ZMod q) (ZMod q) m n) :
    PMF (Knapsack q k m) :=
  (dualLaw k x.1).map fun G => (G, G *ᵥ x.2)

/-- The law of `toLWE`. -/
@[expose] noncomputable def toLWELaw [Kernels q] (n : ℕ) (y : Knapsack q k m) : PMF (Samples (ZMod q) (ZMod q) m n) :=
  (dualLaw n y.1ᵀ).bind fun A => (uniformLaw _).map fun s => (Aᵀ, Aᵀ *ᵥ s + solveMod y.1 y.2)

variable (χ : PMF (Fin m → ZMod q))

/-- Instances of the knapsack problem with inputs of law `χ`, and their inputs. -/
@[expose] noncomputable def planted (k : ℕ) : PMF (Knapsack q k m × (Fin m → ZMod q)) :=
  (uniformLaw _).bind fun G => χ.map fun e => ((G, G *ᵥ e), e)

/-- [MM11] Lemma 4.8. -/
theorem tv_toKnapsackLaw_le [Kernels q] (size : k + n = m) (s : Fin n → ZMod q) :
    ((uniformLaw _).bind fun A => χ.bind fun e => (toKnapsackLaw k (A, A *ᵥ s + e)).map (·, e)).totalVariation
      (planted χ k) ≤
      singular q k + singular q n := by
  simp only [toKnapsackLaw, PMF.map_map, bind_map_comm χ]
  refine tv_dualLaw_le size fun A G _ sol => ?_
  simp [mulVec_add, sol.2]

/-- [MM11] Lemma 4.9, knapsack instances. -/
theorem tv_toLWELaw_planted_le [Kernels q] (size : k + n = m) :
    (((planted χ k).map Prod.fst).bind (toLWELaw n)).totalVariation (lweSamples (uniformLaw _) χ) ≤
      singular q n + singular q k := by
  have target : lweSamples (uniformLaw _) χ = (uniformLaw (Matrix (Fin n) (Fin m) (ZMod q))).bind fun A =>
      χ.bind fun e => (uniformLaw _).map fun s => (Aᵀ, Aᵀ *ᵥ s + e) := by
    unfold lweSamples lweSamplesAt
    rw [PMF.bind_comm, ← uniformLaw_map_transpose (ι := Fin n), bind_map']
    simp only [bind_map_comm χ]
  rw [target, planted, ← uniformLaw_map_transpose (ι := Fin m) (κ := Fin k)]
  simp only [toLWELaw, pmf, PMF.bind_comm χ (dualLaw _ _), transpose_transpose]
  refine tv_dualLaw_le ((add_comm ..).trans size) fun G A inst sol => bind_ext fun e => ?_
  have solved : Gᵀ *ᵥ (solveMod Gᵀ (Gᵀ *ᵥ e) - e) = 0 := by rw [mulVec_sub, mulVec_solveMod ⟨e, rfl⟩, sub_self]
  obtain ⟨t, ht⟩ := exists_mulVec_eq inst sol solved
  conv_rhs => rw [← PMF.map_add_right_uniform t, PMF.map_map]
  simp only [mulVec_add, ht, add_assoc, sub_add_cancel]

/-- [MM11] Lemma 4.9, uniform instances. -/
theorem tv_toLWELaw_uniformLaw_le [Kernels q] (size : k + n = m) :
    ((uniformLaw (Knapsack q k m)).bind (toLWELaw n)).totalVariation (uniformLaw _) ≤ singular q n + singular q k := by
  have target :
      uniformLaw (Samples (ZMod q) (ZMod q) m n) = (uniformLaw (Matrix (Fin n) (Fin m) (ZMod q))).bind fun A =>
      (uniformLaw _).map (Aᵀ, ·) := by
    rw [PMF.uniform_prod, ← uniformLaw_map_transpose (ι := Fin n), bind_map']
  rw [target, PMF.uniform_prod, ← uniformLaw_map_transpose (ι := Fin m) (κ := Fin k)]
  simp only [toLWELaw, pmf, PMF.bind_comm (uniformLaw (Fin k → ZMod q)) (dualLaw _ _), transpose_transpose]
  refine tv_dualLaw_le ((add_comm ..).trans size) fun G A inst sol => ?_
  have solved (c) : Gᵀ *ᵥ solveMod Gᵀ c = c := mulVec_solveMod (mulVec_surjective_iff.2 inst.2 c)
  have surj : Function.Surjective fun z : (Fin k → ZMod q) × (Fin n → ZMod q) => Aᵀ *ᵥ z.2 + solveMod Gᵀ z.1 :=
    fun y => by
      obtain ⟨t, ht⟩ :=
        exists_mulVec_eq inst sol (v := y - solveMod Gᵀ (Gᵀ *ᵥ y)) (by rw [mulVec_sub, solved, sub_self])
      exact ⟨(Gᵀ *ᵥ y, t), by simp [ht]⟩
  have bij := (Fintype.bijective_iff_surjective_and_card _).2 ⟨surj, by simp [← pow_add, size]⟩
  rw [← map_uniform_of_bijective bij, uniform_prod]
  simp only [pmf]

/-! ## With random bits -/

theorem close_unifMod : Close .fair (Draw.unifMod q p) (uniformLaw _) (2⁻¹ ^ p) :=
  ⟨_, Draw.dist_unifMod q p, Draw.tv_unifMod q p⟩

theorem close_vector : Close .fair (vector q p a) (uniformLaw _) (a * 2⁻¹ ^ p) := by
  simpa [vector, ← PMF.pi_uniform] using Close.tab fun _ : Fin a => close_unifMod (q := q) (p := p)

theorem close_matrix : Close .fair (matrix q p a b) (uniformLaw _) (a * b * 2⁻¹ ^ p) := by
  simpa [matrix, uniformLaw_rows, mul_assoc] using
    (Close.tab fun _ : Fin a => close_vector (q := q) (p := p) (a := b)).map of

private theorem close_unimodular :
    Close .fair (unimodular q p a) (uniformOnSet (units q a)) ((4 * a ^ 2 + 1) * 2⁻¹ ^ p) := by
  let attempt := kept (uniformLaw (Matrix (Fin a) (Fin a) (ZMod q))) (·.det ≠ 0)
  have fails : attempt.real none ≤ 1 - 4⁻¹ := by
    have share := Matrix.card_isUnit_div (ZMod q) a
    have two_le : (2 : ℝ) ≤ Nat.card (ZMod q) := mod_cast (Nat.card_zmod q).symm ▸ (Fact.out : q.Prime).two_le
    simp only [isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at share
    rw [real_kept_none, pr_compl, PMF.pr_uniform_natCard]
    exact sub_le_sub_left (le_trans (by norm_num) ((Real.lt_prod_one_sub_inv_pow two_le a).le.trans share.ge)) 1
  have accepted := kept_uniformOnSet (P := (·.det ≠ 0)) units_nonempty (subset_univ (units q a)) (by simp [units])
  rw [uniformOnSet_eq univ_nonempty] at accepted
  have rest : (PMF.firstOf attempt (3 * p) 1).totalVariation (uniformOnSet (units q a)) ≤ 2⁻¹ ^ p := by
    refine (tv_firstOf_thinned accepted ..).trans ?_
    rw [pow_mul]
    gcongr
    exact (pow_le_pow_left₀ (real_nonneg ..) fails 3).trans (by norm_num)
  have trial := (close_matrix (q := q) (p := p).map fun U => if U.det = 0 then none else some U).congr
    (μ' := attempt) (by simp only [attempt, kept, ne_eq, ite_not])
  exact (((trial.tries four_pos fails _).map _).trans rest).mono (le_of_eq (by ring))

private theorem close_dual [Kernels q] {l} (A : Matrix (Fin a) (Fin b) (ZMod q)) :
    Close .fair (dual p l k A) (dualLaw k A) ((4 * k ^ 2 + 1) * 2⁻¹ ^ p) :=
  .step (close_unimodular.bind_pure fun _ => .step _)

theorem close_toKnapsack [Kernels q] (x : Samples (ZMod q) (ZMod q) m n) :
    Close .fair (toKnapsack p k x) (toKnapsackLaw k x) ((4 * k ^ 2 + 1) * 2⁻¹ ^ p) :=
  (close_dual _).bind_pure fun _ => Law.pure _

theorem close_toLWE [Kernels q] (y : Knapsack q k m) :
    Close .fair (toLWE p n y) (toLWELaw n y) ((4 * n ^ 2 + 1) * 2⁻¹ ^ p + n * 2⁻¹ ^ p) :=
  (close_dual _).bind fun _ _ => close_vector.bind_pure fun _ => Law.pure _

/-- For a nonsingular matrix, the knapsack instance has the error vector as a solution. -/
theorem sure_toKnapsack [Kernels q] {ans} {A : Matrix (Fin m) (Fin n) (ZMod q)}
    (inst : (kernelTask q k m n).IsInstance A) (s e) :
    Sure ans (toKnapsack p k (A, A *ᵥ s + e)) fun y => y.1 *ᵥ e = y.2 := by
  refine .bind (P := fun G : Matrix (Fin k) (Fin m) (ZMod q) => G * A = 0)
    (.step_bind (.bind (P := ⊤) (fun _ _ => trivial) fun U _ =>
    .step_bind (.step ?_))) fun G kernel => .step_bind (.pure ?_)
  · exact (Matrix.mul_assoc ..).trans ((congrArg _ (Search.Method.spec A inst).2).trans (Matrix.mul_zero U))
  · simp [mulVec_add, kernel]

end QL.MM11
