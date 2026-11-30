/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.MP13.Each
public import QL.Cited.MP13.Gauss
import QL.Prob.Uniform.Matrix
import QL.Lattice.Gauss.Law.Image
public import QLStatement.Cited.Text.LWE.MP13
import QL.Lattice.Smoothing.Smooth
import QL.Data.ZModule.Vectors
import QL.Lattice.Reduce.Reduced

/-! # [MP13] Section 3.2: the lattice in rational coordinates, its bases and its discrete Gaussians -/

public section

namespace QL.MP13

open P02 Euclid Real Matrix Draw
open scoped Pointwise

variable {n : ℕ} {B : QMat n} {ε s : ℝ} {r : ℚ} {S S' U l : List (QVec n)} {y : QVec n}

/-- The lattice `Λ`. -/
noncomputable abbrev latB (B : QMat n) : Submodule ℤ (Vec (Fin n)) := latL (cols B)

theorem mem_spanZ_cols : y ∈ listSpan ℤ (cols B) ↔ ∃ k : Fin n → ℤ, B *ᵥ ratV k = y := by
  rw [cols, listSpan_ofFn, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun k => Eq.congr_left (funext fun i => ?_)
  simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem mulVec_latCoef (hB : Indep (cols B)) (hy : y ∈ listSpan ℤ (cols B)) : B *ᵥ ratV (latCoef B y) = y := by
  obtain ⟨k, rfl⟩ := mem_spanZ_cols.1 hy
  rw [latCoef_mulVec (indep_cols_iff.1 hB).isUnit]

private theorem indep_smul (hB : Indep (cols B)) {a : ℕ} (ha : a ≠ 0) : Indep (cols ((a : ℚ) • B)) := by
  rw [indep_cols_iff, det_smul]
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 ha)) (indep_cols_iff.1 hB)

private theorem latL_smul (a : ℕ) (B : QMat n) : latL (cols ((a : ℚ) • B)) = (a : ℝ) • latB B := by
  simp only [latB, latL, cols, fam_ofFn, spannedLattice_comp_of_surjective _ (Fin.rightInverse_cast _).surjective,
    smul_eq_linearImage, linearImage_spannedLattice]
  exact congrArg spannedLattice (funext fun j => by ext; simp)

theorem spans_latB (hB : Indep (cols B)) : IsFullRankLattice (latB B) :=
  hB.isLat.isFullRankLattice (by simp [hB.rk_latL, length_cols])

theorem latB_ne_bot (hn : 1 ≤ n) (hB : Indep (cols B)) : latB B ≠ ⊥ :=
  hB.isLat.one_le_rk_iff.1 (hn.trans_eq (spans_latB hB).rk_eq_fin.symm)

@[sign] theorem eta_latB_pos (hn : 1 ≤ n) (hB : Indep (cols B)) (hε : 0 < ε) : 0 < smoothingParameter ε (latB B) :=
  eta_pos hB.isLat (latB_ne_bot hn hB) hε

theorem content_zero : content (0 : Fin n → ℤ) = 0 := by simpa using! content_mul (0 : Fin n → ℤ) 0

/-! ## Bases -/

theorem independent_ne_none (h : spanL l = ⊤) : independent l ≠ none := by
  obtain ⟨indep, -, span⟩ := pickBasis_spec l
  have len : (pickBasis l).length = n := by rw [← indep.finrank_spanL, span, h, finrank_top, finrank_euclideanSpace_fin]
  simp [independent, len]

theorem independent_spec (h : independent l = some U) : Indep U ∧ U.length = n ∧ ∀ u ∈ U, u ∈ l := by
  rw [independent] at h
  split_ifs at h with len
  obtain rfl := Option.some.inj h
  obtain ⟨indep, sub, -⟩ := pickBasis_spec l
  exact ⟨indep, len, fun u hu => sub.subset hu⟩

theorem gsMaxSq_pos (h : Indep S) (h0 : 1 ≤ S.length) : 0 < gsMaxSq S := by
  rw [← Rat.cast_pos (K := ℝ), h.gsMaxSq_eq]
  exact pow_pos (Euclid.maxGramSchmidtNorm_pos h h0) 2

/-- `U` consists of `n` linearly independent lattice vectors. -/
structure Full (B : QMat n) (U : List (QVec n)) : Prop where
  indep : Indep U
  len : U.length = n
  mem : ∀ u ∈ U, u ∈ listSpan ℤ (cols B)

/-- `S` is a basis of the lattice. -/
structure Basis (B : QMat n) (S : List (QVec n)) : Prop where
  indep : Indep S
  len : S.length = n
  span : latL S = latB B

theorem Full.of_independent (h : independent l = some U) (hl : ∀ x ∈ l, x ∈ listSpan ℤ (cols B)) : Full B U :=
  have ⟨indep, len, sub⟩ := independent_spec h
  ⟨indep, len, fun u hu => hl u (sub u hu)⟩

theorem Full.isFull (h : Full B U) : Common.AreIndependentLatticeVectors B (toFn U) := by
  refine ⟨fun k => ?_, ?_⟩
  · rw [lat_eq_latL]
    exact mem_spanZ.1 (h.mem _ (by simp [toFn, h.len]))
  · convert (indep_iff_rat.1 h.indep).comp (Fin.cast h.len.symm) (Fin.cast_injective _) using 1
    funext k
    simp [h.len, rowsOf, toFn]

theorem Basis.spanZ_eq (h : Basis B S) : listSpan ℤ S = listSpan ℤ (cols B) := by
  ext
  rw [mem_spanZ, mem_spanZ, h.span]

theorem Full.basis (h : Full B U) (hB : Indep (cols B)) : Basis B (basisFrom (cols B) U) :=
  have ⟨indep, span, len, _⟩ := hB.basisFrom h.indep (h.len.trans (length_cols B).symm) h.mem
  ⟨indep, len.trans (length_cols B), span⟩

/-- `‖S̃‖ ≤ ‖Ũ‖ ≤ ‖U‖` for the basis `S` that is constructed from `U`. -/
theorem Full.gsMaxSq_basisFrom_le (h : Full B U) (hB : Indep (cols B)) (hr : 0 ≤ r)
    (short : ∀ u ∈ U, P02.normSq u ≤ r) : gsMaxSq (basisFrom (cols B) U) ≤ r := by
  obtain ⟨indep, -, -, -, gsMax_basis_le, -⟩ := hB.basisFrom h.indep (h.len.trans (length_cols B).symm) h.mem
  have norm_le (i) : ‖fam U i‖ ≤ √r :=
    le_sqrt_of_sq_le ((norm_vecR_sq _).trans_le (mod_cast short _ (List.getElem_mem _)))
  rw [← Rat.cast_le (K := ℝ), indep.gsMaxSq_eq]
  calc _ ≤ √r ^ 2 := by
        gcongr
        exact gsMax_basis_le.trans (maxGramSchmidtNorm_le_of_norm_le (sqrt_nonneg _) norm_le)
    _ = r := sq_sqrt (mod_cast hr)

/-- The constructed basis is size-reduced, so that its vectors are short. -/
theorem Full.normSq_basisFrom_le (h : Full B U) (hB : Indep (cols B)) (hy : y ∈ basisFrom (cols B) U) :
    P02.normSq y ≤ n * gsMaxSq (basisFrom (cols B) U) :=
  have indep := (h.basis hB).indep
  indep.normSq_le (hB.sizeReduced_basisFrom h.indep (h.len.trans (length_cols B).symm) h.mem) indep.gsMaxSq_eq.ge y hy

/-! ## Residues of discrete Gaussians -/

theorem exact_congr (h : Indep S) (h' : Indep S') (e : latL S = latL S') (hs : 0 < s) (c) :
    exact S s c = exact S' s c := PMF.ext_real fun x => by
  rw [← PMF.real_map_of_injective _ toSpace_injective, map_exact h hs, e, ← map_exact h' hs,
    PMF.real_map_of_injective _ toSpace_injective]

open Classical in
private theorem real_exact (h : Indep S) (hs : 0 < s) (c x : QVec n) : (exact S s c).real x =
    if x - c ∈ listSpan ℤ S then gaussianWeight s (toSpace x) / rhoCoset s (latL S) (toSpace c) else 0 := by
  rw [← PMF.real_map_of_injective _ toSpace_injective, map_exact h hs, real_dgauss h.isLat hs,
    mem_spanZ, map_sub]

/-- The lattice vectors with the residue `x` form the coset `a Λ + B x`. -/
private theorem residue_eq_iff (hB : Indep (cols B)) {a : ℕ} [NeZero a] {x : Fin n → ZMod a} :
    y ∈ listSpan ℤ (cols B) ∧ (fun i => (latCoef B y i : ZMod a)) = x ↔
      y - (B *ᵥ fun i => ((x i).val : ℚ)) ∈ listSpan ℤ (cols ((a : ℚ) • B)) := by
  have split (t : Fin n → ℤ) : B *ᵥ ratV (fun i => a * t i + (x i).val) =
      ((a : ℚ) • B) *ᵥ ratV t + B *ᵥ fun i => ((x i).val : ℚ) := by
    rw [smul_mulVec, ← mulVec_smul, ← mulVec_add]
    exact congrArg _ (funext fun i => by simp)
  simp only [mem_spanZ_cols, eq_sub_iff_add_eq, ← split]
  constructor
  · rintro ⟨⟨u, rfl⟩, rfl⟩
    refine ⟨fun i => u i / a, ?_⟩
    simp only [latCoef_mulVec (indep_cols_iff.1 hB).isUnit, ZMod.val_intCast, Int.mul_ediv_add_emod]
  · rintro ⟨t, rfl⟩
    exact ⟨⟨_, rfl⟩, funext fun i => by rw [latCoef_mulVec (indep_cols_iff.1 hB).isUnit]; simp⟩

/-- A sample of `D_(Λ,s)` is first reduced modulo `a Λ`: the residue is nearly uniform, and given the residue the sample
is a discrete Gaussian on the coset. -/
theorem exists_residue (hB : Indep (cols B)) (hε : 0 < ε) {a : ℕ} [NeZero a] (hs : 0 < s)
    (le : a * smoothingParameter ε (latB B) ≤ s) :
    ∃ ρ : PMF (Fin n → ZMod a), ρ.totalVariation (uniformLaw _) ≤ 2 * ε ∧
      (exact (cols B) s 0).map (fun y => (fun i => (latCoef B y i : ZMod a), y)) =
        ρ.bind fun x => (exact (cols ((a : ℚ) • B)) s (B *ᵥ fun i => ((x i).val : ℚ))).map (x, ·) := by
  classical
  have a_pos : (0 : ℝ) < a := mod_cast NeZero.pos a
  have multiple := (spans_latB hB).smul a_pos.ne'
  let residue (y : QVec n) : Fin n → ZMod a := fun i => latCoef B y i
  let center (x : Fin n → ZMod a) : QVec n := B *ᵥ fun i => ((x i).val : ℚ)
  let ν (x : Fin n → ZMod a) := exact (cols ((a : ℚ) • B)) s (center x)
  let mass (x : Fin n → ZMod a) := rhoCoset s ((a : ℝ) • latB B) (toSpace (center x))
  let total := rhoCoset s (latB B) (toSpace 0)
  have total_pos : 0 < total := rhoCoset_pos hB.isLat hs _
  have joint (x y) : (if residue y = x then (exact (cols B) s 0).real y else 0) = mass x / total * (ν x).real y := by
    have mass_pos : 0 < mass x := rhoCoset_pos multiple.isLattice hs _
    rw [real_exact hB hs, real_exact (indep_smul hB (NeZero.ne a)) hs, latL_smul, sub_zero, ← ite_and, mul_ite,
      mul_zero]
    exact if_congr (and_comm.trans (residue_eq_iff hB)) (div_mul_div_cancel₀' mass_pos.ne' ..).symm rfl
  have marginal (x) : ((exact (cols B) s 0).map residue).real x = mass x / total := by
    rw [PMF.real_map, PMF.pr_eq_tsum, ← mul_one (mass x / total), ← (ν x).hasSum_real.tsum_eq, ← tsum_mul_left]
    exact tsum_congr fun y => (Set.indicator_apply ..).trans (joint x y)
  refine ⟨(exact (cols B) s 0).map residue, ?_, PMF.ext_real fun ⟨x, y⟩ => ?_⟩
  · have smooth : flatness ((a : ℝ) • latB B) s ≤ ε :=
      (flatness_le_iff multiple.isLattice hs hε).2 ((eta_smul a_pos ..).trans_le le)
    exact (((nearConst_rhoCoset multiple.isLattice multiple.top hs smooth).comp _).proportional_uniform
      (inv_pos.2 total_pos) fun x => (marginal x).trans (div_eq_inv_mul ..)).tv_le_two_mul hε.le
  · rw [PMF.real_bind_map_prod, marginal, ← joint]
    split_ifs with h
    · exact h ▸ PMF.real_map_of_injective _ (fun _ _ e => congrArg Prod.snd e) y
    · refine PMF.real_eq_zero fun mem => h ?_
      obtain ⟨_, -, rfl, rfl⟩ := (PMF.mem_support_map_iff ..).1 mem
      rfl

/-! ## Integer combinations -/

/-- The law of `y = ∑ z_j y_j / q` for independent `y_j ∼ D_(a Λ + B x_j, s_j)`, `s_j² = w j`. -/
@[expose] noncomputable def quotLaw {m : ℕ} (B : QMat n) (a q : ℕ) (x : Fin m → Fin n → ℕ) (w : Fin m → ℚ)
    (z : Fin m → ℤ) : PMF (QVec n) :=
  (PMF.pi fun j => exact (cols ((a : ℚ) • B)) √(w j) (B *ᵥ fun i => (x j i : ℚ))).map fun y =>
    (q : ℚ)⁻¹ • ∑ j, (z j : ℚ) • y j

variable {m a b d q : ℕ} {x : Fin m → Fin n → ℕ} {w : Fin m → ℚ} {z : Fin m → ℤ}

private theorem vecR_sum (z : Fin m → ℤ) (y : Fin m → QVec n) :
    toSpace (∑ j, (z j : ℚ) • y j) = ∑ j, z j • toSpace (y j) := by
  ext i
  simp [Finset.sum_apply]

theorem map_pi_exact (hS : Indep S) {s : Fin m → ℝ} (hs : ∀ j, 0 < s j) (c : Fin m → QVec n) :
    ((PMF.pi fun j => exact S (s j) (c j)).map fun y => toSpace (∑ j, (z j : ℚ) • y j)) =
      sumLaw (latL S) z s fun j => toSpace (c j) := by
  simp only [sumLaw, ← map_exact hS (hs _), ← PMF.map_pi, PMF.map_comp, vecR_sum]
  rfl

private theorem map_quotLaw (hB : Indep (cols B)) (a0 : a ≠ 0) (hw : ∀ j, 0 < √(w j)) :
    (quotLaw B a q x w z).map toSpace =
      (sumLaw ((a : ℝ) • latB B) z (fun j => √(w j)) fun j => toSpace (B *ᵥ fun i => (x j i : ℚ))).map
        ((q : ℝ)⁻¹ • ·) := by
  rw [← latL_smul, ← map_pi_exact (indep_smul hB a0) hw, quotLaw, PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun y => by simp [toSpace_smul])

/-- `A z = 0` modulo `q` gives `B (A z) / q ∈ Λ`. -/
private theorem center_mem (q0 : q ≠ 0) (ker : ∀ i, (q : ℤ) ∣ ∑ j, z j * x j i) :
    (q : ℝ)⁻¹ • ∑ j, z j • toSpace (B *ᵥ fun i => (x j i : ℚ)) ∈ latB B := by
  choose t ht using ker
  have quotient : (q : ℚ)⁻¹ • ∑ j, (z j : ℚ) • (fun i => (x j i : ℚ)) = ratV t := by
    funext i
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, castVec_apply, eq_intCast]
    rw [inv_mul_eq_iff_eq_mul₀ (mod_cast q0)]
    exact_mod_cast ht i
  rw [← vecR_sum, ← Rat.cast_natCast (α := ℝ) q, ← Rat.cast_inv, ← toSpace_smul, ← mem_spanZ]
  exact mem_spanZ_cols.2 ⟨t, by simp only [← quotient, mulVec_smul, mulVec_sum]⟩

/-- Theorem 3.3 as the proof of Lemma 3.6 uses it. -/
theorem tv_quotLaw (hn : 1 ≤ n) (hB : Indep (cols B)) (hε : 0 < ε) (hq : d * a = q) (q0 : q ≠ 0) (hd : content z = d)
    (ker : ∀ i, (q : ℤ) ∣ ∑ j, z j * x j i) (hb : ∀ j, |z j| ≤ b)
    (hw : ∀ j, 2 * (b * a * smoothingParameter ε (latB B)) ^ 2 ≤ w j) :
    (quotLaw B a q x w z).totalVariation (exact (cols B) √((∑ j, (z j : ℚ) ^ 2 * w j) / q ^ 2 : ℚ) 0) ≤
      4 * n * m * ε := by
  obtain ⟨d0, a0⟩ := mul_ne_zero_iff.1 (hq ▸ q0)
  have hz : z ≠ 0 := fun zero => d0 (by rw [← hd, zero, content_zero])
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 hz
  have b_pos : 0 < b := mod_cast (abs_pos.2 hj).trans_le (hb j₀)
  have multiple := (spans_latB hB).smul (c := a) (mod_cast a0)
  have w_pos (j) : (0 : ℝ) < w j := lt_of_lt_of_le (by positivity) (hw j)
  have wide (j) : √2 * b * smoothingParameter ε ((a : ℝ) • latB B) ≤ √(w j) := le_sqrt_of_sq_le <| by
    rw [eta_smul (by positivity), mul_assoc, mul_pow, sq_sqrt zero_le_two, ← mul_assoc]
    exact hw j
  have close := convolution (c := fun j => toSpace (B *ᵥ fun i => (x j i : ℚ))) multiple.isLattice
    (latL_smul a B ▸ latB_ne_bot hn (indep_smul hB a0)) hε hz (fun j => mod_cast hb j) (by simp [multiple.top]) wide
  set σ := √(∑ j, (z j * √(w j)) ^ 2) with hσ
  have σ_pos : 0 < σ := sqrt_pos.2 (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨j₀, Finset.mem_univ _, sq_pos_of_ne_zero (mul_ne_zero (mod_cast hj) (sqrt_pos.2 (w_pos j₀)).ne')⟩)
  have width : √((∑ j, (z j : ℚ) ^ 2 * w j) / q ^ 2 : ℚ) = (q : ℝ)⁻¹ * σ := by
    push_cast
    rw [sqrt_div' _ (sq_nonneg _), sqrt_sq (Nat.cast_nonneg q), div_eq_inv_mul]
    simp only [hσ, mul_pow, sq_sqrt (w_pos _).le]
  have support : (q : ℝ)⁻¹ • ((Finset.univ.gcd z : ℤ) : ℝ) • (a : ℝ) • latB B = latB B := by
    rw [← content_eq, hd, Int.cast_natCast, smul_smul, smul_smul, mul_assoc, ← Nat.cast_mul, hq,
      inv_mul_cancel₀ (mod_cast q0), one_smul]
  have scaled :=
    map_smul_cosetLaw (multiple.isLattice.smul (Finset.univ.gcd z : ℤ)) σ_pos (a := (q : ℝ)⁻¹) (by positivity)
    (∑ j, z j • toSpace (B *ᵥ fun i => (x j i : ℚ)))
  rw [support, cosetLaw_congr (c' := toSpace 0) hB.isLat (by positivity)
    (by simpa only [map_zero, sub_zero] using center_mem q0 ker)] at scaled
  rw [← PMF.tv_map_of_injective _ _ toSpace_injective, map_quotLaw hB a0 fun j =>
    sqrt_pos.2 (w_pos j), width,
    map_exact hB (by positivity), ← scaled]
  exact (PMF.tv_map_le ..).trans (close.trans_eq (by rw [multiple.rk_eq_fin]))

/-- The first item of Lemma 3.6, given the query and the answer. -/
theorem quotLaw_first (hn : 1 ≤ n) (hB : Indep (cols B)) (hε : 0 < ε) (hε' : ε ≤ 1 / 100) (hm : m * ε ≤ 1) (a0 : a ≠ 0)
    (q0 : q ≠ 0) (hz : z ≠ 0) (hw : ∀ j, 2 * (a * smoothingParameter ε (latB B)) ^ 2 ≤ w j) {b : ℚ} (hr : ∀ j, w j ≤ r)
    (hb : ∑ j, (z j : ℚ) ^ 2 ≤ b) : (quotLaw B a q x w z).HasEx (P02.normSq ·) ∧
      (quotLaw B a q x w z).expectation (P02.normSq ·) ≤ b * n * r / q ^ 2 ∧
      ∀ H : Submodule ℝ (Vec (Fin n)), H ≠ ⊤ → (quotLaw B a q x w z).prob {y | toSpace y ∈ H} ≤ 9 / 10 := by
  have multiple := (spans_latB hB).smul (c := a) (mod_cast a0)
  have w_pos (j) : (0 : ℝ) < w j := lt_of_lt_of_le (by positivity) (hw j)
  obtain ⟨j₀, -⟩ := Function.ne_iff.1 hz
  have r_nonneg : (0 : ℝ) ≤ r := (w_pos j₀).le.trans (mod_cast hr j₀)
  have wide (j) : √2 * smoothingParameter ε ((a : ℝ) • latB B) ≤ √(w j) := le_sqrt_of_sq_le <| by
    rw [eta_smul (by positivity), mul_pow, sq_sqrt zero_le_two]
    exact hw j
  have law := map_quotLaw (q := q) (x := x) (z := z) hB a0 fun j => sqrt_pos.2 (w_pos j)
  set c := fun j => toSpace (B *ᵥ fun i => (x j i : ℚ))
  have c_mem (j) : c j ∈ linearSpan ((a : ℝ) • latB B) := by simp [multiple.top]
  obtain ⟨finite, mean⟩ := ex_normSq_sumLaw (z := z) (r := √r) multiple.isLattice
    (latL_smul a B ▸ latB_ne_bot hn (indep_smul hB a0)) hε hε' hm c_mem wide fun j => sqrt_le_sqrt (mod_cast hr j)
  rw [multiple.rk_eq_fin, sq_sqrt r_nonneg] at mean
  simp only [← norm_vecR_sq]
  refine ⟨?_, ?_, fun H hH => ?_⟩
  · rw [← PMF.HasEx.map_iff (f := (‖·‖ ^ 2)), law, PMF.HasEx.map_iff]
    simpa only [norm_smul, mul_pow] using PMF.HasEx.bdd_mul (.const _) finite
  · calc _ = ((q : ℝ) ^ 2)⁻¹ * (sumLaw ((a : ℝ) • latB B) z (fun j => √(w j)) c).expectation (‖·‖ ^ 2) := by
          rw [← PMF.ex_map_eq _ toSpace (‖·‖ ^ 2), law, PMF.ex_map_eq, ← PMF.ex_const_mul]
          simp [norm_smul, mul_pow]
      _ ≤ ((q : ℝ) ^ 2)⁻¹ * (b * n * r) := by
          gcongr
          exact mean.trans (by gcongr; exact_mod_cast hb)
      _ = _ := (div_eq_inv_mul ..).symm
  · calc _ = (sumLaw ((a : ℝ) • latB B) z (fun j => √(w j)) c).prob H := by
          rw [← Set.preimage_ofPred_eq, ← PMF.pr_map, law, PMF.pr_map]
          exact congrArg _ (Set.ext fun y => H.smul_mem_iff (inv_ne_zero (mod_cast q0)))
      _ ≤ _ := pr_sumLaw_mem multiple.isLattice hε hε' hz c_mem wide (by rwa [multiple.top, top_le_iff])

end QL.MP13
