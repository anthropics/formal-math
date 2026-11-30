/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.MaxSlope.Rational
public import QL.P01.MaxSlope.Power
import QL.P01.Weyl.Word
import QL.LinAlg.Tensor.Exterior
import QL.P01.WeylLattice.Products
import QL.P01.Weyl.Tab
import QL.LinAlg.Tensor.Family
import QL.LinAlg.Tensor.Two

/-! # The Hilbert–Mumford weight (Definitions 25.7, 25.8; Lemma 25.9) -/

public section

namespace QL

open Matrix hiding zpow_mul
open Finset Submodule

variable {δ : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ## Coordinates in a basis of weight vectors -/

section Coords

variable {F : Type*} [Field F] (τ : Rep δ ι) (B : GL (Fin δ) F)

/-- The basis `τ(B) e_i` of weight vectors for the diagonal torus of the basis `B`. -/
@[expose] noncomputable def Rep.basis : GL ι F :=
  ⟨τ.mat B.1, τ.mat (B⁻¹).1, by rw [← τ.mat_mul, B.mul_inv, τ.mat_one], by rw [← τ.mat_mul, B.inv_mul, τ.mat_one]⟩

theorem Rep.mat_mulVec_coords (z : ι → F) : τ.mat B.1 *ᵥ τ.coords B z = z := by
  rw [mulVec_mulVec, ← τ.mat_mul, B.mul_inv, τ.mat_one, one_mulVec]

theorem Rep.coords_mat_mulVec (z : ι → F) : τ.coords B (τ.mat B.1 *ᵥ z) = z := τ.mat_mulVec_coords B⁻¹ z

theorem Rep.coords_map {F' : Type*} [Field F'] (φ : F →+* F') (z : ι → F) :
    τ.coords (B.map φ) (φ ∘ z) = φ ∘ τ.coords B z := by
  ext i
  rw [Function.comp_apply, φ.map_mulVec, ← τ.mat_map]
  rfl

theorem Rep.coords_wordVal (μ : Shape δ) : (tabRep μ).coords B (wordVal μ.len B.1) = hw μ F := by
  rw [wordVal_eq_mulVec_hw, ← mat_wordRep, coords_mat_mulVec]

/-- A vector whose only nonzero coordinates have the weight `μ` is a multiple of `B 𝗉_μ`. -/
theorem Rep.eq_smul_wordVal {μ : Shape δ} {z : Tab μ → F}
    (hz : (tabRep μ).coords B z ∈ (tabRep μ).weightSpace F μ) :
    z = (tabRep μ).coords B z (top μ) • wordVal μ.len B.1 := by
  rw [wordVal_eq_mulVec_hw, ← mulVec_smul, ← eq_smul_hw hz, ← mat_wordRep, mat_mulVec_coords]

/-- The expansion of an exterior product: if the coordinate of `u_1 ∧ … ∧ u_c` at `S` is not zero, and `u_r` involves
only indices `a` with `t_r ≤ x_a`, then `∑ t_r ≤ ∑_(a ∈ S) x_a`. -/
theorem sum_le_of_wedge_ne_zero {c : ℕ} {u : Fin c → Fin δ → F} {S : IndexSubset δ c} (hS : wedge u S ≠ 0)
    {t : Fin c → ℝ} {x : Fin δ → ℝ} (hu : ∀ r a, u r a ≠ 0 → t r ≤ x a) : ∑ r, t r ≤ ∑ r, x (S.increasingList r) := by
  rw [wedge_apply, ← det_transpose, det_apply] at hS
  obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero hS
  rw [← Equiv.sum_comp σ fun r => x (S.increasingList r)]
  exact sum_le_sum fun r hr => hu r _ (prod_ne_zero_iff.1 (right_ne_zero_of_smul hσ) r hr)

end Coords

/-! ## The weight -/

variable {τ : Rep δ ι} {τ' : Rep δ κ} {B : GL (Fin δ) ℂ} {x : Fin δ → ℝ} {z : ι → ℂ} {z' : κ → ℂ} {ξ : WFlag δ}
  {μ : Shape δ} {t : ℝ}

theorem wtDot_add (σ σ' : Fin δ → ℕ) : wtDot (σ + σ') x = wtDot σ x + wtDot σ' x := by
  simp [wtDot, dotProduct, add_mul, sum_add_distrib]

theorem wtDot_intCast (σ : Fin δ → ℕ) (n : Fin δ → ℤ) : wtDot σ (fun a => n a) = (∑ a, σ a * n a : ℤ) := by
  simp [wtDot, dotProduct]

theorem sum_col {c : ℕ} (S : IndexSubset δ c) (f : Fin δ → ℝ) : ∑ a ∈ S.1, f a = ∑ r, f (S.increasingList r) :=
  IndexSubset.prod_eq_prod_increasingList (M := Multiplicative ℝ) S f

theorem wtDot_wordWt {ι : Type} [Fintype ι] {d : ι → ℕ} (A : Word δ d) :
    wtDot A.wt x = ∑ i, ∑ j, x ((A i).increasingList j) := by
  simpa [wtDot, dotProduct, sum_col] using congrArg Multiplicative.toAdd (prod_pow_wt (.ofAdd ∘ x) A)

namespace Rep

theorem mem_weights {σ : Fin δ → ℕ} : σ ∈ τ.weights B z ↔ ∃ i, τ.wt i = σ ∧ τ.coords B z i ≠ 0 := by
  simp [weights, part, funext_iff]

theorem finite_weights : (τ.weights B z).Finite :=
  (Set.finite_range τ.wt).subset fun _ h => (mem_weights.1 h).imp fun _ h => h.1

theorem nonempty_weights (hz : z ≠ 0) : (τ.weights B z).Nonempty := by
  have : τ.coords B z ≠ 0 := fun h => hz (by rw [← τ.mat_mulVec_coords B z, h, mulVec_zero])
  obtain ⟨i, hi⟩ := Function.ne_iff.1 this
  exact ⟨_, mem_weights.2 ⟨i, rfl, hi⟩⟩

/-- PAPER. Definition 25.7, last item: `minWt` is the minimum of the `⟨σ, x⟩`, `σ ∈ Σ_B(z)`. -/
theorem isLeast_minWt (hz : z ≠ 0) : IsLeast ((wtDot · x) '' τ.weights B z) (τ.minWt B x z) :=
  ⟨((nonempty_weights hz).image _).csInf_mem (finite_weights.image _),
    fun _ => csInf_le (finite_weights.image _).bddBelow⟩

theorem minWt_le_of_mem {σ : Fin δ → ℕ} (hσ : σ ∈ τ.weights B z) : τ.minWt B x z ≤ wtDot σ x := by
  obtain ⟨i, -, hi⟩ := mem_weights.1 hσ
  exact (isLeast_minWt fun h0 => hi (by simp [h0])).2 ⟨σ, hσ, rfl⟩

theorem minWt_le {i : ι} (hi : τ.coords B z i ≠ 0) : τ.minWt B x z ≤ wtDot (τ.wt i) x :=
  minWt_le_of_mem (mem_weights.2 ⟨i, rfl, hi⟩)

theorem exists_minWt_eq (τ : Rep δ ι) (B : GL (Fin δ) ℂ) (x : Fin δ → ℝ) (hz : z ≠ 0) :
    ∃ i, τ.coords B z i ≠ 0 ∧ wtDot (τ.wt i) x = τ.minWt B x z := by
  obtain ⟨_, hσ, e⟩ := (isLeast_minWt (τ := τ) (B := B) (x := x) hz).1
  obtain ⟨i, rfl, hi⟩ := mem_weights.1 hσ
  exact ⟨i, hi, e⟩

theorem le_minWt_iff (hz : z ≠ 0) : t ≤ τ.minWt B x z ↔ ∀ i, τ.coords B z i ≠ 0 → t ≤ wtDot (τ.wt i) x := by
  refine ⟨fun h i hi => h.trans (minWt_le hi), fun h => ?_⟩
  obtain ⟨i, hi, e⟩ := τ.exists_minWt_eq B x hz
  exact e ▸ h i hi

theorem minWt_zero : τ.minWt B x 0 = 0 := by
  have : τ.weights B 0 = ∅ := Set.eq_empty_of_forall_notMem fun σ => by simp [mem_weights]
  simp [minWt, this]

theorem Reindex.minWt_eq {e : ι ≃ κ} (h : τ.Reindex τ' e) (z : κ → ℂ) : τ'.minWt B x z = τ.minWt B x (z ∘ e) := by
  rw [minWt, minWt]
  congr 2
  ext
  simp only [mem_weights, coords, h.mat_eq, submatrix_mulVec_equiv, Function.comp_assoc, e.self_comp_symm,
    Function.comp_id, Function.comp_apply, ← h.wt]
  exact (e.exists_congr_left.trans (by simp)).symm

theorem Reindex.contracts_iff {e : ι ≃ κ} (h : τ.Reindex τ' e) {θ : OnePS δ} {z : κ → ℂ} :
    τ'.toRat.Contracts θ z ↔ τ.toRat.Contracts θ (z ∘ e) := by
  have act_eq (g : GL (Fin δ) ℂ) : τ.toRat.act g *ᵥ (z ∘ e) = (τ'.toRat.act g *ᵥ z) ∘ e := by
    change τ.mat g.1 *ᵥ _ = (τ'.mat g.1 *ᵥ z) ∘ e
    rw [h.mat_eq, submatrix_mulVec_equiv, Function.comp_assoc, e.self_comp_symm, Function.comp_id]
  simp only [RatRep.Contracts, act_eq, tendsto_pi_nhds, Function.comp_apply, Pi.zero_apply]
  exact e.surjective.forall

end Rep

/-! ## Independence of the basis (after Definition 25.7) -/

/-- A vector of `X_k` is a combination of basis vectors with coordinates at least `x_k`. -/
theorem WFlag.Compatible.le_coord (h : ξ.Compatible B) {k : ℕ} (hk : k ∈ Icc 1 ξ.len) {u : Fin δ → ℂ}
    (hu : u ∈ ξ.X k) (a : Fin δ) (ha : ((B⁻¹).1 *ᵥ u) a ≠ 0) : ξ.x k ≤ ξ.coord B a :=
  by_contra fun lt => ha (mem_span_basisVec_iff.1 (h.X_eq hk ▸ hu) a lt)

/-- For every compatible basis `B`, the span consists of the vectors whose weights have `⟨σ, x_B(ξ)⟩ ≥ t`, as the
expansion of the `u_ij` in the basis shows. -/
private theorem WFlag.Compatible.mem_wordFil_iff (h : ξ.Compatible B) {d : ι → ℕ} {z : Word δ d → ℂ} :
    z ∈ ξ.wordFil d t ↔ ∀ A, (wordRep δ d).coords B z A ≠ 0 → t ≤ wtDot A.wt (ξ.coord B) := by
  refine ⟨fun hz A hA => ?_, fun hz => mem_of_basisVec_mem (B := (wordRep δ d).basis B) fun A hA => ?_⟩
  · contrapose! hA
    refine (span_le (p := LinearMap.ker (.proj A ∘ₗ ((wordRep δ d).mat (B⁻¹).1).mulVecLin))).2 ?_ hz
    rintro _ ⟨k, u, hu, ht, rfl⟩
    have expand : (wordRep δ d).coords B (tensorOfFamily fun i => wedge (u i)) A =
        ∏ i, wedge (fun r => (B⁻¹).1 *ᵥ u i r) (A i) := by
      simp only [Rep.coords, mat_wordRep, ← compound_mulVec_wedge]
      exact congrFun (tensorMatrixOfFamily_mulVec_tensorOfFamily ..) A
    refine expand.trans (by_contra fun ne => hA.not_ge (ht.trans ?_))
    rw [wtDot_wordWt]
    exact sum_le_sum fun i hi => sum_le_of_wedge_ne_zero (prod_ne_zero_iff.1 ne i hi)
      fun r => h.le_coord (hu i r).1 (hu i r).2
  · refine subset_span ⟨fun i j => ξ.index B ((A i).increasingList j), fun i j => basisVec B ((A i).increasingList j),
      fun i j => ⟨ξ.index_mem .., index_le_iff.1 le_rfl⟩, (hz A hA).trans_eq (wtDot_wordWt A), ?_⟩
    exact (congrArg (·.col A) (mat_wordRep B.1)).trans
      (funext fun _ => Finset.prod_congr rfl fun i _ => (wedge_col B.1 (A i) _).symm)

private theorem WFlag.Compatible.mem_wordFil_iff_le_minWt (h : ξ.Compatible B) {d : ι → ℕ} {z : Word δ d → ℂ}
    (hz : z ≠ 0) : z ∈ ξ.wordFil d t ↔ t ≤ (wordRep δ d).minWt B (ξ.coord B) z :=
  h.mem_wordFil_iff.trans (Rep.le_minWt_iff hz).symm

/-- PAPER. After Definition 25.7, for `⨂_i ∧^(d i)` (a space `𝒯_μ` up to the order of the factors): the vectors with
`z = 0` or `w(z, ξ) ≥ t` form the span `wordFil`. -/
theorem WFlag.mem_wordFil_iff {d : ι → ℕ} {z : Word δ d → ℂ} :
    z ∈ ξ.wordFil d t ↔ z = 0 ∨ t ≤ (wordRep δ d).hmWeight z ξ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · simpa only [hz, false_or] using! (Classical.epsilon_spec ξ.exists_compatible).mem_wordFil_iff_le_minWt hz

/-- PAPER. After Definition 25.7, for `⨂_i ∧^(d i)` (a space `𝒯_μ` up to the order of the factors): `w(z, ξ)` does not
depend on the basis, because the span `wordFil` does not. -/
theorem WFlag.Compatible.hmWeight_wordRep (h : ξ.Compatible B) {d : ι → ℕ} {z : Word δ d → ℂ} :
    (wordRep δ d).hmWeight z ξ = (wordRep δ d).minWt B (ξ.coord B) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact Rep.minWt_zero.trans Rep.minWt_zero.symm
  refine eq_of_forall_le_iff fun t => ?_
  rw [← h.mem_wordFil_iff_le_minWt hz, WFlag.mem_wordFil_iff, or_iff_right hz]

section Sigma

variable {σ : κ → Type} [∀ k, Fintype (σ k)] [∀ k, DecidableEq (σ k)]

/-- PAPER. After Definition 25.7: a tensor product of spaces `𝒯_μ` is such a space, up to the order of the factors. -/
theorem exists_reindex_pi (μ : κ → Shape δ) : ∃ e, (tabRep (∑ j, μ j)).Reindex (Rep.pi fun j => tabRep (μ j)) e := by
  have count g (hg : g ≠ 0) : #{p : Σ j, Fin (μ j).cols | (μ p.1).len p.2 = g} = (∑ j, μ j).mult g := by
    rw [Shape.mult_sum]
    simp only [← Shape.card_len_eq _ hg, card_filter, Fintype.sum_sigma]
  exact ⟨_, ((∑ j, μ j).matching _ count).reindex.symm.trans (reindex_sigmaEquiv fun j => (μ j).len)⟩

private theorem WFlag.Compatible.hmWeight_pi (h : ξ.Compatible B) {μ : κ → Shape δ} {z : (∀ j, Tab (μ j)) → ℂ} :
    (Rep.pi fun j => tabRep (μ j)).hmWeight z ξ = (Rep.pi fun j => tabRep (μ j)).minWt B (ξ.coord B) z := by
  obtain ⟨e, he⟩ := exists_reindex_pi μ
  simp only [Rep.hmWeight, he.minWt_eq]
  exact h.hmWeight_wordRep

/-- In every basis, the minimum for a vector `z ≠ 0` of a direct sum is the least of the minima for the nonzero
components `z_k` of `z`. -/
private theorem Rep.isLeast_minWt_sigma {τ : ∀ k, Rep δ (σ k)} {z : (Σ k, σ k) → ℂ} (hz : z ≠ 0) :
    IsLeast {t | ∃ k, (fun i => z ⟨k, i⟩) ≠ 0 ∧ (τ k).minWt B x (fun i => z ⟨k, i⟩) = t}
      ((Rep.sigma τ).minWt B x z) := by
  have coords_eq (k i) : (Rep.sigma τ).coords B z ⟨k, i⟩ = (τ k).coords B (fun i => z ⟨k, i⟩) i := by
    rw [coords, mat_sigma, mulVec, dotProduct, Fintype.sum_sigma, sum_eq_single k (fun k' _ hk => by
      simp [blockDiagonal'_apply_ne _ _ _ hk.symm]) (by simp)]
    simp [mulVec, dotProduct]
  have le {k} (hk : (fun i => z ⟨k, i⟩) ≠ 0) : (Rep.sigma τ).minWt B x z ≤ (τ k).minWt B x fun i => z ⟨k, i⟩ :=
    (le_minWt_iff hk).2 fun i hi => minWt_le (τ := .sigma τ) (i := ⟨k, i⟩) ((coords_eq k i).trans_ne hi)
  obtain ⟨⟨k, i⟩, hi, e⟩ := (Rep.sigma τ).exists_minWt_eq B x hz
  rw [coords_eq] at hi
  have hk : (fun i => z ⟨k, i⟩) ≠ 0 := fun h0 => hi (by simp [h0])
  exact ⟨⟨k, hk, ((minWt_le hi).trans_eq e).antisymm (le hk)⟩, fun _ ⟨_, hk, e⟩ => e ▸ le hk⟩

/-- PAPER. After Definition 25.7: for a vector `z` of a direct sum `w(z, ξ)` is the least of the numbers `w(z_k, ξ)` for
the nonzero components `z_k` of `z`. -/
theorem Rep.isLeast_hmWeight_sigma {τ : ∀ k, Rep δ (σ k)} {z : (Σ k, σ k) → ℂ} (hz : z ≠ 0) :
    IsLeast {t | ∃ k, (fun i => z ⟨k, i⟩) ≠ 0 ∧ (τ k).hmWeight (fun i => z ⟨k, i⟩) ξ = t}
      ((Rep.sigma τ).hmWeight z ξ) :=
  Rep.isLeast_minWt_sigma hz

/-- PAPER. After Definition 25.7: `w(z, ξ)` does not depend on the basis, for the vectors of a finite direct sum of
tensor products of spaces `𝒯_μ`, hence of every tensor representation (`IsTensorRep`). -/
theorem WFlag.Compatible.hmWeight_tensorRep (h : ξ.Compatible B) {μ : ∀ k, σ k → Shape δ}
    {z : (Σ k, ∀ j, Tab (μ k j)) → ℂ} : (tensorRep μ).hmWeight z ξ = (tensorRep μ).minWt B (ξ.coord B) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact Rep.minWt_zero.trans Rep.minWt_zero.symm
  refine (Rep.isLeast_hmWeight_sigma hz).unique ?_
  simp only [h.hmWeight_pi]
  exact Rep.isLeast_minWt_sigma hz

end Sigma

/-! ## Flag vectors -/

namespace WFlag

variable {p p' : Tab μ → ℂ}

private theorem Sorted.wedgeSpan_X (h : ξ.Sorted B) {k c : ℕ} (e : ξ.dim k = c) (hc : c ≤ δ) :
    wedgeSpan c (ξ.X k) = span ℂ {wedge fun r => basisVec B (Fin.castLE hc r)} := by
  rw [h k, e, ← wedgeSpan_span]
  congr 2
  ext v
  exact ⟨fun ⟨a, ha, e⟩ => ⟨⟨a, ha⟩, e⟩, fun ⟨r, e⟩ => ⟨_, r.2, e⟩⟩

/-- In an ordered compatible basis `B 𝗉_μ` is a tensor `𝗉_μ(ξ)`. -/
theorem Sorted.isTensor_wordVal (h : ξ.Sorted B) (hμ : ξ.Fits μ) : ξ.IsTensor μ (wordVal μ.len B.1) :=
  ⟨_, fun i => (hμ i).imp fun _ hk => ⟨hk.1, hk.2, (h.wedgeSpan_X hk.2 (μ.len_le i)).symm⟩, rfl⟩

/-- In an ordered compatible basis every tensor `𝗉_μ(ξ)` is a nonzero multiple of `B 𝗉_μ`. -/
theorem IsTensor.exists_eq_smul_wordVal (hp : ξ.IsTensor μ p) (h : ξ.Sorted B) :
    ∃ c : ℂ, c ≠ 0 ∧ p = c • wordVal μ.len B.1 := by
  obtain ⟨w, hw, rfl⟩ := hp
  choose k _ hk e using hw
  choose c hc using fun i => span_singleton_eq_span_singleton.1 ((e i).trans (h.wedgeSpan_X (hk i) (μ.len_le i))).symm
  refine ⟨∏ i, c i, prod_ne_zero_iff.2 fun i _ => (c i).ne_zero, ?_⟩
  rw [← funext hc]
  exact tensorOfFamily.map_smul_univ _ _

/-- PAPER. Definition 25.8, first item: `𝗉_μ(ξ)` exists. -/
theorem Fits.exists_isTensor (hμ : ξ.Fits μ) : ∃ p, ξ.IsTensor μ p :=
  let ⟨_, h⟩ := ξ.exists_sorted
  ⟨_, h.isTensor_wordVal hμ⟩

/-- PAPER. Definition 25.8, first item: `𝗉_μ(ξ) ≠ 0`. -/
theorem IsTensor.ne_zero (h : ξ.IsTensor μ p) : p ≠ 0 := by
  obtain ⟨B, hB⟩ := ξ.exists_sorted
  obtain ⟨c, hc, rfl⟩ := h.exists_eq_smul_wordVal hB
  exact smul_ne_zero hc (wordVal_ne_zero B.isUnit)

/-- PAPER. After Definition 25.8: `𝗉_μ(ξ)` is determined up to a nonzero scalar. -/
theorem IsTensor.unique (h : ξ.IsTensor μ p) (h' : ξ.IsTensor μ p') : ∃ c : ℂ, c ≠ 0 ∧ p' = c • p := by
  obtain ⟨B, hB⟩ := ξ.exists_sorted
  obtain ⟨c, hc, rfl⟩ := h.exists_eq_smul_wordVal hB
  obtain ⟨c', hc', rfl⟩ := h'.exists_eq_smul_wordVal hB
  exact ⟨c' / c, div_ne_zero hc' hc, by rw [smul_smul, div_mul_cancel₀ _ hc]⟩

end WFlag

/-! ## The weighted flag of a one-parameter subgroup -/

namespace OnePS

/-- The weighted flag `[θ]`, taken for a chosen basis in which `θ` is diagonal. -/
@[expose] noncomputable def flag (θ : OnePS δ) : WFlag δ :=
  .ofBasis θ.exists_diagIn.choose fun a => θ.exists_diagIn.choose_spec.choose a

variable {θ : OnePS δ} {B' : GL (Fin δ) ℂ} {n n' : Fin δ → ℤ}

/-- A vector of one eigenbasis is a combination of the vectors of another one with the same exponent. -/
private theorem DiagIn.mem_span (h : θ.DiagIn B n) (h' : θ.DiagIn B' n') (b : Fin δ) :
    basisVec B' b ∈ span ℂ (basisVec B '' {a | n a = n' b}) := by
  refine mem_span_basisVec_iff.2 fun a ha => by_contra fun ne => ha (eq_of_forall_zpow_eq fun t => ?_)
  have e := congrArg (fun v => ((B⁻¹).1 *ᵥ v) a) (h' t b)
  simp only [h.eq, ← mulVec_mulVec, mulVec_smul] at e
  rw [mulVec_mulVec, B.inv_mul, one_mulVec, mulVec_diagonal] at e
  exact mul_right_cancel₀ ne e

private theorem DiagIn.span_le (h : θ.DiagIn B n) (h' : θ.DiagIn B' n') (p : ℤ → Prop) :
    span ℂ (basisVec B' '' {a | p (n' a)}) ≤ span ℂ (basisVec B '' {a | p (n a)}) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨b, hb, rfl⟩
  exact span_mono (Set.image_mono fun a (ha : n a = n' b) => show p (n a) from ha ▸ hb) (h.mem_span h' b)

private theorem DiagIn.span_eq (h : θ.DiagIn B n) (h' : θ.DiagIn B' n') (p : ℤ → Prop) :
    span ℂ (basisVec B' '' {a | p (n' a)}) = span ℂ (basisVec B '' {a | p (n a)}) :=
  (h.span_le h' p).antisymm (h'.span_le h p)

private theorem DiagIn.ofBasis_eq (h : θ.DiagIn B n) (h' : θ.DiagIn B' n') :
    (WFlag.ofBasis B' fun a => n' a) = .ofBasis B fun a => n a := by
  set ξ := WFlag.ofBasis B' fun a => n' a
  have hξ : ξ.Compatible B' := WFlag.compatible_ofBasis _ _
  have coord_eq (b) : ξ.x (ξ.index B' b) = n' b := congrFun (WFlag.coord_ofBasis ..) b
  have index_eq {b b'} (e : n' b = n' b') : ξ.index B' b = ξ.index B' b' :=
    ξ.x_anti.injOn (by simpa using ξ.index_mem ..) (by simpa using ξ.index_mem ..) (by rw [coord_eq, coord_eq, e])
  have X_eq (k) : ξ.X k = span ℂ (basisVec B '' {a | ∃ b, ξ.index B' b ≤ k ∧ n' b = n a}) := by
    rw [← h.span_eq h' fun m => ∃ b, ξ.index B' b ≤ k ∧ n' b = m, hξ.X_eq_index]
    congr 2
    exact Set.ext fun b => ⟨fun hb => ⟨b, hb, rfl⟩, fun ⟨_, hb, e⟩ => (index_eq e).ge.trans hb⟩
  refine (WFlag.Compatible.eq_ofBasis fun k => ⟨_, X_eq k⟩).trans (congrArg _ (funext fun a => ?_))
  obtain ⟨b, -, hb⟩ := basisVec_mem_span_iff.1 ((X_eq ξ.len).le ((ξ.X_top _ le_rfl).ge (mem_top (x := basisVec B a))))
  rw [← hb, ← coord_eq, WFlag.coord]
  refine congrArg _ (eq_of_forall_ge_iff fun k => ?_)
  rw [WFlag.index_le_iff, X_eq, basisVec_mem_span_iff]
  exact ⟨fun ⟨_, hk, e⟩ => (index_eq (e.trans hb.symm)).ge.trans hk, fun hk => ⟨b, hk, hb⟩⟩

theorem DiagIn.flag_eq (h : θ.DiagIn B n) : θ.flag = .ofBasis B fun a => n a :=
  h.ofBasis_eq θ.exists_diagIn.choose_spec.choose_spec

theorem hasFlag (θ : OnePS δ) : θ.HasFlag θ.flag :=
  have ⟨B, x, h⟩ := θ.exists_diagIn
  ⟨B, x, h, h.flag_eq ▸ ⟨WFlag.compatible_ofBasis _ _, WFlag.coord_ofBasis _ _⟩⟩

/-- PAPER. After Definition 25.8: `[θ]` exists and does not depend on the basis. -/
theorem existsUnique_hasFlag (θ : OnePS δ) : ∃! ξ, θ.HasFlag ξ :=
  ⟨_, θ.hasFlag, fun _ ⟨_, _, h, compatible, e⟩ => by rw [h.flag_eq, ← e, ← compatible.eq_ofBasis]⟩

theorem HasFlag.eq_flag (h : θ.HasFlag ξ) : ξ = θ.flag := θ.existsUnique_hasFlag.unique h θ.hasFlag

/-- Proof of Lemma 25.9 (d): `θ(t)` acts on a vector of weight `σ` as `t^⟨σ, n⟩`. -/
theorem DiagIn.mat_eq (h : θ.DiagIn B n) (τ : Rep δ ι) (t : ℂˣ) : τ.mat (θ.hom t).1 =
    τ.mat B.1 * diagonal (fun i => (t : ℂ) ^ ∑ a, τ.wt i a * n a) * τ.mat (B⁻¹).1 := by
  simp only [h.eq, τ.mat_mul, τ.mat_diagonal, ← prod_zpow, mul_comm _ (n _), zpow_mul, zpow_natCast]

theorem DiagIn.contracts_iff (h : θ.DiagIn B n) (hz : z ≠ 0) :
    τ.toRat.Contracts θ z ↔ 0 < τ.minWt B (fun a => n a) z := by
  have act_eq (t : ℂˣ) : τ.toRat.act (θ.hom t) *ᵥ z =
      τ.mat B.1 *ᵥ fun i => (t : ℂ) ^ (∑ a, τ.wt i a * n a) * τ.coords B z i := by
    rw [← funext (mulVec_diagonal _ _), mulVec_mulVec, mulVec_mulVec, ← h.mat_eq]
    rfl
  have coords_tendsto : τ.toRat.Contracts θ z ↔ ∀ i, τ.coords B z i ≠ 0 → 0 < ∑ a, τ.wt i a * n a := by
    simp only [← tendsto_zpow_mul_iff, RatRep.Contracts, act_eq]
    rw [← tendsto_pi_nhds]
    refine ⟨fun contracts => ?_, tendsto_mulVec_zero _⟩
    simpa only [← Rep.coords.eq_def, τ.coords_mat_mulVec] using! tendsto_mulVec_zero (τ.mat (B⁻¹).1) contracts
  rw [coords_tendsto]
  constructor
  · intro pos
    obtain ⟨i, hi, e⟩ := τ.exists_minWt_eq B (fun a => n a) hz
    rw [← e, wtDot_intCast]
    exact_mod_cast pos i hi
  · intro pos i hi
    exact_mod_cast (pos.trans_le (Rep.minWt_le hi)).trans_eq (wtDot_intCast ..)

end OnePS

/-! ## Lemma 25.9 -/

/-- Proof of Lemma 25.9 (a): `f` commutes with the torus, so `Σ_B(f(z)) ⊆ Σ_B(z)`. -/
private theorem IsEquivariant.weights_subset {A : Matrix κ ι ℂ} (hA : IsEquivariant τ τ' A) :
    τ'.weights B (A *ᵥ z) ⊆ τ.weights B z := fun σ hσ => by
  obtain ⟨j, rfl, hj⟩ := Rep.mem_weights.1 hσ
  rw [Rep.coords, ← hA.mulVec_mat] at hj
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hj
  exact Rep.mem_weights.2 ⟨i, (hA.wt_eq (left_ne_zero_of_mul hi)).symm, right_ne_zero_of_mul hi⟩

/-- Proof of Lemma 25.9 (a): the first assertion for a map that is given by a matrix. -/
private theorem IsEquivariant.hmWeight_le {A : Matrix κ ι ℂ} (hA : IsEquivariant τ τ' A) (h0 : A *ᵥ z ≠ 0) :
    τ.hmWeight z ξ ≤ τ'.hmWeight (A *ᵥ z) ξ :=
  (Rep.le_minWt_iff h0).2 fun i hi => Rep.minWt_le_of_mem (hA.weights_subset (Rep.mem_weights.2 ⟨i, rfl, hi⟩))

/-- PAPER. Lemma 25.9 (a), first assertion, for a map `f` on a tensor representation `X(ℂ)`. -/
theorem hmWeight_le_of_linearMap {X : Submodule ℚ (ι → ℚ)} (hX : τ.Invariant X) (f : extQ ℂ X →ₗ[ℂ] κ → ℂ)
    (hf : ∀ γ (hγ : IsUnit γ) (x : extQ ℂ X), f ⟨τ.mat γ *ᵥ x, hX.extQ γ hγ x x.2⟩ = τ'.mat γ *ᵥ f x) {z : extQ ℂ X}
    (h0 : f z ≠ 0) : τ.hmWeight z ξ ≤ τ'.hmWeight (f z) ξ := by
  obtain ⟨A, hA, -, e⟩ := exists_isEquivariant hX f hf
  exact e z ▸ hA.hmWeight_le (e z ▸ h0)

namespace Rep

/-- `z_(t)`, the sum of the weight components of `z` with `⟨σ, x⟩ = t`, in the coordinates of the basis `B`. -/
private noncomputable def level (τ : Rep δ ι) (B : GL (Fin δ) ℂ) (x : Fin δ → ℝ) (t : ℝ) (z : ι → ℂ) (i : ι) : ℂ :=
  if wtDot (τ.wt i) x = t then τ.coords B z i else 0

private theorem level_minWt_ne_zero (hz : z ≠ 0) : τ.level B x (τ.minWt B x z) z ≠ 0 := by
  obtain ⟨i, hi, e⟩ := τ.exists_minWt_eq B x hz
  exact Function.ne_iff.2 ⟨i, by rwa [level, ite_eq_left e]⟩

private theorem minWt_eq_of_level (h : τ.level B x t z ≠ 0) (h' : ∀ s < t, τ.level B x s z = 0) :
    τ.minWt B x z = t := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  obtain ⟨e, hi⟩ := ite_ne_right_iff.1 hi
  have hz : z ≠ 0 := fun h => hi (by simp [h])
  exact ((minWt_le hi).trans_eq e).antisymm (not_lt.1 fun hlt => level_minWt_ne_zero hz (h' _ hlt))

private theorem level_tensorOfTwo_apply (s : ℝ) (p : ι × κ) : (τ.kron τ').level B x s (tensorOfTwo z z') p =
    if wtDot (τ.wt p.1) x + wtDot (τ'.wt p.2) x = s then τ.coords B z p.1 * τ'.coords B z' p.2 else 0 := by
  rw [level, coords, mat_kron, kronecker_mulVec_tensorOfTwo, ← wtDot_add]
  rfl

/-- Proof of Lemma 25.9 (a): `(z ⊗ z')_(t + t') = z_(t) ⊗ z'_(t')` for the least values `t`, `t'`. -/
private theorem level_tensorOfTwo : (τ.kron τ').level B x (τ.minWt B x z + τ'.minWt B x z') (tensorOfTwo z z') =
    tensorOfTwo (τ.level B x (τ.minWt B x z) z) (τ'.level B x (τ'.minWt B x z') z') := by
  ext p
  rw [level_tensorOfTwo_apply, tensorOfTwo_apply, level, level]
  by_cases h : τ.coords B z p.1 = 0
  · simp only [h, zero_mul, ite_self]
  by_cases h' : τ'.coords B z' p.2 = 0
  · simp only [h', mul_zero, ite_self]
  simp only [add_eq_add_iff_eq_and_eq (minWt_le h) (minWt_le h'), eq_comm (b := τ.minWt B x z + _),
    eq_comm (a := τ.minWt B x z), eq_comm (a := τ'.minWt B x z'), ite_zero_mul_ite_zero]

/-- Proof of Lemma 25.9 (a): `(z ⊗ z')_(t'') = 0` for `t'' < t + t'`. -/
private theorem level_tensorOfTwo_of_lt {s : ℝ} (hs : s < τ.minWt B x z + τ'.minWt B x z') :
    (τ.kron τ').level B x s (tensorOfTwo z z') = 0 := by
  ext p
  rw [level_tensorOfTwo_apply]
  refine ite_eq_right_iff.2 fun e => by_contra fun h => hs.not_ge (e ▸ add_le_add ?_ ?_)
  exacts [minWt_le (left_ne_zero_of_mul h), minWt_le (right_ne_zero_of_mul h)]

private theorem minWt_tensorOfTwo (hz : z ≠ 0) (hz' : z' ≠ 0) :
    (τ.kron τ').minWt B x (tensorOfTwo z z') = τ.minWt B x z + τ'.minWt B x z' := by
  refine minWt_eq_of_level (level_tensorOfTwo.trans_ne ?_) fun _ => level_tensorOfTwo_of_lt
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (level_minWt_ne_zero hz)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (level_minWt_ne_zero hz')
  exact Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩

/-- PAPER. Lemma 25.9 (a), second assertion. -/
theorem hmWeight_vtens (hz : z ≠ 0) (hz' : z' ≠ 0) :
    (τ.kron τ').hmWeight (tensorOfTwo z z') ξ = τ.hmWeight z ξ + τ'.hmWeight z' ξ := minWt_tensorOfTwo hz hz'

theorem hmWeight_vpow (hz : z ≠ 0) (j : ℕ) : (τ.pow j).hmWeight (tensorPowerVector z j) ξ = j * τ.hmWeight z ξ := by
  induction j with
  | zero =>
    obtain ⟨i, -, e⟩ := (τ.pow 0).exists_minWt_eq _ _ (tensorOfFamily_ne_zero (x := fun _ => z) fun _ => hz)
    exact e.symm.trans (by simp [wtDot, pi])
  | succ j ih =>
    have split :
        tensorPowerVector z (j + 1) = tensorOfTwo z (tensorPowerVector z j) ∘ (Fin.consEquiv fun _ => ι).symm :=
      funext fun _ => Fin.prod_univ_succ _
    rw [split, hmWeight, ← (τ.reindex_pow_succ j).minWt_eq, ← hmWeight,
      hmWeight_vtens hz (tensorOfFamily_ne_zero fun _ => hz), ih]
    push_cast
    ring

end Rep

/-- `w(R(y^(⊗ j)), ξ) ≥ j w(y, ξ)` for an equivariant map `R` on `V_ν^(⊗ j)`, by both assertions of Lemma 25.9 (a). -/
theorem IsEquivariant.mul_hmWeight_le {ν : Shape δ} {j : ℕ} {R : Matrix κ (Fin j → Tab ν) ℂ}
    (hR : IsEquivariant ((tabRep ν).pow j) τ' R) {y : Tab ν → ℂ} (hy : y ≠ 0) (hV : y ∈ V ν ℂ)
    (h0 : R *ᵥ tensorPowerVector y j ≠ 0) : j * (tabRep ν).hmWeight y ξ ≤ τ'.hmWeight (R *ᵥ tensorPowerVector y j) ξ :=
  have mem : tensorPowerVector y j ∈ extQ ℂ (tensorPowerSpan (V ν ℚ) j) :=
    (extQ_tensorSpanOfFamily _).ge (mem_multiSpan fun _ => extQ_VW.ge hV)
  (Rep.hmWeight_vpow hy j).ge.trans <| hmWeight_le_of_linearMap (.pi fun _ => invariant_VW)
    (R.mulVecLin.domRestrict _) (fun γ _ x => hR.mulVec_mat γ x) (z := ⟨_, mem⟩) h0

private theorem castLE_le_emb {c : ℕ} (S : IndexSubset δ c) (r : Fin c) : r.castLE S.le ≤ S.increasingList r := by
  have := card_le_card_of_injOn (s := Iic r) (t := Iic (S.increasingList r)) S.increasingList
    (fun a ha => by simpa using ha)
    S.increasingList.injective.injOn
  simpa [Fin.le_def] using this

private theorem wtDot_shape : wtDot μ x = ∑ i, ∑ r, x (Fin.castLE (μ.len_le i) r) := by
  rw [← wt_top, wtDot_wordWt]
  simp only [top, headWord, increasingList_head]
  rfl

/-- Proof of Lemma 25.9 (b): `⟨ε_S, ξ⁺⟩ ≤ ξ⁺_1 + … + ξ⁺_c` for a set `S` of `c` elements. -/
private theorem sum_plus_emb_le {c : ℕ} (S : IndexSubset δ c) :
    ∑ r, ξ.plus (S.increasingList r) ≤ ∑ r, ξ.plus (Fin.castLE S.le r) :=
  sum_le_sum fun r _ => ξ.antitone_plus (castLE_le_emb S r)

/-- Proof of Lemma 25.9 (b): if `c = g_k`, equality holds for `S = [c]` only, as the coordinates of `ξ⁺` after the
`c`-th are smaller than the first `c`. -/
private theorem eq_head_of_sum_plus_eq {c k : ℕ} (hk : k ∈ Icc 1 ξ.len) (e : ξ.dim k = c) {S : IndexSubset δ c}
    (h : ∑ r, ξ.plus (S.increasingList r) = ∑ r, ξ.plus (Fin.castLE S.le r)) : S = head S.le := by
  have entry_eq r := (sum_eq_sum_iff_of_le fun r _ => ξ.antitone_plus (castLE_le_emb S r)).1 h r (mem_univ _)
  refine Subtype.ext (eq_of_subset_of_card_le (fun a ha => mem_head.2 ?_) (by simp))
  obtain ⟨r, rfl⟩ := S.exists_increasingList_eq ha
  refine lt_of_lt_of_eq ?_ e
  rw [WFlag.lt_dim_iff hk, entry_eq, ← WFlag.lt_dim_iff hk, e]
  exact r.2

/-- Proof of Lemma 25.9 (b): `⟨σ(A), ξ⁺⟩ ≤ ⟨μ, ξ⁺⟩`, by summation over the columns. -/
private theorem wtDot_wt_le (A : Tab μ) : wtDot A.wt ξ.plus ≤ wtDot μ ξ.plus := by
  rw [wtDot_wordWt, wtDot_shape]
  exact sum_le_sum fun i _ => sum_plus_emb_le (A i)

/-- Proof of Lemma 25.9 (b): if the column lengths are among the `g_k`, equality holds for one tableau only. -/
private theorem WFlag.Fits.eq_top (hμ : ξ.Fits μ) {A : Tab μ} (h : wtDot A.wt ξ.plus = wtDot μ ξ.plus) :
    A = top μ := by
  rw [wtDot_wordWt, wtDot_shape] at h
  have column_eq i := (sum_eq_sum_iff_of_le fun i _ => sum_plus_emb_le (A i)).1 h i (mem_univ _)
  refine Word.ext fun i => ?_
  obtain ⟨k, hk, e⟩ := hμ i
  exact congrArg Subtype.val (eq_head_of_sum_plus_eq hk e (column_eq i))

/-- PAPER. Lemma 25.9 (b), first assertion. -/
theorem hmWeight_le_wtDot {z : Tab μ → ℂ} (hz : z ≠ 0) : (tabRep μ).hmWeight z ξ ≤ wtDot μ ξ.plus := by
  obtain ⟨B, h⟩ := ξ.exists_sorted
  obtain ⟨A, -, e⟩ := (tabRep μ).exists_minWt_eq B ξ.plus hz
  rw [h.compatible.hmWeight_wordRep, h.coord_eq, ← e]
  exact wtDot_wt_le A

namespace WFlag

variable {p : Tab μ → ℂ} {q : ℝ}

/-- PAPER. Lemma 25.9 (b), second assertion; `p` is `𝗉_μ(ξ)`. -/
theorem IsTensor.exists_eq_smul (h : ξ.IsTensor μ p) {z : Tab μ → ℂ} (_hz : z ≠ 0) (hμ : ξ.Fits μ)
    (hw : (tabRep μ).hmWeight z ξ = wtDot μ ξ.plus) : ∃ c : ℂ, z = c • p := by
  obtain ⟨B, hB⟩ := ξ.exists_sorted
  obtain ⟨c, hc, rfl⟩ := h.exists_eq_smul_wordVal hB
  rw [hB.compatible.hmWeight_wordRep, hB.coord_eq] at hw
  have top_only : (tabRep μ).coords B z ∈ (tabRep μ).weightSpace ℂ μ := fun A hA => by_contra fun ne => hA <| by
    rw [hμ.eq_top ((wtDot_wt_le A).antisymm (hw.symm.trans_le (Rep.minWt_le ne)))]
    exact wt_top μ
  exact ⟨_ / c, by rw [smul_smul, div_mul_cancel₀ _ hc, ← Rep.eq_smul_wordVal B top_only]⟩

/-- For `μ = q ξ⁺` the rows from `g_(k-1) + 1` to `g_k` have the length `q x_k`. -/
theorem row_eq (hμ : ∀ a, (μ a : ℝ) = q * ξ.plus a) {g k : ℕ} (h : ξ.dim (k - 1) ≤ g) (h' : g < ξ.dim k) :
    (μ.row g : ℝ) = q * ξ.x k := by
  rw [μ.row_of_lt (h'.trans_le (ξ.dim_le k)), hμ, plus_eq h h']

/-- PAPER. Lemma 25.9 (c), first step of the proof: the column lengths of `μ = q ξ⁺` are among the numbers `g_k`, and
`𝗉_μ(ξ)` is defined. -/
theorem fits_of_eq (hμ : ∀ a, (μ a : ℝ) = q * ξ.plus a) : ξ.Fits μ := fun i => by
  have pos := μ.len_pos i
  have hg : μ.len i - 1 < δ := by have := μ.len_le i; omega
  have lower := ξ.dim_pred_block_le hg
  have upper := ξ.lt_dim_block hg
  refine ⟨_, block_mem hg, le_antisymm (not_lt.1 fun lt => μ.mult_len_ne_zero i ?_) (by omega)⟩
  have : μ.row (μ.len i - 1) = μ.row (μ.len i) :=
    Nat.cast_injective ((row_eq hμ lower upper).trans (row_eq hμ (by omega) lt).symm)
  simp [Shape.mult, this]

/-- Step 1 of the proof of Proposition 25.15: the column lengths of `λ = q ξ⁺` are the numbers `g_k` with `k < ℓ` and,
if `x_ℓ > 0`, the number `g_ℓ = δ`. -/
theorem exists_len_eq_iff (hq : 0 < q) (hμ : ∀ a, (μ a : ℝ) = q * ξ.plus a) {c : ℕ} :
    (∃ i, μ.len i = c) ↔ ∃ k ∈ Icc 1 ξ.len, (k = ξ.len → 0 < ξ.x k) ∧ ξ.dim k = c := by
  have last_row {k} (hk : k ∈ Icc 1 ξ.len) : (μ.row (ξ.dim k - 1) : ℝ) = q * ξ.x k := by
    have := dim_pred_lt hk
    exact row_eq hμ (by omega) (by omega)
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨k, hk, e⟩ := fits_of_eq hμ i
    have row_pos : 0 < μ.row (ξ.dim k - 1) := by
      rw [e]
      exact (μ.lt_colLen_iff.1 (Nat.sub_one_lt (μ.len_pos i).ne')).pos
    exact ⟨k, hk, fun _ => pos_of_mul_pos_right (last_row hk ▸ Nat.cast_pos.2 row_pos) hq.le, e⟩
  · rintro ⟨k, hk, hx, rfl⟩
    have drop : μ.row (ξ.dim k) < μ.row (ξ.dim k - 1) := by
      rw [← Nat.cast_lt (α := ℝ), last_row hk]
      rcases (mem_Icc.1 hk).2.eq_or_lt with rfl | lt
      · rw [dim_len, μ.row_of_le le_rfl, Nat.cast_zero]
        exact mul_pos hq (hx rfl)
      · rw [row_eq hμ (g := ξ.dim k) (k := k + 1) le_rfl (dim_lt_succ lt)]
        exact mul_lt_mul_of_pos_left (ξ.x_lt k (mem_Icc.1 hk).1 lt) hq
    have pos : ξ.dim k ≠ 0 := ((Nat.zero_le _).trans_lt (dim_pred_lt hk)).ne'
    obtain ⟨i, hi⟩ := card_pos.1 ((Nat.sub_pos_of_lt drop).trans_eq (μ.card_len_eq pos).symm)
    exact ⟨i, (mem_filter.1 hi).2⟩

/-- PAPER. Lemma 25.9 (c); `p` is `𝗉_μ(ξ)`. -/
theorem IsTensor.hmWeight_eq (h : ξ.IsTensor μ p) (_hq : 0 < q) (hμ : ∀ a, (μ a : ℝ) = q * ξ.plus a)
    (ρ : WFlag δ) : (tabRep μ).hmWeight p ρ = q * ξ.inner ρ := by
  obtain ⟨B, hξ, hρ⟩ := exists_sorted_compatible ξ ρ
  obtain ⟨A, hA, e⟩ := (tabRep μ).exists_minWt_eq B (ρ.coord B) h.ne_zero
  obtain ⟨c, -, rfl⟩ := h.exists_eq_smul_wordVal hξ
  rw [Rep.coords, mulVec_smul, ← Rep.coords, Rep.coords_wordVal] at hA
  have weight_eq (a) : ((tabRep μ).wt A a : ℝ) = q * ξ.coord B a := by
    obtain rfl : A = top μ := by_contra fun hn => hA (by simp [hw, hn])
    rw [hξ.coord_eq, ← hμ, show (tabRep μ).wt (top μ) = μ from wt_top μ]
  rw [hρ.hmWeight_wordRep, ← e, hξ.compatible.inner_eq hρ]
  simp only [wtDot, weight_eq, dotProduct, mul_sum, mul_assoc]

end WFlag

/-- PAPER. Lemma 25.9 (d), for the vectors of a finite direct sum of tensor products of spaces `𝒯_μ`, hence of every
tensor representation; `ξ = [θ]`. -/
theorem contracts_iff_tensorRep {σ : κ → Type} [∀ k, Fintype (σ k)] [∀ k, DecidableEq (σ k)] {μ : ∀ k, σ k → Shape δ}
    {z : (Σ k, ∀ j, Tab (μ k j)) → ℂ} (hz : z ≠ 0) {θ : OnePS δ} (hθ : θ.HasFlag ξ) :
    (tensorRep μ).toRat.Contracts θ z ↔ 0 < (tensorRep μ).hmWeight z ξ := by
  obtain ⟨B, n, h, compatible, e⟩ := hθ
  rw [h.contracts_iff hz, compatible.hmWeight_tensorRep, e]

/-- Lemma 25.9 (d) for the vectors of one space `𝒯_μ`. -/
theorem contracts_iff_tabRep {z : Tab μ → ℂ} (hz : z ≠ 0) {θ : OnePS δ} (hθ : θ.HasFlag ξ) :
    (tabRep μ).toRat.Contracts θ z ↔ 0 < (tabRep μ).hmWeight z ξ := by
  let e : (Σ _ : Unit, ∀ _ : Unit, Tab μ) ≃ Tab μ := (Equiv.uniqueSigma _).trans (Equiv.funUnique _ _)
  have he : (tensorRep fun _ _ : Unit => μ).Reindex (tabRep μ) e :=
    ⟨fun ⟨_, A⟩ ⟨_, A'⟩ => by simp [e, tensorRep, Rep.sigma, Rep.pi, tensorMatrixOfFamily, Equiv.uniqueSigma_apply],
      fun ⟨_, A⟩ => by simp [e, tensorRep, Rep.sigma, Rep.pi, Equiv.uniqueSigma_apply]⟩
  rw [he.contracts_iff, Rep.hmWeight, he.minWt_eq]
  exact contracts_iff_tensorRep (mt (e.surjective.injective_comp_right (a₂ := 0) ·) hz) hθ

end QL
