/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.MaxSlope.Weight
import QL.Num.Special.Exp
import QL.LinAlg.Matrix.Dot
import QL.LinAlg.Matrix.Denominator
import QL.P01.MaxSlope.Polar
import Mathlib.Topology.Algebra.MvPolynomial
import QL.P01.Shape.Basic
import QL.P01.Shape.Dominance
import QL.P01.Weyl.Irreducible
import QL.P01.Weyl.Tab
import QL.P01.WeylLattice.Products
import QL.LinAlg.Tensor.Family
import QL.Num.Field.Inequality

/-! # The optimal weighted flag and the isotypic components of tensor powers (25.10, 25.11, 25.14) -/

public section

namespace QL

open Matrix

variable {δ : ℕ} {ν : Shape δ} {y : Tab ν → ℂ} {ξ ρ : WFlag δ}

/-- Finitely many rational numbers have a common denominator. -/
private theorem exists_intCast_eq_mul {ι : Type*} [Finite ι] {v : ι → ℝ} (h : ∀ a, ∃ q : ℚ, v a = q) :
    ∃ (N : ℕ) (n : ι → ℤ), 0 < N ∧ ∀ a, (n a : ℝ) = N * v a := by
  choose q hq using h
  obtain ⟨d, n, pos, hn⟩ := Rat.exists_clear_den q
  refine ⟨d, n, pos, fun a => ?_⟩
  rw [hq]
  exact_mod_cast hn a

/-! ## The point of least norm of the convex hull of the weights -/

/-- `x` is the point `x*` of least norm of the convex hull `𝖪` of `S`, with the properties in Step 1 of the proof of
Lemma 25.11. -/
private structure LeastNorm (S : Set (Fin δ → ℕ)) (x : Fin δ → ℝ) : Prop where
  mem : x ∈ convexHull ℝ ((fun σ a => (σ a : ℝ)) '' S)
  least : IsMinOn (fun z => z ⬝ᵥ z) (convexHull ℝ ((fun σ a => (σ a : ℝ)) '' S)) x
  /-- `min ⟨σ, x'⟩ ≤ ⟨x*, x'⟩` -/
  le_dot : ∀ t x', (∀ σ ∈ S, t ≤ wtDot σ x') → t ≤ x ⬝ᵥ x'
  /-- `⟨σ, x*⟩ ≥ ‖x*‖²` -/
  norm_le : ∀ σ ∈ S, x ⬝ᵥ x ≤ wtDot σ x
  /-- equality holds for one `σ` -/
  attained : ∃ σ ∈ S, wtDot σ x = x ⬝ᵥ x
  rational : ∀ a, ∃ q : ℚ, x a = q

/-- Proof of Lemma 25.11, Step 1: for a set `F` of integral vectors (the vertices of a face), the orthogonal projection
`x` of `0` onto the affine span of `F` is rational. -/
private theorem rat_of_orthogonal {F : Set (Fin δ → ℕ)} {κ : Type} [Fintype κ] {w : κ → ℝ} {s : κ → Fin δ → ℕ}
    {x : Fin δ → ℝ} {c : ℝ} (h1 : ∑ k, w k = 1) (hx : ∑ k, w k • (fun a => (s k a : ℝ)) = x)
    (hs : ∀ k, w k ≠ 0 → s k ∈ F) (hc : ∀ σ ∈ F, wtDot σ x = c) (a : Fin δ) : ∃ q : ℚ, x a = q := by
  obtain ⟨k₀, -, h₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  let X := Submodule.span ℚ {v : Fin δ → ℚ | ∃ σ ∈ F, v = fun a => (σ a - s k₀ a : ℚ)}
  have diff_mem : (x - fun a => (s k₀ a : ℝ)) ∈ extQ ℝ X := by
    rw [← one_smul ℝ fun a => (s k₀ a : ℝ), ← h1, Finset.sum_smul, ← hx, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : w k = 0
    · simp [hk]
    · rw [← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      simpa [Pi.sub_def] using ratCast_mem_extQ (F := ℝ) (X := X) (Submodule.subset_span ⟨_, hs k hk, rfl⟩)
  have orthogonal : extQ ℝ X ≤ LinearMap.ker (dotProductBilin ℝ ℝ x) := by
    rw [extQ_span, Submodule.span_le]
    rintro _ ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    have := (hc σ hσ).trans (hc _ (hs k₀ h₀)).symm
    simpa [dotProduct, mul_sub, wtDot, sub_eq_zero, mul_comm] using this
  have proj_zero : ((projOf X).map Rat.cast *ᵥ x) a = 0 := by
    have := orthogonal (ratCast_mem_extQ (projOf_col_mem X a))
    rw [← transpose_projOf]
    simpa [dotProduct, mulVec, mul_comm] using this
  have proj_diff := congrFun (mem_extQ_iff.1 diff_mem) a
  have proj_cast : ((projOf X).map Rat.cast *ᵥ fun a => (s k₀ a : ℝ)) a = (projOf X *ᵥ fun a => (s k₀ a : ℚ)) a := by
    simp [mulVec, dotProduct]
  rw [mulVec_sub, Pi.sub_apply, Pi.sub_apply, proj_zero, proj_cast] at proj_diff
  exact ⟨s k₀ a - (projOf X *ᵥ fun a => (s k₀ a : ℚ)) a, by push_cast; linarith⟩

/-- Proof of Lemma 25.11, Step 1: the point `x*` of least norm of the convex hull `𝖪`. -/
private theorem exists_leastNorm {S : Set (Fin δ → ℕ)} (hS : S.Finite) (hne : S.Nonempty) : ∃ x, LeastNorm S x := by
  let K := convexHull ℝ ((fun σ a => (σ a : ℝ)) '' S)
  have mem {σ} (h : σ ∈ S) : (fun a => (σ a : ℝ)) ∈ K := subset_convexHull _ _ ⟨σ, h, rfl⟩
  have compact : IsCompact K := (hS.image _).isCompact_convexHull ℝ
  obtain ⟨x, hx, least⟩ := compact.exists_isMinOn (hne.elim fun _ h => ⟨_, mem h⟩) (f := fun x => x ⬝ᵥ x) (by fun_prop)
  have le_on_hull z (hz : z ∈ K) : x ⬝ᵥ x ≤ z ⬝ᵥ x := by
    refine le_of_forall_le_add_mul (z := (z - x) ⬝ᵥ (z - x) / 2) (div_nonneg (dotProduct_self_nonneg _) zero_le_two)
      fun ε pos le_one => ?_
    have : x ⬝ᵥ x ≤ _ := least ((convex_convexHull ℝ _).add_smul_sub_mem hx hz ⟨pos.le, le_one⟩)
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    rw [dotProduct_comm x (z - x), sub_dotProduct z x x] at this
    exact le_of_mul_le_mul_left (by linarith) pos
  have le σ (h : σ ∈ S) : x ⬝ᵥ x ≤ wtDot σ x := le_on_hull _ (mem h)
  obtain ⟨κ, _, w, z, nonneg, sum_w, hz, x_eq⟩ := mem_convexHull_iff_exists_fintype.1 hx
  choose s hs hz using hz
  simp only [← hz] at x_eq
  have dot_eq x' : x ⬝ᵥ x' = ∑ k, w k * wtDot (s k) x' := by simp [← x_eq, sum_dotProduct, wtDot]
  have face k (hk : w k ≠ 0) : wtDot (s k) x = x ⬝ᵥ x := by
    have : ∑ k, w k * (wtDot (s k) x - x ⬝ᵥ x) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_w, ← dot_eq, one_mul, sub_self]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (nonneg k) (sub_nonneg.2 (le _ (hs k)))] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 (this k (Finset.mem_univ k))).resolve_left hk)
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (sum_w.trans_ne one_ne_zero)
  refine ⟨x, hx, least, fun t x' h => ?_, le, ⟨_, hs k₀, face k₀ hk₀⟩, ?_⟩
  · rw [dot_eq, ← one_mul t, ← sum_w, Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h _ (hs k)) (nonneg k)
  · exact rat_of_orthogonal (F := {σ ∈ S | wtDot σ x = x ⬝ᵥ x}) sum_w x_eq (fun k hk => ⟨hs k, face k hk⟩)
      fun _ h => h.2

/-- Proof of Lemma 25.11, Step 1: the elements of `Σ_B(y)` have the coordinate sum `b`. -/
private theorem sum_weights {B : GL (Fin δ) ℂ} {σ : Fin δ → ℕ} (h : σ ∈ (tabRep ν).weights B y) :
    ∑ a, (σ a : ℝ) = ν.size := by
  obtain ⟨A, rfl, -⟩ := Rep.mem_weights.1 h
  exact_mod_cast (Tab.dom_wt A).sum_eq

section
variable {B : GL (Fin δ) ℂ} {x : Fin δ → ℝ}

/-- Proof of Lemma 25.11, Step 1: the coordinates of `x*` are nonnegative … -/
private theorem LeastNorm.nonneg {S : Set (Fin δ → ℕ)} (h : LeastNorm S x) (a : Fin δ) : 0 ≤ x a := by
  refine convexHull_min (t := Set.Ici 0) ?_ (convex_Ici 0) h.mem a
  rintro _ ⟨σ, -, rfl⟩ a
  exact (σ a).cast_nonneg

/-- … with the sum `b`. -/
private theorem LeastNorm.sum_eq (h : LeastNorm ((tabRep ν).weights B y) x) : ∑ a, x a = ν.size := by
  refine le_antisymm ?_ ?_
  · simpa [dotProduct] using h.le_dot (-ν.size) (-1) fun σ hσ => by simp [wtDot, dotProduct, sum_weights hσ]
  · simpa [dotProduct] using h.le_dot ν.size 1 fun σ hσ => by simp [wtDot, dotProduct, sum_weights hσ]

/-- Proof of Lemma 25.11, Step 1, the display: `min ⟨σ, x'⟩ ≤ ⟨x*, x'⟩ ≤ ‖x*‖ ‖x'‖`. -/
private theorem LeastNorm.minWt_le (h : LeastNorm ((tabRep ν).weights B y) x) (x' : Fin δ → ℝ) :
    (tabRep ν).minWt B x' y ≤ √(x ⬝ᵥ x) * √(x' ⬝ᵥ x') :=
  calc _ ≤ x ⬝ᵥ x' := h.le_dot _ _ fun _ => Rep.minWt_le_of_mem
    _ ≤ _ := by simpa only [dotProduct, ← sq] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x x'

/-- Proof of Lemma 25.11, Step 1: `w(y, ξ') ≤ ‖x*‖ ‖ξ'‖` for the weighted flags `ξ'` that are compatible with `B`. -/
private theorem LeastNorm.hmWeight_le (h : LeastNorm ((tabRep ν).weights B y) x) (c : ξ.Compatible B) :
    (tabRep ν).hmWeight y ξ ≤ √(x ⬝ᵥ x) * ξ.norm := by
  rw [c.hmWeight_wordRep, c.norm_eq]
  exact h.minWt_le _

/-- Proof of Lemma 25.11, Step 1: `w(y, ξ') = ‖x*‖²` for the weighted flag with `x_B(ξ') = x*`. -/
private theorem LeastNorm.hmWeight_eq (h : LeastNorm ((tabRep ν).weights B y) x) (hy : y ≠ 0) :
    (tabRep ν).hmWeight y (.ofBasis B x) = x ⬝ᵥ x := by
  rw [(WFlag.compatible_ofBasis B x).hmWeight_wordRep, WFlag.coord_ofBasis]
  obtain ⟨σ, hσ, e⟩ := h.attained
  exact ((Rep.minWt_le_of_mem hσ).trans_eq e).antisymm
    ((Rep.le_minWt_iff hy).2 fun i hi => h.norm_le _ (Rep.mem_weights.2 ⟨i, rfl, hi⟩))

end

/-- Step 2 of the proof of Lemma 25.11. -/
private theorem exists_max (hy : y ≠ 0) : ∃ (ξ : WFlag δ) (B : GL (Fin δ) ℂ), ξ.Compatible B ∧
    LeastNorm ((tabRep ν).weights B y) (ξ.coord B) ∧ (tabRep ν).hmWeight y ξ = ξ.norm ^ 2 ∧
      ∀ ξ' : WFlag δ, (tabRep ν).hmWeight y ξ' ≤ ξ.norm * ξ'.norm := by
  have least (S : Set (Fin δ → ℕ)) : ∃ x, S.Finite → S.Nonempty → LeastNorm S x := by
    by_cases h : S.Finite ∧ S.Nonempty
    · exact (exists_leastNorm h.1 h.2).imp fun _ hx _ _ => hx
    · exact ⟨0, fun finite nonempty => absurd ⟨finite, nonempty⟩ h⟩
  choose f hf using least
  replace hf B := hf ((tabRep ν).weights B y) Rep.finite_weights (Rep.nonempty_weights hy)
  have finitely_many : (Set.range fun B => (tabRep ν).weights B y).Finite := by
    refine (Set.finite_range (tabRep ν).wt).finite_subsets.subset ?_
    rintro _ ⟨B, rfl⟩ σ hσ
    exact (Rep.mem_weights.1 hσ).imp fun _ h => h.1
  obtain ⟨_, ⟨B, rfl⟩, hmax⟩ := Set.exists_max_image _ (fun S => √(f S ⬝ᵥ f S)) finitely_many (Set.range_nonempty _)
  simp only [Set.forall_mem_range] at hmax
  have hc := WFlag.compatible_ofBasis B (f ((tabRep ν).weights B y))
  have hx := WFlag.coord_ofBasis B (f ((tabRep ν).weights B y))
  refine ⟨_, B, hc, hx.symm ▸ hf B, by rw [(hf B).hmWeight_eq hy, hc.norm_sq, hx], fun ξ' => ?_⟩
  obtain ⟨B', c⟩ := ξ'.exists_compatible
  rw [hc.norm_eq, hx]
  exact ((hf B').hmWeight_le c).trans (mul_le_mul_of_nonneg_right (hmax B') ξ'.norm_nonneg)

/-- Step 3 of the proof of Lemma 25.11. -/
private theorem optimal_of_max (hy : y ≠ 0) (hw : (tabRep ν).hmWeight y ξ = ξ.norm ^ 2)
    (hmax : ∀ ξ' : WFlag δ, (tabRep ν).hmWeight y ξ' ≤ ξ.norm * ξ'.norm) : ξ.Optimal y := by
  refine ⟨hw, fun ρ => ?_⟩
  obtain ⟨B, h, h'⟩ := ξ.exists_compatible_pair ρ
  rw [h.inner_eq h']
  set x := ξ.coord B
  set x' := ρ.coord B
  refine le_of_forall_le_add_mul (z := x' ⬝ᵥ x' / 2) (div_nonneg (dotProduct_self_nonneg _) zero_le_two) fun ε h0 _ =>
    ?_
  have hc := WFlag.compatible_ofBasis B (x + ε • x')
  have hx := WFlag.coord_ofBasis B (x + ε • x')
  set ξε := WFlag.ofBasis B (x + ε • x')
  have lower : (tabRep ν).hmWeight y ξ + ε * (tabRep ν).hmWeight y ρ ≤ (tabRep ν).hmWeight y ξε := by
    rw [h.hmWeight_wordRep, h'.hmWeight_wordRep, hc.hmWeight_wordRep, hx]
    refine (Rep.le_minWt_iff hy).2 fun i hi => ?_
    rw [wtDot, dotProduct_add, dotProduct_smul]
    exact add_le_add (Rep.minWt_le hi) (mul_le_mul_of_nonneg_left (Rep.minWt_le hi) h0.le)
  have upper : (tabRep ν).hmWeight y ξε ≤ x ⬝ᵥ x + ε * (x ⬝ᵥ x') + ε ^ 2 * (x' ⬝ᵥ x') / 2 :=
    calc _ ≤ ξ.norm * ξε.norm := hmax ξε
      _ ≤ ξ.norm ^ 2 / 2 + ξε.norm ^ 2 / 2 := by linarith [two_mul_le_add_sq ξ.norm ξε.norm]
      _ = _ := by
        rw [h.norm_sq, hc.norm_sq, hx]
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm x' x]
        ring
  rw [hw, h.norm_sq] at lower
  exact le_of_mul_le_mul_left (by linarith [lower.trans upper]) h0

/-- Steps 1 to 3 of the proof of Lemma 25.11. -/
private theorem exists_optimal (hy : y ≠ 0) :
    ∃ (ξ : WFlag δ) (B : GL (Fin δ) ℂ), ξ.Optimal y ∧ ξ.Compatible B ∧
      LeastNorm ((tabRep ν).weights B y) (ξ.coord B) :=
  let ⟨ξ, B, c, l, hw, hmax⟩ := exists_max hy
  ⟨ξ, B, optimal_of_max hy hw hmax, c, l⟩

/-- Step 4 of the proof of Lemma 25.11. -/
private theorem WFlag.Optimal.unique (h : ξ.Optimal y) (h' : ρ.Optimal y) : ξ = ρ := by
  obtain ⟨B, c, c'⟩ := ξ.exists_compatible_pair ρ
  have first : ξ.norm ^ 2 ≤ ξ.inner ρ := by
    rw [← h.self, c.inner_eq c', dotProduct_comm, ← c'.inner_eq c]
    exact h'.le ξ
  have second : ρ.norm ^ 2 ≤ ξ.inner ρ := h'.self ▸ h.le ρ
  refine c.eq_of_coord_eq c' (sub_eq_zero.1 (dotProduct_self_eq_zero.1 ((dotProduct_self_nonneg _).antisymm' ?_)))
  calc (ξ.coord B - ρ.coord B) ⬝ᵥ (ξ.coord B - ρ.coord B) = ξ.norm ^ 2 + ρ.norm ^ 2 - 2 * ξ.inner ρ := by
        rw [c.norm_sq, c'.norm_sq, c.inner_eq c']
        simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (ρ.coord B) (ξ.coord B)]
        ring
    _ ≤ 0 := by linarith

/-- PAPER. Lemma 25.11, first assertion. -/
theorem existsUnique_optimal (_hν : ν ≠ 0) (hy : y ≠ 0) : ∃! ξ : WFlag δ, ξ.Optimal y :=
  let ⟨ξ, _, h, _⟩ := exists_optimal hy
  ⟨ξ, h, fun _ h' => h'.unique h⟩

/-- PAPER. Lemma 25.11, second assertion, with `b = ν.size`. -/
theorem WFlag.Optimal.plus_spec (h : ξ.Optimal y) (_hν : ν ≠ 0) (hy : y ≠ 0) :
    (∀ a, ∃ q : ℚ, 0 ≤ q ∧ ξ.plus a = q) ∧ ∑ a, ξ.plus a = ν.size := by
  obtain ⟨ρ, B, h', c, l⟩ := exists_optimal hy
  obtain rfl := h.unique h'
  obtain ⟨π, e⟩ := c.exists_perm
  refine e ▸ ⟨fun a => ?_, (Equiv.sum_comp π _).trans l.sum_eq⟩
  obtain ⟨q, hq⟩ := l.rational (π a)
  exact ⟨q, by simpa [hq] using l.nonneg (π a), hq⟩

/-- Proof of Proposition 25.14 (a): `‖ξ‖ > 0`, as the coordinates of `ξ⁺` have the sum `b > 0`. -/
theorem WFlag.Optimal.norm_pos (h : ξ.Optimal y) (hν : ν ≠ 0) (hy : y ≠ 0) : 0 < ξ.norm := by
  refine Real.sqrt_pos.2 ((dotProduct_self_nonneg _).lt_of_ne' fun e => hν ?_)
  simpa [dotProduct_self_eq_zero.1 e] using (h.plus_spec hν hy).2.symm

/-- PAPER. After Definition 25.12: the optimal weighted flag maximizes `w(y, ρ) / ‖ρ‖` among the weighted flags `ρ` with
`‖ρ‖ > 0`. -/
theorem WFlag.Optimal.div_le (h : ξ.Optimal y) (hν : ν ≠ 0) (hy : y ≠ 0) : 0 < ξ.norm ∧ ∀ ρ : WFlag δ, 0 < ρ.norm →
    (tabRep ν).hmWeight y ρ / ρ.norm ≤ (tabRep ν).hmWeight y ξ / ξ.norm := by
  refine ⟨h.norm_pos hν hy, fun ρ hρ => ?_⟩
  rw [h.self, sq, mul_div_cancel_right₀ _ (h.norm_pos hν hy).ne', div_le_iff₀ hρ]
  exact (h.le ρ).trans (ξ.inner_le ρ)

/-! ## SL-semistable vectors (Step 5 of the proof of Proposition 25.15; also for the flag of Kempf) -/

/-- The weighted flag with the subspaces of `ξ` and the numbers `c x_k + t`. -/
private noncomputable def WFlag.affine (ξ : WFlag δ) {c : ℝ} (hc : 0 < c) (t : ℝ) : WFlag δ :=
  { ξ with
    x k := if k ∈ Finset.Icc 1 ξ.len then c * ξ.x k + t else 0
    x_lt k h₁ h₂ := by
      rw [ite_eq_left (Finset.mem_Icc.2 ⟨by omega, h₂⟩), ite_eq_left (Finset.mem_Icc.2 ⟨h₁, h₂.le⟩)]
      gcongr
      exact ξ.x_lt k h₁ h₂
    x_out k h := ite_eq_right (by rw [Finset.mem_Icc]; omega) }

section Center

variable {B : GL (Fin δ) ℂ} {c t : ℝ}

private theorem WFlag.coord_affine (hc : 0 < c) (B : GL (Fin δ) ℂ) (a : Fin δ) :
    (ξ.affine hc t).coord B a = c * ξ.coord B a + t := ite_eq_left (ξ.index_mem B a)

private theorem WFlag.Compatible.sum_coord (h : ξ.Compatible B) : ∑ a, ξ.coord B a = ∑ a, ξ.plus a := by
  obtain ⟨σ, e⟩ := h.exists_perm
  rw [← e, ← Equiv.sum_comp σ]
  rfl

/-- The weight for the numbers `c x_k + t` is `c w(y, ξ) + t b`, as all weights of `𝒯_ν` have the coordinate sum `b`. -/
private theorem hmWeight_affine (hy : y ≠ 0) (hc : 0 < c) :
    (tabRep ν).hmWeight y (ξ.affine hc t) = c * (tabRep ν).hmWeight y ξ + t * ν.size := by
  obtain ⟨B, hB⟩ := ξ.exists_compatible
  have dot {σ} (hσ : σ ∈ (tabRep ν).weights B y) :
      wtDot σ ((ξ.affine hc t).coord B) = c * wtDot σ (ξ.coord B) + t * ν.size := by
    simp only [wtDot, dotProduct, WFlag.coord_affine, mul_add, Finset.sum_add_distrib, ← sum_weights hσ, Finset.mul_sum,
      mul_left_comm, mul_comm _ t]
  rw [hB.hmWeight_wordRep, (show (ξ.affine hc t).Compatible B from hB).hmWeight_wordRep]
  obtain ⟨A, hA, e⟩ := (tabRep ν).exists_minWt_eq B (ξ.coord B) hy
  obtain ⟨A', hA', e'⟩ := (tabRep ν).exists_minWt_eq B ((ξ.affine hc t).coord B) hy
  refine le_antisymm ((Rep.minWt_le hA).trans_eq ?_) ?_
  · rw [dot (Rep.mem_weights.2 ⟨A, rfl, hA⟩), e]
  · rw [← e', dot (Rep.mem_weights.2 ⟨A', rfl, hA'⟩)]
    gcongr
    exact Rep.minWt_le hA'

/-- The weighted flag `ξ₀` with the numbers `δ x_k - b`. -/
private noncomputable abbrev WFlag.center (ξ : WFlag δ) (hδ : 0 < δ) (b : ℝ) : WFlag δ :=
  ξ.affine (Nat.cast_pos.2 hδ) (-b)

/-- The Cauchy–Schwarz inequality for `x` and `(1, …, 1)` is strict if `x` is not constant. -/
private theorem sq_sum_lt {x : Fin δ → ℝ} {a a' : Fin δ} (ne : x a ≠ x a') (nonneg : 0 ≤ ∑ a, x a) :
    (∑ a, x a) ^ 2 < δ * x ⬝ᵥ x := by
  let ones : EuclideanSpace ℝ (Fin δ) := .toLp 2 1
  have norm_ones : ‖ones‖ ^ 2 = δ := by simp [ones, EuclideanSpace.norm_sq_eq]
  have ones_ne : ‖ones‖ ≠ 0 := fun zero => by
    rw [zero, zero_pow two_ne_zero] at norm_ones
    exact a.pos.ne (mod_cast norm_ones)
  have not_parallel : ‖ones‖ • WithLp.toLp 2 x ≠ ‖WithLp.toLp 2 x‖ • ones := fun e =>
    ne (mul_left_cancel₀ ones_ne ((congrArg (· a) e).trans (congrArg (· a') e).symm))
  calc (∑ a, x a) ^ 2 < (‖WithLp.toLp 2 x‖ * ‖ones‖) ^ 2 := by
        gcongr
        simpa [ones, PiLp.inner_apply] using inner_lt_norm_mul_iff_real.2 not_parallel
    _ = _ := by
      rw [mul_pow, norm_ones, mul_comm, EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]

namespace WFlag.Optimal

variable (h : ξ.Optimal y) (hν : ν ≠ 0) (hδ : 0 < δ) (hy : y ≠ 0)
include h hν hy

/-- The coordinates of `ξ₀` have the sum zero, and `δ ⟨ξ, ρ⟩ = ⟨ξ₀, ρ⟩ + b ∑ ρ⁺`. -/
private theorem inner_eq_center (ρ : WFlag δ) : ∑ a, (ξ.center hδ ν.size).plus a = 0 ∧
    δ * ξ.inner ρ = (ξ.center hδ ν.size).inner ρ + ν.size * ∑ a, ρ.plus a := by
  obtain ⟨B, hξ, hρ⟩ := ξ.exists_compatible_pair ρ
  have h₀ : (ξ.center hδ ν.size).Compatible B := hξ
  rw [← h₀.sum_coord, hξ.inner_eq hρ, h₀.inner_eq hρ, ← hρ.sum_coord]
  simp only [coord_affine, dotProduct, add_mul, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib, mul_assoc,
    ← Finset.mul_sum, hξ.sum_coord, (h.plus_spec hν hy).2]
  exact ⟨by simp, by ring⟩

omit hν hy in
/-- The display in Step 5: `⟨σ, δ x_B(ξ) - b (1, …, 1)⟩ ≥ δ ‖ξ‖² - b²` for all `σ ∈ Σ_B(y)`. -/
private theorem defect_le_wtDot (hB : ξ.Compatible B) {σ : Fin δ → ℕ} (hσ : σ ∈ (tabRep ν).weights B y) :
    δ * ξ.norm ^ 2 - ν.size ^ 2 ≤ wtDot σ fun a => δ * ξ.coord B a - ν.size :=
  have norm_le : ξ.norm ^ 2 ≤ wtDot σ (ξ.coord B) :=
    (h.self.symm.trans hB.hmWeight_wordRep).trans_le (Rep.minWt_le_of_mem hσ)
  calc δ * ξ.norm ^ 2 - ν.size ^ 2 ≤ δ * wtDot σ (ξ.coord B) - (∑ a, (σ a : ℝ)) * ν.size := by
        rw [sum_weights hσ, ← sq]
        gcongr
    _ = _ := by
      simp only [wtDot, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_left_comm]

omit hν in
/-- The least of these numbers is `δ ‖ξ‖² - b²`. -/
private theorem hmWeight_center : (tabRep ν).hmWeight y (ξ.center hδ ν.size) = δ * ξ.norm ^ 2 - ν.size ^ 2 := by
  rw [hmWeight_affine hy, h.self]
  ring

/-- `‖ξ₀‖² = δ (δ ‖ξ‖² - b²)`. -/
private theorem norm_center_sq : (ξ.center hδ ν.size).norm ^ 2 = δ * (δ * ξ.norm ^ 2 - ν.size ^ 2) := by
  obtain ⟨B, hξ⟩ := ξ.exists_compatible
  rw [hξ.norm_sq, (show (ξ.center hδ ν.size).Compatible B from hξ).norm_sq]
  simp only [coord_affine, dotProduct, add_mul, mul_add, Finset.sum_add_distrib, mul_mul_mul_comm, ← Finset.mul_sum,
    ← Finset.sum_mul, hξ.sum_coord, (h.plus_spec hν hy).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

private theorem norm_center_pos_iff : 0 < (ξ.center hδ ν.size).norm ↔ 0 < δ * ξ.norm ^ 2 - ν.size ^ 2 := by
  refine (norm_nonneg _).lt_iff_ne'.trans (sq_pos_iff.symm.trans ?_)
  rw [h.norm_center_sq hν hδ hy, mul_pos_iff_of_pos_left (Nat.cast_pos.2 hδ)]

/-- If `ℓ > 1`, then `ξ⁺` is not constant, and `δ ‖ξ‖² > b²` by the Cauchy–Schwarz inequality. -/
private theorem defect_pos (hl : 1 < ξ.len) : 0 < δ * ξ.norm ^ 2 - ν.size ^ 2 := by
  have value k (hk : k < ξ.len) : ∃ a, ξ.plus a = ξ.x (k + 1) :=
    ⟨⟨ξ.dim k, (dim_lt_succ hk).trans_le (ξ.dim_le _)⟩, plus_eq (k := k + 1) le_rfl (dim_lt_succ hk)⟩
  obtain ⟨a, ha⟩ := value 0 (by omega)
  obtain ⟨a', ha'⟩ := value 1 hl
  have not_const : ξ.plus a' < ξ.plus a := ha ▸ ha' ▸ ξ.x_lt 1 le_rfl hl
  have cauchy_schwarz := sq_sum_lt not_const.ne ((h.plus_spec hν hy).2 ▸ ν.size.cast_nonneg)
  rwa [(h.plus_spec hν hy).2, ← ξ.norm_sq, ← sub_pos] at cauchy_schwarz

/-- If `δ ‖ξ‖² > b²`, a multiple of `ξ₀` is the weighted flag of a one-parameter subgroup of the special linear group,
which contracts `y`; there `w(y, ρ) / ‖ρ‖ = ‖ξ₀‖ / δ`. -/
private theorem exists_isSpecial (strict : 0 < δ * ξ.norm ^ 2 - ν.size ^ 2) :
    ∃ θ : OnePS δ, θ.IsSpecial θ.flag ∧ (tabRep ν).toRat.Contracts θ y ∧
      δ * ((tabRep ν).hmWeight y θ.flag / θ.flag.norm) = (ξ.center hδ ν.size).norm := by
  have norm_pos := (h.norm_center_pos_iff hν hδ hy).2 strict
  have weight_eq := (h.norm_center_sq hν hδ hy).trans (congrArg _ (h.hmWeight_center hδ hy).symm)
  have sum_eq := (h.inner_eq_center hν hδ hy ξ).1
  obtain ⟨B, hB⟩ := ξ.exists_sorted
  obtain ⟨N, n, hN, hn⟩ := exists_intCast_eq_mul (v := (ξ.center hδ ν.size).coord B) fun a => by
    obtain ⟨q, -, hq⟩ := (h.plus_spec hν hy).1 a
    exact ⟨δ * q - ν.size, by simp [coord_affine, hB.coord_eq, hq, sub_eq_add_neg]⟩
  have h₀ : (ξ.center hδ ν.size).Compatible B := hB.compatible
  have weight_pos : 0 < (tabRep ν).hmWeight y (ξ.center hδ ν.size) := by
    obtain ⟨σ, hσ, least⟩ := (Rep.isLeast_minWt (τ := tabRep ν) (B := B) (x := (ξ.center hδ ν.size).coord B) hy).1
    rw [h₀.hmWeight_wordRep, ← least, funext (coord_affine _ B)]
    exact strict.trans_le (h.defect_le_wtDot hB.compatible hσ)
  generalize ξ.center hδ ν.size = ξ₀ at *
  obtain ⟨θ, hθ⟩ := exists_onePS B n
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have flag_eq : θ.flag = ξ₀.affine N_pos 0 := hθ.flag_eq ▸ (compatible_ofBasis B _).eq_of_coord_eq h₀
    (funext fun a => by rw [coord_ofBasis, coord_affine, hn, add_zero])
  have norm_eq : θ.flag.norm = N * ξ₀.norm := by
    rw [flag_eq, (show (ξ₀.affine N_pos 0).Compatible B from h₀).norm_eq, h₀.norm_eq, funext (coord_affine N_pos B)]
    simp [dotProduct, mul_mul_mul_comm, ← Finset.mul_sum, Real.sqrt_mul (mul_self_nonneg _)]
  have weight_θ : (tabRep ν).hmWeight y θ.flag = N * (tabRep ν).hmWeight y ξ₀ := by
    rw [flag_eq, hmWeight_affine hy, zero_mul, add_zero]
  refine ⟨θ, ⟨fun t => ?_, θ.hasFlag, norm_eq ▸ mul_pos N_pos norm_pos⟩,
    (contracts_iff_tabRep hy θ.hasFlag).2 (weight_θ ▸ mul_pos N_pos weight_pos), ?_⟩
  · have sum_n : ∑ a, n a = 0 := by
      rw [← Int.cast_eq_zero (α := ℝ), Int.cast_sum, funext hn, ← Finset.mul_sum, h₀.sum_coord, sum_eq, mul_zero]
    rw [hθ.eq, det_units_conj, det_diagonal, prod_zpow, sum_n, zpow_zero]
  · rw [norm_eq, weight_θ, mul_div_mul_left _ _ N_pos.ne', ← mul_div_assoc, ← weight_eq, sq,
      mul_div_cancel_right₀ _ norm_pos.ne']

include hδ in
/-- If `ℓ > 1`, then `y` is not SL-semistable. -/
private theorem not_slSemistable (hl : 1 < ξ.len) : ¬(tabRep ν).toRat.SLSemistable y := fun hs => by
  obtain ⟨θ, special, contracts, -⟩ := h.exists_isSpecial hν hδ hy (h.defect_pos hν hy hl)
  exact hs (mem_closure_of_tendsto contracts (.of_forall fun t => ⟨_, special.det t, rfl⟩))

include hδ in
/-- For `ℓ = 1` we have `x_1 = b / δ`. -/
private theorem x_one_eq (hl : ξ.len = 1) : ξ.x 1 = ν.size / δ := by
  have const (a) : ξ.plus a = ξ.x 1 := plus_eq (by simp) (by rw [← hl, dim_len]; exact a.2)
  rw [← (h.plus_spec hν hy).2, eq_div_iff (Nat.cast_pos.2 hδ).ne']
  simp [const, mul_comm]

end WFlag.Optimal

end Center

/-- Step 5 of the proof of Proposition 25.15: the optimal weighted flag of an SL-semistable vector has length one. -/
theorem WFlag.Optimal.len_eq_one (h : ξ.Optimal y) (hν : ν ≠ 0) (hy : y ≠ 0)
    (hs : (tabRep ν).toRat.SLSemistable y) : ξ.len = 1 ∧ ξ.x 1 = ν.size / δ := by
  have hδ := Shape.rank_pos hν
  have pos : 0 < ξ.len := Finset.nonempty_Icc.1 ⟨_, ξ.block_mem hδ⟩
  have len_eq : ξ.len = 1 := le_antisymm (not_lt.1 fun lt => h.not_slSemistable hν hδ hy lt hs) pos
  exact ⟨len_eq, h.x_one_eq hν hδ hy len_eq⟩

/-! ## Isotypic components of tensor powers (Proposition 25.14) -/

variable {j : ℕ}

/-- The vector `ε_(g+1)`. -/
private def unitVec (g : ℕ) (a : Fin δ) : ℝ := if a.1 = g then 1 else 0

/-- Proof of Proposition 25.14 (a): if `x ≤ x'`, then `x' - x` is a linear combination of the vectors `ε_a - ε_(a+1)`
with nonnegative coefficients. -/
private theorem Dom.exists_comb {x x' : Fin δ → ℝ} (h : Dom x x') : ∃ c : ℕ → ℝ, (∀ g, 0 ≤ c g) ∧
    x' - x = ∑ g ∈ Finset.range (δ - 1), c g • (unitVec g - unitVec (g + 1)) := by
  refine ⟨fun g => psum x' (g + 1) - psum x (g + 1), fun g => sub_nonneg.2 (h.1 _), funext fun ⟨a, ha⟩ => ?_⟩
  have psum_step (y : Fin δ → ℝ) : psum y (a + 1) = psum y a + y ⟨a, ha⟩ :=
    (psum_succ y a).trans (by rw [extendByZero_of_lt _ ha])
  have sum_left : ∑ g ∈ Finset.range (δ - 1), (psum x' (g + 1) - psum x (g + 1)) * unitVec g ⟨a, ha⟩ =
      psum x' (a + 1) - psum x (a + 1) := by
    simp only [unitVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    exact ite_eq_left_iff.2 fun h' => by rw [show a + 1 = δ by omega, h.2, sub_self]
  have sum_right : ∑ g ∈ Finset.range (δ - 1), (psum x' (g + 1) - psum x (g + 1)) * unitVec (g + 1) ⟨a, ha⟩ =
      psum x' a - psum x a := by
    rcases a with _ | a
    · simp [unitVec]
    · simp [unitVec, show a < δ - 1 by omega]
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, sum_left,
    sum_right, psum_step]
  ring

/-- Proof of Proposition 25.14 (a): `‖x‖ < ‖x'‖` for nonincreasing vectors `x < x'`. -/
private theorem Dom.norm_lt {x x' : Fin δ → ℝ} (h : Dom x x') (hne : x ≠ x') (hx : Antitone x) :
    √(x ⬝ᵥ x) < √(x' ⬝ᵥ x') := by
  have unit_dot {g} (hg : g < δ) : unitVec g ⬝ᵥ x = x ⟨g, hg⟩ := by
    simp [unitVec, dotProduct, ← Fin.ext_iff (b := ⟨g, hg⟩)]
  have cross_nonneg : 0 ≤ (x' - x) ⬝ᵥ x := by
    obtain ⟨c, hc, e⟩ := h.exists_comb
    rw [e, sum_dotProduct]
    refine Finset.sum_nonneg fun g hg => ?_
    have := Finset.mem_range.1 hg
    rw [smul_dotProduct, sub_dotProduct, unit_dot (by omega), unit_dot (by omega)]
    exact mul_nonneg (hc g) (sub_nonneg.2 (hx (Fin.mk_le_mk.2 g.le_succ)))
  have diff_pos : 0 < (x' - x) ⬝ᵥ (x' - x) := dotProduct_self_star_pos_iff.2 (sub_ne_zero.2 hne.symm)
  refine Real.sqrt_lt_sqrt (dotProduct_self_nonneg x) ?_
  calc x ⬝ᵥ x < x ⬝ᵥ x + 2 * ((x' - x) ⬝ᵥ x) + (x' - x) ⬝ᵥ (x' - x) := by linarith
    _ = x' ⬝ᵥ x' := by
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm x x']
      ring

private theorem contracts_of_sum {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ρ : RatRep δ ι}
    {ρ' : RatRep δ κ} {θ : OnePS δ} {x : ι → ℂ} {x' : κ → ℂ} (h : (ρ.sum ρ').Contracts θ (Sum.elim x x')) :
    ρ.Contracts θ x ∧ ρ'.Contracts θ x' := by
  simp only [RatRep.Contracts, tendsto_pi_nhds] at h ⊢
  exact ⟨fun i => by simpa [RatRep.sum, fromBlocks_mulVec] using h (.inl i),
    fun i => by simpa [RatRep.sum, fromBlocks_mulVec] using h (.inr i)⟩

open Polar in
/-- Proof of Proposition 25.14 (b), Step 1: `𝗉 = B 𝗉_λ` spans `V_λ[λ]`; the factor is a coordinate in the basis `B`. -/
private theorem wordVal_spans (lam : Shape δ) (B : GL (Fin δ) ℂ) :
    (wordVal lam.len B.1 ∈ extQ ℂ (V lam ℚ) ∧ IsWt (tabRep lam) B lam (wordVal lam.len B.1)) ∧
      ∀ v, IsWt (tabRep lam) B lam v → v = (tabRep lam).coords B v (top lam) • wordVal lam.len B.1 := by
  refine ⟨⟨extQ_VW.ge (wordVal_mem_VW _), fun A hA => ?_⟩, fun _ => Rep.eq_smul_wordVal B⟩
  have ne : A ≠ top lam := fun e => hA (e ▸ wt_top lam)
  rw [Rep.coords_wordVal, hw, Pi.single_eq_of_ne ne]

open Polar in
/-- Proof of Proposition 25.14 (b), Step 1: the functional `χ` on `V_λ` that is `1` at `𝗉` and vanishes on the other
weight spaces. -/
private theorem exists_functional (lam : Shape δ) (B : GL (Fin δ) ℂ) :
    ∃ χ : BasisIndex (V lam ℚ) → ℂ, χ ⬝ᵥ coordMat _ *ᵥ wordVal lam.len B.1 = 1 ∧
      ∀ σ ≠ ⇑lam, ∀ v ∈ extQ ℂ (V lam ℚ), IsWt (tabRep lam) B σ v → χ ⬝ᵥ coordMat _ *ᵥ v = 0 := by
  have value {v} (hv : v ∈ extQ ℂ (V lam ℚ)) :
      ((basisMat (V lam ℚ))ᵀ *ᵥ (tabRep lam).mat (B⁻¹).1 (top lam)) ⬝ᵥ coordMat _ *ᵥ v =
        (tabRep lam).coords B v (top lam) := by
    rw [mulVec_transpose, ← dotProduct_mulVec, basisMat_mulVec_coordMat hv]
    rfl
  obtain ⟨⟨mem, weight⟩, spans⟩ := wordVal_spans lam B
  refine ⟨_, (value mem).trans ?_, fun σ hσ v hv h => (value hv).trans (h _ fun e => hσ (e.symm.trans (wt_top lam)))⟩
  exact smul_left_injective ℂ (wordVal_ne_zero B.isUnit) ((spans _ weight).symm.trans (one_smul ..).symm)

namespace WFlag.Optimal

/-- Proof of Proposition 25.14 (b), Step 1: a multiple `λ = q ξ⁺` is integral, hence a shape. -/
private theorem exists_shape (h : ξ.Optimal y) (hν : ν ≠ 0) (hy : y ≠ 0) :
    ∃ q : ℕ, 0 < q ∧ ∃ lam : Shape δ, ∀ a, (lam a : ℝ) = q * ξ.plus a := by
  choose r nonneg hr using (h.plus_spec hν hy).1
  obtain ⟨q, n, hq, hn⟩ := exists_intCast_eq_mul fun a => ⟨r a, hr a⟩
  have n_nonneg (a) : 0 ≤ n a := Int.cast_nonneg_iff (R := ℝ) |>.1 <| by
    rw [hn, hr]
    exact mul_nonneg q.cast_nonneg (Rat.cast_nonneg.2 (nonneg a))
  lift n to Fin δ → ℕ using n_nonneg
  refine ⟨q, hq, ⟨n, fun a b hab => Nat.cast_le (α := ℝ) |>.1 ?_⟩, hn⟩
  exact (hn b).trans_le ((mul_le_mul_of_nonneg_left (ξ.antitone_plus hab) q.cast_nonneg).trans_eq (hn a).symm)

/-- Proof of Proposition 25.14 (a), with an equivariant map `f : V_ν^(⊗ j) → V_λ'` such that `f(y^(⊗ j)) ≠ 0`. -/
private theorem mul_norm_sq_le (h : ξ.Optimal y) (hy : y ≠ 0) (hV : y ∈ V ν ℂ) {lam : Shape δ}
    (h0 : powPart y j lam ≠ 0) : j * ξ.norm ^ 2 ≤ wtDot lam ξ.plus := by
  obtain ⟨f, hf, image_ne⟩ := not_forall₂.1 (mt isoPart_eq_zero_iff.2 h0)
  calc j * ξ.norm ^ 2 = j * (tabRep ν).hmWeight y ξ := by rw [h.self]
    _ ≤ (tabRep lam).hmWeight (f.map Rat.cast *ᵥ tensorPowerVector y j) ξ :=
      hf.1.map_ratCast.mul_hmWeight_le hy hV image_ne
    _ ≤ wtDot lam ξ.plus := hmWeight_le_wtDot image_ne

/-- PAPER. Proposition 25.14 (a), first assertion. -/
theorem mul_norm_le (h : ξ.Optimal y) (hν : ν ≠ 0) (hy : y ≠ 0) (hV : y ∈ V ν ℂ) (_hj : 1 ≤ j) {lam : Shape δ}
    (h0 : powPart y j lam ≠ 0) : j * ξ.norm ≤ √(∑ a, (lam a : ℝ) ^ 2) := by
  refine le_of_mul_le_mul_right ?_ (h.norm_pos hν hy)
  calc j * ξ.norm * ξ.norm = j * ξ.norm ^ 2 := by ring
    _ ≤ wtDot lam ξ.plus := h.mul_norm_sq_le hy hV h0
    _ ≤ √(∑ a, (lam a : ℝ) ^ 2) * ξ.norm := by
      simpa only [WFlag.norm, dotProduct, ← sq, wtDot] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a => (lam a : ℝ)) ξ.plus

/-- PAPER. Proposition 25.14 (a), second assertion: `λ' < j ξ⁺` does not hold. -/
theorem not_lt (h : ξ.Optimal y) (hν : ν ≠ 0) (hy : y ≠ 0) (hV : y ∈ V ν ℂ) (hj : 1 ≤ j) {lam : Shape δ}
    (h0 : powPart y j lam ≠ 0) :
    ¬(Dom (fun a => (lam a : ℝ)) (fun a => j * ξ.plus a) ∧ (fun a => (lam a : ℝ)) ≠ fun a => j * ξ.plus a) := by
  rintro ⟨hd, hne⟩
  refine (hd.norm_lt hne fun a b hab => Nat.cast_le.2 (lam.antitone' hab)).not_ge (le_of_eq_of_le ?_
    ((h.mul_norm_le hν hy hV hj h0).trans_eq (by simp only [dotProduct, sq])))
  rw [show (fun a => j * ξ.plus a) = (j : ℝ) • ξ.plus from rfl, smul_dotProduct, dotProduct_smul, smul_smul,
    smul_eq_mul, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self j.cast_nonneg, WFlag.norm]

/-- PAPER. After Proposition 25.14: for `j` as in (b) the shape `λ = j ξ⁺` is minimal, in the dominance order, among the
highest weights of the nonzero isotypic components of `y^(⊗ j)`. -/
theorem minimal_shape (h : ξ.Optimal y) (hν : ν ≠ 0) (hy : y ≠ 0) (hV : y ∈ V ν ℂ) (hj : 1 ≤ j) {lam : Shape δ}
    (hl : ∀ a, (lam a : ℝ) = j * ξ.plus a) (h0 : powPart y j lam ≠ 0) : Minimal (powPart y j · ≠ 0) lam := by
  refine minimal_iff_forall_lt.2 ⟨h0, fun μ hμ part_ne => h.not_lt hν hy hV hj part_ne ?_⟩
  exact funext hl ▸ ⟨dom_natCast.2 hμ.le, fun e => hμ.ne (DFunLike.ext _ _ fun a => Nat.cast_injective (congrFun e a))⟩

open Polar in
/-- Proof of Proposition 25.14 (b), Step 1: no one-parameter subgroup contracts `(y, χ) ∈ V_ν ⊕ V_λ^∨`. -/
private theorem not_contracts (h : ξ.Optimal y) (hy : y ≠ 0) (hV : y ∈ extQ ℂ (V ν ℚ)) {q : ℕ} (hq : 0 < q)
    {lam : Shape δ} (hlam : ∀ a, (lam a : ℝ) = q * ξ.plus a) {p : Tab lam → ℂ} (hp : ξ.IsTensor lam p)
    (hpV : p ∈ extQ ℂ (V lam ℚ)) {χ : BasisIndex (V lam ℚ) → ℂ} (χ_one : χ ⬝ᵥ coordMat _ *ᵥ p = 1) :
    ¬∃ θ, ((subrep (ρ := tabRep ν) (X := V ν ℚ) invariant_VW).sum
      (subrep (ρ := tabRep lam) (X := V lam ℚ) invariant_VW).dual).Contracts θ (Sum.elim (coordMat _ *ᵥ y) χ) := by
  rintro ⟨θ, hθ⟩
  obtain ⟨contracts_y, contracts_χ⟩ := contracts_of_sum hθ
  have inner_pos : 0 < ξ.inner θ.flag :=
    calc 0 < (tabRep ν).hmWeight y θ.flag :=
      (contracts_iff_tabRep hy θ.hasFlag).1 (contracts_of_subrep _ hV contracts_y)
      _ ≤ ξ.inner θ.flag := h.le _
  have weight_pos : 0 < (tabRep lam).hmWeight p θ.flag :=
    calc 0 < q * ξ.inner θ.flag := mul_pos (Nat.cast_pos.2 hq) inner_pos
      _ = _ := (hp.hmWeight_eq (Nat.cast_pos.2 hq) hlam _).symm
  exact weight_pos.not_gt (hmWeight_neg _ hpV (χ_one.trans_ne one_ne_zero) contracts_χ)

open Polar in
/-- PAPER. Proposition 25.14 (b); the shape `λ` is `j ξ⁺`. -/
theorem exists_isoPart_ne_zero (h : ξ.Optimal y) (hν : ν ≠ 0) (hy : y ≠ 0) (hV : y ∈ V ν ℂ) :
    ∃ j : ℕ, 1 ≤ j ∧ ∃ lam : Shape δ, (∀ a, (lam a : ℝ) = j * ξ.plus a) ∧ powPart y j lam ≠ 0 := by
  obtain ⟨q, hq, lam, hlam⟩ := h.exists_shape hν hy
  obtain ⟨B, hB⟩ := ξ.exists_sorted
  have size_eq : lam.size = q * ν.size := Nat.cast_injective (R := ℝ) <| by
    rw [Nat.cast_mul, ← (h.plus_spec hν hy).2, Finset.mul_sum, Shape.size, Nat.cast_sum,
      Finset.sum_congr rfl fun a _ => hlam a]
  obtain ⟨χ, χ_one, χ_zero⟩ := exists_functional lam B
  have hyV : y ∈ extQ ℂ (V ν ℚ) := extQ_VW.ge hV
  have not_contracted := h.not_contracts hy hyV hq hlam (hB.isTensor_wordVal (fits_of_eq hlam))
    (extQ_VW.ge (wordVal_mem_VW _)) χ_one
  obtain ⟨n, I, hn, homogeneous, invariant, ne⟩ := RatRep.hilbertMumford _ _ not_contracted
  obtain ⟨j, j', M, degree, ne, hM⟩ := exists_bihomogeneous homogeneous invariant ne
  have j_eq : j = q * j' := Nat.eq_of_mul_eq_mul_left ((Shape.cols_pos.2 hν).trans_le ν.cols_le_size) <|
    (hM.mul_eq subrep_scalarGL subrep_scalarGL ne).trans (by rw [size_eq]; ring)
  have hj' : 1 ≤ j' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at j_eq; omega
  obtain ⟨Ψ, equivariant, mem_sym, ev_eq⟩ := hM.exists_isEquivariant
  refine ⟨j, j_eq ▸ mul_pos hq hj', j' • lam, fun a => by simp [j_eq, hlam, mul_assoc, mul_left_comm], fun zero => ?_⟩
  refine isoPart_ne_zero_of_valueAt χ_zero (mem_sym _) (ev_eq y hyV χ ▸ ne) ?_
  rw [← equivariant.mulVec_isoPart (.pi fun _ => invariant_VW) (invariant_symPower invariant_VW) (fun x _ => mem_sym x)
    ((extQ_tensorSpanOfFamily _).ge (mem_multiSpan fun _ => hyV)), ← powPart, zero, mulVec_zero]

/-- PAPER. After Proposition 25.14: `ξ⁺` is the point of least norm of the moment polytope of `y`, and the only one. -/
theorem momentPolytope_spec (h : ξ.Optimal y) (hν : ν ≠ 0) (hy : y ≠ 0) (hV : y ∈ V ν ℂ) :
    WithLp.toLp 2 ξ.plus ∈ momentPolytope y ∧ ‖WithLp.toLp 2 ξ.plus‖ = ξ.norm ∧
      ∀ x ∈ momentPolytope y, x ≠ WithLp.toLp 2 ξ.plus → ξ.norm < ‖x‖ := by
  have hn : ‖WithLp.toLp 2 ξ.plus‖ = ξ.norm := by simp [EuclideanSpace.norm_eq, WFlag.norm, dotProduct, sq]
  refine ⟨subset_closure ?_, hn, fun x hx hne => ?_⟩
  · obtain ⟨j, hj, lam, hl, h0⟩ := h.exists_isoPart_ne_zero hν hy hV
    exact ⟨j, hj, lam, h0, fun a => by rw [hl, mul_div_cancel_left₀ _ (by positivity)]⟩
  have le_inner : ξ.norm ^ 2 ≤ Inner.inner ℝ x (WithLp.toLp 2 ξ.plus) := by
    refine closure_minimal (t := {x | ξ.norm ^ 2 ≤ Inner.inner ℝ x (WithLp.toLp 2 ξ.plus)}) ?_
      (isClosed_le continuous_const (by fun_prop)) hx
    rintro x ⟨j, hj, lam, h0, e⟩
    have := (le_div_iff₀' (Nat.cast_pos.2 hj)).2 (h.mul_norm_sq_le hy hV h0)
    simpa [PiLp.inner_apply, e, wtDot, dotProduct, Finset.sum_div, mul_comm, mul_div_assoc] using this
  have expand := norm_sub_sq_real x (WithLp.toLp 2 ξ.plus)
  have dist_pos := sq_pos_of_pos (norm_sub_pos_iff.2 hne)
  rw [hn] at expand
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith)

end WFlag.Optimal

/-! ## The instability flag of Kempf (text after Definition 25.12) -/

section Kempf

open Filter Topology

variable {θ : OnePS δ}

private theorem OnePS.det_eq (θ : OnePS δ) : ∃ s : ℤ, ∑ a, θ.flag.plus a = s ∧ ∀ t, (θ.hom t).1.det = (t : ℂ) ^ s := by
  obtain ⟨B, n, h⟩ := θ.exists_diagIn
  refine ⟨∑ a, n a, ?_, fun t => by rw [h.eq, det_units_conj, det_diagonal, prod_zpow]⟩
  rw [h.flag_eq, ← (WFlag.compatible_ofBasis B _).sum_coord, WFlag.coord_ofBasis, Int.cast_sum]

private theorem OnePS.IsSpecial.sum_plus (h : θ.IsSpecial ρ) : ∑ a, ρ.plus a = 0 := by
  obtain ⟨s, sum_eq, det_eq⟩ := θ.det_eq
  have zero : s = 0 := eq_of_forall_zpow_eq fun t => by rw [← det_eq, h.det, zpow_zero]
  rw [h.hasFlag.eq_flag, sum_eq, zero, Int.cast_zero]

/-- The character `1 / det`. -/
private noncomputable def detInv (δ : ℕ) : RatRep δ Unit where
  act :=
    { toFun g := of fun _ _ => g.1.det⁻¹
      map_one' := by ext; simp
      map_mul' g g' := by ext; simp [mul_apply, mul_comm] }
  regular _ _ := regularFun.inv_det_mem

/-- The Hilbert–Mumford criterion for the special linear group, from Fact 25.13 for the vector `(y, 1)` of
`𝒯_ν ⊕ det⁻¹`: a one-parameter subgroup of `GL_δ(ℂ)` whose exponents have a negative sum contracts `y`. -/
private theorem exists_contracts_of_not_slSemistable (hδ : 0 < δ) (hs : ¬(tabRep ν).toRat.SLSemistable y) :
    ∃ θ : OnePS δ, (tabRep ν).toRat.Contracts θ y ∧ ∑ a, θ.flag.plus a < 0 := by
  suffices ∃ θ, ((tabRep ν).toRat.sum (detInv δ)).Contracts θ (Sum.elim y 1) by
    obtain ⟨θ, hθ⟩ := this
    obtain ⟨s, sum_eq, det_eq⟩ := θ.det_eq
    have shrinks := tendsto_pi_nhds.1 (contracts_of_sum hθ).2 ()
    have pos : 0 < -s := (tendsto_zpow_mul_iff (c := 1)).1 (by simpa [detInv, mulVec, det_eq] using shrinks) one_ne_zero
    exact ⟨θ, (contracts_of_sum hθ).1, sum_eq.trans_lt (mod_cast neg_pos.1 pos)⟩
  by_contra not_contracted
  obtain ⟨n, I, hn, homogeneous, invariant, ne⟩ := RatRep.hilbertMumford _ _ not_contracted
  have act (g : GL (Fin δ) ℂ) (z : Tab ν → ℂ) : MvPolynomial.eval (Sum.elim ((tabRep ν).toRat.act g *ᵥ z)
      fun _ => g.1.det⁻¹) I = MvPolynomial.eval (Sum.elim z 1) I := by
    rw [← invariant g (Sum.elim z 1)]
    congr 2
    ext (i | i) <;> simp [RatRep.sum, detInv, mulVec, dotProduct]
  have at_zero : MvPolynomial.eval (Sum.elim y 1) I = MvPolynomial.eval (Sum.elim 0 1) I := by
    have continuous : Continuous fun z : Tab ν → ℂ => Sum.elim z (1 : Unit → ℂ) :=
      continuous_pi fun i => i.casesOn continuous_apply fun _ => continuous_const
    refine (closure_minimal (t := {z | _ = MvPolynomial.eval (Sum.elim z 1) I}) ?_
      (isClosed_eq continuous_const ((MvPolynomial.continuous_eval I).comp continuous)) (not_not.1 hs) :)
    rintro _ ⟨g, det_eq, rfl⟩
    simpa [det_eq] using! (act g y).symm
  obtain ⟨θ, hθ⟩ := exists_onePS (1 : GL (Fin δ) ℂ) fun _ => -1
  have shrinks : Tendsto (fun t => Sum.elim ((tabRep ν).toRat.act (θ.hom t) *ᵥ 0) fun _ : Unit => (θ.hom t).1.det⁻¹)
      unitsZero (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i => i.casesOn (fun _ => by simp) fun _ => ?_
    simpa [hθ.eq] using (tendsto_zpow_mul_iff (c := 1) (n := δ)).2 fun _ => mod_cast hδ
  have limit := tendsto_const_nhds_iff.1
    ((((MvPolynomial.continuous_eval I).tendsto 0).comp shrinks).congr fun t => act _ 0)
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, homogeneous.coeff_eq_zero (by simpa using hn.ne)] at limit
  exact ne (at_zero.trans limit)

namespace WFlag.Optimal

variable (h : ξ.Optimal y) (hν : ν ≠ 0) (hδ : 0 < δ) (hy : y ≠ 0)
include h hν hy

private theorem hmWeight_le_center (hθ : θ.IsSpecial ρ) :
    δ * (tabRep ν).hmWeight y ρ ≤ (ξ.center hδ ν.size).inner ρ := by
  simpa [hθ.sum_plus] using (mul_le_mul_of_nonneg_left (h.le ρ) δ.cast_nonneg).trans_eq (h.inner_eq_center hν hδ hy ρ).2

private theorem norm_center_pos (hs : ¬(tabRep ν).toRat.SLSemistable y) : 0 < (ξ.center hδ ν.size).norm := by
  obtain ⟨θ, contracts, sum_neg⟩ := exists_contracts_of_not_slSemistable hδ hs
  have weight_lt := mul_pos (Nat.cast_pos.2 hδ) (((contracts_iff_tabRep hy θ.hasFlag).1 contracts).trans_le (h.le _))
  have inner_pos : 0 < (ξ.center hδ ν.size).inner θ.flag := by
    nlinarith [(h.inner_eq_center hν hδ hy θ.flag).2, ν.size.cast_nonneg (α := ℝ)]
  exact pos_of_mul_pos_left (inner_pos.trans_le (inner_le ..)) θ.flag.norm_nonneg

end WFlag.Optimal

/-- The case of equality in `⟨ξ, ρ⟩ ≤ ‖ξ‖ ‖ρ‖`. -/
private theorem WFlag.eq_affine_of_le_inner (hξ : 0 < ξ.norm) (hρ : 0 < ρ.norm) (h : ξ.norm * ρ.norm ≤ ξ.inner ρ) :
    ξ = ρ.affine (div_pos hξ hρ) 0 := by
  obtain ⟨B, c, c'⟩ := ξ.exists_compatible_pair ρ
  refine c.eq_of_coord_eq c' (sub_eq_zero.1 (dotProduct_self_eq_zero.1 ((dotProduct_self_nonneg _).antisymm' ?_)))
  rw [show (ρ.affine (div_pos hξ hρ) 0).coord B = (ξ.norm / ρ.norm) • ρ.coord B from
    funext fun a => (coord_affine ..).trans (add_zero _)]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← c.norm_sq, ← c'.norm_sq,
    dotProduct_comm (ρ.coord B) (ξ.coord B), ← c.inner_eq c']
  have scaled : ξ.norm ^ 2 ≤ ξ.norm / ρ.norm * ξ.inner ρ :=
    le_of_eq_of_le (by field_simp) (mul_le_mul_of_nonneg_left h (div_pos hξ hρ).le)
  have square : ξ.norm / ρ.norm * (ξ.norm / ρ.norm * ρ.norm ^ 2) = ξ.norm ^ 2 := by field_simp
  linarith

/-- PAPER. After Definition 25.12: if `y` is not SL-semistable, then `ξ` is, up to a translation and a dilation of the
numbers `x_k`, the instability flag of Kempf. -/
theorem WFlag.Optimal.kempf (h : ξ.Optimal y) (hν : ν ≠ 0) (hy : y ≠ 0) (hs : ¬(tabRep ν).toRat.SLSemistable y) :
    (∃ (θ : OnePS δ) (ρ : WFlag δ), θ.IsKempf ρ y) ∧ ∀ (θ : OnePS δ) (ρ : WFlag δ), θ.IsKempf ρ y →
      ξ.len = ρ.len ∧ ξ.X = ρ.X ∧ ∃ c > 0, ∃ t, ∀ k ∈ Finset.Icc 1 ρ.len, ξ.x k = c * ρ.x k + t := by
  have hδ := Shape.rank_pos hν
  have norm_pos := h.norm_center_pos hν hδ hy hs
  have δ_pos : (0 : ℝ) < δ := Nat.cast_pos.2 hδ
  obtain ⟨θ₀, special, contracts, attained⟩ := h.exists_isSpecial hν hδ hy ((h.norm_center_pos_iff hν hδ hy).1 norm_pos)
  refine ⟨⟨θ₀, _, special, contracts, fun θ ρ hθ => le_of_mul_le_mul_left ?_ δ_pos⟩, fun θ ρ hθ => ?_⟩
  · rw [attained, ← mul_div_assoc, div_le_iff₀ hθ.norm_pos]
    exact (h.hmWeight_le_center hν hδ hy hθ).trans (inner_le ..)
  have norm_le := attained.ge.trans (mul_le_mul_of_nonneg_left (hθ.le θ₀ _ special) δ_pos.le)
  rw [← mul_div_assoc, le_div_iff₀ hθ.norm_pos] at norm_le
  have center_eq :=
    eq_affine_of_le_inner norm_pos hθ.norm_pos (norm_le.trans (h.hmWeight_le_center hν hδ hy hθ.toIsSpecial))
  have factor_pos := div_pos (div_pos norm_pos hθ.norm_pos) δ_pos
  suffices affine_eq : ξ = ρ.affine factor_pos (ν.size / δ) from
    ⟨(congrArg len affine_eq :), (congrArg X affine_eq :), _, factor_pos, _, fun k hk =>
      (congrArg (·.x k) affine_eq).trans (ite_eq_left hk)⟩
  obtain ⟨B, hξ, hρ⟩ := ξ.exists_compatible_pair ρ
  refine hξ.eq_of_coord_eq hρ (funext fun a => ?_)
  have coord_eq := congrArg (·.coord B a) center_eq
  simp only [coord_affine] at coord_eq ⊢
  rw [div_mul_eq_mul_div, ← add_div, eq_div_iff δ_pos.ne']
  linear_combination coord_eq

end Kempf

end QL
