/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Sampler.Shape
import QL.Lattice.Euclid.Integer.Points
import QL.Algo.Lattice.Rat.Sizes
import QL.Lattice.Filtration.Profile
import QL.Lattice.Geometry.Transference
import QL.Num.Logs.Basic
import QL.Lattice.Smoothing.Subspace
import QL.Lattice.Gauss.Tail.Basic
import QL.Gauss.Form.Transference
public import Crypto.Util.Omega

/-! # The minima and the smoothing parameter of an integral lattice and its dual (Remark 1.6 (a), (b))

The remark cites Banaszczyk's `λ₁(L) λ_m(L*) ≤ m` (`exists_short_dual`), [RS23, Corollary 1.2] (`tsum_exp_le`) and
[Reg09, Lemma 2.5 and Corollary 3.16]. -/

public section

namespace QL.Part1

open Real Matrix QL.Sampler

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℤ}

omit [DecidableEq ι] in
private theorem one_le_quad (hG : G.PosDef) (z : ι → ℤ) (hz : z ≠ 0) :
    1 ≤ quad (realM G) fun i => (z i : ℝ) :=
  (Int.cast_one_le_of_pos (hG.quad_pos hz)).trans_eq (quad_map (Int.castRingHom ℝ) G z).symm

/-- PAPER. Remark 1.6 (a) in coordinates: `Λ♯` contains a full-rank set of norm at most `m`. -/
theorem exists_isShortDual_card_sq (hG : G.PosDef) : ∃ W, IsShortDual G W (Fintype.card ι ^ 2) := by
  obtain ⟨W, hW, h⟩ := exists_short_dual (posDef_realM hG) one_pos (by simpa using one_le_quad hG)
  simp only [one_pow, one_mul, ← cast_dualSq] at h
  exact ⟨W, hW, fun i => mod_cast h i⟩

omit [DecidableEq ι] in
/-- Vectors of squared norm `k + 1`, no two of them opposite: the invertible diagonal matrix
`b(x, y) ∏_{1 ≤ j ≤ k} ((k + 1) b(x, y)² - j² b(y, y))` factors through the monomials of degree `2 k + 1` in `y`. -/
private theorem card_le_of_neg_notMem (hG : G.PosDef) {k : ℕ} {T : Finset (ι → ℤ)} (h : ∀ z ∈ T, quad G z = k + 1)
    (apart : ∀ z ∈ T, -z ∉ T) : T.card ≤ Fintype.card ι ^ (2 * k + 1) := by
  classical
  let A : Matrix T (ι × (Fin k → ι × ι)) ℤ := .of fun x φ => (G *ᵥ x.1) φ.1 *
    ∏ j, ((k + 1) * ((G *ᵥ x.1) (φ.2 j).1 * (G *ᵥ x.1) (φ.2 j).2) - (j + 1) ^ 2 * G (φ.2 j).1 (φ.2 j).2)
  let B : Matrix (ι × (Fin k → ι × ι)) T ℤ := .of fun φ y => y.1 φ.1 * ∏ j, y.1 (φ.2 j).1 * y.1 (φ.2 j).2
  have factor (x) (y : T) (c : ℤ) : (k + 1) * G.bilin y.1 x ^ 2 - c * (k + 1) =
      ∑ p : ι × ι, ((k + 1) * ((G *ᵥ x) p.1 * (G *ᵥ x) p.2) - c * G p.1 p.2) * (y.1 p.1 * y.1 p.2) := by
    have length : (k + 1 : ℤ) = ∑ p : ι × ι, y.1 p.1 * (G p.1 p.2 * y.1 p.2) := by
      simp only [← h _ y.2, quad_apply, mulVec, dotProduct, Finset.mul_sum, Fintype.sum_prod_type]
    rw [bilin_apply, dotProduct, sq, Finset.sum_mul_sum, ← Fintype.sum_prod_type', congrArg (c * ·) length,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have entry (x y) : (A * B) x y =
      G.bilin y.1 x.1 * ∏ j : Fin k, ((k + 1) * G.bilin y.1 x.1 ^ 2 - (j + 1) ^ 2 * (k + 1)) := by
    simp only [factor]
    rw [Fintype.prod_sum, bilin_apply, dotProduct, Finset.sum_mul_sum, mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    simp only [A, B, of_apply, Finset.prod_mul_distrib]
    ring
  have product :
      A * B = diagonal fun _ => (k + 1) * ∏ j : Fin k, ((k + 1) * (k + 1) ^ 2 - (j + 1) ^ 2 * (k + 1) : ℤ) := by
    ext x y
    rw [entry, diagonal_apply]
    split_ifs with same
    · rw [same, bilin_self, h _ y.2]
    have difference : 0 < quad G (y.1 - x.1) := hG.quad_pos (sub_ne_zero.2 fun e => same (Subtype.ext e.symm))
    have sum : 0 < quad G (y.1 + x.1) :=
      hG.quad_pos fun e => apart _ x.2 (eq_neg_of_add_eq_zero_left e ▸ y.2)
    have parallelogram := quad_add_add_quad_sub G y.1 x.1
    have expanded := quad_add hG.isSymm y.1 x.1
    rw [h _ x.2, h _ y.2] at parallelogram expanded
    obtain zero | ne := eq_or_ne (G.bilin y.1 x.1) 0
    · rw [zero, zero_mul]
    refine mul_eq_zero_of_right _
      (Finset.prod_eq_zero (Finset.mem_univ ⟨(G.bilin y.1 x.1).natAbs - 1, by omega⟩) ?_)
    rw [show (((G.bilin y.1 x.1).natAbs - 1 : ℕ) : ℤ) + 1 = (G.bilin y.1 x.1).natAbs by omega, Int.natAbs_sq,
      mul_comm,
      sub_self]
  have det_ne : (A * B).det ≠ 0 := by
    rw [product, det_diagonal]
    refine (Finset.prod_pos fun _ _ => mul_pos (by omega) (Finset.prod_pos fun j _ => ?_)).ne'
    have smaller : ((j : ℤ) + 1) ^ 2 < (k + 1) ^ 2 := by gcongr; exact_mod_cast j.2
    nlinarith
  simpa [rank_of_det_ne_zero det_ne, pow_succ', pow_mul, sq] using (rank_mul_le_left A B).trans (rank_le_card_width A)

omit [DecidableEq ι] in
/-- An integral lattice of rank `m` has at most `2 m^(2k + 1)` vectors of squared norm `k + 1`: of two opposite vectors
one comes first in an enumeration. This takes the place of [RS23, Theorem 1.1] in the proof of its Corollary 1.2. -/
private theorem card_quad_eq_le (hG : G.PosDef) {k : ℕ} {T : Finset (ι → ℤ)} (h : ∀ z ∈ T, quad G z = k + 1) :
    T.card ≤ 2 * Fintype.card ι ^ (2 * k + 1) := by
  classical
  obtain ⟨number, inj⟩ := exists_injective_nat (ι → ℤ)
  have first :=
    card_le_of_neg_notMem hG (T := {z ∈ T | number z < number (-z)}) (fun z hz => h z (Finset.filter_subset _ _ hz))
    (by simp +contextual [le_of_lt])
  have second := card_le_of_neg_notMem hG (T := {z ∈ T | ¬number z < number (-z)})
    (fun z hz => h z (Finset.filter_subset _ _ hz)) fun z hz opposite => by
      simp only [Finset.mem_filter, neg_neg, not_lt] at hz opposite
      have zero : z = 0 := self_eq_neg.1 (inj (opposite.2.antisymm hz.2))
      have := h z hz.1
      simp only [zero, quad_apply, zero_dotProduct] at this
      omega
  rw [← T.card_filter_add_card_filter_not fun z => number z < number (-z)]
  omega

/-- [RS23, Corollary 1.2] in coordinates, with `C = 1`. -/
private theorem formMass_le_of_isForm (hG : G.PosDef) {n : ℕ} (hn : 1 ≤ n) (rank : Fintype.card ι ≤ n) :
    formMass ((2 * log (2 * n) / π) • realM G) 0 ≤ 1 + 1 / n := by
  have one_le : (1 : ℝ) ≤ n := mod_cast hn
  have log_pos : 0 < log (2 * n) := log_pos (by linarith)
  rw [← sub_le_iff_le_add', formMass_zero_sub_one ((posDef_realM hG).smul (by positivity))]
  refine Real.tsum_le_of_sum_le (fun _ => (exp_pos _).le) fun T => ?_
  let g (z : {z : ι → ℤ // z ≠ 0}) : ℕ := (quad G z.1).toNat - 1
  have hg (z) : quad G z.1 = g z + 1 := by
    have := hG.quad_pos z.2
    simp only [g]
    omega
  have term (z : {z : ι → ℤ // z ≠ 0}) :
      exp (-π * quad ((2 * log (2 * n) / π) • realM G) fun i => (z.1 i : ℝ)) = ((2 * n : ℝ) ^ (2 * (g z + 1)))⁻¹ := by
    have cast : (quad (realM G) fun i => (z.1 i : ℝ)) = quad G z.1 := quad_map (Int.castRingHom ℝ) G z.1
    rw [map_smul, Pi.smul_apply, smul_eq_mul, cast, hg, ← exp_log (x := (2 * n) ^ _) (by positivity), ← exp_neg,
      log_pow]
    congr 1
    push_cast
    field
  simp only [term]
  rw [Finset.sum_comp (fun k => ((2 * n : ℝ) ^ (2 * (k + 1)))⁻¹) g]
  have geometric : HasSum (fun k : ℕ => 1 / (2 * n) * (4⁻¹ : ℝ) ^ k) (1 / (2 * n) * (1 - 4⁻¹)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc _ ≤ ∑ k ∈ T.image g, 1 / (2 * n) * (4⁻¹ : ℝ) ^ k := Finset.sum_le_sum fun k _ => ?_
    _ ≤ 1 / (2 * n) * (1 - 4⁻¹)⁻¹ := sum_le_hasSum _ (fun _ _ => by positivity) geometric
    _ ≤ 1 / n := by field_simp; norm_num
  have shell : {z ∈ T | g z = k}.card ≤ 2 * n ^ (2 * k + 1) := by
    refine le_trans (Finset.card_map (.subtype _) ▸ card_quad_eq_le hG (k := k) ?_) (by gcongr)
    simp only [Finset.forall_mem_map, Finset.mem_filter]
    rintro z ⟨-, rfl⟩
    exact hg z
  calc _ ≤ (2 * n ^ (2 * k + 1) : ℕ) • ((2 * n : ℝ) ^ (2 * (k + 1)))⁻¹ := by gcongr
    _ = _ := by
      rw [nsmul_eq_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, inv_pow, ← pow_mul]
      push_cast
      field

/-! ## Euclidean lattices `Λ ⊆ Λ♯`, their minima and smoothing parameters -/

open Euclid
open scoped Pointwise

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {Λ : Submodule ℤ F}

section
omit [FiniteDimensional ℝ F]

/-- PAPER. Remark 1.6 (a): the nonzero vectors of an integral lattice have norm at least `1`. -/
theorem one_le_norm (integral : Λ ≤ dual Λ) {y : F} (hy : y ∈ Λ) (h0 : y ≠ 0) : 1 ≤ ‖y‖ :=
  LinearMap.BilinForm.IsIntegralOn.one_le_norm (fun _ hx => (mem_dual.1 (integral hx)).2) hy h0

/-- PAPER. Remark 1.6 (a): hence the point at distance less than `1/2` is unique. -/
theorem eq_of_norm_lt (integral : Λ ≤ dual Λ) {t v v' : F} (hv : v ∈ Λ) (hv' : v' ∈ Λ) (lt : ‖v - t‖ < 1 / 2)
    (lt' : ‖v' - t‖ < 1 / 2) : v = v' := by
  by_contra ne
  linarith [one_le_norm integral (sub_mem hv hv') (sub_ne_zero.2 ne), norm_sub_le_norm_sub_add_norm_sub v t v',
    norm_sub_rev t v']

end

/-- PAPER. Remark 1.6 (a): the radius `1/2` is `α λ₁(Λ)` for `α = 1/(2 λ₁(Λ))`, which is `1/2` if `Λ` contains a vector
of norm one, and less than `1/2` otherwise. Overview, decoding radii: the radius `1` is `α λ₁(Λ)` for `α = 1/λ₁(Λ)`. -/
theorem alpha (h : IsDiscreteLattice Λ) (integral : Λ ≤ dual Λ) (h0 : Λ ≠ ⊥) :
    1 / (2 * successiveMinimum Λ 1) * successiveMinimum Λ 1 = 1 / 2 ∧
      ((∃ u ∈ Λ, ‖u‖ = 1) → 1 / (2 * successiveMinimum Λ 1) = 1 / 2) ∧
    ((¬ ∃ u ∈ Λ, ‖u‖ = 1) → 1 / (2 * successiveMinimum Λ 1) < 1 / 2) ∧
      1 / successiveMinimum Λ 1 * successiveMinimum Λ 1 = 1 := by
  obtain ⟨y, hy, y_ne, value⟩ := exists_shortest h h0
  have one_le : 1 ≤ successiveMinimum Λ 1 := value ▸ one_le_norm integral hy y_ne
  refine ⟨by field_simp, fun ⟨u, hu, unit⟩ => ?_, fun none => ?_, by field_simp⟩
  · rw [le_antisymm ((lam_one_le hu (norm_ne_zero_iff.1 (unit.trans_ne one_ne_zero))).trans_eq unit) one_le, mul_one]
  · have one_lt : 1 < successiveMinimum Λ 1 := one_le.lt_of_ne fun same => none ⟨y, hy, value.trans same.symm⟩
    exact one_div_lt_one_div_of_lt two_pos (by linarith)

/-- PAPER. [RS23, Corollary 1.2], which Remark 1.6 (a), (b) cites, with `C = 1`: the Gaussian mass at `τ* = 2 log 2n` of
an integral lattice of rank at most `n`, such as one in a space of dimension `n`. -/
theorem tsum_exp_le (h : IsDiscreteLattice Λ) (integral : Λ ≤ dual Λ) {n : ℕ} (hn : 1 ≤ n) (rank : latticeRank Λ ≤ n) :
    ∑' y : Λ, exp (-(2 * log (2 * n)) * ‖(y : F)‖ ^ 2) ≤ 1 + 1 / n := by
  have log_pos : 0 < log (2 * n) := log_pos (by linarith [(Nat.one_le_cast.2 hn : (1 : ℝ) ≤ n)])
  let b := Module.finBasis ℤ Λ
  choose G hG using fun i j => (mem_dual.1 (integral (b i).2)).2 _ (b j).2
  have gram_eq : (gram ℝ fun i => (b i : F)) = realM (of G) := Matrix.ext hG
  have form : (of G).PosDef :=
    .of_map (f := Int.castRingHom ℝ) Int.cast_strictMono (gram_eq.subst (h.isBasis b).posDef_gram)
  have mass := (h.isBasis b).gaussianMass_eq_formMass (√(2 * log (2 * n) / π))⁻¹
  rw [gramWidth, gram_eq, inv_pow, inv_inv, sq_sqrt (by positivity)] at mass
  refine le_of_eq_of_le (.trans (tsum_congr fun y => ?_) mass)
    (formMass_le_of_isForm form hn ((Fintype.card_fin _).trans_le rank))
  rw [gaussianWeight, inv_pow, sq_sqrt (by positivity)]
  congr 1
  field

/-- PAPER. Remark 1.6 (b): `η_ε(Λ♯) = O((log (m/ε))^(1/2))`, by [RS23, Corollary 1.2] and because the nonzero vectors of
`Λ` have norm at least `1`; the least number that defines it exists. -/
theorem eta_dual_le (h : IsDiscreteLattice Λ) (integral : Λ ≤ dual Λ) (hm : 1 ≤ latticeRank Λ) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε ≤ 1 / 2) :
    IsLeast {ς | 0 < ς ∧ gaussianMass (1 / ς) ((Λ : Set F) \ {0}) ≤ ε} (smoothingParameter ε (dual Λ)) ∧
      smoothingParameter ε (dual Λ) ≤ √2 * √(log (latticeRank Λ / ε)) := by
  have rank : (1 : ℝ) ≤ latticeRank Λ := mod_cast hm
  have log_pos := log_pos (one_lt_two.trans_le (show 2 ≤ latticeRank Λ / ε by rw [le_div_iff₀ h0]; linarith))
  have dual_ne : dual Λ ≠ ⊥ := h.isLat_dual.one_le_rk_iff.1 (h.rk_dual ▸ hm)
  refine ⟨by simpa only [h.dual_dual] using isLeast_smoothing h.isLat_dual dual_ne h0,
    eta_le_of_flatness_le (by positivity) ?_⟩
  set τ := 2 * log (2 * latticeRank Λ)
  set s := √(π / τ)
  have τ_pos : 0 < τ := mul_pos two_pos (Real.log_pos (by linarith))
  have at_τ (y : F) : gaussianWeight s y = exp (-τ * ‖y‖ ^ 2) := by
    rw [gaussianWeight, sq_sqrt (by positivity)]
    congr 1
    field
  have cited : gaussianMass s ((Λ : Set F) \ {0}) ≤ 1 / latticeRank Λ := by
    rw [gaussianMass_diff_zero h (by positivity), sub_le_iff_le_add', gaussianMass]
    exact (tsum_congr fun y => at_τ _).trans_le (tsum_exp_le h integral hm le_rfl)
  have exponent : τ + log (1 / ε) ≤ π * (2 * log (latticeRank Λ / ε)) := by
    have first : log (2 * latticeRank Λ) ≤ log (latticeRank Λ / ε) := by logs
    have second : log (1 / ε) ≤ log (latticeRank Λ / ε) := by gcongr
    nlinarith [pi_gt_three]
  have term (y : ((Λ : Set F) \ {0} : Set F)) : gaussianWeight (1 / (√2 * √(log (latticeRank Λ / ε)))) (y : F) ≤
      ε * gaussianWeight s (y : F) := by
    have long : 1 ≤ ‖(y : F)‖ ^ 2 := one_le_pow₀ (one_le_norm integral y.2.1 y.2.2)
    have gain : 0 ≤ log (1 / ε) := log_nonneg (one_le_one_div h0 (by linarith))
    rw [at_τ, gaussianWeight, one_div, inv_pow, div_inv_eq_mul, mul_pow, sq_sqrt zero_le_two, sq_sqrt log_pos.le,
      ← exp_log h0, ← exp_add, exp_log h0, exp_le_exp, ← neg_neg (log ε), ← log_inv, ← one_div]
    nlinarith
  rw [flatness, h.dual_dual]
  calc _ ≤ ∑' y : ((Λ : Set F) \ {0} : Set F), ε * gaussianWeight s (y : F) :=
        (summable_gaussianWeight_subset h (by positivity) Set.sdiff_subset).tsum_le_tsum term
          ((summable_gaussianWeight_subset h (by positivity) Set.sdiff_subset).mul_left ε)
    _ = ε * gaussianMass s ((Λ : Set F) \ {0}) := tsum_mul_left
    _ ≤ ε * (1 / latticeRank Λ) := by gcongr
    _ ≤ ε := mul_le_of_le_one_right h0.le (div_le_one_of_le₀ rank (by positivity))

/-- PAPER. Remark 1.6 (a): `λ₁(Λ)` is the least norm of a nonzero vector, and `λ_m(Λ♯)` is the least norm of a full-rank
set. -/
theorem isLeast_minima (h : IsDiscreteLattice Λ) (hm : 1 ≤ latticeRank Λ) :
    IsLeast {l | ∃ y ∈ Λ, y ≠ 0 ∧ ‖y‖ = l} (successiveMinimum Λ 1) ∧
    IsLeast {l | ∃ v : Fin (latticeRank Λ) → F, LinearIndependent ℝ v ∧ ∀ i, v i ∈ dual Λ ∧ ‖v i‖ ≤ l}
    (successiveMinimum (dual Λ) (latticeRank Λ)) :=
  have last {l} := lam_le_iff_exists (l := l) h.isLat_dual hm h.rk_dual.ge
  ⟨⟨exists_shortest h (h.one_le_rk_iff.1 hm), fun _ ⟨_, mem, ne, value⟩ => value ▸ lam_one_le mem ne⟩,
    last.1 le_rfl, fun _ => last.2⟩

/-- PAPER. Remark 1.6 (a): `Λ♯` contains a full-rank set of norm at most `m`, by Banaszczyk's transference theorem. -/
theorem exists_fullRank_le_rk (h : IsDiscreteLattice Λ) (integral : Λ ≤ dual Λ) (hm : 1 ≤ latticeRank Λ) :
    ∃ v : Fin (latticeRank Λ) → F, LinearIndependent ℝ v ∧ ∀ i, v i ∈ dual Λ ∧ ‖v i‖ ≤ latticeRank Λ := by
  obtain ⟨⟨⟨y, mem, ne, first⟩, -⟩, ⟨v, indep, short⟩, -⟩ := isLeast_minima h hm
  have one_le : 1 ≤ successiveMinimum Λ 1 := first ▸ one_le_norm integral mem ne
  have last : successiveMinimum (dual Λ) (latticeRank Λ) ≤ latticeRank Λ :=
    (le_mul_of_one_le_left (lam_pos h.isLat_dual hm h.rk_dual.ge).le one_le).trans
      (transference h (h.one_le_rk_iff.1 hm))
  exact ⟨v, indep, fun i => (short i).imp_right (·.trans last)⟩

/-- `λ_m(Λ♯) = O((m log 2m)^(1/2))`, by [RS23, Corollary 1.2] (`eta_dual_le`). A sample of width
`√2 η_(1/10)(Λ♯)` is short ([Reg09, Lemma 2.5]) and lies outside a given proper subspace ([Reg09, Lemma 3.15], which is
repeated in its Corollary 3.16) with positive probability. -/
private theorem lam_dual_le (h : IsDiscreteLattice Λ) (integral : Λ ≤ dual Λ) (hm : 1 ≤ latticeRank Λ) :
    successiveMinimum (dual Λ) (latticeRank Λ) ≤ √32 * √(latticeRank Λ * log (2 * latticeRank Λ)) := by
  have lat := h.isLat_dual
  have rank : (1 : ℝ) ≤ latticeRank Λ := mod_cast hm
  have pos : 0 < smoothingParameter (1 / 10) (dual Λ) :=
    eta_pos lat (lat.one_le_rk_iff.1 (h.rk_dual ▸ hm)) (by norm_num)
  set s := √2 * smoothingParameter (1 / 10) (dual Λ)
  set radius := 1 * √(2 * latticeRank Λ : ℕ) * s
  have radius_le : radius ≤ √32 * √(latticeRank Λ * log (2 * latticeRank Λ)) := by
    have smoothing := (eta_dual_le h integral hm (ε := 1 / 10) (by norm_num) (by norm_num)).2
    have log_le : log (latticeRank Λ / (1 / 10)) ≤ 2 ^ 2 * log (2 * latticeRank Λ) := by logs
    calc radius ≤ 1 * √(2 * latticeRank Λ : ℕ) * (√2 * (√2 * √(2 ^ 2 * log (2 * latticeRank Λ)))) := by
          unfold radius s
          grw [smoothing, log_le]
      _ = _ := by
          rw [show (32 : ℝ) = 2 * 4 ^ 2 by norm_num]
          simp only [Nat.cast_mul, Nat.cast_ofNat, sqrt_mul, Nat.ofNat_nonneg, sq_nonneg, sqrt_sq, Nat.cast_nonneg]
          linear_combination 2 * √2 * √(latticeRank Λ) * √(log (2 * latticeRank Λ)) *
            mul_self_sqrt (zero_le_two (α := ℝ))
  refine le_trans ((lam_le_iff lat hm h.rk_dual.ge).2 (le_of_not_gt fun small => ?_)) radius_le
  set V := Submodule.span ℝ {x | x ∈ dual Λ ∧ ‖x‖ ≤ radius}
  have proper : ¬ linearSpan (dual Λ) ≤ V := fun le =>
    small.not_ge ((h.rk_dual.symm.trans lat.rk_eq_finrank_linearSpan).trans_le (Submodule.finrank_mono le))
  have outside := outside_subspace lat (ε := 1 / 10) (s := s) (by norm_num) le_rfl le_rfl proper
  have long :=
    pr_latticeGaussian_norm_tail lat (s := s) (t := 1) (n := 2 * latticeRank Λ) (by positivity)
      (by rw [h.rk_dual]; omega)
    (inv_sqrt_two_pi_lt.le.trans (by norm_num))
  have tail : tailFn 1 ^ (2 * latticeRank Λ) < 1 / 10 :=
    calc tailFn 1 ^ (2 * latticeRank Λ) ≤ tailFn 1 ^ 2 :=
          pow_le_pow_of_le_one (tailFn_nonneg zero_le_one) (by linarith [tailFn_one_lt]) (by omega)
      _ < 1 / 10 := by nlinarith [tailFn_one_lt, tailFn_nonneg zero_le_one]
  refine (outside.trans (PMF.pr_mono _ fun y out => ?_)).not_gt (long.trans_lt tail)
  exact le_of_not_ge fun short => out (Submodule.subset_span ⟨y.2, short⟩)

/-- PAPER. Remark 1.6 (a): `Λ♯` contains a full-rank set of norm `O((m log 2m)^(1/2))`. -/
theorem exists_short_fullRank (h : IsDiscreteLattice Λ) (integral : Λ ≤ dual Λ) (hm : 1 ≤ latticeRank Λ) :
    ∃ v : Fin (latticeRank Λ) → F,
      LinearIndependent ℝ v ∧ ∀ i, v i ∈ dual Λ ∧ ‖v i‖ ≤ √32 * √(latticeRank Λ * log (2 * latticeRank Λ)) :=
  have ⟨v, indep, short⟩ := (isLeast_minima h hm).2.1
  ⟨v, indep, fun i => (short i).imp_right (·.trans (lam_dual_le h integral hm))⟩

/-- PAPER. Remark 1.6 (a): the bound `12 m` is larger than `(m log 2m)^(1/2)` by a factor of the order of
`(m / log 2m)^(1/2)`, and the approximation factor `12 m / λ_m(Λ♯)` is at least `C⁻¹ (m / log 2m)^(1/2)`, with `C =
1`. -/
theorem sqrt_le_div_lam (h : IsDiscreteLattice Λ) (integral : Λ ≤ dual Λ) (hm : 1 ≤ latticeRank Λ) :
    12 * latticeRank Λ / √(latticeRank Λ * log (2 * latticeRank Λ)) = 12 * √(latticeRank Λ / log (2 * latticeRank Λ)) ∧
    √(latticeRank Λ / log (2 * latticeRank Λ)) ≤ 12 * latticeRank Λ / successiveMinimum (dual Λ) (latticeRank Λ) := by
  have rank : (1 : ℝ) ≤ latticeRank Λ := mod_cast hm
  have log_pos := log_pos (show (1 : ℝ) < 2 * latticeRank Λ by linarith)
  have lam_pos := lam_pos h.isLat_dual hm h.rk_dual.ge
  have root_le : √32 ≤ 12 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [sqrt_div (by positivity), ← div_sqrt (x := latticeRank Λ), div_div, ← sqrt_mul (by positivity), ← mul_div_assoc]
  refine ⟨rfl, ?_⟩
  rw [← mul_div_mul_left _ _ (show (12 : ℝ) ≠ 0 by norm_num)]
  gcongr
  exact (lam_dual_le h integral hm).trans (by gcongr)

/-- PAPER. Remark 1.6 (a): the approximation factor `12 m / λ_m(Λ♯)` is not bounded above in terms of `m`. -/
theorem exists_lt_div_lam {m : ℕ} (hm : 1 ≤ m) (B : ℝ) : ∃ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m)),
    IsDiscreteLattice Λ ∧ Λ ≤ dual Λ ∧ latticeRank Λ = m ∧ B < 12 * m / successiveMinimum (dual Λ) m := by
  have rank : latticeRank (integerLattice (Fin m)) = m := rk_integerLattice.trans (Fintype.card_fin m)
  have lam_pos : 0 < successiveMinimum (integerLattice (Fin m)) m := lam_pos isLat_integerLattice hm rank.ge
  obtain ⟨a, ha⟩ := exists_nat_gt (max (B * successiveMinimum (integerLattice (Fin m)) m) 0)
  have a_pos : (0 : ℝ) < a := (le_max_right ..).trans_lt ha
  have dual_eq : dual ((a : ℝ) • integerLattice (Fin m)) = (a : ℝ)⁻¹ • integerLattice (Fin m) := by
    rw [dual_smul a_pos.ne', dual_integerLattice]
  refine ⟨(a : ℝ) • integerLattice (Fin m), isLat_integerLattice.smul _, ?_,
    (isLat_integerLattice.rk_smul a_pos.ne').trans rank, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [dual_eq, mem_smul_iff (inv_ne_zero a_pos.ne'), inv_inv]
    simpa [Nat.cast_smul_eq_nsmul] using nsmul_mem (nsmul_mem hx a) a
  · rw [dual_eq, lam_smul isLat_integerLattice, abs_of_pos (inv_pos.2 a_pos), lt_div_iff₀ (by positivity),
      mul_left_comm, inv_mul_lt_iff₀ a_pos]
    have one_le : (1 : ℝ) ≤ 12 * m := by num
    exact ((le_max_left ..).trans_lt ha).trans_le (le_mul_of_one_le_right a_pos.le one_le)

end QL.Part1
