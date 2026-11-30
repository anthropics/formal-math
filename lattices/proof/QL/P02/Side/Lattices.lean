/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.GIVP
import QL.P02.Prelim
public import QL.P02.ModuleTrial.Frame
import QL.NumberField.Cyclo.Field
public import QL.P02.Background.Basic
import QL.Num.Logs.Basic
import QL.NumberField.Cyclo.Canonical
import QL.Lattice.Reduce.Reduced
import QL.LinAlg.Saturated.Image
public import Mathlib.NumberTheory.Cyclotomic.Basic

/-! # Paper 2, Overview, Sections 1 to 4 and 10: claims on lattices and module lattices in the running text -/

public section

namespace QL.P02

open Euclid Module InnerProductSpace Real Submodule Matrix Filter Asymptotics

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {L X₁ X₂ : Submodule ℤ F}
  {k : ℕ}

/-- PAPER. P02 Overview, first paragraph: `L = ℤ x + T ℤ^(n-1)`, with the orthogonal basis `b` and `x = b 0`, satisfies
`λ₂ ≥ c λ₁` if `T ≥ c ‖x‖`. -/
theorem mul_lam_one_le_of_one_short {b : Fin (k + 2) → F} (hb : IsBasis b L)
    (orth : ∀ i j, i ≠ j → ⟪b i, b j⟫_ℝ = 0) {T c : ℝ} (eq : ∀ i ≠ 0, ‖b i‖ = T) (hc : 0 ≤ c) (le : c * ‖b 0‖ ≤ T) :
    c * successiveMinimum L 1 ≤ successiveMinimum L 2 := by
  have first : successiveMinimum L 1 ≤ ‖b 0‖ := lam_one_le (hb.mem 0) (hb.indep.ne_zero 0)
  have second : T ≤ successiveMinimum L 2 := hb.le_lam 1 fun j hj => by
    rw [show gramSchmidt ℝ b = b from gramSchmidt_of_orthogonal ℝ orth, eq j (zero_lt_one.trans_le hj).ne']
  calc c * successiveMinimum L 1 ≤ c * ‖b 0‖ := by gcongr
    _ ≤ successiveMinimum L 2 := le.trans second

/-- PAPER. P02 Section 1.4, on Ajtai's remark: if `L ∩ V` has a basis of vectors that are shorter than all vectors of
`L ∖ V`, then it is a term of the filtration by minima. -/
theorem exists_eq_minimaTerm (h : IsDiscreteLattice L) {V : Submodule ℝ F} {b : Fin k → F}
    (hb : IsBasis b (L ⊓ V.restrictScalars ℤ)) (short : ∀ i, ∀ y ∈ L, y ∉ V → ‖b i‖ < ‖y‖) :
    ∃ r > 0, L ⊓ V.restrictScalars ℤ = minimaTerm L r := by
  obtain ⟨r, pos, above, below⟩ : ∃ r > 0, (∀ i, ‖b i‖ ≤ r) ∧ ∀ y ∈ L, y ∉ V → r < ‖y‖ := by
    rcases k.eq_zero_or_pos with rfl | hk
    · rcases eq_or_ne L ⊥ with rfl | ne
      · exact ⟨1, one_pos, nofun, fun y hy out => (out (hy ▸ V.zero_mem)).elim⟩
      · have := lam_one_pos h ne
        refine ⟨successiveMinimum L 1 / 2, by positivity, nofun, fun y hy out => ?_⟩
        linarith [lam_one_le hy fun e => out (e ▸ V.zero_mem)]
    · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      obtain ⟨i, longest⟩ := Finite.exists_max fun i => ‖b i‖
      exact ⟨_, norm_pos_iff.2 (hb.indep.ne_zero i), longest, short i⟩
  have spanned : span ℝ (Set.range b) ≤ span ℝ {x | x ∈ L ∧ ‖x‖ ≤ r} :=
    span_mono (Set.range_subset_iff.2 fun i => ⟨(hb.mem i).1, above i⟩)
  have inside : span ℝ {x | x ∈ L ∧ ‖x‖ ≤ r} ≤ V :=
    span_le.2 fun y hy => by_contra fun out => (below y hy.1 out).not_ge hy.2
  refine ⟨r, pos, le_antisymm ?_ ?_⟩
  · exact fun x hx => ⟨hx.1, spanned (hb.linearSpan_eq.le (subset_span hx))⟩
  · exact fun x hx => ⟨hx.1, inside hx.2⟩

/-- PAPER. P02 Section 1.4, on Ajtai's remark: if moreover `d = rk (L ∩ V) ≥ 1`, then `L ∩ V` has the first minimum of
`L`, and the first vector of an LLL-reduced basis of `L ∩ V` solves SVP on `L` within `2^((d-1)/2)`. -/
theorem lam_one_inf_eq (h : IsDiscreteLattice L) {V : Submodule ℝ F} {b : Fin k → F}
    (hb : IsBasis b (L ⊓ V.restrictScalars ℤ)) (short : ∀ i, ∀ y ∈ L, y ∉ V → ‖b i‖ < ‖y‖) (hk : 0 < k) :
    successiveMinimum (L ⊓ V.restrictScalars ℤ) 1 = successiveMinimum L 1 ∧
    ∀ c : Fin k → F, IsBasis c (L ⊓ V.restrictScalars ℤ) → IsSiegelReduced c →
      ‖c ⟨0, hk⟩‖ ≤ √2 ^ (k - 1) * successiveMinimum L 1 := by
  have mem := hb.mem ⟨0, hk⟩
  have ne := hb.indep.ne_zero ⟨0, hk⟩
  have same : successiveMinimum (L ⊓ V.restrictScalars ℤ) 1 = successiveMinimum L 1 := by
    obtain ⟨x, hx, x0, shortest⟩ := exists_shortest h fun e => ne (e.le mem.1)
    obtain ⟨y, hy, y0, shortest'⟩ := exists_shortest hb.isLat fun e => ne (e.le mem)
    have inside : x ∈ V := by_contra fun out => (short _ x hx out).not_ge (shortest ▸ lam_one_le mem.1 ne)
    have hx' : x ∈ L ⊓ V.restrictScalars ℤ := ⟨hx, inside⟩
    exact (shortest ▸ lam_one_le hx' x0).antisymm (shortest' ▸ lam_one_le hy.1 y0)
  refine ⟨same, fun c hc red => ?_⟩
  obtain ⟨lower, -, upper⟩ := (Prelim.lll_bounds hc red).2.2 ⟨0, hk⟩
  rw [inv_mul_le_iff₀ (by positivity), zero_add, same] at lower
  simpa using ((Finset.le_sup' (‖c ·‖) (Finset.mem_Iic.2 le_rfl)).trans upper).trans (by simpa using lower)

/-- PAPER. P02 Section 1.4, on [Reg04]: if `4 √n ≤ γ` and `√n / γ ≤ λ₁(Λ) < 2 √n / γ`, the width `1` is below
`η_(1/2)(Λ^*)`. -/
theorem one_lt_eta_dual (h : IsDiscreteLattice L) {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ : 4 * √n ≤ γ)
    (lower : √n / γ ≤ successiveMinimum L 1) (upper : successiveMinimum L 1 < 2 * √n / γ) :
    1 < smoothingParameter (1 / 2) (dual L) := by
  have γ0 : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  have ne : L ≠ ⊥ := by
    rintro rfl
    rw [lam_of_rk_lt h (by simp)] at lower
    exact lower.not_gt (by positivity)
  obtain ⟨x, hx, x0, shortest⟩ := exists_shortest h ne
  have half : ‖x‖ ≤ 1 / 2 := shortest.le.trans (by logs)
  have weight : 1 / 4 < gaussianWeight 1 x := by
    rw [gaussianWeight_one]
    logs
  have mass := two_mul_gaussianWeight_le h.isLat_dual one_pos (y := x) ⟨h.dual_dual.ge hx, x0⟩
  rw [inv_one] at mass
  refine lt_of_not_ge fun le => ?_
  linarith [(flatness_le_iff h.isLat_dual one_pos (by norm_num)).2 le]

/-- PAPER. P02 Section 2.1: a block `X₂ / X₁` of primitive sublattices `X₁ ⊆ X₂` is a lattice, the quotient of `X₂` by
its primitive sublattice `X₁`. -/
theorem isLat_block (h : IsDiscreteLattice L) (h₁ : IsSaturated X₁ L) (h₂ : IsSaturated X₂ L) (le : X₁ ≤ X₂) :
    IsSaturated X₁ X₂ ∧ IsDiscreteLattice (quotientLattice X₁ X₂) :=
  have sat := h₁.of_le le h₂.le
  ⟨sat, (Prelim.along_spec (h.mono h₂.le) sat).1⟩

/-- PAPER. P02 Section 1.3: `det (M / N)` is bounded from above if the last Gram-Schmidt vector of an LLL-reduced basis
of `M` has norm at most `t`. -/
theorem covol_along_le_of_last {b : Fin (k + 1) → F} (hb : IsBasis b L) (red : IsSiegelReduced b)
    (sat : IsSaturated X₁ L) {t : ℝ} (last : ‖gramSchmidt ℝ b (Fin.last k)‖ ≤ t) :
    covolume (quotientLattice X₁ L) ≤ (√2 ^ k * t) ^ (latticeRank L - latticeRank X₁) :=
  (hb.quotient sat).1.trans
  (pow_le_pow_left₀ (maxGramSchmidtNorm_nonneg b) (red.maxGramSchmidtNorm_le_of_last rfl last le_rfl) _)

/-- PAPER. P02, after Theorem A: the case `L' = L` of part (a) is a solution of GIVP for the smoothing parameter. -/
theorem End.Covers.givp {n : ℕ} {B : RatMatrix n n} {v : Fin n → RatVector n} {c ε : ℝ}
    (h : End.Covers B c ε v) (full : Common.AreIndependentLatticeVectors B v) :
    (Common.GIVP n c (smoothingParameter ε)).IsSolution B v := by
  have indep := (Common.linearIndependent_pt).2 full.2
  refine ⟨full, fun i => by_contra fun long => ?_⟩
  have spanned := h _ le_rfl (fun e => indep.ne_zero i (e.le (full.1 i))) _ (full.1 i)
  refine indep.notMem_span_image (s := {i}ᶜ) (by simp) (span_mono ?_ spanned)
  rintro _ ⟨j, short, rfl⟩
  exact ⟨j, fun e => long (e ▸ short), rfl⟩

/-- PAPER. P02 Section 1.4, on [Che13]: `γ = γ'^(1 / (n (n - 1) (n + lg (γ' n))))` is `1 + O(n⁻³)` for a constant
`γ'`. -/
theorem rpow_sub_one_isBigO {γ' : ℝ} (h : 1 ≤ γ') :
    (fun n : ℕ => γ' ^ (1 / (n * (n - 1) * (n + logb 2 (γ' * n))) : ℝ) - 1) =O[atTop] fun n : ℕ => (n ^ 3 : ℝ)⁻¹ := by
  have log_nonneg : 0 ≤ log γ' := log_nonneg h
  refine .of_bound (4 * log γ') ?_
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ⌈log γ'⌉₊] with n two large
  have denominator : n ^ 3 / 2 ≤ n * (n - 1) * (n + logb 2 (γ' * n)) := by
    logs [0 ≤ logb 2 (γ' * n), (n : ℝ) / 2 ≤ n - 1]
  generalize n * (n - 1) * (n + logb 2 (γ' * n)) = D at *
  have exponent : |log γ' * (1 / D)| ≤ 2 * log γ' * (n ^ 3 : ℝ)⁻¹ := by logs
  have small : 2 * log γ' * (n ^ 3 : ℝ)⁻¹ ≤ 1 := by logs [log γ' ≤ n]
  rw [rpow_def_of_pos (by linarith), norm_eq_abs, norm_of_nonneg (by positivity)]
  linarith [Real.abs_exp_sub_one_le (exponent.trans small)]

/-! ## Dilations -/

section
variable {n : ℕ} {a : Vec (Fin n)} {M N : Submodule ℤ (Vec (Fin n))}

/-- PAPER. P02, Overview and Section 1.3: the dilation along a vector of `span M` doubles the determinant of `M`. -/
theorem covol_dil_of_mem (ha : a ≠ 0) (h : IsDiscreteLattice M) (mem : a ∈ linearSpan M) :
    covolume (linearImage (lin (dil a.ofLp)) M) = 2 * covolume M :=
  lin_dil a ▸ covol_stretch_of_mem ha h two_pos mem

/-- PAPER. P02, Overview and Section 1.3: the dilation along a vector that is nearly orthogonal to `W` multiplies norms
on `W` by at most `1 + O(n⁻²)`. -/
theorem norm_dil_le_of_nearOrth (ha : a ≠ 0) {W : Submodule ℝ (Vec (Fin n))} (near : NearOrth a W) {y} (hy : y ∈ W) :
    ‖lin (dil a.ofLp) y‖ ≤ (1 + 0.03 / n ^ 2) * ‖y‖ := by
  have along : ⟪a, y⟫_ℝ ^ 2 / ‖a‖ ^ 2 ≤ 1 / 64 * (‖y‖ ^ 2 / n ^ 2) := by
    rw [div_le_iff₀ (by positivity), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (near y hy) 2).trans_eq (by ring)
  refine le_of_sq_le_sq (h := ?_) (by positivity)
  calc _ = ‖y‖ ^ 2 + 3 * (⟪a, y⟫_ℝ ^ 2 / ‖a‖ ^ 2) := by rw [(norm_dil ha y).1, mul_div_assoc]
    _ ≤ ‖y‖ ^ 2 + 2 * 0.03 * (‖y‖ ^ 2 / n ^ 2) + (0.03 / n ^ 2 * ‖y‖) ^ 2 := by
        linarith [sq_nonneg (0.03 / n ^ 2 * ‖y‖), show 0 ≤ ‖y‖ ^ 2 / n ^ 2 by positivity]
    _ = _ := by ring

/-- PAPER. P02, Overview and Section 1.3: if `N` is replaced by its image, `det (M / N)` grows by a constant factor
greater than `1` with a dilation along a vector of `span M` that is nearly orthogonal to `N`. -/
theorem covol_along_dil (hn : 1 ≤ n) (ha : a ≠ 0) (h : IsDiscreteLattice M) (sat : IsSaturated N M)
    (mem : a ∈ linearSpan M) (near : NearOrth a (linearSpan N)) :
    1.9 * covolume (quotientLattice N M) ≤
      covolume (quotientLattice (linearImage (lin (dil a.ofLp)) N) (linearImage (lin (dil a.ofLp)) M)) := by
  have hN := h.mono sat.le
  have expands (y) : ‖y‖ ≤ ‖lin (dil a.ofLp) y‖ := (norm_dil ha y).2.1
  have proj : ‖(linearSpan N).starProjection a‖ ≤ 1 / 8 * ‖a‖ := norm_le_of_inner (by positivity) fun u unit => by
    have small : 1 / (8 * n : ℝ) ≤ 1 / 8 := by logs
    grw [inner_starProjection_left_eq_right, le_abs_self ⟪_, _⟫_ℝ, near _ (starProjection_apply_mem ..), small,
      norm_starProjection_apply_le, unit, mul_one]
  have factor : √(1 + 3 * ‖(linearSpan N).starProjection a‖ ^ 2 / ‖a‖ ^ 2) ≤ 1.05 := by logs
  rw [(Prelim.along_spec h sat).2.2,
    (Prelim.along_spec (h.isLat_linearImage (disjoint_ker_of_le expands _))
    (sat.linearImage (injective_of_le expands))).2.2,
    covol_dil_of_mem ha h mem, covol_dil ha hN]
  grw [factor]
  logs [h.covol_pos, hN.covol_pos]

end

/-! ## Section 10: the ring `𝒪`, module lattices, dilations -/

open Polynomial
open scoped TensorProduct

variable {N n p a : ℕ}

private theorem nonempty_tensor_equiv [NeZero N] : Nonempty (ℚ ⊗[ℤ] Negacyclic ℤ N ≃ₐ[ℚ] Negacyclic ℚ N) :=
  have root : (1 ⊗ₜ zeta ℤ N : ℚ ⊗[ℤ] Negacyclic ℤ N) ^ N = -1 := by
    simp [zeta_pow_card, TensorProduct.tmul_neg, Algebra.TensorProduct.one_def]
  ⟨.symm (.ofBijective _ (Negacyclic.bijective_eval_of_basis root (b := (Negacyclic.basis ℤ N).baseChange ℚ) fun k => by
    simp [Negacyclic.basis_apply]))⟩

/-- PAPER. P02, first sentence of Section 10: `ℚ𝒪 = 𝒪 ⊗ ℚ` is the `2N`-th cyclotomic field `K`, which has degree `N` and
ring of integers `𝒪`. -/
theorem exists_equiv_cyclotomic (K : Type) [Field K] [CharZero K] [hK : IsCyclotomicExtension {2 * 2 ^ a} ℚ K] :
    Nonempty (ℚ ⊗[ℤ] Negacyclic ℤ (2 ^ a) ≃ₐ[ℚ] Negacyclic ℚ (2 ^ a)) ∧
      Function.Injective (Negacyclic.map (N := 2 ^ a) (Int.castRingHom ℚ)) ∧
      ∃ e : Negacyclic ℚ (2 ^ a) ≃ₐ[ℚ] K, finrank ℚ K = 2 ^ a ∧
        ∀ x, IsIntegral ℤ (e x) ↔ x ∈ (Negacyclic.map (Int.castRingHom ℚ)).range := by
  refine ⟨nonempty_tensor_equiv, Negacyclic.map_injective Int.cast_injective, ?_⟩
  rw [← pow_succ'] at hK
  have := IsCyclotomicExtension.numberField {2 ^ (a + 1)} ℚ K
  have hζ := IsCyclotomicExtension.zeta_spec (2 ^ (a + 1)) ℚ K
  obtain ⟨o, -, powers, -⟩ := NumberFields.exists_powers hζ rfl
  let b := o.localizationLocalization ℚ (nonZeroDivisors ℤ) K
  have root := (hζ.pow (by positivity) (pow_succ ..)).eq_neg_one_of_two_right
  have hb (k) : b k = _ := (o.localizationLocalization_apply ..).trans (powers k)
  let e := AlgEquiv.ofBijective _ (Negacyclic.bijective_eval_of_basis root hb)
  refine ⟨e, e.toLinearEquiv.finrank_eq.symm.trans Negacyclic.finrank_eq, fun x => ?_⟩
  calc _ ↔ e x ∈ span ℤ (Set.range b) := by
        rw [o.localizationLocalization_span ℚ (nonZeroDivisors ℤ) K]
        exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
    _ ↔ ∀ j, ∃ z : ℤ, z = x.coefficients j := by
        rw [← Negacyclic.equivFun_eval root hb]
        exact b.mem_span_iff_repr_mem ℤ _
    _ ↔ _ := ⟨fun h => ⟨ofCoefficients fun j => (h j).choose, Negacyclic.ext fun j => by simpa using (h j).choose_spec⟩,
        fun ⟨y, hy⟩ j => ⟨y.coefficients j, by simp [← hy]⟩⟩

/-- PAPER. P02 Section 10: on `K^d`, `K = ℚ𝒪`, the norm of the canonical embedding, with its `N` coordinates for each
entry, is `√N` times the norm of the coefficient vector. -/
theorem norm_canonical [NeZero N] {d : ℕ} (x : Fin d → Negacyclic ℚ N) : Nat.card (Negacyclic ℚ N →+* ℂ) = N ∧
    √(∑ i, ∑ᶠ σ : Negacyclic ℚ N →+* ℂ, ‖σ (x i)‖ ^ 2) = √N * √(∑ i, ∑ j, ((x i).coefficients j : ℝ) ^ 2) := by
  refine ⟨card_embeddings, ?_⟩
  simp only [finsum_norm_sq, ← Finset.mul_sum, sqrt_mul N.cast_nonneg]

/-- PAPER. P02 Section 10, definition of module lattices: `x M = M`, that is, `𝒪 M ⊆ M`. -/
theorem isMod_iff [NeZero N] (hn : N ∣ n) {M : Submodule ℤ (Vec (Fin n))} (hM : IsDiscreteLattice M) :
    IsMod (xMatrix N n) M ↔ ∀ c : Fin N → ℤ, ∀ y ∈ M, lin (matR (actMat n c)) y ∈ M := by
  refine ⟨fun h c _ => h.actMat_mem c, fun h => (isRoot_xMatrix (NeZero.pos N) hn).isMod_of_le hM ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have image := h (zeta ℤ N).coefficients y hy
  rwa [actMat_coef hn, Negacyclic.eval_zeta] at image

/-- PAPER. P02 Section 10.1: for `N = 2^a ≥ 2` a dilation does not commute with `x`, because `x` has no real
eigenvector. -/
theorem not_commute_dil (ha : 1 ≤ a) (hn : 2 ^ a ∣ n) {v : Vec (Fin n)} (ne : v ≠ 0) :
    ¬Commute (dil v.ofLp) (matR (xMatrix (2 ^ a) n)) := by
  intro commute
  set x := matR (xMatrix (2 ^ a) n)
  have root : x ^ 2 ^ a = -1 := (isRoot_xMatrix (Nat.two_pow_pos a) hn).matR_pow
  have images : lin (dil v.ofLp) (lin x v) = lin x (lin (dil v.ofLp) v) := by rw [← lin_mul, commute.eq, lin_mul]
  obtain ⟨t, eigen⟩ : ∃ t : ℝ, lin x v = t • v := by
    rw [lin_dil, stretch_self ne, stretch_apply, two_smul, map_add, add_right_inj] at images
    exact ⟨_, images.symm⟩
  have power (j : ℕ) : lin (x ^ j) v = t ^ j • v := by
    induction j with
    | zero => rw [pow_zero, pow_zero, lin_one, one_smul]
    | succ j ih => rw [pow_succ', lin_mul, ih, map_smul, eigen, smul_smul, pow_succ]
  have minus_one : t ^ 2 ^ a = -1 := by
    refine smul_left_injective ℝ ne ((power _).symm.trans ?_)
    simp [root, lin]
  linarith [(even_two.pow_of_ne_zero (by omega : a ≠ 0)).pow_nonneg t]

end QL.P02
