/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Side.Slopes
import QL.Analysis.Asymp.Tactic.Rules
public import QL.Lattice.Hermitian.Degree.Extend
import QL.P01.Weyl.Dim
public import QL.P01.Major.SpecialShapes
import QL.P01.MaxSlope.Limit
import QL.P01.MaxSlope.SymPow
import QL.P01.MaxSlope.Stronger
import QL.LinAlg.Tensor.Exterior
import QL.P01.Weyl.Tab
import QL.P01.Major.Weyl
import QL.P01.Shape.Dominance
import QL.NumberField.Ideal.Basic
import QL.Lattice.Slope.RankTwo
public import QL.Lattice.Hermitian.Degree.Complexify

/-! # The hexagonal lattice and the shapes `m ω_1` (Example 25.3) -/

public section

namespace QL.Hex

open Matrix Shape Filter Asymptotics

/-- PAPER. Example 25.3: the metric `h` has determinant one. -/
theorem det_gram : gram.det = 1 := by
  have : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp [gram, det_fin_two]
  field_simp
  linarith

theorem herm_gram (x : Fin 2 → ℂ) :
    hermitianProduct gram x = 2 / √3 * (‖x 0‖ ^ 2 + (x 0 * starRingEnd ℂ (x 1)).re + ‖x 1‖ ^ 2) := by
  simp [hermitianProduct_eq, quad_apply, gram, Complex.sq_norm, Complex.normSq_apply, dotProduct, mulVec,
    Fin.sum_univ_two]
  ring

private theorem norm_quad_le (x : Fin 2 → ℂ) : ‖x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2‖ ≤ √3 / 2 * hermitianProduct gram x := by
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (by positivity) (hermitianProduct_nonneg posDef_gram.posSemidef x)) |>.2
  rw [herm_gram, ← mul_assoc, show √3 / 2 * (2 / √3) = 1 by field_simp]
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]
  nlinarith [sq_nonneg ((x 0).re * (x 1).im - (x 0).im * (x 1).re)]

instance : lat.Full := inferInstanceAs (HermitianLattice.free _).Full

/-- The lattice `U ⊗ 𝓞'` for the ring of integers `𝓞'` of a number field `E`. -/
noncomputable abbrev ext (E : Type) [Field E] [NumberField E] : HermitianLattice E (Fin 2) ℂ := lat.complexify.extend E

variable {R : Type} [CommRing R] {E : Type} [Field E]

private theorem tens_letters (x y : Fin 2 → R) (f : Fin 2 → Fin 2) :
    tens x y (letters two_pos 2 f) = x (f 0) * y (f 1) := by
  have factor (i : Fin (2 • ω 2 1).cols) (z : Fin 2 → R) :
      wedge (fun _ => z) (letters two_pos 2 f i) = z (f (i.cast (cols_smul_ω_one two_pos 2))) := by
    have : Subsingleton (Fin ((2 • ω 2 1).len i)) := Fin.subsingleton_iff_le_one.2 (len_smul_ω one_le_two i).le
    rw [wedge_apply, det_eq_elem_of_subsingleton _ ⟨0, len_pos _ _⟩, submatrix_apply, of_apply, emb_letters]
  simp only [tens, tensorOfFamily_apply, factor]
  exact (Fintype.prod_equiv (finCongr (cols_smul_ω_one two_pos 2)) _
    (fun i => (if i.1 = 0 then x else y) (f i)) fun _ => rfl).trans (by simp)

private theorem basis_letters (f : Fin 2 → Fin 2) (i : Fin 3) :
    basis R i (letters two_pos 2 f) = if (f 0 : ℕ) + f 1 = i then 1 else 0 := by
  fin_cases i <;> simp only [basis, cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply, tens_letters] <;>
    generalize f 0 = a, f 1 = b <;> fin_cases a <;> fin_cases b <;> simp

/-- PAPER. Example 25.3: the three vectors are a basis of `L_(2,1)(U)`. -/
theorem isPseudoBasis_basis : IsPseudoBasis (weylLattice (2 • ω 2 1) lat).carrierModule (fun _ => 1) (basis ℚ) := by
  have mem_iff {y : Tab (2 • ω 2 1) → ℚ} : y ∈ (weylLattice (2 • ω 2 1) lat).carrierModule ↔
      (∀ A, IsIntegral ℤ (y A)) ∧ IsSymmTensor (y ∘ letters two_pos 2) := by
    refine and_congr ?_ (mem_V_row_iff two_pos)
    change y ∈ wordMod _ (fun _ => directSumOfIdeals fun _ => 1) ↔ _
    simp [wordMod_idealPi, mem_directSumOfIdeals, idealPow, isIntegral_iff_mem_one]
  refine ⟨fun _ => one_ne_zero, Fintype.linearIndependent_iff.2 fun c hc i => ?_,
    le_antisymm (fun y hy => ?_) (iSup_le fun i => ?_)⟩
  · have h f := congrFun hc (letters two_pos 2 f)
    simp only [Finset.sum_apply, Pi.smul_apply, basis_letters, Fin.sum_univ_three] at h
    fin_cases i
    exacts [by simpa using h ![0, 0], by simpa using h ![0, 1], by simpa using h ![1, 1]]
  · obtain ⟨integral, symmetric⟩ := mem_iff.1 hy
    have expand : y = ∑ i : Fin 3, y (letters two_pos 2 (![![0, 0], ![0, 1], ![1, 1]] i)) • basis ℚ i := by
      ext A
      obtain ⟨f, rfl⟩ := (letters two_pos 2).surjective A
      obtain ⟨a, b, rfl⟩ : ∃ a b, f = ![a, b] := ⟨f 0, f 1, by ext i; fin_cases i <;> rfl⟩
      have := symmetric (Equiv.swap 0 1) ![0, 1]
      rw [show (![0, 1] : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = ![1, 0] by decide] at this
      fin_cases a <;> fin_cases b <;> simp_all [basis_letters, Fin.sum_univ_three]
    exact expand ▸ Submodule.sum_mem _ fun i _ =>
      Submodule.mem_iSup_of_mem i (smul_mem_idealLine (isIntegral_iff_mem_one.1 (integral _)) _)
  · rintro _ ⟨a, ha, rfl⟩
    refine mem_iff.2 ⟨(letters two_pos 2).forall_congr_right.1 fun f => ?_, fun σ f => ?_⟩
    · change IsIntegral ℤ (a * _)
      rw [basis_letters]
      split_ifs
      exacts [by simpa using isIntegral_iff_mem_one.2 ha, by simpa using isIntegral_zero]
    · change a * _ = a * _
      have := Equiv.sum_comp σ fun i => (f i : ℕ)
      simp only [Fin.sum_univ_two] at this
      simp only [basis_letters, Function.comp_apply, this]

private theorem chi_letters (f : Fin 2 → Fin 2) : chi E (letters two_pos 2 f) = if f 0 = f 1 then 1 else 1 / 2 := by
  have := prod_pow_wt_letters two_pos (l := 2) (fun a => Multiplicative.ofAdd (if a = 0 then 1 else 0 : ℕ)) f
  simp only [Fin.prod_univ_two] at this
  generalize f 0 = a, f 1 = b at this ⊢
  fin_cases a <;> fin_cases b <;> simp_all [chi, ← ofAdd_nsmul, ← ofAdd_add]

private theorem chi_dotProduct (y : Tab (2 • ω 2 1) → E) : chi E ⬝ᵥ y = y (letters two_pos 2 ![0, 0]) +
    (y (letters two_pos 2 ![0, 1]) + y (letters two_pos 2 ![1, 0])) / 2 + y (letters two_pos 2 ![1, 1]) := by
  rw [dotProduct, ← (letters two_pos 2).sum_comp, ← (finTwoArrowEquiv _).symm.sum_comp]
  simp [Fintype.sum_prod_type, chi_letters]
  ring

/-- PAPER. Example 25.3: `χ` is the sum of the coordinates in the basis. -/
theorem chi_basis [CharZero E] (i : Fin 3) : chi E ⬝ᵥ basis E i = 1 := by
  fin_cases i <;> simp [chi_dotProduct, basis_letters]

theorem chi_dotProduct_tens [CharZero E] (x y : Fin 2 → E) :
    chi E ⬝ᵥ tens x y = x 0 * y 0 + (x 0 * y 1 + x 1 * y 0) / 2 + x 1 * y 1 := by
  simp [chi_dotProduct, tens_letters]

/-- PAPER. Example 25.3: `χ` has the value `x² + xy + y²` at `(x b₁ + y b₂)^(⊗2)`. -/
theorem chi_tens [CharZero E] (x y : E) : chi E ⬝ᵥ tens ![x, y] ![x, y] = x ^ 2 + x * y + y ^ 2 := by
  simp [chi_dotProduct_tens]
  ring

theorem deg_lat : lat.deg = 0 := (HermitianLattice.deg_free _).trans (by simp [Metric.ofReal, det_gram])

/-- PAPER. Example 25.3: `χ` is an `𝓞`-valued functional on `L_(2,1)(U)`. -/
theorem chi_mem_dualMod : chi ℚ ∈ dualModule (weylLattice (2 • ω 2 1) lat).carrierModule := by
  intro y hy
  obtain ⟨c, hc, rfl⟩ := isPseudoBasis_basis.mem_iff.1 hy
  simp only [dotProduct_sum, dotProduct_smul, chi_basis, smul_eq_mul, mul_one]
  exact .sum _ fun i _ => isIntegral_iff_mem_one.2 (hc i)

/-- PAPER. Example 25.3: `|χ| ≤ √3 / 2` at all unit flag vectors. -/
theorem norm_chi_le {p : Tab (2 • ω 2 1) → ℂ} (hp : IsUnitFlag (2 • ω 2 1).len gram p) : ‖chi ℂ ⬝ᵥ p‖ ≤ √3 / 2 := by
  have coords := yMat_mulVec_coord (Submodule.subset_span hp.1)
  obtain ⟨x, hx, e'⟩ := (mem_unitFlags_row two_pos one_le_two posDef_gram).1 ⟨p, hp, rfl⟩
  rw [← coords, show (fun Q : SST _ => p Q.1) = _ from e', chi_dotProduct]
  simp only [yM_mulVec_pw, Fin.prod_univ_two]
  convert norm_quad_le x using 2
  · simp
    ring
  · rw [hx, mul_one]

/-- The bound at the unit flag vectors, for `x ⊗ x` of any norm. -/
private theorem norm_chi_tens_le {x : Fin 2 → ℂ} (hx : x ≠ 0) :
    ‖chi ℂ ⬝ᵥ tens x x‖ ≤ √3 / 2 * hermitianProduct gram x := by
  have pos : 0 < hermitianProduct gram x := hermitianProduct_pos posDef_gram hx
  set c : ℝ := (√(hermitianProduct gram x))⁻¹
  have c_sq : c ^ 2 * hermitianProduct gram x = 1 := by rw [inv_pow, Real.sq_sqrt pos.le, inv_mul_cancel₀ pos.ne']
  have unit : hermitianProduct gram ((c : ℂ) • x) = 1 := by
    rw [hermitianProduct_smul_right, Complex.norm_real, Real.norm_eq_abs, sq_abs, c_sq]
  have bound := norm_chi_le (mem_unitFlags_iff_yM.1
    ((mem_unitFlags_row two_pos one_le_two posDef_gram).2 ⟨_, unit, rfl⟩))
  have value : chi ℂ ⬝ᵥ yM _ ℂ *ᵥ pw 2 ((c : ℂ) • x) = (c ^ 2 : ℝ) * chi ℂ ⬝ᵥ tens x x := by
    rw [chi_dotProduct_tens, chi_dotProduct]
    simp [yM_mulVec_pw]
    ring
  rw [value, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg c)] at bound
  calc ‖chi ℂ ⬝ᵥ tens x x‖ = c ^ 2 * ‖chi ℂ ⬝ᵥ tens x x‖ * hermitianProduct gram x := by
        rw [mul_right_comm, c_sq, one_mul]
    _ ≤ √3 / 2 * hermitianProduct gram x := by gcongr

variable [NumberField E]

/-- The functional `χ` stays integral on `L_(2,1)(U ⊗ 𝓞') = L_(2,1)(U) ⊗ 𝓞'`. -/
private theorem chi_mem_dualMod_ext : chi E ∈ dualModule (weylLattice (2 • ω 2 1) (ext E)).carrierModule := by
  have value (y : Tab (2 • ω 2 1) → ℚ) : chi E ⬝ᵥ atPlace (algebraMap ℚ E) y = algebraMap ℚ E (chi ℚ ⬝ᵥ y) := by
    simp [chi_dotProduct]
  intro y hy
  rw [← HermitianLattice.extend_weyl] at hy
  induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨y, hy, rfl⟩ := h
    exact (value y).symm ▸ (chi_mem_dualMod y hy).algebraMap
  | zero => simpa using isIntegral_zero
  | add _ _ _ _ h h' => simpa using h.add h'
  | smul a _ _ h =>
    rw [dotProduct_smul, Algebra.smul_def]
    exact IsIntegral.mul a.2 h

private theorem mem_ext {x : Fin 2 → E} : x ∈ (ext E).carrierModule ↔ ∀ i, IsIntegral ℤ (x i) := by
  simp only [isIntegral_iff_mem_one]
  exact (iff_of_eq (congrArg (x ∈ ·) extendMod_directSumOfIdeals_one)).trans mem_directSumOfIdeals

private theorem log_normAt (v : Place E ℂ) (x : Fin 2 → E) :
    2 * Real.log ((ext E).metric.normAt v x) = Real.log (hermitianProduct gram (atPlace v x)) := by
  rw [Metric.normAt, Metric.normOver, Real.log_sqrt ((ext E).metric.squaredNormOver_nonneg v _),
    mul_div_cancel₀ _ two_ne_zero]
  rfl

omit [NumberField E] in
private theorem tens_smul (a c : E) (x : Fin 2 → E) : tens (a • x) (c • x) = (a * c) • tens x x := by
  ext A
  obtain ⟨f, rfl⟩ := (letters two_pos 2).surjective A
  simp only [tens_letters, Pi.smul_apply, smul_eq_mul]
  ring

/-- `W^(⊗2) ⊆ L_(2,1)(U ⊗ 𝓞')` for a line `W`. -/
private theorem tens_mem {a c : E} {x : Fin 2 → E} (ha : a • x ∈ (ext E).carrierModule)
    (hc : c • x ∈ (ext E).carrierModule) :
    tens (a • x) (c • x) ∈ (weylLattice (2 • ω 2 1) (ext E)).carrierModule := by
  refine ⟨mem_multiSpan fun i =>
    wedge_mem_exteriorPowerModule fun _ => by split_ifs <;> assumption,
    (mem_V_row_iff two_pos).2 fun σ f => ?_⟩
  have := Equiv.prod_comp σ fun i => x (f i)
  simp only [Fin.prod_univ_two] at this
  simp only [tens_smul, Function.comp_apply, Pi.smul_apply, tens_letters, this]

/-- Example 25.3: `2 deg W ≤ log (√3 / 2)` if `χ(W^(⊗2)) ≠ 0`, by the product formula. -/
theorem two_mul_deg_le {W : (ext E).Saturated} (h : moduleRank W.1 = 1) (h0 : ¬Isotropic W) :
    2 * (ext E).metric.degree W.1 ≤ Real.log (√3 / 2) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (moduleRank_eq_zero_iff.not.1 (h ▸ one_ne_zero))
  obtain ⟨𝔞, h𝔞, e⟩ := exists_eq_idealLine ((ext E).fg_of_le W.2.le) h (Submodule.subset_span hx) hx0
  have value_ne : chi E ⬝ᵥ tens x x ≠ 0 := fun zero => h0 fun y hy z hz => by
    obtain ⟨a, -, rfl⟩ := e.le hy
    obtain ⟨c, -, rfl⟩ := e.le hz
    exact (congrArg _ (tens_smul a c x)).trans (by rw [dotProduct_smul, zero, smul_zero])
  have integral : chi E ⬝ᵥ tens x x ∈ (𝔞 * 𝔞)⁻¹ := by
    rw [FractionalIdeal.mem_inv_iff (mul_ne_zero h𝔞 h𝔞)]
    refine fun y hy => FractionalIdeal.mul_induction_on hy (fun a ha c hc => ?_) fun y z hy hz => ?_
    · have := chi_mem_dualMod_ext _
        (tens_mem (W.2.le (e.ge (smul_mem_idealLine ha x))) (W.2.le (e.ge (smul_mem_idealLine hc x))))
      rwa [tens_smul, dotProduct_smul, smul_eq_mul, mul_comm, isIntegral_iff_mem_one] at this
    · exact mul_add _ y z ▸ Submodule.add_mem _ hy hz
  have product_formula := log_absNorm_le (𝕜 := ℂ) integral value_ne
  have at_place (v : Place E ℂ) :
      Real.log ‖v (chi E ⬝ᵥ tens x x)‖ ≤ Real.log (√3 / 2) + 2 * Real.log ((ext E).metric.normAt v x) := by
    have value : v (chi E ⬝ᵥ tens x x) = chi ℂ ⬝ᵥ tens (atPlace v x) (atPlace v x) := by
      simp [chi_dotProduct_tens, map_ofNat]
    have ne := (atPlace_eq_zero v).not.2 hx0
    rw [log_normAt, ← Real.log_mul (by positivity) (hermitianProduct_pos posDef_gram ne).ne']
    exact Real.log_le_log (norm_pos_iff.2 ((map_ne_zero v).2 value_ne)) (value ▸ norm_chi_tens_le ne)
  have archimedean := mean_le_mean at_place
  rw [mean_add, mean_const, mean_mul_left] at archimedean
  rw [map_inv₀, map_mul, Rat.cast_inv, Rat.cast_mul, Real.log_inv,
    Real.log_mul (absNorm_pos h𝔞).ne' (absNorm_pos h𝔞).ne', ← two_mul, ← mul_neg, mul_div_assoc] at product_formula
  rw [e, Metric.deg_idealLine _ h𝔞 hx0]
  linarith

/-- An isotropic line is `𝓞' (w, 1)` for a root `w` of `w² + w + 1`. -/
private theorem Isotropic.exists_eq {W : (ext E).Saturated} (h : moduleRank W.1 = 1) (h0 : Isotropic W) :
    ∃ w : E, w ^ 2 + w + 1 = 0 ∧ W.1 = idealLine 1 ![w, 1] := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (moduleRank_eq_zero_iff.not.1 (h ▸ one_ne_zero))
  have value : x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 = 0 := by
    linear_combination h0 x hx x hx - chi_dotProduct_tens x x
  have second_ne : x 1 ≠ 0 :=
    fun second_ne => hx0 (funext (Fin.forall_fin_two.2 ⟨by simpa [second_ne] using value, second_ne⟩))
  have root : (x 0 / x 1) ^ 2 + x 0 / x 1 + 1 = 0 := by field_simp; linear_combination value
  have mem_span : ![x 0 / x 1, 1] ∈ Submodule.span E (W.1 : Set (Fin 2 → E)) := by
    convert Submodule.smul_mem _ (x 1)⁻¹ (Submodule.subset_span hx) using 1
    exact funext (Fin.forall_fin_two.2 ⟨by simp [div_eq_inv_mul], by simp [second_ne]⟩)
  have mem : ![x 0 / x 1, 1] ∈ W.1 := W.2.mem _ (mem_ext.2 (Fin.forall_fin_two.2
    ⟨⟨Polynomial.X ^ 2 + Polynomial.X + 1, by monicity!, by simpa using root⟩, isIntegral_one⟩)) mem_span
  obtain ⟨𝔞, -, e⟩ := exists_eq_idealLine ((ext E).fg_of_le W.2.le) h mem_span (by simp)
  refine ⟨_, root, le_antisymm (fun y hy => ?_) ?_⟩
  · obtain ⟨a, -, rfl⟩ := mem_idealLine.1 (e.le hy)
    exact smul_mem_idealLine (isIntegral_iff_mem_one.1 (by simpa using mem_ext.1 (W.2.le hy) 1)) _
  · rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩
    exact W.1.smul_mem a mem

/-- Example 25.3: at most two lines `W` have `χ(W^(⊗2)) = 0`. -/
theorem ncard_isotropic_le : {W : (ext E).Saturated | moduleRank W.1 = 1 ∧ Isotropic W}.encard ≤ 2 := by
  rcases Set.eq_empty_or_nonempty {W : (ext E).Saturated | moduleRank W.1 = 1 ∧ Isotropic W} with e | ⟨W, h, h0⟩
  · simp [e]
  obtain ⟨w, hw, -⟩ := h0.exists_eq h
  refine (Set.encard_le_encard_of_injOn (f := Subtype.val) (t := {idealLine 1 ![w, 1], idealLine 1 ![-1 - w, 1]})
    (fun W' hW => ?_) Subtype.val_injective.injOn).trans
    ((Set.encard_insert_le _ _).trans_eq (by rw [Set.encard_singleton]; rfl))
  obtain ⟨w', hw', e⟩ := hW.2.exists_eq hW.1
  rcases mul_eq_zero.1 (show (w' - w) * (w' - (-1 - w)) = 0 by linear_combination hw' - hw) with h | h <;>
    simp [e, sub_eq_zero.1 h]

/-- Example 25.3: the lines `W` with `χ(W^(⊗2)) = 0` have degree `-(1/4) log 3`. -/
theorem deg_of_isotropic {W : (ext E).Saturated} (h : moduleRank W.1 = 1) (h0 : Isotropic W) :
    (ext E).metric.degree W.1 = -(1 / 4) * Real.log 3 := by
  obtain ⟨w, hw, e⟩ := h0.exists_eq h
  have log_norm (v : Place E ℂ) : Real.log ((ext E).metric.normAt v ![w, 1]) = 1 / 4 * Real.log 3 := by
    have root : v w ^ 2 + v w + 1 = 0 := by simpa using congrArg v hw
    have := log_normAt v ![w, 1]
    rw [herm_gram] at this
    simp only [atPlace_apply, cons_val_zero, cons_val_one, map_one, mul_one, norm_one, one_pow] at this
    generalize v w = z at root this
    have real_part := congrArg Complex.re root
    have imaginary_part := congrArg Complex.im root
    simp [sq] at real_part imaginary_part
    have re_eq : z.re = -1 / 2 := by
      by_contra re_eq
      have : z.im = 0 := by
        refine (mul_eq_zero.1 (show z.im * (2 * z.re + 1) = 0 by linarith)).resolve_right fun h => re_eq (by linarith)
      nlinarith [sq_nonneg (2 * z.re + 1)]
    have norm_eq : ‖z‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
    rw [norm_eq, re_eq, show 2 / √3 * (1 + -1 / 2 + 1) = √3 by field_simp; norm_num,
      Real.log_sqrt (by norm_num)] at this
    linarith
  rw [e, Metric.deg_idealLine _ one_ne_zero (by simp)]
  simp [log_norm]

/-- Example 25.3: over every number field the lines of `U ⊗ 𝓞'` have degree at most `-(1/4) log (4/3)`. -/
theorem deg_line_le {W : (ext E).Saturated} (h : moduleRank W.1 = 1) :
    (ext E).metric.degree W.1 ≤ -(1 / 4) * Real.log (4 / 3) := by
  by_cases h0 : Isotropic W
  · have := Real.log_le_log (by norm_num) (show (4 / 3 : ℝ) ≤ 3 by norm_num)
    linarith [deg_of_isotropic h h0]
  · have log_eq : Real.log (4 / 3) = -2 * Real.log (√3 / 2) := by
      rw [show (4 / 3 : ℝ) = ((√3 / 2) ^ 2)⁻¹ by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num, Real.log_inv,
        Real.log_pow]
      simp
    linarith [two_mul_deg_le h h0]

/-- PAPER. Example 25.3, the lines of `U ⊗ 𝓞'` over every number field. -/
theorem exists_lines (E : Type) [Field E] [NumberField E] : ∃ U' : HermitianLattice E (Fin 2) ℂ, Lines U' :=
  ⟨ext E, ⟨rfl, fun _ => rfl⟩, fun _ => deg_line_le, fun _ => two_mul_deg_le, ncard_isotropic_le,
    fun _ => deg_of_isotropic⟩

private theorem absDeg_le : lat.complexify.absDeg 1 ≤ (-(1 / 4) * Real.log (4 / 3) : ℝ) :=
  HermitianLattice.absDeg_le_iff.2 fun E' _ _ a => by
    obtain rfl : a = DivisionRing.toRatAlgebra := Subsingleton.elim ..
    exact fun W hW => EReal.coe_le_coe_iff.2 (deg_line_le hW)

private theorem deg_le_absDeg {W : lat.Saturated} (h : moduleRank W.1 = 1) :
    (lat.metric.degree W.1 : ℝ) ≤ lat.complexify.absDeg 1 := by
  rw [← Metric.deg_complexify _ (lat.fg_of_le W.2.le)]
  exact HermitianLattice.deg_le_absDeg_self (M := lat.complexify) W.2.le h

/-- PAPER. Example 25.3: the largest degree of a line of `U`. -/
theorem isGreatest_deg_line :
    IsGreatest {t | ∃ W : lat.Saturated, moduleRank W.1 = 1 ∧ t = lat.metric.degree W.1}
    (-(1 / 4) * Real.log (4 / 3)) := by
  have upper {W : lat.Saturated} (h : moduleRank W.1 = 1) : lat.metric.degree W.1 ≤ -(1 / 4) * Real.log (4 / 3) :=
    EReal.coe_le_coe_iff.1 ((deg_le_absDeg h).trans absDeg_le)
  have ne : (![1, 0] : Fin 2 → ℚ) ≠ 0 := by simp
  have rk_eq := lat.rk_line (HermitianLattice.Full.span_eq.ge trivial) ne
  refine ⟨⟨_, rk_eq, (upper rk_eq).antisymm' (le_trans (le_of_eq ?_) (lat.neg_mean_log_le_deg_line
    (HermitianLattice.mem_free.2 fun i => by fin_cases i <;> simp [isIntegral_one, isIntegral_zero]) ne))⟩,
      fun _ ⟨W, h, e⟩ =>
      e ▸ upper h⟩
  have norm_eq (v : Place ℚ) : Real.log (lat.metric.normAt v ![1, 0]) = 1 / 4 * Real.log (4 / 3) := by
    have h : lat.metric.normAt v ![1, 0] ^ 2 = 2 / √3 :=
      (lat.metric.normAt_sq v _).trans
        (by simp [Metric.squaredNormAt_real, Metric.ofReal, lat, HermitianLattice.free, HermitianLattice.ofIdeals,
          gram, dotProduct, mulVec])
    rw [show (4 / 3 : ℝ) = (2 / √3) ^ 2 by rw [div_pow, Real.sq_sqrt zero_le_three]; norm_num, ← h, ← pow_mul,
      Real.log_pow]
    ring
  simp [norm_eq]

/-- PAPER. Example 25.3: `U` is semistable. -/
theorem semistable : lat.Semistable :=
  lat.degree.semistable_of_lines lat.rk_eq_card deg_lat fun W h => (isGreatest_deg_line.2 ⟨W, h, rfl⟩).trans
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))

private theorem polygon_one : lat.polygon 1 = 0 := by
  have mu_eq : lat.slopeOfLattice = 0 := by
    rw [HermitianLattice.slopeOfLattice, Metric.submoduleSlope,
      show lat.metric.degree lat.carrierModule = 0 from deg_lat, zero_div]
  exact EReal.coe_injective ((lat.degree.polygon_one (one_le_two.trans_eq lat.rk_eq_card.symm)).trans
    (mu_eq ▸ (lat.semistable_iff.1 semistable).2))

/-- PAPER. Example 25.3: `p_U(m ω_1) = 0` for all `m ≥ 1`. -/
theorem eval_polygon {m : ℕ} (_ : 1 ≤ m) : (m • ω 2 1).eval lat.polygon = 0 := by
  rw [eval_smul, eval_ω_of_pos one_pos one_le_two, polygon_one, mul_zero]

/-- PAPER. After Theorem 25.1, with Example 25.3: the bounds `∑ a_g deg W_g` and `p_U(ν)` need not agree. For
`ν = m ω_1`, `m ≥ 1`, they differ for every chain. -/
theorem eval_deg_lt {m : ℕ} (hm : 1 ≤ m) {W : ℕ → lat.Saturated} (hW : IsFlagFor (m • ω 2 1) W) :
    ((m • ω 2 1).eval fun g => lat.metric.degree (W g).1) < (m • ω 2 1).eval lat.polygon := by
  have line : moduleRank (W 1).1 = 1 := hW.rk_eq 1 (by simpa [mult_ω one_pos one_le_two] using Nat.ne_of_gt hm)
  rw [eval_polygon hm, eval_smul, eval_ω_of_pos one_pos one_le_two]
  exact mul_neg_of_pos_of_neg (Nat.cast_pos.2 hm) ((isGreatest_deg_line.2 ⟨_, line, rfl⟩).trans_lt
    (mul_neg_of_neg_of_pos (by norm_num) (Real.log_pos (by norm_num))))

/-- The supremum of the degrees of the lines over all number fields. -/
private theorem absDeg_lt :
    lat.complexify.absDeg 1 = (-(1 / 4) * Real.log (4 / 3) : ℝ) ∧
      lat.complexify.absDeg 1 < lat.complexify.polygon 1 := by
  have value : lat.complexify.absDeg 1 = (-(1 / 4) * Real.log (4 / 3) : ℝ) := by
    obtain ⟨W, hW, deg_eq⟩ := isGreatest_deg_line.1
    exact absDeg_le.antisymm (deg_eq ▸ deg_le_absDeg hW)
  rw [value, HermitianLattice.polygon_complexify, polygon_one, EReal.coe_lt_coe_iff]
  exact ⟨rfl, mul_neg_of_neg_of_pos (by norm_num) (Real.log_pos (by norm_num))⟩

/-- PAPER. Remark 25.18, last item: the supremum may be smaller than `p_U(g)`; here `U'` is `U` as a Hermitian
lattice. -/
theorem exists_absDeg_lt :
    ∃ U' : HermitianLattice ℚ (Fin 2) ℂ, IsExtension U' ∧ U'.absDeg 1 = (-(1 / 4) * Real.log (4 / 3) : ℝ) ∧
    U'.absDeg 1 < lat.polygon 1 :=
  ⟨lat.complexify, ⟨congrArg HermitianLattice.carrierModule (lat.complexify.extend_self).symm, fun _ => rfl⟩,
    lat.polygon_complexify ▸ absDeg_lt⟩

/-- PAPER. Example 25.3: `μ_max(L_(m,1)(U)) = -(m/4) log (4/3) + o(m)`, by the theorem of Zhang in the last item of
Remark 25.18. -/
theorem exists_muMax_eq : ∃ r : ℕ → ℝ, (r =o[atTop] fun m : ℕ => (m : ℝ)) ∧
    ∀ m : ℕ, (weylLattice (m • ω 2 1) lat).muMax = (-(m / 4) * Real.log (4 / 3) + r m : ℝ) := by
  obtain ⟨μ, s, muMax_eq, sup_eq, zhang⟩ := lat.complexify.tendsto_muMax_weyl one_pos one_le_two
  obtain rfl := EReal.coe_injective (sup_eq.symm.trans absDeg_lt.1)
  simp only [← HermitianLattice.herm_weylLattice, HermitianLattice.muMax_complexify] at muMax_eq
  exact ⟨fun m => μ m - -(m / 4) * Real.log (4 / 3), by asymp, fun m => by rw [muMax_eq, add_sub_cancel]⟩

/-- PAPER. Example 25.3, last sentence: the difference of the two sides of the second inequality of Theorem 25.1 (a),
for `ν = m ω_1`, is not `o(m)`; the left-hand side is `μ m`. -/
theorem not_isLittleO : ∃ μ : ℕ → ℝ, (∀ m, (weylLattice (m • ω 2 1) lat).muMax = μ m) ∧
    ¬(fun m : ℕ => (m • ω 2 1).eval lat.polygon + Real.log (m • ω 2 1).ddProd / 2 - μ m) =o[atTop]
      fun m : ℕ => (m : ℝ) := by
  obtain ⟨r, small, muMax_eq⟩ := exists_muMax_eq
  refine ⟨_, muMax_eq, fun h => ?_⟩
  have ddProd_eq (m : ℕ) : ((m • ω 2 1).ddProd : ℝ) = m + 1 := by
    simp [ddProd, dd, Fin.prod_univ_two, show Finset.Ioi (0 : Fin 2) = {1} from rfl,
      show Finset.Ioi (1 : Fin 2) = ∅ from rfl]
  refine not_isLittleO_mul_natCast (div_pos (Real.log_pos (show (1 : ℝ) < 4 / 3 by norm_num)) four_pos).ne'
    (((h.add small).sub (log_succ_isLittleO.const_mul_left (1 / 2))).congr' ?_ .rfl)
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [eval_polygon hm, ddProd_eq]
  ring

end QL.Hex
