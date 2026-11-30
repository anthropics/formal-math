/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.GateSets.Solovay.Numeric
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # [vMW12] Sections 4.3.2 and 4.3.5: distances; the kernel of the Solovay-Kitaev algorithm -/

public section

namespace QL.VMW12

open NormedSpace
open scoped commutatorElement

/-! ## [vMW12] Section 4.3.2: distances in `SU(d)` and in `su(d)`, with explicit constants -/

section
variable {A : Type} [CStarAlgebra A] {F F₁ F₂ G H V W V' W' X Y X' Y' : A} {g h γ f₁ f₂ x y a b : ℝ}

theorem exp_mem_unitary (hF : F ∈ skewAdjoint A) : exp F ∈ unitary A :=
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  exp_mem_unitary_of_mem_skewAdjoint hF

/-- [vMW12] Fact 4.7. -/
theorem norm_exp_sub_exp_le (h₁ : F₁ ∈ skewAdjoint A) (h₂ : F₂ ∈ skewAdjoint A) : ‖exp F₁ - exp F₂‖ ≤ ‖F₁ - F₂‖ := by
  have deriv (t : ℝ) : HasDerivAt (fun t : ℝ => exp (t • F₁) * exp ((1 - t) • F₂))
      (exp (t • F₁) * (F₁ - F₂) * exp ((1 - t) • F₂)) t := by
    have second := (hasDerivAt_exp_smul_const' F₂ (1 - t)).scomp t ((hasDerivAt_id t).const_sub 1)
    refine ((hasDerivAt_exp_smul_const F₁ t).mul second).congr_deriv ?_
    simp [mul_add, add_mul, mul_assoc, sub_eq_add_neg]
  have norm_deriv (t : ℝ) : ‖exp (t • F₁) * (F₁ - F₂) * exp ((1 - t) • F₂)‖ = ‖F₁ - F₂‖ := by
    rw [CStarRing.norm_mul_mem_unitary _ (exp_mem_unitary (skewAdjoint.smul_mem _ h₂)),
      CStarRing.norm_mem_unitary_mul _ (exp_mem_unitary (skewAdjoint.smul_mem _ h₁))]
  simpa using norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t _ => (deriv t).hasDerivWithinAt)
    fun t _ => (norm_deriv t).le

theorem norm_exp_sub_one_le (hF : F ∈ skewAdjoint A) : ‖exp F - 1‖ ≤ ‖F‖ := by
  simpa using norm_exp_sub_exp_le hF (zero_mem _)

/-- The remainder of the Taylor series, from the scalar bound on the spectrum. -/
private theorem norm_exp_sub_sum_le (hF : F ∈ skewAdjoint A) (small : ‖F‖ ≤ 1) {n : ℕ} (pos : 0 < n) :
    ‖exp F - ∑ m ∈ Finset.range n, (m.factorial : ℂ)⁻¹ • F ^ m‖ ≤ ‖F‖ ^ n * (n.succ * (n.factorial * n : ℝ)⁻¹) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · simp [Subsingleton.elim F 0, pos.ne', norm_of_subsingleton]
  have normal := skewAdjoint.isStarNormal_of_mem hF
  have remainder : exp F - ∑ m ∈ Finset.range n, (m.factorial : ℂ)⁻¹ • F ^ m =
      cfc (fun z : ℂ => Complex.exp z - ∑ m ∈ Finset.range n, (m.factorial : ℂ)⁻¹ • z ^ m) F := by
    rw [cfc_sub .., Complex.exp_eq_exp_ℂ, CFC.exp_eq_normedSpace_exp, ← Finset.sum_fn, cfc_sum ..]
    simp only [cfc_smul _ _ F (continuousOn_pow _), cfc_pow_id F]
  rw [remainder]
  refine norm_cfc_le (by positivity) fun z hz => ?_
  have z_le := spectrum.norm_le_norm_of_mem hz
  simp only [smul_eq_mul, ← div_eq_inv_mul]
  exact (Complex.exp_bound (z_le.trans small) pos).trans (by gcongr)

/-- The Taylor series of the exponential up to the first order. -/
theorem norm_exp_sub_first_le (hF : F ∈ skewAdjoint A) (small : ‖F‖ ≤ 1) : ‖exp F - (1 + F)‖ ≤ 3 / 4 * ‖F‖ ^ 2 := by
  have partial_sum : ∑ m ∈ Finset.range 2, (m.factorial : ℂ)⁻¹ • F ^ m = 1 + F := by simp [Finset.sum_range_succ]
  exact partial_sum ▸ (norm_exp_sub_sum_le hF small two_pos).trans_eq (by norm_num [mul_comm])

/-- The Taylor series of the exponential up to the second order. -/
theorem norm_exp_sub_second_le (hF : F ∈ skewAdjoint A) (small : ‖F‖ ≤ 1) :
    ‖exp F - (1 + F + (2 : ℂ)⁻¹ • (F * F))‖ ≤ 2 / 9 * ‖F‖ ^ 3 := by
  have partial_sum : ∑ m ∈ Finset.range 3, (m.factorial : ℂ)⁻¹ • F ^ m = 1 + F + (2 : ℂ)⁻¹ • (F * F) := by
    simp [Finset.sum_range_succ, sq]
  exact partial_sum ▸ (norm_exp_sub_sum_le hF small three_pos).trans_eq (by norm_num [mul_comm, Nat.factorial])

private theorem remainder_le (hX : X ∈ skewAdjoint A) (le : ‖X‖ ≤ x) (small : x ≤ 1) :
    ‖exp X - 1 - X‖ ≤ 3 / 4 * x ^ 2 :=
  sub_sub (exp X) 1 X ▸ (norm_exp_sub_first_le hX (le.trans small)).trans (by gcongr)

theorem norm_lie_le (hX : ‖X‖ ≤ x) (hY : ‖Y‖ ≤ y) : ‖⁅X, Y⁆‖ ≤ 2 * (x * y) :=
  calc ‖X * Y - Y * X‖ ≤ x * y + y * x := norm_sub_le_of_le (norm_mul_le_of_le hX hY) (norm_mul_le_of_le hY hX)
    _ = 2 * (x * y) := by ring

private theorem norm_lie_sub_le (hX : ‖X‖ ≤ x) (hY : ‖Y‖ ≤ y) (X_near : ‖X' - X‖ ≤ a) (Y_near : ‖Y' - Y‖ ≤ b) :
    ‖⁅X', Y'⁆ - ⁅X, Y⁆‖ ≤ 2 * (a * y) + 2 * (x * b) + 2 * (a * b) := by
  have expand : ⁅X', Y'⁆ - ⁅X, Y⁆ = ⁅X' - X, Y⁆ + ⁅X, Y' - Y⁆ + ⁅X' - X, Y' - Y⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  rw [expand]
  exact norm_add₃_le.trans (by gcongr <;> apply norm_lie_le <;> assumption)

theorem lie_mem_skewAdjoint (hG : G ∈ skewAdjoint A) (hH : H ∈ skewAdjoint A) : ⁅G, H⁆ ∈ skewAdjoint A := by
  simp [skewAdjoint.mem_iff, Ring.lie_def, skewAdjoint.mem_iff.1 hG, skewAdjoint.mem_iff.1 hH]

theorem norm_mul_sub_mul_le (hV : V ∈ unitary A) (hW' : W' ∈ unitary A) : ‖V * W - V' * W'‖ ≤ ‖V - V'‖ + ‖W - W'‖ := by
  have split : V * W - V' * W' = (V - V') * W' + V * (W - W') := by noncomm_ring
  grw [split, norm_add_le, CStarRing.norm_mul_mem_unitary _ hW', CStarRing.norm_mem_unitary_mul _ hV]

private theorem norm_star_mul_star_sub_le (hV : V ∈ unitary A) (hW' : W' ∈ unitary A) :
    ‖star V * star W - star V' * star W'‖ ≤ ‖V - V'‖ + ‖W - W'‖ := by
  grw [norm_mul_sub_mul_le (Unitary.star_mem hV) (Unitary.star_mem hW'), ← star_sub, ← star_sub, norm_star, norm_star]

/-- The group commutator in terms of the commutator. -/
private theorem group_commutator_eq (hV : V ∈ unitary A) (hW : W ∈ unitary A) :
    V * W * star V * star W = 1 + ⁅V - 1, W - 1⁆ * (star V * star W) := by
  have cancel : W * V * (star V * star W) = 1 := by
    rw [mul_assoc, ← mul_assoc V, hV.2, one_mul, hW.2]
  calc V * W * star V * star W = W * V * (star V * star W) + ⁅V - 1, W - 1⁆ * (star V * star W) := by
        rw [Ring.lie_def]
        noncomm_ring
    _ = 1 + ⁅V - 1, W - 1⁆ * (star V * star W) := by rw [cancel]

/-- [vMW12] Fact 4.10, with a bound for each of `G` and `H`. -/
theorem norm_exp_commutator_sub_le (hG : G ∈ skewAdjoint A) (hH : H ∈ skewAdjoint A) (G_le : ‖G‖ ≤ g) (H_le : ‖H‖ ≤ h)
    (hg : g ≤ 1 / 2) (hh : h ≤ 1 / 2) :
    ‖exp (G * H - H * G) - exp G * exp H * star (exp G) * star (exp H)‖ ≤
      7 / 2 * (g * h * (g + h)) + 33 / 8 * (g * h) ^ 2 := by
  have h_nonneg := (norm_nonneg H).trans H_le
  have lie_le : ‖⁅G, H⁆‖ ≤ 2 * (g * h) := norm_lie_le G_le H_le
  have product_le : g * h ≤ 1 / 2 * (1 / 2) := by gcongr
  set S := star (exp G) * star (exp H)
  have S_unitary : S ∈ unitary A :=
    mul_mem (Unitary.star_mem (exp_mem_unitary hG)) (Unitary.star_mem (exp_mem_unitary hH))
  have S_near : ‖S - 1‖ ≤ g + h := by
    simpa using (norm_star_mul_star_sub_le (V' := 1) (exp_mem_unitary hG) (one_mem _)).trans
      (add_le_add ((norm_exp_sub_one_le hG).trans G_le) ((norm_exp_sub_one_le hH).trans H_le))
  have lie_near : ‖(⁅exp G - 1, exp H - 1⁆ - ⁅G, H⁆) * S‖ ≤
      2 * (3 / 4 * g ^ 2 * h) + 2 * (g * (3 / 4 * h ^ 2)) + 2 * (3 / 4 * g ^ 2 * (3 / 4 * h ^ 2)) := by
    rw [CStarRing.norm_mul_mem_unitary _ S_unitary]
    exact norm_lie_sub_le G_le H_le (remainder_le hG G_le (by linarith)) (remainder_le hH H_le (by linarith))
  calc ‖exp ⁅G, H⁆ - exp G * exp H * star (exp G) * star (exp H)‖
      = ‖exp ⁅G, H⁆ - 1 - ⁅G, H⁆ - ⁅G, H⁆ * (S - 1) - (⁅exp G - 1, exp H - 1⁆ - ⁅G, H⁆) * S‖ := by
        rw [group_commutator_eq (exp_mem_unitary hG) (exp_mem_unitary hH)]
        congr 1
        noncomm_ring
    _ ≤ 3 / 4 * (2 * (g * h)) ^ 2 + 2 * (g * h) * (g + h) +
          (2 * (3 / 4 * g ^ 2 * h) + 2 * (g * (3 / 4 * h ^ 2)) + 2 * (3 / 4 * g ^ 2 * (3 / 4 * h ^ 2))) :=
        norm_sub_le_of_le
          (norm_sub_le_of_le (remainder_le (lie_mem_skewAdjoint hG hH) lie_le (by linarith))
            (norm_mul_le_of_le lie_le S_near)) lie_near
    _ = 7 / 2 * (g * h * (g + h)) + 33 / 8 * (g * h) ^ 2 := by ring

/-- [vMW12] Fact 4.11, with a bound for each of `V - I` and `W - I`. -/
theorem norm_commutator_sub_le (hV : V ∈ unitary A) (hW : W ∈ unitary A) (hV' : V' ∈ unitary A) (hW' : W' ∈ unitary A)
    (V_le : ‖V - 1‖ ≤ g) (W_le : ‖W - 1‖ ≤ h) (V_near : ‖V - V'‖ ≤ γ) (W_near : ‖W - W'‖ ≤ γ) :
    ‖V * W * star V * star W - V' * W' * star V' * star W'‖ ≤ 2 * γ * (g + h) + 2 * γ ^ 2 + 4 * (g * h) * γ := by
  have stars_near : ‖star V * star W - star V' * star W'‖ ≤ γ + γ :=
    (norm_star_mul_star_sub_le hV hW').trans (add_le_add V_near W_near)
  have lie_near : ‖(⁅V' - 1, W' - 1⁆ - ⁅V - 1, W - 1⁆) * (star V' * star W')‖ ≤
      2 * (γ * h) + 2 * (g * γ) + 2 * (γ * γ) := by
    rw [CStarRing.norm_mul_mem_unitary _ (mul_mem (Unitary.star_mem hV') (Unitary.star_mem hW'))]
    exact norm_lie_sub_le V_le W_le (by simpa [norm_sub_rev] using V_near) (by simpa [norm_sub_rev] using W_near)
  calc ‖V * W * star V * star W - V' * W' * star V' * star W'‖
      = ‖⁅V - 1, W - 1⁆ * (star V * star W - star V' * star W') -
          (⁅V' - 1, W' - 1⁆ - ⁅V - 1, W - 1⁆) * (star V' * star W')‖ := by
        rw [group_commutator_eq hV hW, group_commutator_eq hV' hW']
        congr 1
        noncomm_ring
    _ ≤ 2 * (g * h) * (γ + γ) + (2 * (γ * h) + 2 * (g * γ) + 2 * (γ * γ)) :=
        norm_sub_le_of_le (norm_mul_le_of_le (norm_lie_le V_le W_le) stars_near) lie_near
    _ = 2 * γ * (g + h) + 2 * γ ^ 2 + 4 * (g * h) * γ := by ring

/-- The estimate that [vMW12] Section 4.3.5 cites as Problem 8.16 of its reference [26]. -/
theorem norm_exp_add_sub_le (h₁ : F₁ ∈ skewAdjoint A) (h₂ : F₂ ∈ skewAdjoint A) (le₁ : ‖F₁‖ ≤ f₁) (le₂ : ‖F₂‖ ≤ f₂)
    (small : f₁ + f₂ ≤ 1) : ‖exp (F₁ + F₂) - exp F₁ * exp F₂‖ ≤ 3 / 2 * (f₁ + f₂) ^ 2 := by
  have nonneg₁ := (norm_nonneg F₁).trans le₁
  have nonneg₂ := (norm_nonneg F₂).trans le₂
  calc ‖exp (F₁ + F₂) - exp F₁ * exp F₂‖
      = ‖exp (F₁ + F₂) - 1 - (F₁ + F₂) - (exp F₁ - 1 - F₁) * exp F₂ - F₁ * (exp F₂ - 1) - (exp F₂ - 1 - F₂)‖ := by
        congr 1
        noncomm_ring
    _ ≤ 3 / 4 * (f₁ + f₂) ^ 2 + 3 / 4 * f₁ ^ 2 + f₁ * f₂ + 3 / 4 * f₂ ^ 2 := by
        refine norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le ?_ ?_) ?_) (remainder_le h₂ le₂ (by linarith))
        · exact remainder_le (add_mem h₁ h₂) (norm_add_le_of_le le₁ le₂) small
        · rw [CStarRing.norm_mul_mem_unitary _ (exp_mem_unitary h₂)]
          exact remainder_le h₁ le₁ (by linarith)
        · exact norm_mul_le_of_le le₁ ((norm_exp_sub_one_le h₂).trans le₂)
    _ ≤ 3 / 2 * (f₁ + f₂) ^ 2 := by linarith [mul_nonneg nonneg₁ nonneg₂]

/-- The logarithm of a unitary near the identity, by `‖V - I‖ = 2 sin (‖F‖ / 2)` and the Taylor series. -/
private theorem exists_skew_log (hV : V ∈ unitary A) {δ : ℝ} (near : ‖V - 1‖ ≤ δ) (half : δ ≤ 1 / 2) :
    ∃ F ∈ skewAdjoint A, exp F = V ∧ ‖F‖ ≤ δ + 3 * δ ^ 2 := by
  have lt_two : ‖V - 1‖ < 2 := by linarith
  set angle := Unitary.argSelfAdjoint (⟨V, hV⟩ : unitary A)
  have skew : Complex.I • angle.1 ∈ skewAdjoint A := angle.2.smul_mem_skewAdjoint Complex.conj_I
  have exp_eq : exp (Complex.I • angle.1) = V := congrArg Subtype.val (expUnitary_argSelfAdjoint (u := ⟨V, hV⟩) lt_two)
  have double_le : ‖Complex.I • angle.1‖ ≤ 2 * δ := by
    refine le_of_sq_le_sq ?_ (by linarith [norm_nonneg (V - 1)])
    calc ‖Complex.I • angle.1‖ ^ 2 = 4 * (2 * (2 / 4 ^ 2 * ‖angle‖ ^ 2)) := by
          simp [norm_smul]
          ring
      _ ≤ 4 * (2 * (2 / Real.pi ^ 2 * ‖angle‖ ^ 2)) := by gcongr; exact Real.pi_le_four
      _ ≤ 4 * (2 * (1 - Real.cos ‖angle‖)) := by
          linarith [Real.cos_le_one_sub_mul_cos_sq ((abs_norm angle).trans_le (Unitary.norm_argSelfAdjoint_le_pi _))]
      _ = 4 * ‖V - 1‖ ^ 2 := by rw [Unitary.two_mul_one_sub_cos_norm_argSelfAdjoint lt_two]
      _ ≤ 4 * δ ^ 2 := by gcongr
      _ = (2 * δ) ^ 2 := by ring
  refine ⟨_, skew, exp_eq, ?_⟩
  generalize Complex.I • angle.1 = F at skew exp_eq double_le
  calc ‖F‖ = ‖V - 1 - (exp F - (1 + F))‖ := by simp [exp_eq]
    _ ≤ δ + 3 / 4 * ‖F‖ ^ 2 := norm_sub_le_of_le near (norm_exp_sub_first_le skew (by linarith))
    _ ≤ δ + 3 / 4 * (2 * δ) ^ 2 := by gcongr
    _ = δ + 3 * δ ^ 2 := by ring

end

open Matrix
open scoped Matrix.Norms.L2Operator

section
variable {n : Type} [Fintype n] [DecidableEq n] {F : Matrix n n ℂ}

/-- `F ∈ su(d)`: skew-hermitian with trace zero. -/
structure IsSu (F : Matrix n n ℂ) : Prop where
  skew : F ∈ skewAdjoint (Matrix n n ℂ)
  trace : F.trace = 0

private theorem det_exp (skew : F ∈ skewAdjoint (Matrix n n ℂ)) : (exp F).det = Complex.exp F.trace := by
  have hermitian : (-Complex.I • F).IsHermitian := by
    simp [IsHermitian, ← star_eq_conjTranspose, skewAdjoint.mem_iff.1 skew]
  obtain ⟨U, d, rfl⟩ : ∃ (U : (Matrix n n ℂ)ˣ) (d : n → ℂ), F = U * diagonal d * U⁻¹ := by
    refine ⟨Unitary.toUnits hermitian.eigenvectorUnitary, Complex.I • (RCLike.ofReal ∘ hermitian.eigenvalues), ?_⟩
    simpa [smul_smul, diagonal_smul] using congrArg (Complex.I • ·) hermitian.spectral_theorem
  rw [Matrix.exp_units_conj, det_units_conj, trace_units_conj, exp_diagonal, det_diagonal, trace_diagonal,
    Complex.exp_sum]
  simp [Complex.exp_eq_exp_ℂ]

theorem IsSu.exp_mem (h : IsSu F) : exp F ∈ specialUnitaryGroup n ℂ :=
  mem_specialUnitaryGroup_iff.2 ⟨exp_mem_unitary h.skew, by rw [det_exp h.skew, h.trace, Complex.exp_zero]⟩

/-- [vMW12] Fact 4.8, for the logarithm of an operator near the identity. -/
theorem exists_log (U : specialUnitaryGroup n ℂ) {δ : ℝ} (near : ‖(U - 1 : Matrix n n ℂ)‖ ≤ δ) (half : δ ≤ 1 / 2)
    (small : Fintype.card n * δ ≤ 1) : ∃ F : Matrix n n ℂ, IsSu F ∧ exp F = U.1 ∧ ‖F‖ ≤ δ + 3 * δ ^ 2 := by
  obtain ⟨unitary, det_eq⟩ := mem_specialUnitaryGroup_iff.1 U.2
  obtain ⟨F, skew, exp_eq, F_le⟩ := exists_skew_log unitary near half
  have nonneg := (norm_nonneg _).trans near
  obtain ⟨k, trace_eq⟩ := Complex.exp_eq_one_iff.1 ((det_exp skew).symm.trans (exp_eq ▸ det_eq))
  have abs_lt : |(k : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) :=
    calc |(k : ℝ)| * (2 * Real.pi) = ‖F.trace‖ := by simp [trace_eq, abs_of_pos Real.pi_pos]
      _ ≤ ∑ _ : n, (δ + 3 * (δ * (1 / 2))) := norm_sum_le_of_le _ fun j _ =>
          ((norm_entry_le F j j).trans F_le).trans (by rw [sq]; gcongr)
      _ = 5 / 2 * (Fintype.card n * δ) := by
          simp
          ring
      _ < 1 * (2 * Real.pi) := by linarith [Real.pi_gt_three]
  have abs_lt_one : |(k : ℝ)| < 1 := lt_of_mul_lt_mul_right abs_lt Real.two_pi_pos.le
  have k_eq : k = 0 := Int.abs_lt_one_iff.1 (mod_cast abs_lt_one)
  exact ⟨F, ⟨skew, by simp [trace_eq, k_eq]⟩, exp_eq, F_le⟩

end

/-! ## [vMW12] Lemma 4.6 in the form of Section 4.3.5: the kernel of the Solovay-Kitaev algorithm -/

variable {n : Type} [Fintype n] [DecidableEq n]

/-! ### The constants -/

/-- The constants are numbers times powers of `2^(lgDim d)`, the least power of two that is at least `d - 1`. -/
@[expose] def lgDim (d : ℕ) : ℕ := Nat.clog 2 (d - 1)

/-- The constant `b` of Lemma 4.6. -/
@[expose] def bConst (d : ℕ) : ℚ := 2 ^ (4 + 4 * lgDim d)

/-- The constant `c` of Lemma 4.6. -/
@[expose] def cConst (d : ℕ) : ℚ := 2 ^ (6 + lgDim d)

/-- The constant `ε₀` of Lemma 4.6; `b² ε₀ = 1/2`. -/
@[expose] def epsZero (d : ℕ) : ℚ := 2⁻¹ ^ (9 + 8 * lgDim d)

/-! ### The algorithm -/

/-- A numbering of the basis states, the diagonal place that step (1) overwrites, and `√d` times a Fourier matrix. -/
structure Frame (n : Type) where
  pos : n → ℕ
  corner : n
  fourier : Mat n

/-- The numbering is a bijection onto `0, …, d - 1`; the Fourier matrix is unitary with entries of one absolute
value. -/
structure Frame.Valid (F : Frame n) : Prop where
  inj : F.pos.Injective
  lt : ∀ j, F.pos j < Fintype.card n
  entry : ∀ j k, (F.fourier j k).sq = 1
  orth : F.fourierᴴ * F.fourier = (Fintype.card n : QI) • 1

/-- Four operators `V₁, W₁, V₂, W₂`. -/
structure Quad (α : Type) where
  v₁ : α
  w₁ : α
  v₂ : α
  w₂ : α

/-- A map applied to each of the four operators. -/
@[expose] def Quad.map {α β : Type} (f : α → β) (q : Quad α) : Quad β := ⟨f q.v₁, f q.w₁, f q.v₂, f q.w₂⟩

/-- A relation holds between corresponding operators. -/
structure Quad.Rel {α β : Type} (R : α → β → Prop) (q : Quad α) (q' : Quad β) : Prop where
  v₁ : R q.v₁ q'.v₁
  w₁ : R q.w₁ q'.w₁
  v₂ : R q.v₂ q'.v₂
  w₂ : R q.w₂ q'.w₂

/-- `V₁ W₁ V₁† W₁† V₂ W₂ V₂† W₂†` -/
@[expose] def Quad.comm (q : Quad (specialUnitaryGroup n ℂ)) : specialUnitaryGroup n ℂ := ⁅q.v₁, q.w₁⁆ * ⁅q.v₂, q.w₂⁆

namespace Frame

variable (F : Frame n)

/-- Step (1): the skew-hermitian matrix with trace zero that is read off the upper triangle and the diagonal of `X`. -/
@[expose] def skew (X : Mat n) : Mat n := of fun j k =>
  if F.pos j < F.pos k then X j k
  else if F.pos k < F.pos j then -star (X k j)
  else if j = F.corner then ⟨0, -∑ i ∈ Finset.univ.erase F.corner, (X i i).im⟩
  else ⟨0, (X j j).im⟩

/-- The diagonal matrix `H` with the entries `i s (j - (d - 1) / 2)`. -/
@[expose] def ramp (s : ℚ) : Mat n := diagonal fun j => ⟨0, s * (F.pos j - (Fintype.card n - 1) / 2)⟩

/-- The off-diagonal matrix `G` with `[G, H] = X` for an off-diagonal `X`. -/
@[expose]
def solve (s : ℚ) (X : Mat n) : Mat n := of fun j k => if j = k then 0 else X j k / ⟨0, s * (F.pos k - F.pos j)⟩

/-- Conversion to the Fourier basis. -/
@[expose] def toFourier (X : Mat n) : Mat n := (Fintype.card n : QI)⁻¹ • (F.fourierᴴ * X * F.fourier)

/-- Conversion back to the computational basis. -/
@[expose] def ofFourier (X : Mat n) : Mat n := (Fintype.card n : QI)⁻¹ • (F.fourier * X * F.fourierᴴ)

/-- Step (2): `G₁, H₁, G₂, H₂` with `[G₁, H₁]` the diagonal and `[G₂, H₂]` the off-diagonal part of `X`. -/
@[expose] def split (s : ℚ) (X : Mat n) : Quad (Mat n) where
  v₁ := F.ofFourier (F.solve s (F.toFourier (diagonal X.diag)))
  w₁ := F.ofFourier (F.ramp s)
  v₂ := F.solve s (X - diagonal X.diag)
  w₂ := F.ramp s

end Frame

/-- Step (3): `I + G + G² / 2`. -/
@[expose] def expTwo (X : Mat n) : Mat n := 1 + X + (2 : QI)⁻¹ • (X * X)

/-- The algorithm of Lemma 4.6; the parameter `ε` is given by `k` with `√ε ≤ 2⁻ᵏ ≤ 2 √ε`. -/
@[expose] def computeVW (F : Frame n) (k : ℕ) (U : Mat n) : Quad (Mat n) :=
  (F.split (2⁻¹ ^ k) (F.skew (U - 1))).map fun X => expTwo (trunc (3 * k + 9) X)

/-- `A` is at distance at most `δ` from the operator `U`. -/
@[expose] def Close (δ : ℝ) (A : Mat n) (U : specialUnitaryGroup n ℂ) : Prop := ‖val A - U‖ ≤ δ

/-- The distance of two operators is at most `δ`. -/
@[expose] def Within (δ : ℝ) (U V : specialUnitaryGroup n ℂ) : Prop := ‖(U - V : Matrix n n ℂ)‖ ≤ δ

/-! ### Step (1) -/

/-- A bound for the norm by bounds for the diagonal and for the off-diagonal entries. -/
private theorem norm_le_of_entries {A : Matrix n n ℂ} {a b E : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hE : 0 ≤ E)
    (card : (Fintype.card n : ℝ) - 1 ≤ E) (diag : ∀ j, ‖A j j‖ ≤ a) (off : ∀ j k, j ≠ k → ‖A j k‖ ≤ b) :
    ‖A‖ ≤ a + E * b := by
  have sum_le (j : n) (f : n → ℝ) (at_j : f j ≤ a) (other : ∀ k, k ≠ j → f k ≤ b) : ∑ k, f k ≤ a + E * b := by
    have card_pos : 1 ≤ Fintype.card n := Fintype.card_pos_iff.2 ⟨j⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    calc f j + ∑ k ∈ Finset.univ.erase j, f k ≤ a + (Finset.univ.erase j).card • b := by
          gcongr
          exact Finset.sum_le_card_nsmul _ _ _ fun k hk => other k (Finset.ne_of_mem_erase hk)
      _ = a + (Fintype.card n - 1) * b := by simp [card_pos]
      _ ≤ a + E * b := by gcongr
  exact norm_le_of_sums (by positivity) (fun j => sum_le j _ (diag j) fun k hk => off j k hk.symm)
    fun k => sum_le k _ (diag k) fun j hj => off j k hj

omit [Fintype n] [DecidableEq n] in
private theorem mem_skewAdjoint_iff {A : Matrix n n ℂ} :
    A ∈ skewAdjoint (Matrix n n ℂ) ↔ ∀ j k, starRingEnd ℂ (A k j) = -A j k := by
  simp [skewAdjoint.mem_iff, ← Matrix.ext_iff, star_apply]

private theorem toC_imag (y : ℚ) : QI.toC ⟨0, y⟩ = y * Complex.I := Complex.ext (by simp) (by simp)

theorem Frame.isSu_skew {F : Frame n} (hF : F.Valid) (X : Mat n) : IsSu (val (F.skew X)) := by
  constructor
  · refine mem_skewAdjoint_iff.2 fun j k => ?_
    rcases lt_trichotomy (F.pos j) (F.pos k) with lt | eq | gt
    · simp [skew, lt, lt.not_gt, QI.toC_star]
    · obtain rfl := hF.inj eq
      simp only [val_apply, skew, of_apply, lt_irrefl, ite_false]
      split_ifs <;> simp [toC_imag]
    · simp [skew, gt, gt.not_gt, QI.toC_star]
  · rw [trace, ← Finset.add_sum_erase _ _ (Finset.mem_univ F.corner)]
    rw [Finset.sum_congr rfl fun j hj => show (val (F.skew X)).diag j = (X j j).im * Complex.I by
      simp [skew, Finset.ne_of_mem_erase hj, toC_imag]]
    simp [skew, toC_imag, ← Finset.sum_mul, ← add_mul]

/-- The entries of `F' - F`, where `F'` is computed from an approximation `X` of `F ∈ su(d)`. -/
private theorem Frame.skew_sub_entries {F : Frame n} (hF : F.Valid) {X : Mat n} {E : ℝ} {Y : Matrix n n ℂ} (hY : IsSu Y)
    {η : ℝ} (near : ‖val X - Y‖ ≤ η) (one_le : 1 ≤ E) (card : (Fintype.card n : ℝ) - 1 ≤ E) :
    (∀ j, ‖(val (F.skew X) - Y) j j‖ ≤ E * η) ∧ ∀ j k, j ≠ k → ‖(val (F.skew X) - Y) j k‖ ≤ η := by
  have η_nonneg : 0 ≤ η := (norm_nonneg _).trans near
  have entry (j k) : ‖QI.toC (X j k) - Y j k‖ ≤ η := (norm_entry_le (val X - Y) j k).trans near
  have conj := mem_skewAdjoint_iff.1 hY.skew
  have other (j) (hj : j ≠ F.corner) : ‖(val (F.skew X) - Y) j j‖ ≤ η := by
    have re_zero : (Y j j).re = 0 := by simpa [← two_mul, eq_neg_iff_add_eq_zero] using congrArg Complex.re (conj j j)
    have imag : (val (F.skew X) - Y) j j = (QI.toC (X j j) - Y j j).im * Complex.I :=
      Complex.ext (by simp [skew, hj, re_zero]) (by simp [skew, hj])
    simpa [imag, -Complex.sub_im] using (Complex.abs_im_le_norm _).trans (entry j j)
  refine ⟨fun j => ?_, fun j k ne => ?_⟩
  · obtain rfl | hj := eq_or_ne j F.corner
    · have trace_zero : (val (F.skew X) - Y).trace = 0 := by
        rw [trace_sub, (isSu_skew hF X).trace, hY.trace, sub_zero]
      have card_pos : 1 ≤ Fintype.card n := Fintype.card_pos_iff.2 ⟨F.corner⟩
      rw [trace, ← Finset.add_sum_erase _ _ (Finset.mem_univ F.corner), add_eq_zero_iff_eq_neg] at trace_zero
      calc _ = ‖∑ j ∈ Finset.univ.erase F.corner, (val (F.skew X) - Y) j j‖ := by
            exact (congrArg norm trace_zero).trans (norm_neg _)
        _ ≤ (Finset.univ.erase F.corner).card • η := (norm_sum_le ..).trans
            (Finset.sum_le_card_nsmul _ _ _ fun j hj => other j (Finset.ne_of_mem_erase hj))
        _ = (Fintype.card n - 1) * η := by simp [card_pos]
        _ ≤ E * η := by gcongr
    · exact (other j hj).trans (le_mul_of_one_le_left η_nonneg one_le)
  · rcases lt_trichotomy (F.pos j) (F.pos k) with lt | eq | gt
    · simpa [skew, lt] using entry j k
    · exact absurd (hF.inj eq) ne
    · have mirror : (val (F.skew X) - Y) j k = -starRingEnd ℂ (QI.toC (X k j) - Y k j) := by
        simp [skew, gt, gt.not_gt, QI.toC_star, conj j k]; ring
      simpa [mirror, -map_sub] using entry k j

/-! ### Step (2) -/

/-- `Y = [G, H]` with `G, H ∈ su(d)` of norms at most `g` and `h`. -/
structure Splits (Y G H : Matrix n n ℂ) (g h : ℝ) : Prop where
  left : IsSu G
  right : IsSu H
  comm : G * H - H * G = Y
  left_le : ‖G‖ ≤ g
  right_le : ‖H‖ ≤ h

theorem IsSu.conj {Y Φ : Matrix n n ℂ} (h : IsSu Y) (hΦ : Φ ∈ unitary (Matrix n n ℂ)) : IsSu (Φ * Y * star Φ) where
  skew := skewAdjoint.conjugate h.skew Φ
  trace := by rw [trace_mul_cycle, hΦ.1, one_mul, h.trace]

private theorem norm_conj {Φ : Matrix n n ℂ} (hΦ : Φ ∈ unitary (Matrix n n ℂ)) (Y : Matrix n n ℂ) :
    ‖Φ * Y * star Φ‖ = ‖Y‖ := by
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hΦ), CStarRing.norm_mem_unitary_mul _ hΦ]

theorem Splits.conj {Y G H Φ : Matrix n n ℂ} {g h : ℝ} (s : Splits Y G H g h) (hΦ : Φ ∈ unitary (Matrix n n ℂ)) :
    Splits (Φ * Y * star Φ) (Φ * G * star Φ) (Φ * H * star Φ) g h where
  left := s.left.conj hΦ
  right := s.right.conj hΦ
  comm := by
    have cancel (A : Matrix n n ℂ) : star Φ * (Φ * A) = A := by rw [← mul_assoc, hΦ.1, one_mul]
    simp only [← s.comm, mul_sub, sub_mul, mul_assoc, cancel]
  left_le := (norm_conj hΦ G).trans_le s.left_le
  right_le := (norm_conj hΦ H).trans_le s.right_le

theorem Splits.norm_le {Y G H : Matrix n n ℂ} {g h : ℝ} (s : Splits Y G H g h) : ‖Y‖ ≤ 2 * (g * h) :=
  s.comm ▸ norm_lie_le s.left_le s.right_le

theorem Splits.isSu {Y G H : Matrix n n ℂ} {g h : ℝ} (s : Splits Y G H g h) : IsSu Y where
  skew := s.comm ▸ lie_mem_skewAdjoint s.left.skew s.right.skew
  trace := by rw [← s.comm, trace_sub, trace_mul_comm, sub_self]

namespace Frame

variable {F : Frame n} (hF : F.Valid) {X : Mat n} {E φ : ℝ} {s : ℚ}

private theorem val_ramp :
    val (F.ramp s) = diagonal fun j => (s * (F.pos j - (Fintype.card n - 1) / 2) * Complex.I : ℂ) := by
  simp [ramp, toC_imag]

private theorem val_solve_apply (j k : n) :
    val (F.solve s X) j k = if j = k then 0 else val X j k / (s * (F.pos k - F.pos j) * Complex.I) := by
  simp [solve, apply_ite QI.toC, toC_imag]

/-- The Fourier matrix. -/
private noncomputable def fourierMatrix (F : Frame n) : Matrix n n ℂ := ((√(Fintype.card n))⁻¹ : ℝ) • val F.fourier

private theorem fourierMatrix_mul_mul (A : Matrix n n ℂ) :
    F.fourierMatrix * A * star F.fourierMatrix = (Fintype.card n : ℂ)⁻¹ • (val F.fourier * A * (val F.fourier)ᴴ) ∧
    star F.fourierMatrix * A * F.fourierMatrix = (Fintype.card n : ℂ)⁻¹ • ((val F.fourier)ᴴ * A * val F.fourier) := by
  have square : ((√(Fintype.card n))⁻¹ * (√(Fintype.card n))⁻¹ : ℝ) = (Fintype.card n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have cast (B : Matrix n n ℂ) : (Fintype.card n : ℝ)⁻¹ • B = (Fintype.card n : ℂ)⁻¹ • B := by
    rw [← Complex.coe_smul]
    simp
  simp [fourierMatrix, smul_smul, square, star_eq_conjTranspose, cast]

private theorem val_ofFourier : val (F.ofFourier X) = F.fourierMatrix * val X * star F.fourierMatrix := by
  simp [ofFourier, (fourierMatrix_mul_mul _).1]

private theorem val_toFourier : val (F.toFourier X) = star F.fourierMatrix * val X * F.fourierMatrix := by
  simp [toFourier, (fourierMatrix_mul_mul _).2]

include hF

private theorem Valid.sum_pos : ∑ j, (F.pos j : ℚ) = Fintype.card n * (Fintype.card n - 1) / 2 := by
  have image : Finset.univ.image F.pos = Finset.range (Fintype.card n) :=
    Finset.eq_of_subset_of_card_le (by simp [Finset.subset_iff, hF.lt])
      (by simp [Finset.card_image_of_injective _ hF.inj])
  rw [← Finset.sum_image (f := fun i : ℕ => (i : ℚ)) hF.inj.injOn, image]
  induction Fintype.card n with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem isSu_ramp : IsSu (val (F.ramp s)) := by
  rw [val_ramp]
  refine ⟨mem_skewAdjoint_iff.2 fun j k => ?_, ?_⟩
  · obtain rfl | ne := eq_or_ne j k
    · simp [map_ofNat]
    · simp [ne, ne.symm]
  · have sum_pos : ∑ j, (F.pos j : ℂ) = Fintype.card n * (Fintype.card n - 1) / 2 := mod_cast hF.sum_pos
    simp only [trace_diagonal, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_pos]
    simp [mul_div_assoc]

private theorem norm_ramp_le (hs : 0 < s) (hE : 0 ≤ E) (card : (Fintype.card n : ℝ) - 1 ≤ E) :
    ‖val (F.ramp s)‖ ≤ E * s / 2 := by
  have s_pos : (0 : ℝ) < s := mod_cast hs
  rw [val_ramp, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have upper : (F.pos j : ℝ) + 1 ≤ Fintype.card n := mod_cast hF.lt j
  have centered : |(F.pos j - (Fintype.card n - 1) / 2 : ℝ)| ≤ E / 2 :=
    abs_le.2 ⟨by linarith [(F.pos j).cast_nonneg (α := ℝ)], by linarith⟩
  calc _ = s * |(F.pos j - (Fintype.card n - 1) / 2 : ℝ)| := by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ratCast, abs_of_pos s_pos, ← Real.norm_eq_abs,
          ← Complex.norm_real]
        push_cast
        rfl
    _ ≤ s * (E / 2) := by gcongr
    _ = E * s / 2 := by ring

private theorem Valid.one_le_gap {j k : n} (ne : j ≠ k) : (1 : ℝ) ≤ ‖(F.pos k - F.pos j : ℂ)‖ := by
  have : (F.pos k - F.pos j : ℤ) ≠ 0 := sub_ne_zero.2 (mod_cast hF.inj.ne ne.symm)
  exact_mod_cast Int.one_le_abs this

/-- The simple manipulations for an off-diagonal matrix. -/
private theorem splits_solve (hs : 0 < s) (hE : 0 ≤ E) (card : (Fintype.card n : ℝ) - 1 ≤ E)
    (skew : val X ∈ skewAdjoint (Matrix n n ℂ)) (diag : ∀ j, val X j j = 0) (entry : ∀ j k, ‖val X j k‖ ≤ φ) :
    Splits (val X) (val (F.solve s X)) (val (F.ramp s)) (E * (φ / s)) (E * s / 2) := by
  have φ_nonneg : 0 ≤ φ := (norm_nonneg _).trans (entry F.corner F.corner)
  have s_pos : (0 : ℝ) < s := mod_cast hs
  have diag_zero (j) : val (F.solve s X) j j = 0 := by rw [val_solve_apply, ite_eq_left rfl]
  refine ⟨⟨mem_skewAdjoint_iff.2 fun j k => ?_, Finset.sum_eq_zero fun j _ => diag_zero j⟩, isSu_ramp hF, ?_, ?_,
    norm_ramp_le hF hs hE card⟩
  · simp only [val_solve_apply, eq_comm (a := k)]
    split_ifs
    · simp
    · simp only [map_div₀, mem_skewAdjoint_iff.1 skew j k, map_mul, map_sub, map_ratCast, map_natCast, Complex.conj_I]
      rw [← neg_div]
      congr 1
      ring
  · ext j k
    simp only [val_ramp, Matrix.sub_apply, mul_diagonal, diagonal_mul, val_solve_apply]
    split_ifs with eq
    · simp [eq, diag, -val_apply]
    · have gap_ne : (F.pos k - F.pos j : ℂ) ≠ 0 := norm_pos_iff.1 (one_pos.trans_le (hF.one_le_gap eq))
      have s_ne : (s : ℂ) ≠ 0 := mod_cast hs.ne'
      field_simp
      ring
  · rw [← zero_add (E * _)]
    refine norm_le_of_entries le_rfl (by positivity) hE card (fun j => by rw [diag_zero, norm_zero]) fun j k ne => ?_
    rw [val_solve_apply, ite_eq_right ne, norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ratCast,
      abs_of_pos s_pos]
    gcongr
    exacts [entry j k, le_mul_of_one_le_right s_pos.le (hF.one_le_gap ne)]

private theorem fourierMatrix_mem : F.fourierMatrix ∈ unitary (Matrix n n ℂ) := by
  have card_ne : (Fintype.card n : ℂ) ≠ 0 := mod_cast (Fintype.card_pos_iff.2 ⟨F.corner⟩).ne'
  have orth : (val F.fourier)ᴴ * val F.fourier = (Fintype.card n : ℂ) • 1 := by
    simpa using congrArg val hF.orth
  have left := (F.fourierMatrix_mul_mul 1).2
  rw [mul_one, mul_one, orth, smul_smul, inv_mul_cancel₀ card_ne, one_smul] at left
  exact mem_unitaryGroup_iff'.2 left

/-- A diagonal matrix of trace zero is off-diagonal in the Fourier basis. -/
private theorem toFourier_diagonal {v : n → QI} (sum : ∑ i, v i = 0) (j : n) :
    val (F.toFourier (diagonal v)) j j = 0 := by
  have unit (i) : star (F.fourier i j) * F.fourier i j = 1 := by
    refine QI.toC.injective ?_
    rw [map_mul, QI.toC_star, Complex.conj_mul', map_one, ← Complex.ofReal_pow, ← QI.cast_sq, hF.entry]
    simp
  have entry : (F.fourierᴴ * diagonal v * F.fourier) j j = ∑ i, v i := by
    simp only [mul_apply (M := _ * _), mul_diagonal, conjTranspose_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_right_comm, unit, one_mul]
  simp [toFourier, entry, sum]

/-- Step (2) on `F' ∈ su(d)` with entries of absolute value at most `φ`. -/
private theorem splits_split (hs : 0 < s) (hE : 0 ≤ E) (card : (Fintype.card n : ℝ) - 1 ≤ E) (hX : IsSu (val X))
    (entry : ∀ j k, ‖val X j k‖ ≤ φ) :
    Splits (val (diagonal X.diag)) (val (F.split s X).v₁) (val (F.split s X).w₁) (E * (φ / s)) (E * s / 2) ∧
      Splits (val (X - diagonal X.diag)) (val (F.split s X).v₂) (val (F.split s X).w₂) (E * (φ / s)) (E * s / 2) := by
  have φ_nonneg : 0 ≤ φ := (norm_nonneg _).trans (entry F.corner F.corner)
  have hΦ := fourierMatrix_mem hF
  have val_diag : val (diagonal X.diag) = diagonal (val X).diag := val_diagonal _
  have diag_skew : val (diagonal X.diag) ∈ skewAdjoint (Matrix n n ℂ) := by
    refine val_diag ▸ mem_skewAdjoint_iff.2 fun j k => ?_
    obtain rfl | ne := eq_or_ne j k
    · simpa using mem_skewAdjoint_iff.1 hX.skew j j
    · simp [ne, ne.symm]
  have diag_le : ‖val (diagonal X.diag)‖ ≤ φ := by
    rw [val_diag, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg φ_nonneg]
    exact fun j => entry j j
  constructor
  · have sum_zero : ∑ i, X.diag i = 0 := QI.toC.injective (by simpa [trace] using hX.trace)
    have conj_skew : val (F.toFourier (diagonal X.diag)) ∈ skewAdjoint (Matrix n n ℂ) :=
      val_toFourier (F := F) ▸ skewAdjoint.conjugate' diag_skew _
    have conj_le : ‖val (F.toFourier (diagonal X.diag))‖ ≤ φ := by
      simpa [val_toFourier] using (norm_conj (Unitary.star_mem hΦ) _).trans_le diag_le
    have back : F.fourierMatrix * val (F.toFourier (diagonal X.diag)) * star F.fourierMatrix =
        val (diagonal X.diag) := by
      rw [val_toFourier, ← mul_assoc, ← mul_assoc, hΦ.2, one_mul, mul_assoc, hΦ.2, mul_one]
    simpa only [split, val_ofFourier, back] using (splits_solve hF hs hE card conj_skew (toFourier_diagonal hF sum_zero)
      fun j k => (norm_entry_le _ j k).trans conj_le).conj hΦ
  · refine splits_solve hF hs hE card (by simpa only [map_sub] using sub_mem hX.skew diag_skew) (by simp) ?_
    intro j k
    obtain rfl | ne := eq_or_ne j k
    · simpa
    · simpa [ne] using entry j k

end Frame

/-! ### Step (3) and the commutators -/

private theorem norm_expTwo_sub_le {A : Mat n} {G : Matrix n n ℂ} {g τ : ℝ} (hG : IsSu G) (le : ‖G‖ ≤ g)
    (hg : g ≤ 1 / 2) (near : ‖val A - G‖ ≤ τ) (hτ : τ ≤ 1) :
    ‖val (expTwo A) - NormedSpace.exp G‖ ≤ 2 * τ + 2 / 9 * g ^ 3 := by
  have τ_nonneg : 0 ≤ τ := (norm_nonneg _).trans near
  have A_le : ‖val A‖ ≤ 3 / 2 := by linarith [norm_le_norm_add_norm_sub' (val A) G]
  have square : val A * val A - G * G = (val A - G) * G + val A * (val A - G) := by noncomm_ring
  have square_le : ‖val A * val A - G * G‖ ≤ 2 * τ := by
    grw [square, norm_add_le, norm_mul_le, norm_mul_le, near, A_le, le, hg]
    linarith
  have poly_eq : val (expTwo A) - (1 + G + (2 : ℂ)⁻¹ • (G * G)) = val A - G + (2 : ℂ)⁻¹ • (val A * val A - G * G) := by
    simp only [expTwo, map_add, map_one, val_smul, map_mul, map_inv₀, map_ofNat, smul_sub]
    abel
  have poly_le : ‖val (expTwo A) - (1 + G + (2 : ℂ)⁻¹ • (G * G))‖ ≤ 2 * τ := by
    grw [poly_eq, norm_add_le, norm_smul, near, square_le]
    norm_num
    linarith
  have taylor : ‖NormedSpace.exp G - (1 + G + (2 : ℂ)⁻¹ • (G * G))‖ ≤ 2 / 9 * g ^ 3 := by
    grw [norm_exp_sub_second_le hG.skew (by linarith), le]
  grw [← poly_le, ← taylor, norm_sub_rev (NormedSpace.exp G)]
  exact norm_sub_le_norm_sub_add_norm_sub ..

/-- The operator that corresponds to `G ∈ su(d)`. -/
@[expose] noncomputable def IsSu.exp {G : Matrix n n ℂ} (h : IsSu G) : specialUnitaryGroup n ℂ := ⟨_, h.exp_mem⟩

/-- Facts 4.10 and 4.11 together. -/
private theorem Splits.norm_exp_sub_le {Y G H : Matrix n n ℂ} {g h γ : ℝ} (s : Splits Y G H g h) (hg : g ≤ 1 / 2)
    (hh : h ≤ 1 / 2) {V W : specialUnitaryGroup n ℂ} (hV : Within γ s.left.exp V) (hW : Within γ s.right.exp W) :
    ‖NormedSpace.exp Y - ⁅V, W⁆.1‖ ≤
      7 / 2 * (g * h * (g + h)) + 33 / 8 * (g * h) ^ 2 + (2 * γ * (g + h) + 2 * γ ^ 2 + 4 * (g * h) * γ) := by
  have lie := norm_exp_commutator_sub_le s.left.skew s.right.skew s.left_le s.right_le hg hh
  have group := norm_commutator_sub_le s.left.exp.2.1 s.right.exp.2.1 V.2.1 W.2.1
    ((norm_exp_sub_one_le s.left.skew).trans s.left_le) ((norm_exp_sub_one_le s.right.skew).trans s.right_le) hV hW
  rw [s.comm] at lie
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add lie group)

/-! ### The three steps together -/

/-- The sizes in the proof: `ρ = √ε`, `E ≥ d - 1`, and the scale `s` of step (2). -/
@[sign] structure Scales (ρ E s : ℝ) : Prop where
  pos : 0 < ρ
  one_le : 1 ≤ E
  small : E ^ 4 * ρ ≤ 1 / 22
  lower : ρ ≤ s
  upper : s ≤ 2 * ρ

namespace Scales

variable {ρ E s : ℝ} (h : Scales ρ E s)
include h

private theorem pow_mul_le {k : ℕ} (hk : k ≤ 4) : E ^ k * ρ ≤ 1 / 22 :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_le hk) h.pos.le).trans h.small

private theorem le : ρ ≤ 1 / 22 := by simpa using h.pow_mul_le (Nat.zero_le 4)

private theorem mul_le : E * ρ ≤ 1 / 22 := by simpa using h.pow_mul_le (k := 1) (by norm_num)

/-- A term of the fourth order is small against `E⁴ ρ³`. -/
private theorem fourth_le {k : ℕ} (hk : k ≤ 4) : E ^ k * ρ ^ 4 ≤ 1 / 22 * (E ^ 4 * ρ ^ 3) := by
  have one_le := h.one_le
  calc E ^ k * ρ ^ 4 = ρ * (E ^ k * ρ ^ 3) := by ring
    _ ≤ 1 / 22 * (E ^ 4 * ρ ^ 3) := by gcongr; exact h.le

private theorem left_le : E * (21 / 20 * ρ ^ 2 / s) ≤ 21 / 20 * (E * ρ) := by
  calc E * (21 / 20 * ρ ^ 2 / s) ≤ E * (21 / 20 * ρ ^ 2 / ρ) := by gcongr; exact h.lower
    _ = 21 / 20 * (E * ρ) := by field_simp

private theorem right_le : E * s / 2 ≤ 21 / 20 * (E * ρ) := by
  calc E * s / 2 ≤ E * (2 * ρ) / 2 := by gcongr; exact h.upper
    _ ≤ 21 / 20 * (E * ρ) := by linarith [show 0 < E * ρ by positivity]

private theorem left_mul_right : E * (21 / 20 * ρ ^ 2 / s) * (E * s / 2) = 21 / 40 * (E ^ 2 * ρ ^ 2) := by
  have : s ≠ 0 := (h.pos.trans_le h.lower).ne'
  field_simp
  ring

private theorem left_add_right_le : E * (21 / 20 * ρ ^ 2 / s) + E * s / 2 ≤ 31 / 20 * (E * ρ) := by
  have s_pos := h.pos.trans_le h.lower
  have between : 0 ≤ (s - ρ) * (2 * ρ - s) := mul_nonneg (sub_nonneg.2 h.lower) (sub_nonneg.2 h.upper)
  have above : 0 ≤ ρ * (s - ρ) := mul_nonneg h.pos.le (sub_nonneg.2 h.lower)
  have sum_le : 21 / 20 * ρ ^ 2 / s + s / 2 ≤ 31 / 20 * ρ := by
    rw [← le_sub_iff_add_le, div_le_iff₀ s_pos]
    linarith
  calc _ = E * (21 / 20 * ρ ^ 2 / s + s / 2) := by ring
    _ ≤ E * (31 / 20 * ρ) := by gcongr
    _ = _ := by ring

/-- The error of one commutator. -/
private theorem commutator_le {g k : ℝ} (mul : g * k = 21 / 40 * (E ^ 2 * ρ ^ 2)) (add : g + k ≤ 31 / 20 * (E * ρ)) :
    7 / 2 * (g * k * (g + k)) + 33 / 8 * (g * k) ^ 2 + (2 * ρ ^ 2 * (g + k) + 2 * (ρ ^ 2) ^ 2 + 4 * (g * k) * ρ ^ 2) ≤
      13 / 2 * (E ^ 4 * ρ ^ 3) := by
  have one_le := h.one_le
  have cube : E ^ 3 * ρ ^ 3 ≤ E ^ 4 * ρ ^ 3 := by gcongr; norm_num
  have single : E ^ 1 * ρ ^ 3 ≤ E ^ 4 * ρ ^ 3 := by gcongr; norm_num
  have := h.fourth_le le_rfl
  have := h.fourth_le (k := 2) (by norm_num)
  have := h.fourth_le (Nat.zero_le 4)
  have : 0 < E ^ 4 * ρ ^ 3 := by positivity
  grw [mul, add]
  linarith

/-- The error of step (3). -/
private theorem third_le : 2 * (ρ ^ 3 / 64) + 2 / 9 * (21 / 20 * (E * ρ)) ^ 3 ≤ ρ ^ 2 / (64 * E) := by
  have first : E * ρ * ρ ^ 2 ≤ 1 / 22 * ρ ^ 2 := by gcongr; exact h.mul_le
  have second : E ^ 4 * ρ * ρ ^ 2 ≤ 1 / 22 * ρ ^ 2 := by gcongr; exact h.small
  rw [le_div_iff₀ (by positivity)]
  linarith [sq_nonneg ρ]

end Scales

section
variable {F : Frame n} {ρ E : ℝ} {k : ℕ} {A : Mat n} {U : specialUnitaryGroup n ℂ}

/-- Step (1): `F'` is within `O(ε^1.5)` of the logarithm of `U`, and its entries are `O(ε)`. -/
private theorem exists_log_near_skew (hF : F.Valid) {s : ℝ} (h : Scales ρ E s) (card : (Fintype.card n : ℝ) - 1 ≤ E)
    (hA : Close (3 / 4 * (E ^ 3 * ρ ^ 3)) A U) (hU : Within (ρ ^ 2) U 1) :
    ∃ Y, IsSu Y ∧ NormedSpace.exp Y = U.1 ∧ ‖val (F.skew (A - 1)) - Y‖ ≤ 8 / 5 * (E ^ 4 * ρ ^ 3) ∧
      ∀ j k, ‖val (F.skew (A - 1)) j k‖ ≤ 21 / 20 * ρ ^ 2 := by
  have one_le := h.one_le
  have sq_le : ρ ^ 2 ≤ (1 / 22) ^ 2 := by gcongr; exact h.le
  have card_mul : Fintype.card n * ρ ^ 2 ≤ 1 :=
    calc Fintype.card n * ρ ^ 2 ≤ 2 * E * ρ ^ 2 := by gcongr; linarith
      _ = 2 * (E * ρ) * ρ := by ring
      _ ≤ 2 * (1 / 22) * (1 / 22) := by gcongr; exacts [h.mul_le, h.le]
      _ ≤ 1 := by norm_num
  obtain ⟨Y, hY, exp_eq, log_le⟩ := exists_log U hU (by linarith) card_mul
  have Y_le : ‖Y‖ ≤ 101 / 100 * ρ ^ 2 := by
    have : ρ ^ 2 * ρ ^ 2 ≤ (1 / 22) ^ 2 * ρ ^ 2 := by gcongr
    linarith [sq_nonneg ρ]
  have taylor : ‖U.1 - (1 + Y)‖ ≤ 1 / 20 * (E ^ 3 * ρ ^ 3) :=
    calc ‖U.1 - (1 + Y)‖ ≤ 3 / 4 * ‖Y‖ ^ 2 := exp_eq ▸ norm_exp_sub_first_le hY.skew (by linarith)
      _ ≤ 3 / 4 * (101 / 100 * ρ ^ 2) ^ 2 := by gcongr
      _ = 3 / 4 * (101 / 100) ^ 2 * ρ * (1 * ρ ^ 3) := by ring
      _ ≤ 1 / 20 * (E ^ 3 * ρ ^ 3) := by gcongr; exacts [by linarith [h.le], one_le_pow₀ h.one_le]
  have near : ‖val (A - 1) - Y‖ ≤ 4 / 5 * (E ^ 3 * ρ ^ 3) := by
    have split : val (A - 1) - Y = val A - U.1 + (U.1 - (1 + Y)) := by rw [map_sub, map_one]; abel
    grw [split, norm_add_le, taylor, show ‖val A - U.1‖ ≤ _ from hA]
    linarith
  obtain ⟨diag, off⟩ := Frame.skew_sub_entries hF hY near h.one_le card
  refine ⟨Y, hY, exp_eq, ?_, fun j k => ?_⟩
  · exact (norm_le_of_entries (by positivity) (by positivity) (by positivity) card diag off).trans_eq (by ring)
  · have entry : ‖(val (F.skew (A - 1)) - Y) j k‖ ≤ E * (4 / 5 * (E ^ 3 * ρ ^ 3)) := by
      obtain rfl | ne := eq_or_ne j k
      exacts [diag j, (off j k ne).trans (le_mul_of_one_le_left (by positivity) h.one_le)]
    have small : E ^ 4 * ρ * ρ ^ 2 ≤ 1 / 22 * ρ ^ 2 := by gcongr; exact h.small
    have triangle := norm_le_norm_add_norm_sub' (val (F.skew (A - 1)) j k) (Y j k)
    rw [Matrix.sub_apply] at entry
    linarith [norm_entry_le Y j k, sq_nonneg ρ]

/-- Step (3) on a truncated matrix. -/
private theorem close_expTwo_trunc (h : Scales ρ E (2⁻¹ ^ k)) {X : Mat n} (hX : IsSu (val X))
    (le : ‖val X‖ ≤ 21 / 20 * (E * ρ)) : Close (ρ ^ 2 / (64 * E)) (expTwo (trunc (3 * k + 9) X)) hX.exp := by
  have fine : (2⁻¹ : ℝ) ^ (3 * k + 9) ≤ ρ ^ 3 / 64 :=
    calc (2⁻¹ : ℝ) ^ (3 * k + 9) = (2⁻¹ ^ k) ^ 3 / 512 := by rw [pow_add, pow_mul']; norm_num; ring
      _ ≤ (2 * ρ) ^ 3 / 512 := by gcongr; exact h.upper
      _ = ρ ^ 3 / 64 := by ring
  have cube : ρ ^ 3 ≤ 1 := pow_le_one₀ h.pos.le (by linarith [h.le])
  exact (norm_expTwo_sub_le hX le (by linarith [h.mul_le]) ((norm_trunc_sub_le ..).trans fine) (by linarith)).trans
    h.third_le

open NormedSpace in
/-- Lemma 4.6 in terms of `ρ = √ε`. -/
private theorem computeVW_scaled (hF : F.Valid) (h : Scales ρ E (2⁻¹ ^ k)) (card : (Fintype.card n : ℝ) - 1 ≤ E)
    (hA : Close (3 / 4 * (E ^ 3 * ρ ^ 3)) A U) (hU : Within (ρ ^ 2) U 1) :
    ∃ q, Quad.Rel (Close (ρ ^ 2 / (64 * E))) (computeVW F k A) q ∧
      ∀ q', Quad.Rel (Within (ρ ^ 2)) q q' → Within (16 * E ^ 4 * ρ ^ 3) U q'.comm := by
  obtain ⟨Y, hY, exp_eq, near, entry⟩ := exists_log_near_skew hF h card hA hU
  set X := F.skew (A - 1)
  have hX : IsSu (val X) := Frame.isSu_skew hF _
  obtain ⟨one, two⟩ := Frame.splits_split hF (s := 2⁻¹ ^ k) (by positivity) (by positivity) card hX entry
  push_cast at one two
  refine ⟨⟨one.left.exp, one.right.exp, two.left.exp, two.right.exp⟩, ⟨?_, ?_, ?_, ?_⟩, fun q' hq => ?_⟩
  · exact close_expTwo_trunc h one.left (one.left_le.trans h.left_le)
  · exact close_expTwo_trunc h one.right (one.right_le.trans h.right_le)
  · exact close_expTwo_trunc h two.left (two.left_le.trans h.left_le)
  · exact close_expTwo_trunc h two.right (two.right_le.trans h.right_le)
  set X₁ := val (diagonal X.diag)
  set X₂ := val (X - diagonal X.diag)
  have left_half := h.left_le.trans (show _ ≤ 1 / 2 by linarith [h.mul_le])
  have right_half := h.right_le.trans (show _ ≤ 1 / 2 by linarith [h.mul_le])
  have each := h.commutator_le h.left_mul_right h.left_add_right_le
  have first : ‖exp X₁ - ⁅q'.v₁, q'.w₁⁆.1‖ ≤ 13 / 2 * (E ^ 4 * ρ ^ 3) :=
    (one.norm_exp_sub_le left_half right_half hq.v₁ hq.w₁).trans each
  have second : ‖exp X₂ - ⁅q'.v₂, q'.w₂⁆.1‖ ≤ 13 / 2 * (E ^ 4 * ρ ^ 3) :=
    (two.norm_exp_sub_le left_half right_half hq.v₂ hq.w₂).trans each
  have log_near : ‖U.1 - exp (val X)‖ ≤ 8 / 5 * (E ^ 4 * ρ ^ 3) := by
    grw [← exp_eq, norm_exp_sub_exp_le hY.skew hX.skew, norm_sub_rev, near]
  have product : ‖exp (val X) - exp X₁ * exp X₂‖ ≤ 1 / 2 * (E ^ 4 * ρ ^ 3) := by
    have parts : val X = X₁ + X₂ := by simp [X₁, X₂]
    have sq_le : (E * ρ) ^ 2 ≤ (1 / 22) ^ 2 := by gcongr; exact h.mul_le
    have small₁ : ‖X₁‖ ≤ 2 * (21 / 40 * (E ^ 2 * ρ ^ 2)) := h.left_mul_right ▸ one.norm_le
    have small₂ : ‖X₂‖ ≤ 2 * (21 / 40 * (E ^ 2 * ρ ^ 2)) := h.left_mul_right ▸ two.norm_le
    grw [parts, norm_exp_add_sub_le one.isSu.skew two.isSu.skew small₁ small₂ (by linarith)]
    linarith [h.fourth_le le_rfl, show 0 < E ^ 4 * ρ ^ 3 by positivity]
  have replace : ‖exp X₁ * exp X₂ - q'.comm.1‖ ≤ 13 / 2 * (E ^ 4 * ρ ^ 3) + 13 / 2 * (E ^ 4 * ρ ^ 3) :=
    (norm_mul_sub_mul_le one.isSu.exp_mem.1 ⁅q'.v₂, q'.w₂⁆.2.1).trans (add_le_add first second)
  calc ‖U.1 - q'.comm.1‖
      ≤ ‖U.1 - exp (val X)‖ + ‖exp (val X) - exp X₁ * exp X₂‖ + ‖exp X₁ * exp X₂ - q'.comm.1‖ := by
        simpa only [dist_eq_norm] using dist_triangle4 U.1 (exp (val X)) (exp X₁ * exp X₂) q'.comm.1
    _ ≤ 16 * E ^ 4 * ρ ^ 3 := by linarith [show 0 < E ^ 4 * ρ ^ 3 by positivity]

end

/-- [vMW12] Lemma 4.6, in the form of Section 4.3.5. -/
theorem computeVW_spec {F : Frame n} (hF : F.Valid) {ε : ℝ} (pos : 0 < ε) (le : ε ≤ epsZero (Fintype.card n)) {k : ℕ}
    (lower : √ε ≤ 2⁻¹ ^ k) (upper : 2⁻¹ ^ k ≤ 2 * √ε) {A : Mat n} {U : specialUnitaryGroup n ℂ}
    (hA : Close (3 * bConst (Fintype.card n) * ε ^ (1.5 : ℝ) / cConst (Fintype.card n)) A U) (hU : Within ε U 1) :
    ∃ q, Quad.Rel (Close (ε / cConst (Fintype.card n))) (computeVW F k A) q ∧
      ∀ q', Quad.Rel (Within ε) q q' → Within (bConst (Fintype.card n) * ε ^ (1.5 : ℝ)) U q'.comm := by
  obtain ⟨ρ, ρ_pos, rfl⟩ : ∃ ρ, 0 < ρ ∧ ε = ρ ^ 2 := ⟨√ε, by positivity, (Real.sq_sqrt pos.le).symm⟩
  set E : ℝ := 2 ^ lgDim (Fintype.card n) with hE
  have one_le : 1 ≤ E := one_le_pow₀ one_le_two
  have card : (Fintype.card n : ℝ) - 1 ≤ E := by
    have : Fintype.card n ≤ 2 ^ lgDim (Fintype.card n) + 1 := tsub_le_iff_right.1 (Nat.le_pow_clog one_lt_two _)
    exact sub_le_iff_le_add.2 (hE ▸ mod_cast this)
  have b_eq : (bConst (Fintype.card n) : ℝ) = 16 * E ^ 4 := by simp [bConst, hE]; ring
  have c_eq : (cConst (Fintype.card n) : ℝ) = 64 * E := by simp [cConst, hE]; ring
  have eps_eq : (epsZero (Fintype.card n) : ℝ) = (512 * E ^ 8)⁻¹ := by simp [epsZero, hE]; ring
  have cube : (ρ ^ 2) ^ (1.5 : ℝ) = ρ ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ρ_pos.le, ← Real.rpow_natCast]
    norm_num
  have small : E ^ 4 * ρ ≤ 1 / 22 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    calc (E ^ 4 * ρ) ^ 2 = E ^ 8 * ρ ^ 2 := by ring
      _ ≤ E ^ 8 * (512 * E ^ 8)⁻¹ := by gcongr; exact eps_eq ▸ le
      _ = 1 / 512 := by field_simp
      _ ≤ (1 / 22) ^ 2 := by norm_num
  have input : 3 * (16 * E ^ 4) * ρ ^ 3 / (64 * E) = 3 / 4 * (E ^ 3 * ρ ^ 3) := by field_simp; ring
  rw [Real.sqrt_sq ρ_pos.le] at lower upper
  rw [b_eq, c_eq, cube] at hA ⊢
  exact computeVW_scaled hF ⟨ρ_pos, one_le, small, lower, upper⟩ card (input ▸ hA) hU

end QL.VMW12

/-! ### [vMW12] Section 4.3.5: the frame of a register of qubits -/

namespace QL.VMW12.Frame

open Matrix

variable {n n' : Type}

/-- The frame of `l` qubits: binary numbering and the Walsh-Hadamard matrix. -/
@[expose] def walsh (l : ℕ) : Frame (Fin l → Bool) where
  pos := Nat.ofBits
  corner := fun _ => false
  fourier := of fun x y => ∏ i, if x i ∧ y i then -1 else 1

/-- A frame on a type that is in bijection with the index type. -/
@[expose] def comap (F : Frame n) (e : n' ≃ n) : Frame n' := ⟨F.pos ∘ e, e.symm F.corner, F.fourier.submatrix e e⟩

theorem valid_walsh (l : ℕ) : (walsh l).Valid where
  inj x y same := funext fun i => by simpa [walsh] using congrArg (·.testBit i) same
  lt x := by simpa [walsh] using Nat.ofBits_lt_two_pow x
  entry x y := by
    have norm_eq : ‖((walsh l).fourier x y).toC‖ = 1 := by simp [walsh, apply_ite]
    exact Rat.cast_injective (α := ℝ) (by simp [QI.cast_sq, norm_eq])
  orth := by
    have one_qubit (a b : Bool) :
        ∑ c : Bool, ((if c ∧ a then -1 else 1) * if c ∧ b then -1 else 1 : QI) = if a = b then 2 else 0 := by
      cases a <;> cases b <;> norm_num
    ext1 x y
    calc ((walsh l).fourierᴴ * (walsh l).fourier) x y
        = ∑ z : Fin l → Bool, ∏ i, ((if z i ∧ x i then -1 else 1) * if z i ∧ y i then -1 else 1) := by
          simp only [walsh, mul_apply, conjTranspose_apply, of_apply, star_prod, apply_ite star, star_neg, star_one,
            Finset.prod_mul_distrib]
      _ = ∏ i, if x i = y i then 2 else 0 := by simp only [← one_qubit, Fintype.prod_sum]
      _ = ((Fintype.card (Fin l → Bool) : QI) • (1 : Mat _)) x y := by
        simp [Fintype.prod_ite_zero, one_apply, funext_iff]

theorem Valid.comap [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {F : Frame n} (h : F.Valid) (e : n' ≃ n) :
    (F.comap e).Valid where
  inj := h.inj.comp e.injective
  lt j := (h.lt (e j)).trans_eq (Fintype.card_congr e).symm
  entry j k := h.entry (e j) (e k)
  orth := by
    rw [Frame.comap, conjTranspose_submatrix, submatrix_mul_equiv, h.orth, submatrix_smul, Fintype.card_congr e]
    simp

end QL.VMW12.Frame
