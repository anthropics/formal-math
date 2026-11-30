/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Ket.Measure.Born
public import QL.Ket.Operator.Fourier
import QL.Gauss.Form.Basic
import Mathlib.Algebra.Order.Star.Real
public import QLStatement.Base.Lattice.Form

/-! # The objects of P01 Appendix B in coordinates

`Λ = ℤ^ι` with the Gram matrix `G` of the basis `(e_i)`. A point `z` of `L = Λ/M` is given by the coordinates `k` of
`M z`, its coset `z + Λ` by `residueOf M k`, a point `y` of `Λ*` by the integers `⟨y, e_i⟩`, and the center `c` by the
numbers `⟨c, e_i⟩`; so `D_{Λ*,1,c}` is `dualLaw G c` and `ρ_1(Λ ∖ 0)` is `formMass G 0 - 1`. -/

public section

namespace QL.Regev

open Real Matrix Crypto.Quantum QL.Ket

variable {ι : Type} [Fintype ι] [DecidableEq ι] (M : ℕ) (G : Matrix ι ι ℝ) (c : ι → ℝ)

/-- The amplitude `ρ(k - c)` for the form `S`. -/
@[expose] noncomputable def amp (S : Matrix ι ι ℝ) (c : ι → ℝ) (k : ι → ℤ) : ℝ := exp (-π * quad S fun i => k i - c i)

/-- The form of `ρ_{1/√2}` on `L`. -/
noncomputable abbrev fine : Matrix ι ι ℝ := (2 / (M : ℝ) ^ 2) • G

/-- The form of `ρ_{√2}` on `Λ*`: `amp (coarse G) c` is the function `g(y) = ρ_{√2}(y - c)`. -/
noncomputable abbrev coarse : Matrix ι ι ℝ := (1 / 2 : ℝ) • G⁻¹

/-- The distribution `z ↦ ρ_{1/2}(z)/ρ_{1/2}(L)` on `L`. -/
@[expose] noncomputable def fineLaw : PMF (ι → ℤ) := formLaw ((4 / (M : ℝ) ^ 2) • G) 0

/-- The phase `exp(2πi ⟨c, z⟩)`. -/
@[expose] noncomputable def phase (k : ι → ℤ) : ℂ := Complex.exp (2 * π * Complex.I * ((∑ i, c i * k i) / M : ℝ))

/-- The unit vector `f/‖f‖`, `f(z) = ρ_{1/√2}(z) exp(2πi ⟨c, z⟩)`. -/
@[expose] noncomputable def start (k : ι → ℤ) : ℂ := phase M c k * squareRootState (fineLaw M G) k

/-- The set `𝒬` of Construction B.1. -/
@[expose] def window : Set (ι → ℤ) := {y | ∀ i, y i - c i ∈ Set.Ioc (-(M / 2 : ℝ)) (M / 2)}

/-- The sum of `f` over the integer vectors in the class `t` modulo `M`. -/
@[expose]
noncomputable def per {E : Type} [AddCommMonoid E] [TopologicalSpace E] (f : (ι → ℤ) → E) (t : ι → ZMod M) : E :=
  ∑' k : residueOf M ⁻¹' {t}, f k

/-- The vector of norm one in the direction of `ψ`. -/
@[expose] noncomputable def normed {T : Type} [Fintype T] (ψ : T → ℂ) : T → ℂ := ((knorm ψ)⁻¹ : ℝ) • ψ

theorem normed_smul {T : Type} [Fintype T] (ψ : T → ℂ) {a : ℝ} (ha : 0 < a) : normed (a • ψ) = normed ψ := by
  have : knorm (a • ψ) = a * knorm ψ := by simp [knorm, nsq, mul_pow, ← Finset.mul_sum, ha.le]
  rw [normed, normed, this, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ ha.ne', one_mul]

theorem nsq_normed {T : Type} [Fintype T] {ψ : T → ℂ} (h : 0 < knorm ψ) : nsq (normed ψ) = 1 :=
  (nsq_smul ((knorm ψ)⁻¹ : ℝ) ψ).trans (by simp [nsq_eq_sq_knorm, h.ne'])

theorem normed_ofReal {T : Type} [Fintype T] (f : T → ℝ) :
    normed (fun t => (f t : ℂ)) = fun t => ((f t / √(∑ t, f t ^ 2) : ℝ) : ℂ) :=
  funext fun t => by simp [normed, knorm, nsq, div_eq_inv_mul]

/-! ## Amplitudes -/

section Amplitudes

variable {M G} {S : Matrix ι ι ℝ}

omit [DecidableEq ι] in
@[sign] theorem amp_pos (S : Matrix ι ι ℝ) (k) : 0 < amp S c k := exp_pos _

theorem summable_amp (hS : S.PosDef) : Summable (amp S c) := gaussSummable_form hS c

omit [DecidableEq ι] in
theorem amp_sq (S : Matrix ι ι ℝ) (k) : amp S c k ^ 2 = amp ((2 : ℝ) • S) c k := by
  rw [amp, amp, ← exp_nat_mul, map_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  push_cast
  ring

theorem real_formLaw_two (hS : S.PosDef) (k) :
    (formLaw ((2 : ℝ) • S) c).real k = amp S c k ^ 2 / formMass ((2 : ℝ) • S) c :=
  amp_sq c S k ▸ formLaw_real (hS.smul (two_pos (α := ℝ))) c k

/-- The unit vector in the direction of the amplitudes. -/
theorem root_formLaw_two (hS : S.PosDef) :
    squareRootState (formLaw ((2 : ℝ) • S) c) = (√(formMass ((2 : ℝ) • S) c))⁻¹ • fun k => (amp S c k : ℂ) :=
  funext fun k => by
  rw [squareRootState, real_formLaw_two c hS, sqrt_div (sq_nonneg _), sqrt_sq (amp_pos ..).le]
  simp [div_eq_inv_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem posDef_fine [NeZero M] (hG : G.PosDef) : (fine M G).PosDef := hG.smul (by positivity)

theorem posDef_coarse (hG : G.PosDef) : (coarse G).PosDef := hG.inv.smul one_half_pos

omit [DecidableEq ι] in
theorem fineLaw_eq : fineLaw M G = formLaw ((2 : ℝ) • fine M G) 0 := by
  rw [fineLaw, smul_smul]
  congr 2
  ring

theorem two_smul_coarse (G : Matrix ι ι ℝ) : (2 : ℝ) • coarse G = G⁻¹ := by simp [smul_smul]

end Amplitudes

omit [Fintype ι] [DecidableEq ι]

theorem red_eq_iff {x y : ι → ℤ} : residueOf M y = residueOf M x ↔ ∃ w, y = x + M • w := by
  simp only [funext_iff, residueOf, eq_comm (a := ((y _ : ℤ) : ZMod M)), ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_def,
    Classical.skolem, sub_eq_iff_eq_add', Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]

theorem red_rep [NeZero M] (j : ι → ZMod M) : residueOf M (rep M c j) = j := by
  funext i
  simp [residueOf, rep]

theorem rep_mem_window [NeZero M] (j : ι → ZMod M) : rep M c j ∈ window M c := fun i => by
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have h1 := Int.le_ceil ((((j i).val : ℝ) - c i) / M - 1 / 2)
  have h2 := Int.ceil_lt_add_one ((((j i).val : ℝ) - c i) / M - 1 / 2)
  rw [sub_le_iff_le_add, div_le_iff₀ hM] at h1
  rw [← sub_lt_iff_lt_add, lt_sub_iff_add_lt, lt_div_iff₀ hM] at h2
  simp only [rep, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Set.mem_Ioc]
  constructor <;> linarith

/-- P01 Construction B.1, the claim on `𝒬`: it is a complete set of representatives of `Λ*/MΛ*`. -/
theorem existsUnique_window [NeZero M] (j : ι → ZMod M) : ∃! y, y ∈ window M c ∧ residueOf M y = j := by
  refine ⟨rep M c j, ⟨rep_mem_window M c j, red_rep M c j⟩, fun y ⟨mem, class_eq⟩ => ?_⟩
  obtain ⟨w, hw⟩ := (red_eq_iff M).1 ((red_rep M c j).trans class_eq.symm)
  have shift_zero : w = 0 := funext fun i => by
    obtain ⟨lower, upper⟩ := mem i
    obtain ⟨lower', upper'⟩ := rep_mem_window M c j i
    rw [hw, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] at lower' upper'
    push_cast at lower' upper'
    have lt_one : (w i : ℝ) < (1 : ℤ) := by push_cast; nlinarith
    have neg_one_lt : ((-1 : ℤ) : ℝ) < w i := by push_cast; nlinarith
    rw [Int.cast_lt] at lt_one neg_one_lt
    exact show w i = 0 by lia
  simp [hw, shift_zero]

theorem rep_red_eq_iff [NeZero M] {y : ι → ℤ} : rep M c (residueOf M y) = y ↔ y ∈ window M c :=
  ⟨fun h => h ▸ rep_mem_window M c _,
    fun h => (existsUnique_window M c _).unique ⟨rep_mem_window M c _, red_rep M c _⟩ ⟨h, rfl⟩⟩

theorem rep_injective [NeZero M] : (rep M c).Injective := Function.LeftInverse.injective (red_rep M c)

/-! ## Sums over classes -/

/-- A class modulo `M` is a translate of `M ℤ^ι`. -/
theorem per_eq_tsum [NeZero M] {E : Type} [AddCommMonoid E] [TopologicalSpace E] (f : (ι → ℤ) → E) (x : ι → ℤ) :
    per M f (residueOf M x) = ∑' w, f (x + M • w) :=
  (Equiv.ofBijective (fun w => (⟨x + M • w, (red_eq_iff M).2 ⟨w, rfl⟩⟩ : residueOf M ⁻¹' {residueOf M x}))
    ⟨fun _ _ h => nsmul_right_injective (NeZero.ne M) (add_left_cancel (congrArg Subtype.val h)),
      fun y => ((red_eq_iff M).1 y.2).imp fun _ h => Subtype.ext h.symm⟩).tsum_eq (fun k => f k) |>.symm

theorem per_nonneg {g : (ι → ℤ) → ℝ} (hg : ∀ k, 0 ≤ g k) (t : ι → ZMod M) : 0 ≤ per M g t :=
  tsum_nonneg fun _ => hg _

theorem per_ofReal (f : (ι → ℤ) → ℝ) : per M (fun k => (f k : ℂ)) = fun t => ((per M f t : ℝ) : ℂ) :=
  funext fun _ => (Complex.ofReal_tsum _).symm

theorem per_smul (a : ℝ) (f : (ι → ℤ) → ℂ) : per M (a • f) = a • per M f := funext fun _ => tsum_const_smul'' a

theorem le_per {g : (ι → ℤ) → ℝ} (hg : Summable g) (h0 : ∀ k, 0 ≤ g k) (k : ι → ℤ) : g k ≤ per M g (residueOf M k) :=
  (hg.subtype (residueOf M ⁻¹' {residueOf M k})).le_tsum ⟨k, rfl⟩ fun _ _ => h0 _

theorem knorm_per_pos [NeZero M] [Fintype ι] [DecidableEq ι] {g : (ι → ℤ) → ℝ} (hg : Summable g) (h0 : ∀ k, 0 < g k) :
    0 < knorm fun t => ((per M g t : ℝ) : ℂ) :=
  sqrt_pos.2 (Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨residueOf M 0, Finset.mem_univ _, by
    simpa using pow_pos ((h0 0).trans_le (le_per M hg (fun _ => (h0 _).le) 0)) 2⟩)

section Normed

variable {E : Type} [NormedAddCommGroup E] {f : (ι → ℤ) → E}

theorem norm_per_le (hf : Summable fun k => ‖f k‖) (t : ι → ZMod M) : ‖per M f t‖ ≤ per M (fun k => ‖f k‖) t :=
  norm_tsum_le_tsum_norm (hf.subtype _)

/-- The sum over a class differs from one of its terms by at most the sum of the norms of the other terms. -/
theorem norm_per_sub_le [CompleteSpace E] (hf : Summable fun k => ‖f k‖) (k : ι → ℤ) :
    ‖per M f (residueOf M k) - f k‖ ≤ per M (fun k => ‖f k‖) (residueOf M k) - ‖f k‖ := by
  classical
  have hs := hf.subtype (residueOf M ⁻¹' {residueOf M k})
  exact (hasSum_ite_sub_hasSum hs.of_norm.hasSum ⟨k, rfl⟩).norm_le_of_bounded
    (hasSum_ite_sub_hasSum hs.hasSum ⟨k, rfl⟩) fun _ => by split <;> simp

variable [NeZero M] [Fintype ι] [DecidableEq ι]

/-- The classes modulo `M` partition `ℤ^ι`. -/
theorem sum_per [CompleteSpace E] (hf : Summable f) : ∑ t, per M f t = ∑' k, f k :=
  (hasSum_fintype _).unique (hf.hasSum.tsum_fiberwise (residueOf M))

end Normed

section Field

variable [NeZero M] [Fintype ι] [DecidableEq ι] {𝕜 : Type} [RCLike 𝕜] {f : (ι → ℤ) → 𝕜}

theorem summable_red_mul (hf : Summable f) (φ : (ι → ZMod M) → 𝕜) : Summable fun k => φ (residueOf M k) * f k :=
  (hf.norm.mul_left ‖φ‖).of_norm_bounded fun k => by
    rw [norm_mul]
    gcongr
    exact norm_le_pi_norm φ _

/-- A sum against a function of the class unfolds into a sum over `ℤ^ι`. -/
theorem sum_mul_per (hf : Summable f) (φ : (ι → ZMod M) → 𝕜) :
    ∑ t, φ t * per M f t = ∑' k, φ (residueOf M k) * f k := by
  rw [← sum_per M (summable_red_mul M hf φ)]
  exact Finset.sum_congr rfl fun t _ => tsum_mul_left.symm.trans
    (tsum_congr fun k => congrArg (φ · * f k) k.2.symm)

/-- The Fourier coefficient of the sum over classes is a value of the Fourier transform. -/
theorem fourierMatrix_per_apply {f : (ι → ℤ) → ℂ} (hf : Summable f) (y : ι → ℤ) :
    (fourierMatrix M ι *ᵥ per M f) (residueOf M y) = ((√M : ℝ) : ℂ)⁻¹ ^ Fintype.card ι *
      ∑' k, f k * Complex.exp (-(2 * π * Complex.I * (∑ i, (k i : ℂ) * y i) / M)) := by
  rw [mulVec, dotProduct, sum_mul_per M hf, ← tsum_mul_left]
  exact tsum_congr fun k => by rw [fourierMatrix_red, mul_assoc, mul_comm (f k)]

end Field

/-! ## The norm of the periodic Gaussian -/

variable [NeZero M] [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}

omit [NeZero M] [DecidableEq ι] in
/-- The parallelogram law `‖z‖² + ‖z + v‖² = 2 ‖z + v/2‖² + ‖v‖²/2`, for `v = M w`. -/
private theorem amp_mul_amp (w k : ι → ℤ) : amp S 0 (k + M • w) * amp S 0 k =
    amp (((M : ℝ) ^ 2 / 2) • S) 0 w * amp ((2 : ℝ) • S) (fun i => -(M / 2 * w i)) k := by
  set middle : ι → ℝ := fun i => k i - -(M / 2 * w i)
  have parallelogram := quad_add_add_quad_sub S middle ((M / 2 : ℝ) • fun i => (w i : ℝ))
  have sum : (middle + (M / 2 : ℝ) • fun i => (w i : ℝ)) = fun i => ((k + M • w) i : ℝ) := by
    funext i
    simp [middle]
    ring
  have difference : (middle - (M / 2 : ℝ) • fun i => (w i : ℝ)) = fun i => (k i : ℝ) := funext fun i => by simp [middle]
  rw [sum, difference, quad_smul_vec] at parallelogram
  simp only [amp, ← exp_add, ← mul_add, Pi.zero_apply, sub_zero, map_smul, Pi.smul_apply, smul_eq_mul, parallelogram]
  congr 2
  ring

/-- The squared norm `∑_v ∑_z ρ(z) ρ(z + v)` of the sum over classes, summed over `z` by the parallelogram law (P01
Proposition B.2, Step 2; P02 (19.2)). -/
theorem hasSum_per_amp_sq (hS : S.PosDef) :
    HasSum (fun w => amp (((M : ℝ) ^ 2 / 2) • S) 0 w * formMass ((2 : ℝ) • S) fun i => -(M / 2 * w i))
      (∑ t, per M (amp S 0) t ^ 2) := by
  have twice := hS.smul (two_pos (α := ℝ))
  have row (w : ι → ℤ) := (summable_amp (fun i => -(M / 2 * w i)) twice).hasSum.mul_left
    (amp (((M : ℝ) ^ 2 / 2) • S) 0 w)
  have rows : Summable fun w => amp (((M : ℝ) ^ 2 / 2) • S) 0 w * formMass ((2 : ℝ) • S) fun i => -(M / 2 * w i) :=
    ((summable_amp 0 (hS.smul (by positivity))).mul_right _).of_nonneg_of_le
      (fun _ => mul_nonneg (amp_pos ..).le (formMass_pos twice _).le)
      fun _ => mul_le_mul_of_nonneg_left (formMass_le_zero twice _) (amp_pos ..).le
  simp only [← amp_mul_amp] at row
  have pairs : Summable (Function.uncurry fun w k : ι → ℤ => amp S 0 (k + M • w) * amp S 0 k) :=
    (summable_prod_of_nonneg fun _ => (mul_pos (amp_pos ..) (amp_pos ..)).le).2
      ⟨fun w => (row w).summable, rows.congr fun w => (row w).tsum_eq.symm⟩
  simp only [sq (per ..), sum_mul_per M (summable_amp 0 hS), per_eq_tsum, ← tsum_mul_right, pairs.tsum_comm]
  exact (tsum_congr fun w => (row w).tsum_eq).symm ▸ rows.hasSum

end QL.Regev
