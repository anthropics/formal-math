/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Ket.Method.Erase
import QL.Quantum.Built.Prepare.Regev.Window
public import QL.Quantum.Built.Prepare.Regev.Basic
import QL.LinAlg.Positive.Factor
import QL.Gauss.Form.Basic
public import QL.Ket.Distance.Gap
import QL.LinAlg.Matrix.Inverse

/-! # P01 Proposition B.2, Steps 1 to 3: the state after the point `z` is uncomputed, and its Fourier transform -/

public section

namespace QL.Regev

open Real Matrix Crypto.Quantum QL.Ket

/-! ## The vector `F = ∑ f(z) |z + Λ⟩` and its Fourier transform (Proposition B.2, Steps 2 and 3) -/

section Periodic

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M] {G : Matrix ι ι ℝ}

/-- The modulus `|f(z)|/‖f‖`. -/
private noncomputable def modulus (M : ℕ) (G : Matrix ι ι ℝ) (k : ι → ℤ) : ℝ := √((fineLaw M G).real k)

omit [NeZero M] [DecidableEq ι] in
theorem norm_phase (c : ι → ℝ) (k : ι → ℤ) : ‖phase M c k‖ = 1 := by
  rw [phase, mul_right_comm, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.norm_exp_ofReal_mul_I]

omit [NeZero M] [DecidableEq ι] in
private theorem norm_start (c : ι → ℝ) (k : ι → ℤ) : ‖start M G c k‖ = modulus M G k := by
  rw [start, norm_mul, norm_phase, one_mul, squareRootState, Complex.norm_of_nonneg (sqrt_nonneg _), modulus]

omit [NeZero M] [DecidableEq ι] in
private theorem modulus_mul_self (k : ι → ℤ) : modulus M G k * modulus M G k = (fineLaw M G).real k :=
  mul_self_sqrt (PMF.real_nonneg _ _)

private theorem modulus_eq (hG : G.PosDef) :
    modulus M G = fun k => amp (fine M G) 0 k / √(formMass ((2 : ℝ) • fine M G) 0) := funext fun k => by
  rw [modulus, fineLaw_eq, real_formLaw_two 0 (posDef_fine hG), sqrt_div (sq_nonneg _), sqrt_sq (amp_pos ..).le]

private theorem summable_modulus (hG : G.PosDef) : Summable (modulus M G) :=
  modulus_eq (M := M) hG ▸ (summable_amp 0 (posDef_fine hG)).div_const _

private theorem summable_norm_start (hG : G.PosDef) (c : ι → ℝ) : Summable fun k => ‖start M G c k‖ := by
  simpa only [norm_start] using summable_modulus hG

/-- Step 2: `∑_v ∑_z |f(z) f(z + v)| ≤ (1 + δ_Λ) ‖f‖²`. -/
private theorem sum_per_modulus_sq_le (hG : G.PosDef) : ∑ t, per M (modulus M G) t ^ 2 ≤ formMass G 0 := by
  have twice := (posDef_fine (M := M) hG).smul (two_pos (α := ℝ))
  have pairs := hasSum_per_amp_sq M (posDef_fine (M := M) hG)
  rw [smul_smul, show (M : ℝ) ^ 2 / 2 * (2 / M ^ 2) = 1 by field_simp, one_smul] at pairs
  simp only [modulus_eq hG, per, tsum_div_const, div_pow, sq_sqrt (formMass_pos twice 0).le, ← Finset.sum_div]
  refine (div_le_iff₀ (formMass_pos twice 0)).2 (hasSum_le (fun w => ?_) pairs ((summable_amp 0 hG).hasSum.mul_right _))
  exact mul_le_mul_of_nonneg_left (formMass_le_zero twice _) (amp_pos ..).le

/-- Step 2: `‖F‖² ≤ (1 + δ_Λ) ‖f‖²`. -/
theorem nsq_per_start_le (hG : G.PosDef) (c : ι → ℝ) : nsq (per M (start M G c)) ≤ formMass G 0 := by
  refine le_trans (Finset.sum_le_sum fun t _ => ?_) (sum_per_modulus_sq_le (M := M) hG)
  gcongr
  simpa only [norm_start] using norm_per_le M (summable_norm_start hG c) t

theorem summable_mul_start (hG : G.PosDef) (c : ι → ℝ) {a : (ι → ℤ) → ℝ} (h0 : ∀ k, 0 ≤ a k) (h1 : ∀ k, a k ≤ 1) :
    Summable fun k => a k * start M G c k := (summable_norm_start hG c).of_norm_bounded fun k => by
  rw [norm_mul, Complex.norm_of_nonneg (h0 k)]
  exact mul_le_of_le_one_left (norm_nonneg _) (h1 k)

private theorem summable_miss {α : Type} (μ : PMF α) {P : α → ℝ} (h0 : ∀ x, 0 ≤ P x) (h1 : ∀ x, P x ≤ 1) :
    Summable fun x => (1 - P x) * μ.real x :=
  μ.summable_real.of_nonneg_of_le (fun x => mul_nonneg (sub_nonneg.2 (h1 x)) (PMF.real_nonneg ..))
    fun x => mul_le_of_le_one_left (PMF.real_nonneg ..) (sub_le_self _ (h0 x))

/-- Step 2: in the inner product of `F` with `∑ a(z) f(z) |z + Λ⟩` the terms with `v = 0` add up to `∑ a(z) |f(z)|²`,
and the absolute values of the others to at most `δ_Λ`. -/
theorem le_re_braket_per (hG : G.PosDef) (c : ι → ℝ) {a : (ι → ℤ) → ℝ} (h0 : ∀ k, 0 ≤ a k) (h1 : ∀ k, a k ≤ 1) :
    1 - ∑' k, (1 - a k) * (fineLaw M G).real k - (formMass G 0 - 1) ≤
      (braket (per M (start M G c)) (per M fun k => a k * start M G c k)).re := by
  have weighted := summable_mul_start (M := M) hG c h0 h1
  have total := (fineLaw M G).hasSum_real
  have missed := summable_miss (fineLaw M G) h0 h1
  have all_pairs := summable_red_mul M (summable_modulus (M := M) hG) (per M (modulus M G))
  have pairs_le := sum_per_modulus_sq_le (M := M) hG
  simp only [sq, sum_mul_per M (summable_modulus hG)] at pairs_le
  rw [braket, dotProduct, sum_mul_per M weighted]
  refine le_trans (by linarith) (hasSum_le (fun k => ?_) ((total.sub missed.hasSum).sub (all_pairs.hasSum.sub total))
    (Complex.hasSum_re (summable_red_mul M weighted _).hasSum))
  have others := norm_per_sub_le M (summable_norm_start (M := M) hG c) k
  simp only [norm_start] at others
  have split : star (per M (start M G c)) (residueOf M k) * (a k * start M G c k) = (a k * (fineLaw M G).real k : ℝ) +
      star (per M (start M G c) (residueOf M k) - start M G c k) * (a k * start M G c k) := by
    rw [← modulus_mul_self, ← norm_start c, ← sq]
    push_cast
    rw [← Complex.conj_mul', Pi.star_apply, star_sub, Complex.star_def]
    ring
  have others_le : ‖star (per M (start M G c) (residueOf M k) - start M G c k) * (a k * start M G c k)‖ ≤
      (per M (modulus M G) (residueOf M k) - modulus M G k) * (1 * modulus M G k) := by
    rw [norm_mul, norm_mul, norm_star, Complex.norm_of_nonneg (h0 k), norm_start]
    gcongr
    exacts [mul_nonneg (h0 k) (sqrt_nonneg _), (norm_nonneg _).trans others, sqrt_nonneg _, h1 k]
  rw [split, Complex.add_re, Complex.ofReal_re]
  linarith [(abs_le.1 ((Complex.abs_re_le_norm _).trans others_le)).1, modulus_mul_self (M := M) (G := G) k]

/-- Step 3: by (Poisson) for `L* = M Λ*`, the coefficient of `|j⟩` in the transform of `F` is a positive constant times
`g_u`. -/
theorem fourierMatrix_per_start (hG : G.PosDef) (c : ι → ℝ) : ∃ κ : ℝ, 0 < κ ∧
    fourierMatrix M ι *ᵥ per M (start M G c) = κ • fun j => ((per M (amp (coarse G) c) j : ℝ) : ℂ) := by
  have hS := posDef_fine (M := M) hG
  have hZ := formMass_pos (hS.smul (two_pos (α := ℝ))) 0
  have hd := hS.det_pos
  refine ⟨(√M)⁻¹ ^ Fintype.card ι * (√(formMass ((2 : ℝ) • fine M G) 0))⁻¹ * (√(fine M G).det)⁻¹,
    by positivity, funext fun j => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, residueOf M y = j := ⟨_, red_rep M c j⟩
  set shift : ι → ℝ := fun i => (c i - y i) / M
  have term (k : ι → ℤ) : start M G c k * Complex.exp (-(2 * π * Complex.I * (∑ i, (k i : ℂ) * y i) / M)) =
      ((√(formMass ((2 : ℝ) • fine M G) 0))⁻¹ : ℝ) * Complex.exp (-π * quad (fine M G) (fun i => (k i : ℝ)) +
        2 * π * Complex.I * (shift ⬝ᵥ (fun i => (k i : ℝ)) : ℝ)) := by
    have phases : shift ⬝ᵥ (fun i => (k i : ℝ)) = (∑ i, c i * k i) / M - (∑ i, (k i : ℝ) * y i) / M := by
      rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [start, fineLaw_eq, root_formLaw_two 0 hS, phase, phases, amp, Pi.smul_apply, Complex.real_smul,
      Pi.zero_apply, sub_zero]
    push_cast
    simp only [Complex.exp_add, mul_sub, Complex.exp_sub, Complex.exp_neg, mul_div_assoc]
    ring
  have dual (w : ι → ℤ) : exp (-π * quad (fine M G)⁻¹ fun i => w i - shift i) = amp (coarse G) c (y + M • w) := by
    have scaled : (fun i => ((y + M • w) i : ℝ) - c i) = (M : ℝ) • fun i => (w i : ℝ) - shift i := by
      funext i
      simp [shift]
      field
    rw [amp, scaled, quad_smul_vec, Matrix.inv_smul_of_ne (by positivity), map_smul, map_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    field_simp
  have poisson := formMass_inv_poisson hS shift
  rw [formMass, gaussianSum, tsum_congr dual, ← per_eq_tsum] at poisson
  rw [fourierMatrix_per_apply M (summable_norm_start hG c).of_norm, tsum_congr term, tsum_mul_left, Pi.smul_apply,
    poisson, Complex.real_smul]
  push_cast
  rw [mul_assoc _ (_ : ℂ)⁻¹, mul_assoc _ (_ : ℂ)⁻¹, inv_mul_cancel_left₀ (mod_cast (sqrt_pos.2 hd).ne')]

/-- Step 3, for the unit vectors. -/
theorem fourierMatrix_normed_per_start (hG : G.PosDef) (c : ι → ℝ) :
    fourierMatrix M ι *ᵥ normed (per M (start M G c)) = normed fun j => ((per M (amp (coarse G) c) j : ℝ) : ℂ) := by
  obtain ⟨κ, hκ, e⟩ := fourierMatrix_per_start (M := M) hG c
  rw [← normed_smul (fun _ => (_ : ℝ)) hκ, ← e, normed, normed, mulVec_smul,
    knorm_mulVec_of_isometry _ (fourierMatrix_isometry M)]

omit [NeZero M] [DecidableEq ι] in
theorem start_zero : start M G 0 = squareRootState (fineLaw M G) := funext fun _ => by simp [start, phase]

omit [NeZero M] [DecidableEq ι] in
theorem hasSum_norm_start_sq (c : ι → ℝ) : HasSum (fun k => ‖start M G c k‖ ^ 2) 1 := by
  simpa only [norm_start, sq, modulus_mul_self] using (fineLaw M G).hasSum_real

end Periodic

/-! ## The circuit `𝒞`: the numbers `P(z)` and `δ_𝒞`, and its unitary form -/

open Crypto

/-- The basis state `|z⟩|t⟩`. -/
@[expose] def place {X A T N : Type} [Zero A] [Zero N] (z : X) (t : T) : Short X A T N := (((z, 0), t), 0)

/-- An addition to the first register. -/
@[expose] def Short.plus {X A T N : Type} [Add X] (r : Short X A T N) (x : X) : Short X A T N :=
  (((r.first + x, r.1.1.2), r.1.2), r.2)

/-- The mean of `1 - P` is at most `δ + Pr[A]` if `P ≥ 1 - δ` outside `A`. -/
theorem tsum_miss_le {α : Type} (μ : PMF α) {P : α → ℝ} (h0 : ∀ x, 0 ≤ P x) {δ : ℝ} (hδ : 0 ≤ δ) {A : Set α}
    (h : ∀ x ∉ A, 1 - δ ≤ P x) : ∑' x, (1 - P x) * μ.real x ≤ δ + μ.prob A := by
  by_cases hs : μ.HasEx fun x => 1 - P x
  · simpa only [PMF.expectation, mul_comm] using
      PMF.ex_le_add_pr (fun x => sub_le_self 1 (h0 x)) hδ (fun x _ hx => sub_le_comm.1 (h x hx)) hs
  · rw [tsum_eq_zero_of_not_summable (by simpa only [PMF.HasEx, mul_comm] using hs)]
    exact add_nonneg hδ (μ.pr_nonneg A)

section
variable {X Z : Type} [Fintype X] {pt : X → Z} (inj : pt.Injective) (ν : PMF Z)
include inj

variable {ν} in
/-- A mean under the distribution of the outcome of a measurement of the register. -/
theorem sum_root_comp_mul (supp : ν.support ⊆ Set.range pt) (f : Z → ℝ) :
    ∑ x, ‖squareRootState ν (pt x)‖ ^ 2 * f (pt x) = ν.expectation f := by
  simp only [norm_root_sq]
  rw [PMF.expectation, ← inj.tsum_eq fun z hz => supp fun e => hz (by simp [PMF.real, e]), tsum_fintype]

end

/-- The end of Step 2: `F ≠ 0`, and the inner product with `F/‖F‖` has real part at least
`(1 - δ' - δ) / ‖F‖ ≥ (1 - δ' - δ) (1 - δ/2) ≥ 1 - δ' - 3δ/2`. -/
private theorem le_re_braket_normed {S : Type} [Fintype S] {Υ F : S → ℂ} {δ δ' : ℝ} (hF : nsq F ≤ 1 + δ) (h0 : 0 ≤ δ)
    (h0' : 0 ≤ δ') (h1 : δ' + δ < 1) (h : 1 - δ' - δ ≤ (braket F Υ).re) :
    0 < knorm F ∧ 1 - δ' - 3 / 2 * δ ≤ (braket (normed F) Υ).re := by
  have pos : 0 < knorm F := (knorm_nonneg F).lt_of_ne' fun e => by
    have := re_dot_le F Υ
    rw [e, zero_mul] at this
    linarith! [le_abs_self (braket F Υ).re]
  have norm_le : knorm F ≤ √(1 + δ) := sqrt_le_sqrt hF
  have inv : 1 - δ / 2 ≤ (knorm F)⁻¹ := by
    have root_le : √(1 + δ) ≤ 1 + δ / 2 := sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    rw [inv_eq_one_div, le_div_iff₀ pos]
    nlinarith
  refine ⟨pos, ?_⟩
  calc 1 - δ' - 3 / 2 * δ ≤ (1 - δ / 2) * (1 - δ' - δ) := by nlinarith
    _ ≤ (knorm F)⁻¹ * (braket F Υ).re := mul_le_mul inv h (by linarith) (inv_nonneg.2 pos.le)
    _ = (braket (normed F) Υ).re := by
      rw [normed, ← Complex.coe_smul, braket_smul_left, Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} {R X W : Type}

/-- `P(z)`: the probability that the output of `𝒞` on the coset `z + Λ` is `z`. Here `K t` is the law of the content of
the output register, and the content `x` stands for the point `pt x`. -/
@[expose] noncomputable def success (pt : X → ι → ℤ) (K : (ι → ZMod M) → PMF (Option X)) (k : ι → ℤ) : ℝ :=
  (K (residueOf M k)).prob {o | o.map pt = some k}

/-- `δ_𝒞` -/
@[expose] noncomputable def miss (pt : X → ι → ℤ) (K : (ι → ZMod M) → PMF (Option X)) (G : Matrix ι ι ℝ) : ℝ :=
  ∑' k, (1 - success pt K k) * (fineLaw M G).real k

/-- The unitary circuit `V t`, started in the state `ω`, returns through `out t` an output with the distribution
`K t`. -/
structure Dilates {T Y : Type} [Fintype W] [DecidableEq W] [Nonempty W] (K : T → PMF Y) (V : T → Matrix W W ℂ)
    (ω : W → ℂ) (out : T → W → Y) : Prop where
  unit : nsq ω = 1
  unitary : ∀ t, IsUnitary (V t)
  law : ∀ t, K t = (born (V t *ᵥ ω)).map (out t)

theorem Dilates.pr_eq {T Y : Type} [Fintype W] [DecidableEq W] [Nonempty W] {K : T → PMF Y}
    {V : T → Matrix W W ℂ} {ω out} (h : Dilates K V ω out) (t : T) (S : Set Y) :
    (K t).prob S = weight (V t *ᵥ ω) (out t ⁻¹' S) := by
  rw [h.law, PMF.pr_map, pr_born ((nsq_mulVec_of_isometry _ (h.unitary t) _).trans h.unit)]

theorem Dilates.map {T Y Z : Type} [Fintype W] [DecidableEq W] [Nonempty W] {K : T → PMF Y}
    {V : T → Matrix W W ℂ} {ω out} (h : Dilates K V ω out) (f : T → Y → Z) :
    Dilates (fun t => (K t).map (f t)) V ω fun t w => f t (out t w) :=
  ⟨h.unit, h.unitary, fun t => (congrArg _ (h.law t)).trans (PMF.map_comp ..)⟩

/-- `μ` is the law of what `rd` reads after these steps: `B` prepares the registers, a unitary form of `K` is applied to
their part `τ`, its output updates them by `u`, its inverse is applied, and then `A`. -/
@[expose] def Erases {S T Y Z : Type} [Fintype R] [DecidableEq R] [Fintype S] [Nonempty S] (B : Matrix R Unit ℂ)
    (τ : R → T) (K : T → PMF Y) (u : R → Y → R) (A : Matrix S R ℂ) (rd : S → Z) (μ : PMF Z) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Nonempty W) (V : T → Matrix W W ℂ) (ω : W → ℂ) (out : _),
    Dilates K V ω out ∧ μ = (born (around A (fun r => V (τ r)) (fun r w => u r (out (τ r) w)) B *ᵥ
      tensorOfTwo (ket ()) ω)).map fun s => rd s.1

variable [NeZero M] [Fintype W] [DecidableEq W] [Nonempty W] {pt : X → ι → ℤ}
  {K : (ι → ZMod M) → PMF (Option X)} {V : (ι → ZMod M) → Matrix W W ℂ} {ω : W → ℂ}
  {out : (ι → ZMod M) → W → Option X}

/-! ## The unit vector `Υ`, in which the first register has the basis `|z⟩`, `z ∈ L` (Proposition B.2, Step 1) -/

section Ideal

variable (pt V ω out) (f : (ι → ℤ) → ℂ)

/-- The point that `Sub` subtracts: the content of the output register, or `0` if it is «none». -/
@[expose] def taken (q : (ι → ZMod M) × W) : ι → ℤ := ((out q.1 q.2).map pt).getD 0

/-- The coefficient of `|x⟩|t⟩|w⟩` in `∑ f(z) Sub 𝒞° |z⟩|z + Λ⟩|ω⟩`: it comes from `z = x + o`. -/
@[expose] noncomputable def subtracted (x : ι → ℤ) (q : (ι → ZMod M) × W) : ℂ :=
  if residueOf M (x + taken pt out q) = q.1 then f (x + taken pt out q) * (V q.1 *ᵥ ω) q.2 else 0

/-- `Υ = ∑ f(z) (𝒞°)⁻¹ Sub 𝒞° |z⟩|z + Λ⟩|ω⟩`. -/
@[expose] noncomputable def uncomputed (p : (ι → ℤ) × (ι → ZMod M) × W) : ℂ :=
  ((ctl V)ᴴ *ᵥ subtracted pt V ω out f p.1) p.2

variable {pt V ω out f}

theorem Dilates.sum_norm_sq {T Y : Type} {K : T → PMF Y} {V : T → Matrix W W ℂ} {out} (run : Dilates K V ω out)
    (t : T) :
    ∑ w, ‖(V t *ᵥ ω) w‖ ^ 2 = 1 := (nsq_mulVec_of_isometry _ (run.unitary t) ω).trans run.unit

/-- Step 1: `Υ` is a unit vector. -/
theorem Dilates.hasSum_uncomputed (run : Dilates K V ω out) (hf : HasSum (fun k => ‖f k‖ ^ 2) 1) :
    HasSum (fun p => ‖uncomputed pt V ω out f p‖ ^ 2) 1 := by
  have shifted (q) : HasSum (fun x => ‖subtracted pt V ω out f x q‖ ^ 2)
      (per M (fun k => ‖f k‖ ^ 2) q.1 * ‖(V q.1 *ᵥ ω) q.2‖ ^ 2) := by
    have onClass : HasSum ((residueOf M ⁻¹' {q.1}).indicator fun k => ‖f k‖ ^ 2) (per M (fun k => ‖f k‖ ^ 2) q.1) :=
      hasSum_subtype_iff_indicator.1 (hf.summable.subtype _).hasSum
    convert (Equiv.addRight (taken pt out q)).hasSum_iff.2 (onClass.mul_right (‖(V q.1 *ᵥ ω) q.2‖ ^ 2)) using 2 with x
    by_cases same : residueOf M (x + taken pt out q) = q.1 <;> simp [subtracted, same, mul_pow]
  have fiber (x) : ∑ q, ‖uncomputed pt V ω out f (x, q)‖ ^ 2 = ∑ q, ‖subtracted pt V ω out f x q‖ ^ 2 :=
    nsq_mulVec_of_isometry _ (isUnitary_ctl run.unitary).adj (subtracted pt V ω out f x)
  have total : HasSum (fun x => ∑ q, ‖uncomputed pt V ω out f (x, q)‖ ^ 2) 1 := by
    have sum := hasSum_sum fun q (_ : q ∈ Finset.univ) => shifted q
    rw [Fintype.sum_prod_type] at sum
    simp only [← Finset.mul_sum, run.sum_norm_sq, mul_one, sum_per M hf.summable, hf.tsum_eq] at sum
    simpa only [fiber] using sum
  have summable : Summable fun p => ‖uncomputed pt V ω out f p‖ ^ 2 :=
    (summable_prod_of_nonneg fun _ => sq_nonneg _).2
      ⟨fun _ => .of_finite, by simpa only [tsum_fintype] using total.summable⟩
  exact total.unique (summable.hasSum.prod_fiberwise fun _ => hasSum_fintype _) ▸ summable.hasSum

variable (pt K) in
/-- The number `a(z)` of Step 1: the probability that `z - o = 0`. -/
private noncomputable def kept (k : ι → ℤ) : ℝ := (K (residueOf M k)).prob {o | (o.map pt).getD 0 = k}

omit [NeZero M] [Fintype ι] [DecidableEq ι]

/-- Step 1: `a(z) = P(z)` for `z ≠ 0`. -/
private theorem kept_eq_success {k : ι → ℤ} (hk : k ≠ 0) : kept pt K k = success pt K k := by
  rw [kept, success]
  congr 1
  ext (_ | x) <;> simp [hk.symm]

/-- Step 1: `P(0) ≤ a(0)`. -/
private theorem success_zero_le_kept : success pt K 0 ≤ kept pt K 0 :=
  PMF.pr_mono _ fun o (ho : o.map pt = some 0) => show (o.map pt).getD 0 = 0 by rw [ho, Option.getD_some]

private theorem success_le_kept (k : ι → ℤ) : success pt K k ≤ kept pt K k := by
  obtain rfl | hk := eq_or_ne k 0
  exacts [success_zero_le_kept, (kept_eq_success hk).ge]

end Ideal

/-- Steps 1 and 2: the summand for `z` has the inner product `a(z) f(z)` with `|0⟩|z + Λ⟩|ω⟩`; so the inner product of
`|0⟩ ⊗ F ⊗ ω` with `Υ` is that of `F` with `∑ a(z) f(z) |z + Λ⟩`. -/
private theorem Dilates.braket_uncomputed (run : Dilates K V ω out) (f : (ι → ℤ) → ℂ) (F : (ι → ZMod M) → ℂ) :
    braket (tensorOfTwo F ω) ((ctl V)ᴴ *ᵥ subtracted pt V ω out f 0) =
      braket F (per M fun k => kept pt K k * f k) := by
  have each (t w) : HasSum
      (fun k : residueOf M ⁻¹' {t} => if taken pt out (t, w) = k then (‖(V t *ᵥ ω) w‖ ^ 2 : ℝ) * f k else 0)
      (star ((V t *ᵥ ω) w) * subtracted pt V ω out f 0 (t, w)) := by
    by_cases same : residueOf M (taken pt out (t, w)) = t
    · convert hasSum_single (⟨_, same⟩ : residueOf M ⁻¹' {t}) fun k ne => ?_ using 1
      · simp only [subtracted, zero_add, same, ite_true]
        rw [Complex.ofReal_pow, ← Complex.conj_mul', Complex.star_def]
        ring
      · exact ite_eq_right fun e => ne (Subtype.ext e.symm)
    · have never (k : residueOf M ⁻¹' {t}) : taken pt out (t, w) ≠ k := fun e => same (e ▸ k.2)
      simp [never, subtracted, same]
  have summand (t) : ∑ w, star ((V t *ᵥ ω) w) * subtracted pt V ω out f 0 (t, w) =
      per M (fun k => kept pt K k * f k) t := by
    rw [← (hasSum_sum fun w (_ : w ∈ Finset.univ) => each t w).tsum_eq]
    refine tsum_congr fun ⟨k, (hk : residueOf M k = t)⟩ => ?_
    simp [kept, hk, run.pr_eq, weight, Finset.sum_filter, Finset.sum_mul, taken, apply_ite]
  rw [braket_mulVec, conjTranspose_conjTranspose, ctl_mulVec_tensorOfTwo, braket, braket, dotProduct, dotProduct,
    Fintype.sum_prod_type]
  simp only [← summand, Finset.mul_sum, Pi.star_apply, star_mul', mul_assoc]

/-! ## The registers of the circuit -/

variable {A : Type} [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X] [AddGroup X] [Fintype A] [DecidableEq A]
  [Zero A]

/-- The registers: `place (z, a) t` is the basis state `|z⟩|t⟩` with the ancillas of operation 1 in the state `a`, `τ`
reads the second register, and `sub` subtracts the output. -/
structure Subtracts (place : X × A → (ι → ZMod M) → R) (τ : R → ι → ZMod M) (out : (ι → ZMod M) → W → Option X)
    (sub : R → W → R) : Prop where
  place_inj : place.Injective2
  read_place : ∀ p t, τ (place p t) = t
  sub_inj : ∀ w, (sub · w).Injective
  sub_place : ∀ z a t w, sub (place (z, a) t) w = place (z - (out t w).getD 0, a) t

variable {place : X × A → (ι → ZMod M) → R} {τ : R → ι → ZMod M} {sub : R → W → R}

variable (pt place) in
/-- The distance of the state `ψ` of the circuit from a vector `Φ` in which the first register has the basis `|z⟩`,
`z ∈ L`. -/
noncomputable abbrev gapOn (ψ : R × W → ℂ) (Φ : (ι → ℤ) × (ι → ZMod M) × W → ℂ) : ℝ :=
  gap (fun y : X × (ι → ZMod M) × W => (place (y.1, 0) y.2.1, y.2.2)) (Prod.map pt id) ψ Φ

omit [Fintype ι] [DecidableEq ι] [NeZero M] [Fintype W] [DecidableEq W] [Nonempty W] [Fintype R] [DecidableEq R]
  [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] in
private theorem Subtracts.blank_injective (h : Subtracts place τ out sub) :
    (fun y : X × (ι → ZMod M) × W => (place (y.1, 0) y.2.1, y.2.2)).Injective := fun _ _ e => by
  simpa [h.place_inj.eq_iff, Prod.ext_iff, and_assoc] using e

/-- Step 1: if the first register represents the differences `z - o` on the support of the state `φ` of operation 1,
then operations 2 and 3 end as far from `Υ` as `φ` is from `f`. -/
theorem Subtracts.gapOn_erase (h : Subtracts place τ out sub) (run : Dilates K V ω out) (inj : pt.Injective)
    {f : (ι → ℤ) → ℂ} (hf : HasSum (fun k => ‖f k‖ ^ 2) 1) {φ : X × A → ℂ}
    (represents : ∀ z, φ (z, 0) ≠ 0 → ∀ t w, pt (z - (out t w).getD 0) = pt z - taken pt out (t, w)) :
    gapOn pt place
      (erase (fun r => V (τ r)) sub *ᵥ tensorOfTwo (funMatrix (fun p => place p (residueOf M (pt p.1))) *ᵥ φ) ω)
      (uncomputed pt V ω out f) = gap (·, 0) pt φ f := by
  have loads : (fun p => place p (residueOf M (pt p.1))).Injective := fun _ _ e => (h.place_inj e).1
  let moved (u : (X × A) × W) : R × W :=
    (place (u.1.1 - (out (residueOf M (pt u.1.1)) u.2).getD 0, u.1.2) (residueOf M (pt u.1.1)), u.2)
  let called (u : (X × A) × W) : ℂ := φ u.1 * (V (residueOf M (pt u.1.1)) *ᵥ ω) u.2
  have middle : funMatrix (fun p => (sub p.1 p.2, p.2)) *ᵥ ctl (fun r => V (τ r)) *ᵥ
      tensorOfTwo (funMatrix (fun p => place p (residueOf M (pt p.1))) *ᵥ φ) ω = funMatrix moved *ᵥ called := by
    have call : ctl (fun r => V (τ r)) *ᵥ tensorOfTwo (funMatrix (fun p => place p (residueOf M (pt p.1))) *ᵥ φ) ω =
        funMatrix (fun u => (place u.1 (residueOf M (pt u.1.1)), u.2)) *ᵥ called := by
      rw [ctl_mulVec_tensorOfTwo]
      funext ⟨r, w⟩
      by_cases loaded : ∃ p, r = place p (residueOf M (pt p.1))
      · obtain ⟨p, rfl⟩ := loaded
        rw [funMatrix_mulVec_apply loads, h.read_place]
        exact (funMatrix_mulVec_apply (loads.prodMap Function.injective_id) called (p, w)).symm
      · rw [funMatrix_mulVec_of_ne fun p e => loaded ⟨p, e⟩,
          funMatrix_mulVec_of_ne fun u e => loaded ⟨u.1, congrArg Prod.fst e⟩, zero_mul]
    rw [call, mulVec_mulVec, funMatrix_mul]
    exact congrArg (funMatrix · *ᵥ called) (funext fun u => Prod.ext (h.sub_place ..) rfl)
  have slice (ψ : R × W → ℂ) (x) : (fun q : (ι → ZMod M) × W =>
      ((ctl fun r => V (τ r))ᴴ *ᵥ ψ) (place (x, 0) q.1, q.2)) = (ctl V)ᴴ *ᵥ fun q => ψ (place (x, 0) q.1, q.2) := by
    simp only [ctl_conjTranspose, ctl_mulVec, h.read_place]
  have term (z w) :
      φ (z, 0) * star (subtracted pt V ω out f (pt (z - (out (residueOf M (pt z)) w).getD 0)) (residueOf M (pt z), w)) =
      φ (z, 0) * star (f (pt z) * (V (residueOf M (pt z)) *ᵥ ω) w) := by
    by_cases zero : φ (z, 0) = 0
    · simp [zero]
    · simp [subtracted, represents z zero]
  rw [← sq_eq_sq₀ gap_nonneg gap_nonneg, gap_sq h.blank_injective (inj.prodMap Function.injective_id)
    (run.hasSum_uncomputed hf), gap_sq (Prod.mk_left_injective _) inj hf,
    nsq_mulVec_of_isometry _ (isUnitary_erase (fun _ => run.unitary _) h.sub_inj), nsq_tensorOfTwo, run.unit, mul_one,
    nsq_mulVec_of_isometry _ (funMatrix_isometry loads), erase, ← mulVec_mulVec, ← mulVec_mulVec, middle]
  congr 3
  calc _ = ∑ x, braket ((ctl V)ᴴ *ᵥ subtracted pt V ω out f (pt x))
        ((ctl V)ᴴ *ᵥ fun q => (funMatrix moved *ᵥ called) (place (x, 0) q.1, q.2)) := by
        rw [dotProduct, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun x _ => slice _ x ▸ rfl
    _ = ∑ x, ∑ q, ∑ u, if (place (x, 0) q.1, q.2) = moved u then
          called u * star (subtracted pt V ω out f (pt x) q) else 0 := by
        simp only [braket_unitary (isUnitary_ctl run.unitary).adj]
        simp [braket, dotProduct, mulVec, funMatrix_apply, Finset.mul_sum, mul_comm]
    _ = ∑ z, ∑ w, (V (residueOf M (pt z)) *ᵥ ω) w * (φ (z, 0) *
          star (subtracted pt V ω out f (pt (z - (out (residueOf M (pt z)) w).getD 0)) (residueOf M (pt z), w))) := by
        rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
        simp [moved, called, h.place_inj.eq_iff, Prod.ext_iff, Fintype.sum_prod_type, ite_and, mul_left_comm, mul_assoc]
    _ = _ := by
        refine Finset.sum_congr rfl fun z _ => ?_
        have unit : ∑ w, (V (residueOf M (pt z)) *ᵥ ω) w * star ((V (residueOf M (pt z)) *ᵥ ω) w) = 1 := by
          simpa [Complex.mul_conj'] using congrArg Complex.ofReal (run.sum_norm_sq (residueOf M (pt z)))
        simp only [term, star_mul', mul_left_comm ((V _ *ᵥ ω) _), ← Finset.mul_sum, unit]
        simp [mul_comm]

omit [Fintype A] [DecidableEq A] in
/-- Step 2: the distance between the unit vectors `|0⟩ ⊗ F/‖F‖ ⊗ ω` and `Υ` is at most `(2 δ_𝒞 + 3 δ_Λ)^(1/2)`. -/
theorem Subtracts.gapOn_normed_le (h : Subtracts place τ out sub) (run : Dilates K V ω out) (inj : pt.Injective)
    (zero : pt 0 = 0) {G : Matrix ι ι ℝ} (hG : G.PosDef) (c : ι → ℝ) (hΛ : formMass G 0 - 1 ≤ 1 / 3)
    (hC : miss pt K G ≤ 1 / 2) : nsq (normed (per M (start M G c))) = 1 ∧
      gapOn pt place (tensorOfTwo (funMatrix (place (0, 0)) *ᵥ normed (per M (start M G c))) ω)
        (uncomputed pt V ω out (start M G c)) ≤ √(2 * miss pt K G + 3 * (formMass G 0 - 1)) := by
  set F := per M (start M G c)
  have success_nonneg (k) : 0 ≤ success pt K k := PMF.pr_nonneg ..
  have success_le (k) : success pt K k ≤ 1 := PMF.pr_le_one ..
  have kept_nonneg (k) : 0 ≤ kept pt K k := PMF.pr_nonneg ..
  have kept_le (k) : kept pt K k ≤ 1 := PMF.pr_le_one ..
  have fewer : ∑' k, (1 - kept pt K k) * (fineLaw M G).real k ≤ miss pt K G :=
    (summable_miss _ kept_nonneg kept_le).tsum_le_tsum (fun k => by gcongr; exact success_le_kept k)
      (summable_miss _ success_nonneg success_le)
  have inner : 1 - miss pt K G - (formMass G 0 - 1) ≤ (braket F (per M fun k => kept pt K k * start M G c k)).re := by
    linarith [le_re_braket_per (M := M) hG c kept_nonneg kept_le]
  have norm_le : nsq F ≤ 1 + (formMass G 0 - 1) := (nsq_per_start_le hG c).trans_eq (add_sub_cancel ..).symm
  have miss_nonneg : 0 ≤ miss pt K G :=
    tsum_nonneg fun k => mul_nonneg (sub_nonneg.2 (success_le k)) (PMF.real_nonneg ..)
  obtain ⟨pos, large⟩ := le_re_braket_normed norm_le (sub_nonneg.2 (one_le_formMass hG)) miss_nonneg (by linarith) inner
  have blank : Function.Injective (place (0, 0)) := fun _ _ e => (h.place_inj e).2
  have first (x t) : (funMatrix (place (0, 0)) *ᵥ normed F) (place (x, 0) t) = if x = 0 then normed F t else 0 := by
    split
    next e => exact e ▸ funMatrix_mulVec_apply blank ..
    next ne => exact funMatrix_mulVec_of_ne (fun _ e => ne (congrArg Prod.fst (h.place_inj e).1)) _
  refine ⟨nsq_normed pos, le_sqrt_of_sq_le ?_⟩
  rw [gap_sq h.blank_injective (inj.prodMap Function.injective_id) (run.hasSum_uncomputed (hasSum_norm_start_sq c)),
    nsq_tensorOfTwo, run.unit, nsq_mulVec_of_isometry _ (funMatrix_isometry blank), nsq_normed pos]
  have only_zero : star (uncomputed pt V ω out (start M G c) ∘ Prod.map pt id) ⬝ᵥ
      (tensorOfTwo (funMatrix (place (0, 0)) *ᵥ normed F) ω ∘ fun y : X × (ι → ZMod M) × W =>
        (place (y.1, 0) y.2.1, y.2.2)) =
      star (braket (tensorOfTwo (normed F) ω) ((ctl V)ᴴ *ᵥ subtracted pt V ω out (start M G c) 0)) := by
    simp [braket, dotProduct, Fintype.sum_prod_type (α₁ := X), tensorOfTwo_apply, first, uncomputed, zero, mul_comm]
  rw [only_zero, run.braket_uncomputed, Complex.star_def, Complex.conj_re]
  linarith

omit [Fintype A] [DecidableEq A] [DecidableEq X] [AddGroup X] [Nonempty W] in
/-- Two states of the circuit are compared through `Φ`. -/
theorem knorm_sub_le_gapOn (ψ ψ' : R × W → ℂ) (Φ : (ι → ℤ) × (ι → ZMod M) × W → ℂ) :
    knorm (ψ - ψ') ≤ gapOn pt place ψ Φ + gapOn pt place ψ' Φ :=
  (knorm_sub_le _ _ _).trans (add_le_add knorm_le_gap (by rw [← knorm_neg, neg_sub]; exact knorm_le_gap))

end QL.Regev
