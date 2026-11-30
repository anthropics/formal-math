/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Invert.Methods
public import QL.Run.Inside.Det
public import QLStatement.P03.PartTwo
public import QL.Crypto.Lwe.Gadget
import QL.P03.Invert.Relations
import QL.Algo.Lattice.Data.Basis
import QL.Lattice.Lwe.Torus
public import QLStatement.P03.Lemmas.Two
public import QL.Prob.Uniform.Matrix
import QL.Num.Logs.Basic
public import QL.LinAlg.Euclid.Norm

/-! # Paper 3, Theorem C: the inversion algorithm and its analysis -/

public section

namespace QL.P03

open QL.Common Matrix Real MeasureTheory ProbabilityTheory

variable {N k q p : ℕ} {α γ ε : ℝ}

/-! ## The algorithm -/

section
variable [Methods] (A : Matrix (Fin N) (Fin k) (ZMod q)) (b : RatVector N) (z : Family N)

theorem inverted_eq : inverted A b z = (solveTask N k q).run (A, rightSide q b ((of z)⁻¹ *ᵥ residues b z)) :=
  Alg.Out.value_eq (by simp [invert])

variable {S : Interface} {A b z}

theorem dist_invert {L : Laws S} : (invert A b z).Dist L (.pure (inverted A b z)) := inverted_eq A b z ▸ Alg.Law.pure _

theorem asks_invert {ans : AllowedAnswers S} {ok} : (invert A b z).Asks ans ok :=
  .bind .step fun _ _ => .bind .step fun _ _ => .bind .step fun _ _ => .step

end

section
variable [NeZero q] {A : Matrix (Fin N) (Fin k) (ZMod q)} {s : Fin k → ZMod q} {b e' : RatVector N}

/-- `⟨z, Aᵀ s⟩ ∈ q ℤ` for `z ∈ Λ^⊥(A)`, hence `⟨z, b⟩ ≡ ⟨z, e'⟩ (mod 1)`. -/
private theorem exists_dotProduct_eq {z : RatVector N} (mem : toSpace z ∈ kernelLattice Aᵀ) {m : Fin N → ℤ}
    (hb : ∀ i, b i = fracVec (A *ᵥ s) i + e' i + m i) : ∃ c : ℤ, z ⬝ᵥ b = z ⬝ᵥ e' + c := by
  have q_ne : (q : ℚ) ≠ 0 := NeZero.ne _
  obtain ⟨y, relation, coords⟩ := mem_qperp.1 mem
  have z_eq (i) : z i = y i := Rat.cast_injective (α := ℝ) (by simpa using coords i)
  have vanishes : (fun i => (y i : ZMod q)) ⬝ᵥ A *ᵥ s = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, relation, zero_dotProduct]
  obtain ⟨c, hc⟩ : (q : ℤ) ∣ y ⬝ᵥ fun i => (((A *ᵥ s) i).val : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 (by simpa [dotProduct] using vanishes)
  have c_eq : (c : ℚ) = ∑ i, y i * fracVec (A *ᵥ s) i := by
    refine mul_left_cancel₀ q_ne ?_
    rw [← Int.cast_natCast, ← Int.cast_mul, ← hc]
    simp [dotProduct, fracVec, Finset.mul_sum, mul_left_comm, mul_div_cancel₀ _ q_ne]
  refine ⟨c + y ⬝ᵥ m, ?_⟩
  simp [dotProduct, hb, c_eq, z_eq, mul_add, Finset.sum_add_distrib]
  ring

/-- If all `|⟨zⱼ, e'⟩|` are less than `1/2`, the algorithm finds the secret. -/
theorem inverted_eq_secret [Methods] {z : Fin N → RatVector N} (inj : Function.Injective A.mulVec)
    (mem : ∀ j, toSpace (z j) ∈ kernelLattice Aᵀ) (indep : LinearIndependent ℚ z)
    (hb : ∀ i, ∃ m : ℤ, b i = fracVec (A *ᵥ s) i + e' i + m) (small : ∀ j, |z j ⬝ᵥ e'| < 1 / 2) :
    inverted A b z = s := by
  have q_ne : (q : ℚ) ≠ 0 := NeZero.ne _
  choose m hm using hb
  have representative : residues b z = of z *ᵥ e' := funext fun j => by
    obtain ⟨c, hc⟩ := exists_dotProduct_eq (mem j) hm
    have round_zero : round (z j ⬝ᵥ e') = 0 :=
      round_eq_zero_iff.2 ⟨(abs_lt.1 (small j)).1.le, (abs_lt.1 (small j)).2⟩
    change z j ⬝ᵥ b - round (z j ⬝ᵥ b) = z j ⬝ᵥ e'
    rw [hc, round_add_intCast, round_zero]
    simp
  have nonsingular : IsUnit (of z).det := (isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 indep)
  have numerator (i) : (q * (b i - e' i)).num = ((A *ᵥ s) i).val + q * m i := by
    rw [← Rat.num_intCast (_ + _)]
    congr 1
    simp [hm, fracVec, mul_add, mul_div_cancel₀ _ q_ne, add_right_comm _ (e' i)]
  have image : A *ᵥ s = rightSide q b e' := funext fun i => by simp [rightSide, numerator]
  simp only [inverted_eq, representative, mulVec_mulVec, nonsing_inv_mul _ nonsingular, one_mulVec]
  exact inj (Eq.trans (Search.Method.spec (A := solveTask N k q) (A, _) ⟨s, image⟩) image.symm)

end

/-! ## The errors -/

/-- The law of the integers `⌊2^p (cᵢ + eᵢ)⌋` for independent errors `eᵢ ∼ ν_α`. -/
@[expose] noncomputable def truncLaw (p : ℕ) (α : ℝ) (c : RatVector N) : PMF (Fin N → ℤ) :=
  .pi fun i => floorLaw (2 ^ p * α) (2 ^ p * c i)

/-- `e' = e - u`, the error minus the error of the truncation. -/
@[expose] def truncErr (p : ℕ) (c : RatVector N) (n : Fin N → ℤ) : RatVector N := fun i => n i / 2 ^ p - c i

/-- The integers `⌊2^p (cᵢ + eᵢ)⌋`. -/
@[expose]
noncomputable def truncInt (p : ℕ) (c : RatVector N) (e : Fin N → ℝ) : Fin N → ℤ := fun i => ⌊2 ^ p * (c i + e i : ℝ)⌋

theorem measurable_truncInt (c : RatVector N) : Measurable (truncInt p c) := .of_eval fun _ => .floor (by fun_prop)

theorem toMeasure_truncLaw (c : RatVector N) :
    (truncLaw p α c).toMeasure = (Measure.pi fun _ => realGaussian α).map (truncInt p c) := by
  unfold truncInt
  simp only [truncLaw, toMeasure_pi_floorLaw_mul (fun _ => 2 ^ p) fun _ => α, mul_add]

/-- The truncated numbers are `c + e - u` modulo one. -/
theorem fracVec_cast (c : RatVector N) (n : Fin N → ℤ) (i) :
    ∃ m : ℤ, fracVec (fun i => (n i : ZMod (2 ^ p))) i = c i + truncErr p c n i + m := by
  have residue : ((n i : ZMod (2 ^ p)).val : ℤ) = n i - 2 ^ p * (n i / 2 ^ p) := by
    rw [ZMod.val_intCast, Int.emod_def]
    simp
  refine ⟨-(n i / 2 ^ p), ?_⟩
  rw [fracVec, ← Int.cast_natCast, residue, truncErr]
  push_cast
  field

/-- `|⟨z, u⟩| ≤ ‖z‖ √N 2^(-p)` for the error `u ∈ [0, 2^(-p))^N` of the truncation. -/
private theorem abs_sub_truncErr_le (z c : RatVector N) (e : Fin N → ℝ) :
    |∑ i, z i * e i - (z ⬝ᵥ truncErr p c (truncInt p c e) : ℚ)| ≤ ‖toSpace z‖ * √N / 2 ^ p := by
  let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i => Int.fract (2 ^ p * (c i + e i : ℝ)) / 2 ^ p
  have norm_le : ‖u‖ ≤ √N * (1 / 2 ^ p) := by
    refine (PiLp.norm_le_sqrt_card_mul (c := 1 / 2 ^ p) (by positivity) fun i => ?_).trans_eq (by simp)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Int.fract_nonneg _), abs_of_pos (by positivity)]
    gcongr
    exact (Int.fract_lt_one _).le
  have inner_eq : ∑ i, z i * e i - (z ⬝ᵥ truncErr p c (truncInt p c e) : ℚ) = inner ℝ u (toSpace z) := by
    simp only [dotProduct, truncErr, truncInt, PiLp.inner_apply, u]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, conj_trivial, castPoint_apply, eq_ratCast, Int.fract]
    field
  calc _ ≤ ‖u‖ * ‖toSpace z‖ := inner_eq ▸ abs_real_inner_le_norm ..
    _ ≤ √N * (1 / 2 ^ p) * ‖toSpace z‖ := by gcongr
    _ = _ := by ring

/-- `⟨z, e⟩` is Gaussian of width `α ‖z‖`. -/
private theorem map_sum_realGaussian (hα : 0 < α) (z : RatVector N) :
    (Measure.pi fun _ => realGaussian α).map (fun e : Fin N → ℝ => ∑ i, z i * e i) =
      realGaussian (α * ‖toSpace z‖) := by
  rw [realGaussian_pi_map_sum, norm_pt_two, ← sqrt_sq hα.le, ← sqrt_mul (sq_nonneg α), sqrt_sq hα.le]
  simp only [dotProduct, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
  congr 3 with i
  ring

theorem pr_wrap_le (hα : 0 < α) {z : RatVector N} (hz : z ≠ 0) (c : RatVector N)
    (hu : ‖toSpace z‖ * √N / 2 ^ p ≤ 0.005) :
    (truncLaw p α c).prob {n | 1 / 2 ≤ |z ⬝ᵥ truncErr p c n|} ≤
      2 * exp (-π * (0.495 / (α * ‖toSpace z‖)) ^ 2) := by
  have width_pos : 0 < α * ‖toSpace z‖ := mul_pos hα (norm_pos_iff.2 (by simpa using hz))
  refine le_trans ?_ (realGaussian_abs_tail width_pos (by positivity))
  rw [← PMF.real_toMeasure _ .of_discrete, toMeasure_truncLaw, div_mul_cancel₀ _ width_pos.ne',
    ← map_sum_realGaussian hα, map_measureReal_apply (measurable_truncInt c) .of_discrete,
    map_measureReal_apply (by fun_prop) (measurableSet_le (by fun_prop) (by fun_prop))]
  refine measureReal_mono fun e (wraps : 1 / 2 ≤ |z ⬝ᵥ truncErr p c (truncInt p c e)|) => ?_
  have wraps_real : (1 / 2 : ℝ) ≤ |((z ⬝ᵥ truncErr p c (truncInt p c e) : ℚ) : ℝ)| := by
    simpa using (Rat.cast_le (K := ℝ)).2 wraps
  have close := (abs_abs_sub_abs_le_abs_sub ..).trans ((abs_sub_truncErr_le z c e).trans hu)
  change 0.495 ≤ |∑ i, z i * e i|
  linarith [(abs_le.1 close).1]

/-! ## The analysis -/

namespace InvertRange

variable (H : InvertRange (2 ^ 8) N k q p α γ ε)
include H

@[sign] theorem rate_pos : 0 < α := H.reals.1

@[sign] theorem one_le_factor : 1 ≤ γ := H.reals.2.1

theorem error_mem : 0 < ε ∧ ε < 1 := H.reals.2.2

@[sign] theorem le_rank : (256 : ℝ) ≤ N := by linarith [H.rank]

theorem two_pow_le : 2 ^ 8 * N / α ≤ 2 ^ p := (logb_le_iff_le_two_pow (by positivity)).1 H.digits

private theorem le_div_error : 256 ≤ N / ε := by logs [H.le_rank, H.error_mem]

private theorem one_le_log : 1 ≤ log (2 * N / ε) := by logs [H.le_div_error, H.error_mem.1]

/-- `1/α ≥ 24 γ √(N ln (2N/ε)) q^(k/N)`, as `ln (2N/ε) ≤ 2 ln (N/ε)`. -/
private theorem noise_le : 24 * γ * √(N * log (2 * N / ε)) * q ^ (k / N : ℝ) ≤ 1 / α := by
  have log_le : log (2 * N / ε) ≤ 2 * log (N / ε) := by logs [H.le_div_error, H.error_mem.1]
  exact le_trans (by logs [H.one_le_log]) H.noise

variable {A : Matrix (Fin k) (Fin N) (ZMod q)} {z : Fin N → RatVector N}

/-- `α ‖zⱼ‖ ≤ (20/24) (ln (2N/ε))^(-1/2)` -/
private theorem width_le (hA : Generic A) (hz : IsSIVP γ (kernelLattice A) z) (j) :
    α * ‖toSpace (z j)‖ * √(log (2 * N / ε)) ≤ 20 / 24 := by
  calc _ ≤ α * (γ * (20 * √N * q ^ (k / N : ℝ))) * √(log (2 * N / ε)) := by grw [hz.2 j, hA.short]
    _ ≤ 20 / 24 := by logs [H.noise_le, H.one_le_log, H.modulus.1]

/-- One `|⟨zⱼ, e'⟩|` is at least `1/2` with probability at most `ε/N`. -/
private theorem pr_wrap_one {w : RatVector N} (hw : w ≠ 0)
    (short : α * ‖toSpace w‖ * √(log (2 * N / ε)) ≤ 20 / 24) (c : RatVector N) :
    (truncLaw p α c).prob {n | 1 / 2 ≤ |w ⬝ᵥ truncErr p c n|} ≤ ε / N := by
  have α_pos := H.rate_pos
  have ε_pos := H.error_mem.1
  have norm_pos : 0 < ‖toSpace w‖ := norm_pos_iff.2 (by simpa using hw)
  have digits : 200 * N / α ≤ 2 ^ p := le_trans (by gcongr; norm_num) H.two_pow_le
  have truncation : ‖toSpace w‖ * √N / 2 ^ p ≤ 0.005 := by logs [H.one_le_log, H.le_rank]
  have constant : 1 ≤ π * 0.495 ^ 2 * (24 / 20) ^ 2 := by linarith [pi_gt_three]
  have exponent : log (2 * N / ε) ≤ π * (0.495 / (α * ‖toSpace w‖)) ^ 2 :=
    calc log (2 * N / ε) ≤ π * 0.495 ^ 2 * (24 / 20) ^ 2 * log (2 * N / ε) :=
          le_mul_of_one_le_left (by linarith [H.one_le_log]) constant
      _ ≤ _ := by logs [H.one_le_log]
  calc _ ≤ 2 * exp (-π * (0.495 / (α * ‖toSpace w‖)) ^ 2) := pr_wrap_le α_pos hw c truncation
    _ ≤ ε / N := by logs [H.le_rank]

/-- For `A` as in Lemma 19.1 and a solution `z`, some `|⟨zⱼ, e'⟩|` is at least `1/2` with probability at most `ε`. -/
theorem pr_wrap (hA : Generic A) (hz : IsSIVP γ (kernelLattice A) z) (c : RatVector N) :
    (truncLaw p α c).prob {n | ∃ j, 1 / 2 ≤ |z j ⬝ᵥ truncErr p c n|} ≤ ε := by
  have N_pos : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num) H.le_rank
  calc _ ≤ ∑ j, (truncLaw p α c).prob {n | 1 / 2 ≤ |z j ⬝ᵥ truncErr p c n|} := PMF.pr_le_sum_of_subset _ fun _ h => h
    _ ≤ ∑ _ : Fin N, ε / N := Finset.sum_le_sum fun j _ => H.pr_wrap_one (hz.1.2.ne_zero j) (H.width_le hA hz j) c
    _ = ε := by simp [mul_div_cancel₀ _ N_pos.ne']

variable [NeZero q]

/-- The conclusion of Lemma 19.1 fails with probability at most `2^(2 - N/4) ≤ 2^(-N/8)`. -/
private theorem le_pr_generic :
    1 - 2 ^ (-N / 8 : ℝ) ≤ (uniformLaw (Matrix (Fin N) (Fin k) (ZMod q))).prob {A | Generic Aᵀ} := by
  have le_rank := H.le_rank
  calc 1 - 2 ^ (-N / 8 : ℝ) ≤ (1 : ℝ) - 2 ^ (2 - N / 4 : ℝ) := sub_le_sub_left (by logs) 1
    _ ≤ (uniformLaw (Matrix (Fin k) (Fin N) (ZMod q))).prob {A | Generic A} :=
        relations (mod_cast (by linarith : (16 : ℝ) ≤ N)) H.dim.1 H.dim.2 H.modulus.2.1 H.modulus.2.2
    _ = _ := by rw [← uniformLaw_map_transpose, PMF.pr_map]; rfl

/-- The analysis of Theorem C, for numbers `b` with the errors `e - u` of truncated samples with any centers `c`. -/
theorem le_pr_inverted [Methods] (s : Fin k → ZMod q) (c : Matrix (Fin N) (Fin k) (ZMod q) → RatVector N)
    (b : Matrix (Fin N) (Fin k) (ZMod q) → (Fin N → ℤ) → RatVector N)
    (hb : ∀ A n i, ∃ m : ℤ, b A n i = fracVec (A *ᵥ s) i + truncErr p (c A) n i + m)
    (Z : Matrix (Fin k) (Fin N) (ZMod q) → PMF (Fin N → RatVector N))
    (hZ : ∀ A, ∀ z ∈ (Z A).support, IsSIVP γ (kernelLattice A) z) :
    1 - (ε + 2 ^ (-N / 8 : ℝ)) ≤
      ((uniformLaw _).bind fun A => (truncLaw p α (c A)).bind fun n => (Z Aᵀ).map (inverted A (b A n))).prob
        {o | o = s} := by
  refine le_trans (by linarith [H.le_pr_generic])
    (PMF.le_pr_bind (S := {A | Generic Aᵀ}) _ _ H.error_mem.1.le fun A generic => ?_)
  simp only [← PMF.bind_pure_comp, Function.comp_def]
  rw [PMF.bind_comm]
  refine PMF.le_pr_bind_of_forall fun z hz => ?_
  have solution : IsSIVP γ (kernelLattice Aᵀ) z := hZ _ z hz
  calc 1 - ε ≤ (truncLaw p α (c A)).prob {n | ∃ j, 1 / 2 ≤ |z j ⬝ᵥ truncErr p (c A) n|}ᶜ := by
        grw [PMF.pr_compl, H.pr_wrap generic solution]
    _ ≤ (truncLaw p α (c A)).prob {n | inverted A (b A n) z = s} := PMF.pr_mono _ fun n small =>
        inverted_eq_secret generic.inj solution.1.1 solution.1.2 (hb A n) (by simpa using small)
    _ = _ := (PMF.pr_map _ (fun n => inverted A (b A n) z) {s}).symm

end InvertRange

variable [NeZero q]

theorem lweTorusAt_eq (α : ℝ) (s : Fin k → ZMod q) : lweTorusAt N q p α s =
    (uniformLaw _).bind fun A => (truncLaw p α (fracVec (A *ᵥ s))).map fun n => (A, fun i => (n i : ZMod (2 ^ p))) := by
  simp only [lweTorusAt_eq_bind, truncLaw, fracVec, Rat.cast_div, Rat.cast_natCast]

/-- What Theorem C says of the text `invert`, for the constant `C`. -/
structure Inversion (C : ℝ) : Prop where
  time {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {N k q : Γ.ι → ℕ}
    {A : ∀ i, Matrix (Fin (N i)) (Fin (k i)) (ZMod (q i))} {b : ∀ i, RatVector (N i)} {z : ∀ i, Family (N i)} :
    PolyEnum Γ (fun i => Fin (k i)) → Poly Γ q → Poly Γ A → Poly Γ b → Poly Γ z →
      Brisk Γ ans fun i => invert (A i) (b i) (z i)
  finds {N k q p : ℕ} [NeZero q] {α γ ε : ℝ} : InvertRange C N k q p α γ ε → ∀ (s : Fin k → ZMod q)
    (Z : Matrix (Fin k) (Fin N) (ZMod q) → PMF (Family N)), (∀ A, ∀ z ∈ (Z A).support, IsSIVP γ (kernelLattice A) z) →
      1 - (ε + 2 ^ (-N / 8 : ℝ)) ≤
        ((lweTorusAt N q p α s).bind fun x => (Z x.1ᵀ).map (inverted x.1 (fracVec x.2))).prob {o | o = s}

/-- P03 Theorem C, with `C = 2^8`. -/
theorem inversion : Inversion (2 ^ 8) where
  time hk hq hA hb hz := by
    have rows := hb.enum_of_fun
    poly [invert, residues, rightSide]
  finds H s Z hZ := by
    simpa [lweTorusAt_eq, PMF.bind_map, Function.comp_def] using
      H.le_pr_inverted s (fun A => fracVec (A *ᵥ s)) _ (fun A n => fracVec_cast _ n) Z hZ

/-- Theorem C holds for all methods of linear algebra. -/
theorem InvertRange.le_pr_inversion (H : InvertRange (2 ^ 8) N k q p α γ ε) (M : Invert.LinearAlgebra)
    (s : Fin k → ZMod q) (Z : Matrix (Fin k) (Fin N) (ZMod q) → PMF (Family N))
    (hZ : ∀ A, ∀ z ∈ (Z A).support, IsSIVP γ (kernelLattice A) z) : 1 - (ε + 2 ^ (-N / 8 : ℝ)) ≤
      ((lweTorusAt N q p α s).bind fun x => (Z x.1ᵀ).map (M.inversion x)).prob {o | o = s} := by
  let _ : Methods := { (inferInstance : Methods) with toLinearAlgebra := M }
  have same (x : Samples (ZMod q) (ZMod (2 ^ p)) N k) : M.inversion x = inverted x.1 (fracVec x.2) :=
    funext fun z => (inverted_eq ..).symm
  simpa [same, lweTorusAt_eq, PMF.bind_map, Function.comp_def] using
    H.le_pr_inverted s (fun A => fracVec (A *ᵥ s)) _ (fun A n => fracVec_cast _ n) Z hZ

omit [NeZero q] in
/-- The methods that the programs use. -/
noncomputable abbrev usedAlgebra : Invert.LinearAlgebra := inferInstance

omit [NeZero q] in
theorem inversion_used (x : Samples (ZMod q) (ZMod (2 ^ p)) N k) :
    usedAlgebra.inversion x = inverted x.1 (fracVec x.2) :=
  funext fun _ => (inverted_eq ..).symm

/-! ## Random variables on a probability space -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → Matrix (Fin N) (Fin k) (ZMod q)} {e : Ω → Fin N → ℝ}
  {z : Ω → Fin N → RatVector N}

namespace Sampled

variable (h : Sampled α P A e z)
include h

private theorem measurableSet_fiber (a) : MeasurableSet (A ⁻¹' {a}) := h.measurable_matrix (.singleton a)

private theorem measure_fiber (a) : P (A ⁻¹' {a}) = uniformLaw _ a := by
  rw [← Measure.map_apply h.measurable_matrix (.singleton a), h.uniform,
    PMF.toMeasure_apply_singleton _ _ (.singleton a)]

private theorem measure_fiber_ne (a) : P (A ⁻¹' {a}) ≠ 0 := by simp [h.measure_fiber]

variable [IsProbabilityMeasure P]

/-- The conditional law of `z` given `A`. -/
private theorem exists_condLaw : ∃ Z : Matrix (Fin N) (Fin k) (ZMod q) → PMF (Fin N → RatVector N),
    ∀ a v, Z a v = P[z ⁻¹' {v}|A ⁻¹' {a}] := by
  have prob (a) : IsProbabilityMeasure (P[|A ⁻¹' {a}].map z) :=
    have := cond_isProbabilityMeasure (h.measure_fiber_ne a)
    ⟨(Measure.map_apply h.measurable_vectors .univ).trans measure_univ⟩
  exact ⟨fun a => (P[|A ⁻¹' {a}].map z).toPMF, fun a v => by
    rw [Measure.toPMF_apply, Measure.map_apply h.measurable_vectors (.singleton v)]⟩

private theorem measure_inter (a v) {E : Set (Fin N → ℝ)} (hE : MeasurableSet E) :
    P (A ⁻¹' {a} ∩ (z ⁻¹' {v} ∩ e ⁻¹' E)) = P (A ⁻¹' {a}) * (P (e ⁻¹' E) * P[z ⁻¹' {v}|A ⁻¹' {a}]) := by
  have errors_indep : P[e ⁻¹' E|A ⁻¹' {a}] = P (e ⁻¹' E) := by
    rw [cond_apply (h.measurableSet_fiber a), h.indep.measure_inter_preimage_eq_mul _ _ (.singleton a) hE,
      ← mul_assoc, ENNReal.inv_mul_cancel (h.measure_fiber_ne a) (by finiteness), one_mul]
  rw [← cond_mul_eq_inter (h.measurableSet_fiber a),
    (h.cond_indep a).measure_inter_preimage_eq_mul _ _ (.singleton v) hE, errors_indep]
  ring

/-- The instance and `z` have the joint law that is used in `Inverts`. -/
theorem exists_kernel (s : Fin k → ZMod q) : ∃ Z : Matrix (Fin k) (Fin N) (ZMod q) → PMF (Fin N → RatVector N),
    (∀ a, ∀ v ∈ (Z a).support, ∃ ω, (A ω)ᵀ = a ∧ z ω = v) ∧
      ∀ F : Samples (ZMod q) (ZMod (2 ^ p)) N k × (Fin N → RatVector N) → Prop,
        P.real {ω | F ((A ω, fun i => truncInt p (fracVec (A ω *ᵥ s)) (e ω) i), z ω)} =
          ((lweTorusAt N q p α s).bind fun x => (Z x.1ᵀ).map (x, ·)).prob {o | F o} := by
  obtain ⟨Z, Z_apply⟩ := h.exists_condLaw
  let Φ ω := (A ω, truncInt p (fracVec (A ω *ᵥ s)) (e ω), z ω)
  have centers (i) : Measurable fun ω => (fracVec (A ω *ᵥ s) i : ℝ) :=
    (Measurable.of_discrete (f := fun a => (fracVec (a *ᵥ s) i : ℝ))).comp h.measurable_matrix
  have measurable : Measurable Φ := h.measurable_matrix.prodMk
    (.prodMk (.of_eval fun i => .floor (((centers i).add h.measurable_errors.eval).const_mul _)) h.measurable_vectors)
  have law : P.map Φ =
      ((uniformLaw _).bind fun a =>
        ((truncLaw p α (fracVec (a *ᵥ s))).bind fun n => (Z a).map (n, ·)).map (a, ·)).toMeasure := by
    refine Measure.ext_of_singleton fun ⟨a, n, v⟩ => ?_
    have cell : MeasurableSet (truncInt p (fracVec (a *ᵥ s)) ⁻¹' {n}) := measurable_truncInt _ (.singleton n)
    have fiber : Φ ⁻¹' {(a, n, v)} = A ⁻¹' {a} ∩ (z ⁻¹' {v} ∩ e ⁻¹' (truncInt p (fracVec (a *ᵥ s)) ⁻¹' {n})) := by
      ext ω
      simp only [Φ, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_inter_iff]
      exact and_congr_right fun eq => eq ▸ and_comm
    have errors : truncLaw p α (fracVec (a *ᵥ s)) n = P (e ⁻¹' (truncInt p (fracVec (a *ᵥ s)) ⁻¹' {n})) := by
      rw [← PMF.toMeasure_apply_singleton _ _ (.singleton n), toMeasure_truncLaw,
        Measure.map_apply (measurable_truncInt _) (.singleton n),
        ← h.gaussian, Measure.map_apply h.measurable_errors cell]
    rw [Measure.map_apply measurable (.singleton _), fiber, h.measure_inter a v cell,
      PMF.toMeasure_apply_singleton _ _ (.singleton _), PMF.bind_map_prod_apply, PMF.bind_map_prod_apply, Z_apply,
      errors, h.measure_fiber]
  refine ⟨fun a => Z aᵀ, fun a v hv => ?_, fun F => ?_⟩
  · rw [PMF.mem_support_iff, Z_apply, cond_apply (h.measurableSet_fiber _)] at hv
    obtain ⟨ω, matrix_eq, vectors_eq⟩ := nonempty_of_measure_ne_zero (right_ne_zero_of_mul hv)
    exact ⟨ω, congrArg transpose matrix_eq, vectors_eq⟩
  · let S := {y : Matrix (Fin N) (Fin k) (ZMod q) × (Fin N → ℤ) × (Fin N → RatVector N) | F
      ((y.1, fun i => y.2.1 i), y.2.2)}
    calc _ = (P.map Φ).real S := (map_measureReal_apply measurable .of_discrete).symm
      _ = _ := by
          rw [law, PMF.real_toMeasure _ .of_discrete]
          same_draws [lweTorusAt_eq, PMF.pr_bind, PMF.pr_map]

private theorem le_real {r : ℝ} {s : Fin k → ZMod q}
    {f : Samples (ZMod q) (ZMod (2 ^ p)) N k × (Fin N → RatVector N) → Fin k → ZMod q}
    (inverts : ∀ Z : Matrix (Fin k) (Fin N) (ZMod q) → PMF (Fin N → RatVector N),
      (∀ A, ∀ z ∈ (Z A).support, IsSIVP γ (kernelLattice A) z) →
        r ≤ ((lweTorusAt N q p α s).bind fun x => (Z x.1ᵀ).map fun z => f (x, z)).prob {o | o = s})
    (sol : ∀ ω, IsSIVP γ (kernelLattice (A ω)ᵀ) (z ω)) :
    r ≤ P.real {ω | f ((A ω, fun i => truncInt p (fracVec (A ω *ᵥ s)) (e ω) i), z ω) = s} := by
  obtain ⟨Z, support, law⟩ := h.exists_kernel (p := p) s
  have solutions (a v) (hv : v ∈ (Z a).support) : IsSIVP γ (kernelLattice a) v := by
    obtain ⟨ω, rfl, rfl⟩ := support a v hv
    exact sol ω
  rw [law (f · = s)]
  refine (inverts Z solutions).trans_eq ?_
  simp only [PMF.pr_bind, PMF.pr_map]
  rfl

end Sampled

omit [NeZero q] in
/-- PAPER. P03 Theorem C, for random variables: `z` is «conditionally independent of the errors of the instance given
`A`». -/
theorem Inverts.sampled [Invert.Methods] {C : ℝ} {Q : PolyOracleProgram} (h : Inverts C Q) :
    ∃ f : ∀ {N k q p : ℕ}, Samples (ZMod q) (ZMod (2 ^ p)) N k × (Fin N → RatVector N) → Fin k → ZMod q,
    ∀ (N k q p : ℕ) [NeZero q], (1 ≤ N → 1 ≤ k → ∀ x, Q.Maps 0 x (@f N k q p x)) ∧
      ∀ α γ ε : ℝ, InvertRange C N k q p α γ ε →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] A e z (s : Fin k → ZMod q),
        Sampled α P A e z → (∀ ω, IsSIVP γ (kernelLattice (A ω)ᵀ) (z ω)) → 1 - (ε + 2 ^ (-N / 8 : ℝ)) ≤
          P.real {ω | @f N k q p ((A ω, fun i => ⌊2 ^ p * (fracVec (A ω *ᵥ s) i + e ω i : ℝ)⌋), z ω) = s} :=
  h.imp fun _ inverts N k q p _ =>
    ⟨fun hN hk x => ((inverts N k q p).1 hN hk x).1, fun α γ ε range _ _ _ _ _ _ _ s sampled =>
      sampled.le_real ((inverts N k q p).2 α γ ε range s)⟩

end QL.P03
