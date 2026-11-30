/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Built.Party.Around
import QL.Lattice.Lwe.SIS
import QL.Close.Short.FP
public import QL.P03.Sivp.FromLwe
import QL.Quantum.Built.Universal.Composition.Unit
import QL.P03.Sivp.FromSvp
import QL.P03.Quick
import Mathlib.Algebra.Order.Chebyshev
import QL.Prob.Test.Solvers
import QL.Quantum.Listing.Units.Templates
import QL.Quantum.Uniform.Template.Flat
import QL.P02.LweCircuit
import QL.Num.Logs.Basic
import QL.Prob.Test.Dual
public import QL.Algo.Draw.Gaussian.Real.Model

/-! # Paper 3, Corollary 18.10: SIVP from SIS

The distinguisher of the basic dual attack, its advantage, its circuit, and Theorem B applied to it. -/

public section

namespace QL.P03

open QL.Common Alg Matrix MeasureTheory Real

variable {k m q p n : ℕ}

/-! ## The distinguisher and its advantage -/

/-- The constant `C₀` of Corollary 18.10. -/
@[expose] def cSis : ℕ := 5

/-- The distribution of the truncated `bᵢ` in an instance of LWE with the matrix `A` and the secret `s`. -/
private noncomputable def lweNoise (p : ℕ) (α : ℝ) (A : Matrix (Fin m) (Fin k) (ZMod q)) (s : Fin k → ZMod q) :
    PMF (Fin m → ZMod (2 ^ p)) :=
  (PMF.pi fun i => floorLaw (2 ^ p * α) (2 ^ p * (((A *ᵥ s) i).val / q))).map fun b i => (b i : ZMod (2 ^ p))

variable {α : ℚ} {z : Fin m → ℤ} {A : Matrix (Fin m) (Fin k) (ZMod q)}
  {W : RandomFunction (Matrix (Fin k) (Fin m) (ZMod q)) fun _ => Fin m → ℤ}

theorem isDualShort_iff (hα : 0 < α) : IsDualShort α A z ↔ (SIS k m q (1 / (4 * α))).IsSolution Aᵀ z := by
  have short_iff : √(∑ i, z i ^ 2 : ℤ) ≤ 1 / (4 * α : ℝ) ↔ 16 * α ^ 2 * (∑ i, z i ^ 2 : ℤ) ≤ 1 := by
    rw [sqrt_le_iff, and_iff_right (by positivity), div_pow, le_div_iff₀' (by positivity), ← Rat.cast_le (K := ℝ)]
    push_cast
    ring_nf
  exact ⟨fun ⟨ne_zero, kernel, short⟩ => ⟨short_iff.2 short, ne_zero, kernel⟩,
    fun ⟨short, ne_zero, kernel⟩ => ⟨ne_zero, kernel, short_iff.1 short⟩⟩

theorem le_two_pow_sisDigits (m : ℕ) (α : ℚ) : (25 * m / α : ℝ) ≤ 2 ^ sisDigits m α := by
  unfold sisDigits
  exact_mod_cast (Nat.le_ceil (25 * m / α : ℚ)).trans (Nat.cast_le.2 (Nat.le_pow_clog one_lt_two _))

private theorem nearInt_iff {b : Fin m → ZMod (2 ^ p)} :
    NearInt z b ↔ ‖∑ i, z i • ZMod.toAddCircle (b i)‖ < 1 / 4 := by
  have sum_eq : ∑ i, z i • ZMod.toAddCircle (b i) =
      (((∑ i, z i * ((b i).val / 2 ^ p : ℚ) : ℚ) : ℝ) : UnitAddCircle) := by
    simp only [ZMod.toAddCircle_apply, ← AddCircle.coe_zsmul, ← QuotientAddGroup.mk_sum, zsmul_eq_mul]
    push_cast
    rfl
  rw [sum_eq, UnitAddCircle.norm_eq, NearInt, Rat.round_cast, ← Rat.cast_lt (K := ℝ)]
  push_cast
  rfl

private theorem IsDualShort.sum_sq_le (hz : IsDualShort α A z) : 16 * (α : ℝ) ^ 2 * ∑ i, (z i : ℝ) ^ 2 ≤ 1 :=
  mod_cast hz.2.2

section
variable (hα : 0 < α) (hz : IsDualShort α A z)
include hα hz

private theorem sum_abs_le : 4 * α * ∑ i, |(z i : ℝ)| ≤ √m := by
  have cauchy : (∑ i, |(z i : ℝ)|) ^ 2 ≤ m * ∑ i, (z i : ℝ) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |(z i : ℝ)|)
  logs [hz.sum_sq_le]

/-- A tail bound for the Gaussian variable `∑ zᵢ eᵢ`, which has a width of at most `1/4`. -/
private theorem gauss_tail_le : (Measure.pi fun _ : Fin m => realGaussian (2 ^ p * α)).real
    {e | 0.24 ≤ |∑ i, (z i : ℝ) / 2 ^ p * e i|} ≤ 0.28 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hz.1
  let w := √(∑ i, ((z i : ℝ) / 2 ^ p * (2 ^ p * α)) ^ 2)
  have w_eq : w = √(α ^ 2 * ∑ i, (z i : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by field_simp)
  have sum_pos : 0 < ∑ i, (z i : ℝ) ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero (Int.cast_ne_zero.2 hj)⟩
  have w_pos : 0 < w := w_eq ▸ by positivity
  have w_le : w ≤ 1 / 4 := w_eq ▸ sqrt_le_iff.2 ⟨by norm_num, by linarith [hz.sum_sq_le]⟩
  calc _ = (realGaussian w).real {x | 0.24 ≤ |x|} := by
        rw [← realGaussian_pi_map_sum,
          map_measureReal_apply (by fun_prop) (measurableSet_le (by fun_prop) (by fun_prop))]
        rfl
    _ ≤ (realGaussian w).real {x | 0.96 * w ≤ |x|} :=
      measureReal_mono fun x (large : _ ≤ _) => le_trans (by linarith) large
    _ ≤ 2 * exp (-π * 0.96 ^ 2) := realGaussian_abs_tail w_pos (by norm_num)
    _ ≤ 0.28 := by interval

variable (hp : (25 * √m / α : ℝ) ≤ 2 ^ p)
include hp

/-- The effect of the truncation. -/
private theorem norm_trunc_le (b : Fin m → UnitAddCircle) :
    ‖∑ i, z i • b i - ∑ i, z i • ZMod.toAddCircle (trunc p (b i))‖ ≤ 0.01 := by
  have each (i) : ‖z i • b i - z i • ZMod.toAddCircle (trunc p (b i))‖ ≤ |(z i : ℝ)| * (1 / 2 ^ p) := by
    rw [← zsmul_sub, ← Int.norm_eq_abs]
    exact (norm_zsmul_le ..).trans (mul_le_mul_of_nonneg_left (norm_sub_trunc_le p _) (norm_nonneg _))
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun i _ => each i).trans ?_
  rw [← Finset.sum_mul]
  logs [sum_abs_le hα hz]

/-- On uniform samples, `∑ zᵢ bᵢ` is close to a uniform element of `ℝ/ℤ`. -/
private theorem pr_uniformLaw_le : (uniformLaw (Fin m → ZMod (2 ^ p))).prob {b | NearInt z b} ≤ 0.52 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hz.1
  let f : (Fin m → UnitAddCircle) →+ UnitAddCircle := ∑ i, (zsmulAddGroupHom (z i)).comp (Pi.evalAddMonoidHom _ i)
  have f_apply (b) : f b = ∑ i, z i • b i := by simp [f]
  have surjective : Function.Surjective f := fun x => ⟨Pi.single j (DivisibleBy.div x (z j)), by
    rw [f_apply, Finset.sum_eq_single j (by simp +contextual) (by simp), Pi.single_eq_same,
      DivisibleBy.div_cancel _ hj]⟩
  have uniform : MeasurePreserving f (Measure.pi fun _ => volume) volume :=
    AddMonoidHom.measurePreserving (funext f_apply ▸ by fun_prop) surjective (by simp)
  have near (b) (hb : NearInt z fun i => trunc p (b i)) : ‖f b‖ ≤ 0.26 := by
    rw [f_apply]
    linarith [norm_le_norm_add_norm_sub' (∑ i, z i • b i) (∑ i, z i • ZMod.toAddCircle (trunc p (b i))),
      norm_trunc_le hα hz hp b, nearInt_iff.1 hb]
  rw [← PMF.pi_uniform, ← PMF.real_toMeasure _ .of_discrete, PMF.toMeasure_pi]
  simp only [← volume_map_trunc]
  rw [← Measure.pi_map_pi fun _ => (measurable_trunc p).aemeasurable, map_measureReal_apply (by fun_prop) .of_discrete]
  calc _ ≤ (Measure.pi fun _ => volume).real (f ⁻¹' Metric.closedBall 0 0.26) :=
        measureReal_mono fun b hb => mem_closedBall_zero_iff.2 (near b hb)
    _ = volume.real (Metric.closedBall (0 : UnitAddCircle) 0.26) :=
        uniform.measureReal_preimage measurableSet_closedBall.nullMeasurableSet
    _ ≤ 0.52 := by
        rw [measureReal_def, AddCircle.volume_closedBall]
        norm_num

variable [NeZero q] (s : Fin k → ZMod q)

/-- On an instance of LWE with the noise `e`, `∑ zᵢ bᵢ` is close to `∑ zᵢ eᵢ` modulo `1`. -/
private theorem nearInt_of_noise {e : Fin m → ℝ} (small : |∑ i, (z i : ℝ) / 2 ^ p * e i| < 0.24) :
    NearInt z fun i => ((⌊2 ^ p * (((A *ᵥ s) i).val / q : ℝ) + e i⌋ : ℤ) : ZMod (2 ^ p)) := by
  let b (i) : UnitAddCircle := ((((A *ᵥ s) i).val / q + e i / 2 ^ p : ℝ) : UnitAddCircle)
  have kernel : ∑ i, z i • ZMod.toAddCircle ((A *ᵥ s) i) = 0 := by
    simp only [← map_zsmul, ← map_sum, zsmul_eq_mul]
    rw [← dotProduct, dotProduct_mulVec, ← mulVec_transpose, hz.2.1, zero_dotProduct, map_zero]
  have sum_eq : ∑ i, z i • b i = ((∑ i, (z i : ℝ) / 2 ^ p * e i : ℝ) : UnitAddCircle) := by
    simp only [b, AddCircle.coe_add, zsmul_add, Finset.sum_add_distrib, ← ZMod.toAddCircle_apply, kernel, zero_add]
    simp only [← AddCircle.coe_zsmul, ← QuotientAddGroup.mk_sum, zsmul_eq_mul]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  have trunc_eq (i) : trunc p (b i) = (⌊2 ^ p * (((A *ᵥ s) i).val / q : ℝ) + e i⌋ : ℤ) := by
    rw [trunc_coe, mul_add, mul_div_cancel₀ _ (by positivity)]
  have sum_lt : ‖∑ i, z i • b i‖ < 0.24 := sum_eq ▸ QuotientAddGroup.norm_mk_le_norm.trans_lt small
  simp only [nearInt_iff, ← trunc_eq]
  linarith [norm_le_norm_add_norm_sub (∑ i, z i • b i) (∑ i, z i • ZMod.toAddCircle (trunc p (b i))),
    norm_trunc_le hα hz hp b]

private theorem le_pr_lwe : 0.72 ≤ (lweNoise p α A s).prob {b | NearInt z b} := by
  have meas : MeasurableSet {e : Fin m → ℝ | 0.24 ≤ |∑ i, (z i : ℝ) / 2 ^ p * e i|} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  rw [lweNoise, PMF.pr_map, ← PMF.real_toMeasure _ .of_discrete, PMF.toMeasure_pi]
  simp only [toMeasure_floorLaw]
  rw [← Measure.pi_map_pi fun _ => Measurable.aemeasurable (by fun_prop),
    map_measureReal_apply (by fun_prop) .of_discrete]
  calc (0.72 : ℝ) ≤ (Measure.pi fun _ : Fin m => realGaussian (2 ^ p * α)).real
        {e | 0.24 ≤ |∑ i, (z i : ℝ) / 2 ^ p * e i|}ᶜ := by
        rw [probReal_compl_eq_one_sub meas]
        linarith [gauss_tail_le (p := p) hα hz]
    _ ≤ _ := measureReal_mono fun e small => nearInt_of_noise hα hz hp s (not_le.1 small)

end

open _root_.Classical in
/-- With at least `lg (25 √m/α)` binary digits, the acceptance probabilities differ by at least `δ/C₀`. -/
theorem success_le_adv [NeZero q] (hα : 0 < α) (hp : (25 * √m / α : ℝ) ≤ 2 ^ p) :
    W.success (SIS k m q (1 / (4 * α))) (uniformLaw _) / cSis ≤
      RandomFunction.signedAdvantage (fun y => (sisLaw W α y).map some) (lweTorus k m q p α) (uniformLaw _) := by
  have success : W.success (SIS k m q (1 / (4 * α))) (uniformLaw _) =
      (uniformLaw (Matrix (Fin m) (Fin k) (ZMod q))).expectation fun A =>
        (SIS k m q (1 / (4 * α))).wins Aᵀ (W Aᵀ) := by
    rw [RandomFunction.success_eq_ex, ← uniformLaw_map_transpose, PMF.ex_map_eq]
  have samples (s : Fin k → ZMod q) :
      lweTorusAt m q p α s = (uniformLaw _).bind fun A => (lweNoise p α A s).map (A, ·) := by
    same_draws [lweTorusAt_eq_bind, lweNoise]
  rw [RandomFunction.signedAdvantage, lweTorus, RandomFunction.accepts_bind, le_sub_iff_add_le]
  refine PMF.le_ex fun s _ => ?_
  rw [samples, uniformLaw_samples, success, div_eq_inv_mul, ← le_sub_iff_add_le]
  simp only [RandomFunction.accepts, sisLaw, PMF.map_bind]
  refine PMF.mul_ex_le_pr_sub_pr _ (fun A => W Aᵀ) (fun A b o => ((PMF.uniformOfFintype (Fin 1 → Bool)).map fun c =>
    sisVerdict b (o.filter fun z => IsDualShort α A z) (c 0)).map some) (fun A => lweNoise p α A s)
    (fun _ => uniformLaw _) (good := fun A o => ∃ z ∈ o, (SIS k m q (1 / (4 * α))).IsSolution Aᵀ z) ?_ ?_
  · rintro A _ ⟨z, rfl, sol⟩
    have short : IsDualShort α A z := (isDualShort_iff hα).2 sol
    have tested (κ : PMF (Fin m → ZMod (2 ^ p))) :
        (κ.bind fun b => .pure (some (decide (NearInt z b)))).prob {o | o = some true} = κ.prob {b | NearInt z b} :=
      (PMF.pr_map κ (fun b => some (decide (NearInt z b))) _).trans (congrArg _ (Set.ext fun _ => by simp))
    simp only [Option.filter_some, short, decide_true, ite_true, sisVerdict, Option.elim, PMF.map_const', PMF.pure_map,
      tested, cSis, Nat.cast_ofNat]
    linarith [pr_uniformLaw_le hα short hp, le_pr_lwe hα short hp s]
  · rintro A (_ | z) fails
    · simp [sisVerdict]
    · have long : ¬IsDualShort α A z := fun short => fails ⟨z, rfl, (isDualShort_iff hα).1 short⟩
      simp [sisVerdict, Option.filter_some, long]

/-! ## The distinguisher as a unit -/

section
variable [HMode] [Phase] {Γ : Ctx} {a o : Γ.ι → ℕ} {I J O : Γ.ι → Type} [∀ i, Enc (I i)] [∀ i, Dec (I i)]
  [∀ i, Zero (I i)] [∀ i, Enc (J i)] [∀ i, Enc (O i)] [∀ i, Dec (O i)] {len b : Γ.ι → ℕ} {ask : ∀ i, I i → J i}
  {good : ∀ i, I i → O i → Bool} {out : ∀ i, I i → Option (O i) → (Fin (len i) → Bool) → Bool}
  (hΓ : (QCtx.of Γ).Ok) (ha : PolyU Γ a) (ho : PolyU Γ o) (hb : PolyU Γ b) (hl : PolyU Γ len) (hI : PolyDec Γ I)
  (hO : PolyDec Γ O) (zero : Poly Γ fun i => (0 : I i)) (hask : Poly (Γ.all I) fun x => ask x.1 x.2.1)
  (hgood : Poly (Γ.all fun i => I i × Option (O i)) fun x => x.2.1.2.any (good x.1 x.2.1.1))
  (hout : Poly (Γ.all fun i => I i × Option (O i) × (Fin (len i) → Bool)) fun x => out x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2)
include hΓ ha ho hb hl hI hO zero hask hgood hout

private theorem hcalls_once : HCalls ((QCtx.of Γ).ext (fun i => Fin (b i) → Bool) ⊤) a o (fun _ => 22)
    (fun _ => 1) (fun _ => 0 + (1 + (0 + 0))) ⊤ fun 𝓑 x =>
      onceCircuit (len x.1) (ask x.1) (good x.1) (out x.1) (b x.1) (𝓑.socket (a x.1) (o x.1)) x.2.1 := by
  let Q₀ := (QCtx.of Γ).ext (fun i => Fin (b i) → Bool) ⊤
  have ok₀ : Q₀.Ok := hΓ.ext (by size)
  let y (x : Q₀.all.ι) : I x.1 := (reading (true :: .ofFn x.2.1)).getD 0
  have hy : Poly Q₀.all y := (Poly.reading hI.weaken ((Poly.const true).cons Poly.var.ofFn_fun)).option_getD zero.weaken
  have query : Poly Q₀.all fun x => ask x.1 (y x) := hask.feed (f := ask) Ctx.Le.refl.ext hy fun _ => trivial
  have input : Poly Q₀.all fun x => bitsOf (ask x.1 (y x)) := by poly
  have register : Small Q₀.all (fun x => Fin (a x.1) → Bool) ⊤ := QCtx.Reg.pi (Q := Q₀) (.fin ha.weaken) .bool
  have held := (HCalls.pure (a := a) (o := o) ok₀
    (y := fun x (i : Fin (a x.1)) => (bitsOf (ask x.1 (y x))).getD i false)
    (.of_ofFn' ha.weaken (.ofFn_padTo ha.weaken input)) (.of_small register) fun _ => trivial).shown
      (v := fun _ => enc) [] fun _ _ _ => rfl
  let Q₁ := Q₀.ext (fun x => Fin (a x.1) → Bool) ⊤
  have run := HCalls.runHeld (Q := Q₁) (ok₀.ext register) ha ho (x := (·.2.1)) .var
  have bits : Small Q₁.all (fun x => Fin (o x.1.1) → Bool) ⊤ := QCtx.Reg.pi (Q := Q₁) (.fin ho.weaken⁺) .bool
  have bit {Q : QCtx} : Small Q.all (fun _ => Fin 1 → Bool) ⊤ := QCtx.Reg.pi (.fin (.const _)) .bool
  let Q₂ := Q₁.ext (fun x => Fin (o x.1.1) → Bool) ⊤
  have ok₂ : Q₂.Ok := (ok₀.ext register).ext bits
  let read (z : Q₂.all.ι) : Option (O z.1.1.1) :=
    if (bitsOf (ask z.1.1.1 (y z.1.1))).length ≤ a z.1.1.1 then reading (.ofFn z.2.1) else none
  have output : Poly Q₂.all fun z => (reading (.ofFn z.2.1) : Option (O z.1.1.1)) :=
    .reading hO.weaken⁺ Poly.var.ofFn_fun
  have hread : Poly Q₂.all read := .ite (input.list_length.nat_le ha.toPoly.weaken).weaken⁺ output.weakenSub .none
  have flag : Small Q₂.all (fun _ => Bool) ⊤ := QCtx.Reg.bool
  have passes := hgood.feed (f := fun i (x : I i × Option (O i)) => x.2.any (good i x.1)) (Δ := Q₂.all)
    Ctx.Le.refl.ext⁺ (hy.weaken.weaken.mk hread) fun _ => trivial
  have tested := (HCalls.pure (Q := Q₂) (a := a) (o := o) ok₂ passes (.of_small flag) fun _ => trivial).shown
    (v := fun _ => enc) [] fun _ _ _ => rfl
  let Q₃ := Q₂.ext (fun _ => Bool) ⊤
  have coins : Small Q₃.all (fun z => Fin (len z.1.1.1.1) → Bool) ⊤ := QCtx.Reg.pi (Q := Q₃) (.fin hl.weaken⁺) .bool
  let kept (z : Q₃.all.ι) : Option (O z.1.1.1.1) := if z.2.1 then read z.1 else none
  have hkept : Poly Q₃.all kept := .ite Poly.var.eq_true hread.weaken⁺ .none
  have verdict := hout.feed (f := fun i (x : I i × Option (O i) × (Fin (len i) → Bool)) => out i x.1 x.2.1 x.2.2)
    (Δ := Q₃.all.ext (fun z => Fin (len z.1.1.1.1) → Bool) ⊤) Ctx.Le.refl.ext⁺
    (hy.weaken.weaken.weaken.weaken.mk (hkept.weaken.mk .var)) fun _ => trivial
  have answer := ((HCalls.of (Q := Q₃) (a := a) (o := o) (.coins (ok₂.ext flag) hl) (.of_small coins)
    fun _ _ _ => trivial).map (f := fun z c (_ : Fin 1) => out z.1.1.1.1 (y z.1.1.1) (kept z) c)
      (.lam (.fin (.const _)) verdict.weaken) (.of_small bit) fun _ _ _ => trivial).shown
        (v := fun _ => enc) [] fun _ _ _ => rfl
  let toss (𝓑 : Plug) (z : Q₂.all.ι) (passed : Bool) : Caller 𝓑.T 0 (Fin 1 → Bool) :=
    ((Caller.of (.coins (len z.1.1.1))).map fun c (_ : Fin 1) =>
      out z.1.1.1 (y z.1.1) (kept ⟨z, passed, trivial⟩) c).shown enc
  let last (𝓑 : Plug) (z : Q₂.all.ι) : Caller 𝓑.T (0 + 0) (Fin 1 → Bool) :=
    ((Caller.of (.pure ((read z).any (good z.1.1.1 (y z.1.1))))).shown enc).bind (toss 𝓑 z)
  have ending := HCalls.bind (N' := fun _ => 2) (c' := fun _ => 0) (r' := fun _ => 0) tested (L := toss) answer
    (.of_small bit)
  have rest := HCalls.bind (N' := fun _ => 8) (c' := fun _ => 0) (r' := fun _ => 0 + 0) run
    (L := fun 𝓑 x z => last 𝓑 ⟨x, z, trivial⟩) ending (.of_small bit)
  exact HCalls.bind (N' := fun _ => 16) (c' := fun _ => 1) (r' := fun _ => 1 + (0 + 0)) held
    (L := fun 𝓑 x q => (((𝓑.socket (a x.1) (o x.1)).run q).shown fun z => enc (List.ofFn z)).bind fun z =>
      last 𝓑 ⟨⟨x, q, trivial⟩, z, trivial⟩) rest (.of_small bit)

/-- A test that runs the given circuit once, as a unit. -/
private theorem exists_once [∀ i, Enc.Injective (I i)] : ∃ T : ∀ i, HUnit (b i) 1, P02.Once Γ a o T ∧
    ∀ i, (∀ y : I i, (bitsOf y).length ≤ b i) →
      Builds (a i) (o i) (runOnce (len i) (ask i) (good i) (out i)) (T i) ∧
      ∀ wf (β : HBox (a i) (o i)) y, ((T i).box wf β).test (I i) y = (β.orc (J i) (fun _ => O i) (ask i y)).bind
        fun z => (PMF.uniformOfFintype (Fin (len i) → Bool)).map fun c => some (out i y (z.filter (good i y)) c) := by
  obtain ⟨w, D, hT, ⟨_, bound, cost⟩, spec⟩ := HCalls.unit
    (R := fun 𝓑 i => onceCircuit (len i) (ask i) (good i) (out i) (b i) (𝓑.socket (a i) (o i)))
    (hcalls_once hΓ ha ho hb hl hI hO zero hask hgood hout) hΓ hb (.const (UnaryNumber.mk 1))
  choose wf calls runs using spec
  refine ⟨_, ⟨hb, hT, ((PBd.const 23).mul bound).of_le cost, wf, calls, fun _ => rfl⟩, fun i fit =>
    ⟨(Builds.purification (wf i) (runs i)).mono fun _ _ h => ⟨_, fit, h⟩, fun wf β y => ?_⟩⟩
  have law := (runs i _ (Plug.good_single (β := β))).hasLaw wf (padTo _ (bitsOf y))
  have read := reading_eq_some.2 (List.cons_prefix_cons.2 ⟨rfl, ofFn_padTo (fit y) ▸ List.prefix_append ..⟩ :
    true :: bitsOf y <+: true :: .ofFn (padTo (b i) (bitsOf y)))
  let v (z : Fin (o i) → Bool) : Option (O i) := if (bitsOf (ask i y)).length ≤ a i then reading (.ofFn z) else none
  have run := ((Caller.HasLaw.of (φ := β.adv) (.pure (padTo (a i) (bitsOf (ask i y))))).shown enc).bind β.nsq_adv
    fun q _ => ((Caller.HasLaw.run β q).shown fun z => enc (List.ofFn z)).bind β.nsq_adv fun z _ =>
      ((Caller.HasLaw.of (φ := β.adv) (.pure ((v z).any (good i y)))).shown enc).bind β.nsq_adv fun passed _ =>
        ((Caller.HasLaw.of (φ := β.adv) (.coins (len i))).map fun c (_ : Fin 1) =>
          out i y (if passed then v z else none) c).shown enc
  have kept (z : Option (O i)) : (if z.any (good i y) then z else none) = z.filter (good i y) := by
    cases z <;> simp [Option.filter_some]
  simp only [onceCircuit, read, Option.getD_some] at law
  rw [HBox.test, ite_eq_left (fit y), law.unique run, HBox.orc]
  simp only [PMF.pure_bind, kept, v]
  split <;> simp [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def]

end

/-- The success probability of `β` for SIS bounds the advantage of `β'`. -/
@[expose] def SisTells (k m q p : ℕ) (α : ℚ) {a o b : ℕ} (β : HBox a o) (β' : HBox b 1) : Prop := ∀ _ : NeZero q,
  (β.orc _ _).success (SIS k m q (1 / (4 * α))) (uniformLaw _) / cSis ≤
    |(β'.test _).signedAdvantage (lweTorus k m q p α) (uniformLaw _)|

section
variable {Γ : Ctx} {k m q p a o : Γ.ι → ℕ} {α : Γ.ι → ℚ}

/-- The units `T i` carry out the distinguisher with one copy of the given circuit. -/
structure SisUnits [HMode] [Phase] (Γ : Ctx) (k m q p a o : Γ.ι → ℕ) (α : Γ.ι → ℚ) (b : Γ.ι → ℕ)
    (T : ∀ i, HUnit (b i) 1) : Prop where
  ins : PolyU Γ b
  poly : Poly Γ T
  cost : PBd Γ fun i => (T i).cost
  wf : ∀ i, (T i).WF (a i) (o i)
  calls : ∀ i, (T i).calls ≤ 1
  builds : ∀ i, NeZero (q i) → Builds (a i) (o i) (sisTest (k i) (m i) (q i) (p i) (α i)) (T i)
  law : ∀ i (β : HBox (a i) (o i)), NeZero (q i) → ((T i).box (wf i) β).test _ =
    fun y : Samples (ZMod (q i)) (ZMod (2 ^ p i)) (m i) (k i) => (sisLaw (β.orc _ _) (α i) y).map some
  tells : ∀ i (β : HBox (a i) (o i)), 0 < α i → 1 ≤ m i → (25 * m i / α i : ℝ) ≤ 2 ^ p i →
    SisTells (k i) (m i) (q i) (p i) (α i) β ((T i).box (wf i) β)

theorem polyU_sisDigits (hm : PolyU Γ m) (hα : Poly Γ α) : PolyU Γ fun i => sisDigits (m i) (α i) := by
  poly [sisDigits]

variable (hk : PolyU Γ k) (hm : PolyU Γ m) (hq : Poly Γ q) (hp : PolyU Γ p) (hα : Poly Γ α)
include hk hm hq hp hα

omit hp in
open _root_.Classical in
private theorem poly_isDualShort {A : ∀ i, Matrix (Fin (m i)) (Fin (k i)) (ZMod (q i))}
    {z : ∀ i, Option (Fin (m i) → ℤ)} (hA : Poly Γ A) (hz : Poly Γ z) :
    Poly Γ fun i => (z i).any fun v => IsDualShort (α i) (A i) v := by
  unfold IsDualShort
  poly [Option.any]

omit hk hq hα in
private theorem poly_sisVerdict {b : ∀ i, Fin (m i) → ZMod (2 ^ p i)} {z : ∀ i, Option (Fin (m i) → ℤ)}
    {c : Γ.ι → Bool} (hb : Poly Γ b) (hz : Poly Γ z) (hc : Poly Γ c) :
    Poly Γ fun i => sisVerdict (b i) (z i) (c i) := by
  refine .option_elim hz hc.weakenSub (@Poly.decide _ _ (_) ?_)
  enter z hz given
  have sum : Poly Γ fun i => ∑ j, z i j * ((b i j).val / 2 ^ p i : ℚ) := by poly
  exact sum.let_ (f := fun _ (s : ℚ) => |s - round s| < 1 / 4) (by poly)

open _root_.Classical in
/-- P03 Corollary 18.10 (a), for boxes: the distinguisher that (b) hands to Theorem B. -/
theorem exists_sisUnit [HMode] [Phase] (hΓ : (QCtx.of Γ).Ok) (ha : PolyU Γ a) (ho : PolyU Γ o) :
    ∃ b T, SisUnits Γ k m q p a o α b T := by
  have hb : PolyU Γ fun i => 100 * (m i + k i + (q i).size + p i + 1) ^ 3 := by poly
  have zero : Poly Γ fun i => ((0, 0) : P02.Query (k i) (m i) (q i) (p i)) := by poly
  obtain ⟨T, once, spec⟩ := exists_once (len := fun _ => 1)
    (ask := fun i (y : P02.Query (k i) (m i) (q i) (p i)) => y.1ᵀ) (good := fun i y z => IsDualShort (α i) y.1 z)
    (out := fun i y o c => sisVerdict y.2 o (c 0))
    hΓ ha ho hb (.const _) (.prod (.matrix (.fin hm) (.fin hk) (.zmod hq)) (.pi (.fin hm) (.zmod (by poly))))
    (polyDec_ints (.fin hm)) zero (by poly)
    (poly_isDualShort hk.weaken hm.weaken hq.weaken hα.weaken Poly.var.fst.fst Poly.var.snd)
    (poly_sisVerdict hm.weaken hp.weaken Poly.var.fst.snd Poly.var.snd.fst (by poly))
  have law i β (_ : NeZero (q i)) : ((T i).box (once.wf i) β).test _ =
      fun y : P02.Query (k i) (m i) (q i) (p i) => (sisLaw (β.orc _ _) (α i) y).map some := by
    funext y
    simp only [(spec i size_lweIn_le).2, sisLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine ⟨_, T, hb, once.poly, once.cost, once.wf, once.calls, fun i _ => (spec i size_lweIn_le).1, law,
    fun i β α_pos m_pos digits _ => ?_⟩
  rw [law i β ‹_›]
  have enough : (25 * √(m i) / α i : ℝ) ≤ 2 ^ p i := le_trans (by logs) digits
  exact (success_le_adv α_pos enough).trans (le_abs_self _)

end

/-- The box solves `SIS_(k,m,q,1/(4α))` with probability at least `C₀ δ`, and a test is to read enough digits. -/
structure LweArgs.Sis (a : LweArgs) {x y : ℕ} (β : HBox x y) : Prop where
  test : a.solver = false
  digits : (25 * a.m / a.α : ℝ) ≤ 2 ^ a.p
  plain : β.Plain
  solves : ∃ _ : NeZero a.q, cSis * a.δ ≤ (β.orc _ _).success (SIS a.k a.m a.q (1 / (4 * a.α))) (uniformLaw _)

theorem LweArgs.Sis.by {a : LweArgs} {x y b : ℕ} {β : HBox x y} {β' : HBox b 1} (h : a.Sis β) (plain : β'.Plain)
    (tells : SisTells a.k a.m a.q a.p a.α β β') : a.By β' := by
  obtain ⟨_, solves⟩ := h.solves
  rw [LweArgs.By, h.test]
  exact ⟨plain, _, ((le_div_iff₀' (by norm_num [cSis])).2 solves).trans (tells _)⟩

/-- The distinguisher as units for Theorem B. -/
theorem exists_units_sis [HMode] [Phase] [Among] {r : LweArgs → ℕ → Prop} (valid : ∀ a n, r a n → a.Valid) :
    ∃ b U, Units (ι := Dom r) (fun w β => w.1.1.a.Sis β) (fun w β => w.1.1.a.By β) (fun _ => 1) b
      (fun _ => 1) (fun z => sisTest z.1.a.k z.1.a.m z.1.a.q z.1.a.p z.1.a.α) U := by
  have hz : Poly (ParCtx (Dom r)) fun w => w.1.1 := par_fst.val
  have hq : Poly (ParCtx (Dom r)) fun w => w.1.1.a.q := (poly_at_args hz).snd.snd.fst
  have hα : Poly (ParCtx (Dom r)) fun w => w.1.1.a.α := (poly_at_args hz).snd.snd.snd.snd.fst
  obtain ⟨b, T, units⟩ := exists_sisUnit (poly_at_k hz) (poly_at_m hz) hq (poly_at_p hz) hα ok_par par_ins par_outs
  refine ⟨b, T, units.ins, .const _, units.poly, units.cost, .const _, units.wf, units.calls,
    fun w β _ h => ?_, fun w => (units.builds w (valid _ _ w.1.2).neZero).among⟩
  obtain ⟨-, m_pos, -, α_pos, -⟩ := valid _ _ w.1.2
  exact h.by (HUnit.plain_box _ h.plain) (units.tells w β α_pos m_pos h.digits)

/-- Theorem B is applied to the distinguisher. -/
private theorem toAlg_sis (i : ℕ) [HMode] [Phase] [Among] [Circuits] [Circuits.Built] [HSlot.Listed]
    [Fact HMode.allow] :
    ToAlg (ι := Dom (·.InRange (xi i) cB)) (I := fun z => RatMatrix z.1.n z.1.n) (O := fun z _ => Invert.Family z.1.n)
      (fun w β => w.1.1.a.Sis β) (fun _ => HasIndependentColumns)
      (fun z => Wins (SIVP z.1.n (z.1.a.factor cB z.1.n)) fun _ => 1 - 2⁻¹ ^ z.1.n)
      (fun z => z.1.a.count z.1.n (eB i) * 1)
      fun z B => (thmBText i z.1.a z.1.n B).afterWriting [18, 10, 1]
        (sisTest z.1.a.k z.1.a.m z.1.a.q z.1.a.p z.1.a.α) :=
  have ⟨_, _, units⟩ := exists_units_sis (r := (·.InRange (xi i) cB)) fun _ _ range => range.1
  (exists_thmB ⟨(xi_spec.1 i).1, le_rfl⟩).fillWriting _ units fun _ _ _ _ => LweArgs.By.emb

/-! ## Part (a) -/

variable {β : ℝ} {δ : ℚ} {G : Type} [Gates G] [Gates.Matrices G] {V : QuantumCircuit G}

namespace SolvesSIS

variable (h : SolvesSIS k m q β α δ V)
include h

@[sign] theorem one_le_m : 1 ≤ m := have ⟨_, one_le, _⟩ := h; one_le

@[sign] theorem one_le_β : 1 ≤ β := have ⟨_, _, _, one_le, _⟩ := h; one_le

theorem le_α : 1 / (5 * β) ≤ α := have ⟨_, _, _, _, _, _, le, _⟩ := h; le

theorem wf : V.WellFormed := have ⟨_, _, _, _, _, _, _, _, wf, _⟩ := h; wf

@[sign] private theorem cast_pos : (0 : ℝ) < α := lt_of_lt_of_le (by have := h.one_le_β; positivity) h.le_α

theorem pos : 0 < α := mod_cast h.cast_pos

theorem valid {p s} : LweArgs.Valid ⟨k, m, q, p, α, δ, s⟩ := by
  obtain ⟨hk, hm, two_le, hβ, δ_pos, δ_le, -, α_le, -⟩ := id h
  have α_lt : (α : ℝ) < 1 := α_le.trans_lt ((div_lt_one (by positivity)).2 (by linarith))
  exact ⟨hk, hm, two_le, h.pos, mod_cast α_lt, δ_pos, δ_le⟩

theorem valid_args : (sisArgs cSis k m q α δ).Valid := by
  obtain ⟨hk, hm, hq, α_pos, α_lt, δ_pos, δ_le⟩ := h.valid (p := 0) (s := false)
  exact ⟨hk, hm, hq, α_pos, α_lt, div_pos δ_pos (by decide), (div_le_self δ_pos.le (by decide)).trans δ_le⟩

/-- The length of the input of the circuit bounds `k`. -/
theorem k_le : k ≤ V.inputQubits := by
  obtain ⟨-, -, -, -, δ_pos, -, -, -, -, _, solves⟩ := h
  by_contra! lt
  have silent : (V.solver : RandomFunction (Matrix (Fin k) (Fin m) (ZMod q)) fun _ => Fin m → ℤ) = fun _ =>
      .pure none :=
    funext fun x => ite_eq_right (lt.trans_le ((dim_le_leafCount x.row).trans (leafCount_le_length_bitsOf x))).not_ge
  simp only [silent, RandomFunction.success_eq_ex, Search.wins] at solves
  simp [PMF.prob, δ_pos.not_ge] at solves

/-- As `β ≤ 1/(4α)`, every solution is a vector that the distinguisher uses. -/
theorem sis [Gates.Lawful G] (E : HEnv := .trivial) : (sisArgs cSis k m q α δ).Sis (V.box h.wf V.blank E) := by
  obtain ⟨-, -, -, one_le, -, -, -, α_le, -, _, solves⟩ := id h
  have β_le : β ≤ 1 / (4 * α) := by
    rw [le_div_iff₀ (by positivity)] at α_le ⊢
    linarith
  refine ⟨rfl, le_two_pow_sisDigits .., QuantumCircuit.plain_box h.wf E, ‹_›, ?_⟩
  rw [QuantumCircuit.orc_box]
  refine le_trans (le_of_eq ?_) (solves.trans (SIS.success_mono _ β_le _))
  simp [sisArgs, cSis, mul_div_cancel₀]

end SolvesSIS

variable (G) in
/-- Witness for the hypotheses of Corollary 18.10 on the circuit: it returns the first unit vector. -/
theorem exists_solvesSIS [Gates.Lawful G] [Enc G] [Gates.Kitted G] (hk : 1 ≤ k) (hm : 1 ≤ m) (hq : 2 ≤ q) (hβ : 1 ≤ β)
    (le_α : 1 / (5 * β) ≤ α) (α_le : α ≤ 1 / (4 * β)) : ∃ (δ : ℚ) (V : QuantumCircuit G), SolvesSIS k m q β α δ V := by
  have neZero : NeZero q := ⟨by omega⟩
  let I := Matrix (Fin k) (Fin m) (ZMod q)
  let e : Fin m → ℤ := Pi.single ⟨0, hm⟩ 1
  obtain ⟨V, -, wf, returns⟩ := exists_solvesUpTo G (A := ⟨fun _ : I => True, fun _ z => z = e⟩)
    (fun _ _ => ⟨e, rfl⟩) (bitSize (0 : I))
  let 𝒪 : RandomFunction I fun _ => Fin m → ℤ := V.solver
  have wins : 2 / 3 ≤ (SIS k m q β).wins 0 (𝒪 0) := by
    refine (returns 0 trivial le_rfl).trans (PMF.pr_mono _ ?_)
    rintro _ ⟨_, rfl, rfl⟩
    exact ⟨_, rfl, by simp [SIS.sol_iff, e, Pi.single_apply, hβ]⟩
  have pos : 0 < 𝒪.success (SIS k m q β) (uniformLaw I) :=
    calc 0 < (uniformLaw I).prob {0} * (2 / 3) := by simp [PMF.real, Fintype.card_pos]
      _ = (uniformLaw I).expectation (Set.indicator {0} fun _ => 2 / 3) := (PMF.ex_indicator_const ..).symm
      _ ≤ _ := by
          rw [RandomFunction.success_eq_ex]
          refine PMF.ex_le_ex fun x _ => Set.indicator_apply_le' (fun zero => ?_) fun _ => PMF.pr_nonneg ..
          exact Set.mem_singleton_iff.1 zero ▸ wins
  obtain ⟨δ, δ_pos, δ_lt⟩ := exists_rat_btwn pos
  have δ_le : (δ : ℝ) ≤ 1 := δ_lt.le.trans (RandomFunction.success_le_one ..)
  exact ⟨δ, V, hk, hm, hq, hβ, mod_cast δ_pos, mod_cast δ_le, le_α, α_le, wf, neZero, δ_lt.le⟩

variable (G) in
/-- No assumption. P03 Corollary 18.10 (a). The hypotheses can be satisfied: `exists_solvesSIS`,
`exists_solvesSIS_total`. -/
theorem exists_distinguisherFromSIS [Gates.Lawful G] [Enc G] [Gates.Kitted G] :
    ∃ᵈ (s : Machine.Source) (C : ℕ), DistinguisherFromSIS G cSis C s.plain := by
  obtain ⟨_, _⟩ := Gates.Kitted.exists_letters (G := G)
  let _ := HMode.all.gates G
  let _ := Phase.none
  let Γ := Ctx.given fun z : ℕ × ℕ × ℕ × ℚ × QuantumCircuit G => (z.1, unary z.2.1, z.2.2)
  have given : Poly Γ fun z => (z.1, unary z.2.1, z.2.2) := .given
  have hV : Poly Γ fun z => z.2.2.2.2 := given.snd.snd.snd.snd
  let Par := ℕ × UnaryNumber × ℕ × ℚ × UnaryNumber × UnaryNumber
  have par : Poly (.of Par) fun w => w := .self
  have hα : Poly (.of Par) fun w => w.2.2.2.1 := par.snd.snd.snd.fst
  have hm : PolyU (.of Par) fun w => w.2.1.n := par.snd.fst
  have ins : PolyU (.of Par) fun w => w.2.2.2.2.1.n := par.snd.snd.snd.snd.fst
  have hk : PolyU (.of Par) fun w => min w.1 w.2.2.2.2.1.n :=
    .of_bd (par.fst.nat_min ins.toPoly) (ins.bd.of_le fun _ => min_le_right ..)
  obtain ⟨b, T, units⟩ := exists_sisUnit hk hm par.snd.snd.fst (polyU_sisDigits hm hα) hα ok_of ins
    par.snd.snd.snd.snd.snd
  have samples : PolyU Γ fun z => z.2.1 := given.snd.fst.un_length.congr fun _ => by simp
  have known :
      Γ.Le (.of Par) fun z => (z.1, ⟨z.2.1⟩, z.2.2.1, z.2.2.2.1, ⟨z.2.2.2.2.inputQubits⟩, ⟨z.2.2.2.2.outputQubits⟩) :=
    .call (given.fst.mk (samples.mk (given.snd.snd.fst.mk (given.snd.snd.snd.fst.mk (hV.circuit_a.mk hV.circuit_o)))))
  obtain ⟨s, C, time⟩ := ((units.poly.le known).hunit_circuit (units.cost.le known) hV).exists_fp
  refine ⟨s, C, fun k m q α V => (T (k, ⟨m⟩, q, α, ⟨V.inputQubits⟩, ⟨V.outputQubits⟩)).circuit V,
    fun k m q α a o => (T (k, ⟨m⟩, q, α, ⟨a⟩, ⟨o⟩)).template G, time C le_rfl, fun k m q β α δ V h => ?_⟩
  have wf := units.wf (k, ⟨m⟩, q, α, ⟨V.inputQubits⟩, ⟨V.outputQubits⟩)
  have tells : SisTells (min k V.inputQubits) m q (sisDigits m α) α _ _ :=
    units.tells (k, ⟨m⟩, q, α, ⟨V.inputQubits⟩, ⟨V.outputQubits⟩) (V.box h.wf V.blank (Letters.env G)) h.pos h.one_le_m
      (le_two_pow_sisDigits ..)
  rw [min_eq_left h.k_le] at tells
  obtain ⟨-, neZero, adv⟩ := (h.sis _).by (HUnit.plain_box wf (QuantumCircuit.plain_box _ _)) tells
  rw [← HUnit.test_circuit wf h.wf] at adv
  have law : _ = fun y : Samples _ _ m (min k V.inputQubits) => _ :=
    units.law (k, ⟨m⟩, q, α, ⟨V.inputQubits⟩, ⟨V.outputQubits⟩) (V.box h.wf V.blank (Letters.env G)) neZero
  rw [min_eq_left h.k_le, ← HUnit.test_circuit wf h.wf, QuantumCircuit.orc_box] at law
  obtain ⟨𝓢, _, carries, built⟩ := units.builds (k, ⟨m⟩, q, α, ⟨V.inputQubits⟩, ⟨V.outputQubits⟩) neZero _
    (Plug.ready_single (QuantumCircuit.plain_box (E := Letters.env G) h.wf))
  rw [Plug.socket_single, min_eq_left h.k_le] at built
  exact ⟨rfl, ⟨neZero, wf.circuit h.wf, adv⟩, congrFun law, wf.template,
    exists_copied_whole Gates.Equipped.own _ V wf, HUnit.calls_template.trans_le (units.calls _),
    𝓢, built, carries.template wf⟩

/-! ## Part (b) -/

private theorem ratio_sisArgs :
    (n * (sisArgs cSis k m q α δ).m / (sisArgs cSis k m q α δ).δ : ℝ) = 5 * (n * m / δ) := by
  simp only [sisArgs, cSis]
  push_cast
  rw [div_div_eq_mul_div]
  ring

namespace SolvesSIS

variable (h : SolvesSIS k m q β α δ V) (hn : 2 ≤ n)
include h hn

private theorem two_le : (2 : ℝ) ≤ n * m / δ := (h.valid (p := 0) (s := false)).two_le hn

private theorem ratio_mem :
    (n * (sisArgs cSis k m q α δ).m / (sisArgs cSis k m q α δ).δ : ℝ) ∈ Set.Ioc 0 ((n * m / δ : ℝ) ^ 4) := by
  rw [ratio_sisArgs]
  constructor <;> logs [h.two_le hn]

theorem count_le (valid : (sisArgs cSis k m q α δ).Valid) (i : ℕ) :
    ((sisArgs cSis k m q α δ).count n (eB i) * 1 : ℕ) ≤ (n * m / δ : ℝ) ^ (8 * eB i) := by
  obtain ⟨ratio_pos, ratio_le⟩ := h.ratio_mem hn
  rw [mul_one]
  calc _ ≤ _ := valid.count_le hn le_rfl
    _ ≤ ((n * m / δ : ℝ) ^ 4) ^ (2 * eB i) := pow_le_pow_left₀ ratio_pos.le ratio_le _
    _ = _ := by rw [← pow_mul, ← mul_assoc, show 4 * 2 = 8 from rfl]

/-- `1/α ≤ 5 β` and `ln (C₀ n m/δ) ≤ C ℓ_δ`. -/
theorem factor_le :
    (sisArgs cSis k m q α δ).factor cB n ≤ (5 * cB : ℕ) * n ^ (5 / 4 : ℝ) * √(log (n * m / δ) * β) := by
  obtain ⟨ratio_pos, ratio_le⟩ := h.ratio_mem hn
  have log_pos : 0 < log (n * m / δ) := log_pos (one_lt_two.trans_le (h.two_le hn))
  have ell_le : (sisArgs cSis k m q α δ).ell n ≤ 4 * log (n * m / δ) :=
    (log_le_log ratio_pos ratio_le).trans_eq (by simp)
  have inv_le : 1 / α ≤ 5 * β := (one_div_le h.cast_pos (by positivity)).2 h.le_α
  calc _ ≤ cB * n ^ (5 / 4 : ℝ) * √(4 * log (n * m / δ)) * (α : ℝ) ^ (-1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (by gcongr) (rpow_nonneg h.cast_pos.le _)
    _ ≤ _ := by logs [h.cast_pos]

end SolvesSIS

variable (G)

/-- The situations of Corollary 18.10 (b). -/
private structure SisCase (ξ : ℝ) : Type where
  (k m q n : ℕ)
  (α δ : ℚ)
  β : ℝ
  V : QuantumCircuit G
  B : RatMatrix n n
  solves : SolvesSIS k m q β α δ V
  range : (sisArgs cSis k m q α δ).InRange ξ cB n
  basis : HasIndependentColumns B

/-- The input of the algorithm of Theorem B is computed from that of the algorithm of (b). -/
private theorem poly_sisCase {ξ : ℝ} :
    Poly (told (fun j : SisCase G ξ => j.n + j.m + ⌈1 / j.δ⌉₊) fun j =>
        (((j.k, j.m, j.q, j.α, j.δ), j.B), unary j.V.inputQubits, unary j.V.outputQubits))
      fun j => ((⟨⟨sisArgs cSis j.k j.m j.q j.α j.δ, j.n⟩, j.range⟩ : Dom (·.InRange ξ cB)), j.B) := by
  let Γ := told (fun j : SisCase G ξ => j.n + j.m + ⌈1 / j.δ⌉₊) fun j =>
    (((j.k, j.m, j.q, j.α, j.δ), j.B), unary j.V.inputQubits, unary j.V.outputQubits)
  have given :
      Poly Γ fun j => (UnaryNumber.mk (j.n + j.m + ⌈1 / j.δ⌉₊), ((j.k, j.m, j.q, j.α, j.δ), j.B), unary j.V.inputQubits,
      unary j.V.outputQubits) := .given
  have unary_bd : PBd Γ fun j => j.n + j.m + ⌈1 / j.δ⌉₊ := PolyU.bd given.fst
  have input_bd : PBd Γ fun j => j.V.inputQubits := given.snd.snd.fst.un_length.bd.of_le fun _ => by simp
  have args : Poly Γ fun j => (j.k, j.m, j.q, j.α, j.δ) := given.snd.fst.fst
  have hB : Poly Γ fun j => j.B := given.snd.fst.snd
  have hk : PolyU Γ fun j => j.k := .of_bd args.fst (input_bd.of_le fun j => j.solves.k_le)
  have hm : PolyU Γ fun j => j.m := .of_bd args.snd.fst (unary_bd.of_le fun _ => by omega)
  have hn : PolyU Γ fun j => j.n := hB.enum_of_matrix.un
  have hα : Poly Γ fun j => j.α := args.snd.snd.snd.fst
  have hδ : Poly Γ fun j => j.δ / cSis := args.snd.snd.snd.snd.rat_div (.const _)
  have inv_le (j : SisCase G ξ) : ⌈1 / (j.δ / cSis)⌉₊ ≤ 5 * (j.n + j.m + ⌈1 / j.δ⌉₊) := by
    rw [Nat.ceil_le, one_div_div, cSis, div_eq_mul_one_div]
    push_cast
    gcongr
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_left (by positivity))
  have hinv : PolyU Γ fun j => ⌈1 / (j.δ / cSis)⌉₊ := .of_bd (by poly) (((PBd.const 5).mul unary_bd).of_le inv_le)
  exact Poly.mk ((poly_at_mk hk hm args.snd.snd.fst (polyU_sisDigits hm hα) hα hδ hinv (.const false) hn).of_enc
    fun _ => rfl) hB

/-- No assumption. Corollary 18.10 (b), for the numbers `ξ` of the level `i`.
The hypotheses can be satisfied: `exists_sisRange`. -/
theorem exists_sivpFromSIS [Gates.Lawful G] [Enc G] [Gates.Turned G] (i : ℕ) :
    ∃ᵈ (s : MadeA) (s' : MadeM) (d : ℕ), ∀ ξ, 1 ≤ ξ → IsLevel ξ i →
    SIVPFromSIS G ξ cSis cB (5 * cB) (8 * eB i) (.made s s' d) := by
  obtain ⟨τ₀, words⟩ := exists_words G
  obtain ⟨s, s', d, forms⟩ := exists_obeying words (toAlg_sis i) (κ := SisCase G (xi i))
    (u := fun j => j.n + j.m + ⌈1 / j.δ⌉₊)
    (g := fun j => ((j.k, j.m, j.q, j.α, j.δ), j.B)) (V := (·.V)) (i := fun j => ⟨⟨_, _⟩, j.range⟩) (x := (·.B))
    (·.solves.wf) (·.basis) (poly_sisCase G)
    (fun given => by poly [given.snd.enum_of_matrix.un, given.fst.snd.fst, given.fst.snd.snd.snd.snd])
    fun j => j.solves.one_le_m.trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
  refine ⟨s, s', d, fun ξ one_le le =>
    ⟨sivpMethods, inferInstance, cLv, i, quickB, ⟨by decide, cLv_le_cB⟩, le, fun φ => ?_⟩⟩
  obtain ⟨E, _, red, both⟩ := forms φ
  refine ⟨Form.quickTurns words, fun k m q n β α δ V solves range => ?_⟩
  replace range : (sisArgs cSis k m q α δ).InRange (xi i) cB n := range.mono one_le le.le
  obtain ⟨valid, two_le, -⟩ := id range
  refine ⟨fun B basis => ?_, fun B basis => (both ⟨k, m, q, n, α, δ, β, V, B, solves, range, basis⟩).2⟩
  refine ((both ⟨k, m, q, n, α, δ, β, V, B, solves, range, basis⟩).1 _ (solves.count_le two_le valid i)).mono
    fun μ hμ => ?_
  exact (red.le_wins (w := (⟨⟨_, n⟩, range⟩, ⟨V.inputQubits⟩, ⟨V.outputQubits⟩)) (solves.sis E) hμ basis).trans
    ((sub_SIVP (solves.factor_le two_le)).wins_le basis _)

end QL.P03
