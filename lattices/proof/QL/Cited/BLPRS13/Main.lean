/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Prob.Measure.Kernel
import QL.Prob.Measure.PiMix
public import QL.Cited.BLPRS13.Extended

/-! # BLPRS13, Section 4.3: reducing to a binary secret; Theorem 4.1: the three reductions -/

public section

namespace QL.BLPRS

open MeasureTheory Common Real

variable {k n m q : ℕ} [NeZero q] {ε δ β γ : ℝ}

/-! ## The three transformations -/

/-- The transformation of `𝓑₁`: `(C, A, Nᵀ z) ↦ (A, Aᵀ z - Nᵀ z + ê)`. -/
@[expose] noncomputable def toBin (z : Fin n → ℤ) (γ : ℝ) (x : Ext k n q m) : Measure (Fin m → Pair n q) :=
  .pi fun i => (realGaussian γ).map fun e : ℝ =>
    (x.2.1 i, ZMod.toAddCircle (x.2.1 i ⬝ᵥ (fun j => (z j : ZMod q)) - ((x.2.2 i : ℤ) : ZMod q)) + (e : UnitAddCircle))

/-- The transformation of `𝓑₂`, for one sample: `(B, b) ↦ (q Cᵀ B + N, b)`. -/
@[expose] noncomputable def widen (C : Fin n → Fin k → ZMod q) (β : ℝ) (x : Pair k q) : Measure (Pair n q) :=
  (zGauss (q * β) 0).toMeasure.map fun e => (noisy C x.1 e, x.2)

variable (n) in
/-- The transformation of `𝓑₂`: one uniform `C` for all samples. -/
@[expose] noncomputable def widenAll (β : ℝ) (x : Fin m → Pair k q) : Measure (Fin m → Pair n q) :=
  (uniformLaw (Fin n → Fin k → ZMod q)).mix fun C => .pi fun i => widen C β (x i)

/-- The transformation of `𝓑₃`: `(C, A) ↦ (A, u)`. -/
@[expose] noncomputable def toUnif (x : Ext k n q m) : Measure (Fin m → Pair n q) :=
  .pi fun i => (volume : Measure UnitAddCircle).map (x.2.1 i, ·)

instance (z : Fin n → ℤ) (x : Ext k n q m) : IsProbabilityMeasure (toBin z γ x) := by
  unfold toBin
  infer_instance

instance (x : Ext k n q m) : IsProbabilityMeasure (toUnif x) := by
  unfold toUnif
  infer_instance

theorem isRandom_toBin (z : Fin n → ℤ) (γ : ℝ) : IsRandom (toBin (k := k) (m := m) (q := q) z γ) :=
  .of_countable fun _ => inferInstance

theorem isRandom_widen (C : Fin n → Fin k → ZMod q) (β : ℝ) : IsRandom (widen C β) := by
  have first : Measurable fun p : (Fin k → ZMod q) × (Fin n → ℤ) => noisy C p.1 p.2 := measurable_of_countable _
  exact (IsRandom.const _).map₂ ((first.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd)

theorem isRandom_widenAll (β : ℝ) : IsRandom (widenAll (k := k) (m := m) (q := q) n β) :=
  .mix (fun C => .pi fun _ => isRandom_widen C β) _

theorem isRandom_toUnif : IsRandom (toUnif (k := k) (n := n) (m := m) (q := q)) :=
  .of_countable fun _ => inferInstance

/-! ## The algorithms for extended LWE -/

variable {T : (Fin m → Pair n q) → ℝ}

variable (k) in
/-- The algorithm `𝓑₁`, which chooses `z` uniformly in `{0, 1}^n`. -/
@[expose] noncomputable def viaBin (hT : IsAcceptanceFunction T) (γ : ℝ) : ExtAlg (Fin n → Bool) k n q m where
  law := uniformLaw _
  vec := binVec
  test z := after (toBin (binVec z) γ) T
  isAccept _ := hT.after (isRandom_toBin ..)

variable (k) in
/-- The algorithm `𝓑₃`, which chooses `z = 0`. -/
@[expose] noncomputable def viaUnif (hT : IsAcceptanceFunction T) : ExtAlg (Fin n → Bool) k n q m where
  law := .pure fun _ => false
  vec := binVec
  test _ := after toUnif T
  isAccept _ := hT.after isRandom_toUnif

/-- The noise rate `α' = (β² ‖z‖² + γ²)^(1/2)` of the hybrid `H₀`. -/
@[expose] noncomputable def rate (β γ : ℝ) (z : Fin n → ℤ) : ℝ := √(β ^ 2 * (z ⬝ᵥ z : ℤ) + γ ^ 2)

/-! ## The hybrids -/

section
variable (χ : PMF (Fin n → ℤ)) (z : Fin n → ℤ) (F : (Fin n → ZMod q) → ℤ → Measure (Pair n q))
  [∀ a y, IsProbabilityMeasure (F a y)]

/-- A transformation that acts column by column, applied to `(C, Â, Nᵀ z)`. -/
private theorem extLwe_mix : ((extLwe k q m χ z).mix fun x => Measure.pi fun i => F (x.2.1 i) (x.2.2 i)) =
    (uniformLaw (Fin n → Fin k → ZMod q)).mix fun C => Measure.pi fun _ : Fin m =>
      (uniformLaw (Fin k → ZMod q)).mix fun s => χ.mix fun e => F (noisy C s e) (e ⬝ᵥ z) := by
  simp only [extLwe, PMF.uniform_prod, PMF.mix_bind, PMF.mix_map, pi_mix, PMF.pi_uniform]

/-- The same transformation, applied to `(C, A, Nᵀ z)`. -/
private theorem extUnif_mix : ((extUnif k q m χ z).mix fun x => Measure.pi fun i => F (x.2.1 i) (x.2.2 i)) =
    Measure.pi fun _ : Fin m => (uniformLaw (Fin n → ZMod q)).mix fun a => χ.mix fun e => F a (e ⬝ᵥ z) := by
  simp only [extUnif, PMF.uniform_prod, PMF.mix_bind, PMF.mix_map, pi_mix, PMF.pi_uniform, PMF.mix_const]

end

/-- The law of `b + ê`, for `b ∈ 𝕋_q`. -/
private noncomputable abbrev blurred (γ : ℝ) (b : ZMod q) : Measure UnitAddCircle :=
  (realGaussian γ).map fun e : ℝ => ZMod.toAddCircle b + (e : UnitAddCircle)

private theorem map_blurred {d : ℕ} (a : Fin d → ZMod q) (b : ZMod q) :
    (blurred γ b).map (a, ·) = (realGaussian γ).map fun e : ℝ => (a, ZMod.toAddCircle b + (e : UnitAddCircle)) :=
  Measure.map_map (by fun_prop) (by fun_prop)

/-- The law of `(a, ⟨a, z⟩ - y + ê)`. -/
private noncomputable abbrev binSample (γ : ℝ) (z : Fin n → ℤ) (a : Fin n → ZMod q) (y : ℤ) : Measure (Pair n q) :=
  (blurred γ (a ⬝ᵥ (fun j => (z j : ZMod q)) - (y : ZMod q))).map (a, ·)

private theorem toBin_eq (z : Fin n → ℤ) :
    toBin z γ = fun x : Ext k n q m => Measure.pi fun i => binSample γ z (x.2.1 i) (x.2.2 i) := by
  simp only [map_blurred]
  rfl

variable (m) in
/-- The samples `(Â, b)`, `Â = q Cᵀ B + N`, where `κ s` is the law of the entry of `b` for the column `s` of `B`. -/
private noncomputable abbrev hatSamples (β : ℝ) (κ : (Fin k → ZMod q) → Measure UnitAddCircle)
    (C : Fin n → Fin k → ZMod q) : Measure (Fin m → Pair n q) :=
  .pi fun _ => (uniformLaw (Fin k → ZMod q)).mix fun s => (zGauss (q * β) 0).mix fun e => (κ s).map (noisy C s e, ·)

variable (k n m q)

/-- `H₁ = (A, Aᵀ z - Nᵀ z + ê)` -/
private noncomputable abbrev hybridOne (β γ : ℝ) : Measure (Fin m → Pair n q) :=
  (uniformLaw (Fin n → Bool)).mix fun z => (extUnif k q m (zGauss (q * β) 0) (binVec z)).mix (toBin (binVec z) γ)

/-- `H₂ = (Â, Âᵀ z - Nᵀ z + ê)` -/
private noncomputable abbrev hybridTwo (β γ : ℝ) : Measure (Fin m → Pair n q) :=
  (uniformLaw (Fin n → Bool)).mix fun z => (extLwe k q m (zGauss (q * β) 0) (binVec z)).mix (toBin (binVec z) γ)

/-- `H₃ = (Â, Bᵀ s + ê)` -/
private noncomputable abbrev hybridThree (β γ : ℝ) : Measure (Fin m → Pair n q) :=
  (uniformLaw ((Fin n → Fin k → ZMod q) × (Fin k → ZMod q))).mix fun p =>
    hatSamples m β (fun b => blurred γ (b ⬝ᵥ p.2)) p.1

/-- `H₄ = (Â, u)` -/
private noncomputable abbrev hybridFour (β : ℝ) : Measure (Fin m → Pair n q) :=
  (uniformLaw (Fin n → Fin k → ZMod q)).mix (hatSamples m β fun _ => volume)

variable {k n m q}

/-- By Lemma 2.9, `-⟨N_i, z⟩ + ê_i` is close to `D_α'`. -/
private theorem tv_noise (hε : 0 < ε) (hε' : ε < 1 / 2) (hn : 1 ≤ n) (hβ : √2 * etaBound n ε / q ≤ β)
    (hγ : γ = √n * β) {z : Fin n → ℤ} (hz : z ⬝ᵥ z ≤ n) :
    ((zGauss (q * β) 0).mix fun e => (realGaussian γ).map (-((e ⬝ᵥ z : ℤ) / q : ℝ) + ·)).totalVariation
      (realGaussian (rate β γ z)) ≤ 4 * ε := by
  have q_pos : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have β_pos : 0 < β := hβ.trans_lt' (by positivity)
  have γ_pos : 0 < γ := by rw [hγ]; positivity
  let w : Fin n → ℝ := fun j => -(z j / q)
  have scaled : (q * β) ^ 2 * w ⬝ᵥ w = β ^ 2 * (z ⬝ᵥ z : ℤ) := by
    simp only [w, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have short : (q * β) ^ 2 * w ⬝ᵥ w ≤ γ ^ 2 :=
    calc (q * β) ^ 2 * w ⬝ᵥ w = β ^ 2 * (z ⬝ᵥ z : ℤ) := scaled
      _ ≤ β ^ 2 * n := by gcongr; exact_mod_cast hz
      _ = γ ^ 2 := by rw [hγ, mul_pow, sq_sqrt n.cast_nonneg, mul_comm]
  have inner (e : Fin n → ℤ) : w ⬝ᵥ (fun i => e i - (0 : Fin n → ℝ) i) = -((e ⬝ᵥ z : ℤ) / q : ℝ) := by
    simp only [w, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div, ← Finset.sum_neg_distrib, Pi.zero_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  simpa only [inner, scaled, rate] using
    tv_inner_add_realGaussian_of_le hε hε' hn ((div_le_iff₀' q_pos).1 hβ) γ_pos.le w 0 short

/-- Equation (4.3), for one sample. -/
private theorem tv_hide (hε : 0 < ε) (hε' : ε < 1 / 2) (hn : 1 ≤ n) (hβ : √2 * etaBound n ε / q ≤ β)
    (hγ : γ = √n * β) {z : Fin n → ℤ} (hz : z ⬝ᵥ z ≤ n) :
    ((uniformLaw (Fin n → ZMod q)).mix fun a => (zGauss (q * β) 0).mix fun e => binSample γ z a (e ⬝ᵥ z)).totalVariation
      (torusSample (rate β γ z) (q := q) fun j => z j) ≤ 4 * ε := by
  rw [torusSample_eq_mix]
  refine PMF.tv_mix_mix_le _ _ _ fun a => ?_
  let sample (x : ℝ) : Pair n q := (a, ZMod.toAddCircle (a ⬝ᵥ fun j => (z j : ZMod q)) + (x : UnitAddCircle))
  have meas : Measurable sample := by fun_prop
  have shift (y : ℤ) : binSample γ z a y = ((realGaussian γ).map (-(y / q : ℝ) + ·)).map sample := by
    rw [binSample, map_blurred, Measure.map_map meas (by fun_prop)]
    congr 1 with x : 1
    rw [map_sub, ZMod.toAddCircle_intCast, sub_eq_add_neg, add_assoc]
    rfl
  simp only [shift, ← PMF.map_mix _ _ meas]
  exact (Measure.tv_map_le _ _ meas).trans (tv_noise hε hε' hn hβ hγ hz)

/-- Equation (4.3). -/
private theorem tv_hybridOne (hε : 0 < ε) (hε' : ε < 1 / 2) (hn : 1 ≤ n) (hβ : √2 * etaBound n ε / q ≤ β)
    (hγ : γ = √n * β) : (hybridOne k n m q β γ).totalVariation (lweLaw m q (binSecret n) (rate β γ)) ≤ 4 * m * ε := by
  rw [lweLaw_eq_mix, binSecret_eq, PMF.mix_map]
  refine PMF.tv_mix_mix_le _ _ _ fun z => ?_
  rw [toBin_eq, extUnif_mix _ _ (binSample γ (binVec z))]
  calc _ ≤ ∑ _ : Fin m, 4 * ε :=
        (Measure.tv_pi_le ..).trans (Finset.sum_le_sum fun _ _ => tv_hide hε hε' hn hβ hγ (binVec_dot_self_le z))
    _ = 4 * m * ε := by simp; ring

/-- Equation (4.4). -/
private theorem adv_viaBin (hT : IsAcceptanceFunction T) :
    (viaBin k hT γ).adv (zGauss (q * β) 0) = adv T (hybridTwo k n m q β γ) (hybridOne k n m q β γ) := by
  rw [ExtAlg.adv, PMF.HasEx.ex_sub, adv]
  simp only [hT.integral_mix]
  rfl

/-- `Âᵀ z - Nᵀ z = q Bᵀ C z`, for one column. -/
private theorem noisy_dotProduct_sub {q : ℕ} (C : Fin n → Fin k → ZMod q) (s : Fin k → ZMod q) (e z : Fin n → ℤ) :
    noisy C s e ⬝ᵥ (fun j => (z j : ZMod q)) - ((e ⬝ᵥ z : ℤ) : ZMod q) = s ⬝ᵥ ∑ j, (z j : ZMod q) • C j := by
  rw [dotProduct_sum, dotProduct, sub_eq_iff_eq_add, dotProduct, Int.cast_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_smul, dotProduct_comm, noisy, smul_eq_mul, Int.cast_mul]
  ring

/-- Equation (4.5): `H₂` and `H₃` are derived from `(C, q C z)` and `(C, s)`. -/
private theorem tv_hybridThree (hδ : 0 < δ) (hn : k * logb 2 q + 2 * logb 2 (1 / δ) ≤ n) :
    (hybridTwo k n m q β γ).totalVariation (hybridThree k n m q β γ) ≤ δ := by
  have derived : hybridTwo k n m q β γ = ((uniformLaw (Fin n → Fin k → ZMod q)).bind fun C =>
      (binSecret n).map fun z => (C, ∑ j, (z j : ZMod q) • C j)).mix fun p =>
        hatSamples m β (fun b => blurred γ (b ⬝ᵥ p.2)) p.1 := by
    simp only [PMF.mix_bind, binSecret_eq, PMF.mix_map]
    rw [PMF.mix_comm, hybridTwo]
    congr 1 with z : 1
    rw [toBin_eq, extLwe_mix _ _ (binSample γ (binVec z))]
    simp only [binSample, noisy_dotProduct_sub]
  rw [derived]
  exact (PMF.tv_mix_le ..).trans (hash_binary hδ hn)

/-- The transformation of `𝓑₂` turns `(B, b)` into `(Â, b)`. -/
private theorem pi_bind_widenAll (κ : (Fin k → ZMod q) → Measure UnitAddCircle) [∀ s, IsProbabilityMeasure (κ s)] :
    (Measure.pi fun _ : Fin m => (uniformLaw (Fin k → ZMod q)).mix fun s => (κ s).map (s, ·)).bind (widenAll n β) =
      (uniformLaw (Fin n → Fin k → ZMod q)).mix (hatSamples m β κ) := by
  have column (C : Fin n → Fin k → ZMod q) (s) : ((κ s).map (s, ·)).bind (widen C β) =
      (zGauss (q * β) 0).mix fun e => (κ s).map (noisy C s e, ·) := by
    rw [Measure.bind_map _ measurable_prodMk_left (isRandom_widen C β).measurable]
    simp only [widen, PMF.toMeasure_map _ _ (measurable_of_countable _), PMF.toMeasure_map_eq_mix_dirac]
    rw [Measure.bind_mix_comm _ _ fun e => Measure.measurable_dirac.fun_comp measurable_prodMk_left]
    simp only [Measure.bind_dirac_eq_map _ measurable_prodMk_left]
  unfold widenAll
  rw [Measure.bind_mix_comm _ _ fun C => (IsRandom.pi fun _ => isRandom_widen C β).measurable]
  congr 1 with C : 1
  rw [IsRandom.pi_bind fun _ => isRandom_widen C β]
  simp only [PMF.bind_mix _ _ (isRandom_widen C β).measurable, column]

/-- Equation (4.6). -/
private theorem adv_after_widenAll (hT : IsAcceptanceFunction T) :
    adv (after (widenAll n β) T) (lweLaw m q (anySecret k q) fun _ => γ) (unifLaw k m q) =
      adv T (hybridThree k n m q β γ) (hybridFour k n m q β) := by
  have lwe : (lweLaw m q (anySecret k q) fun _ => γ).bind (widenAll n β) = hybridThree k n m q β γ := by
    rw [lweLaw_anySecret, PMF.bind_mix _ _ (isRandom_widenAll β).measurable, hybridThree, PMF.mix_uniform_prod,
      PMF.mix_comm]
    simp only [torusSample_eq_mix, ← map_blurred, pi_bind_widenAll]
  have uniform : (unifLaw k m q).bind (widenAll n β) = hybridFour k n m q β := by
    rw [unifLaw, unifPair_eq_mix, pi_bind_widenAll fun _ => volume]
  rw [adv_after hT (isRandom_widenAll β), lwe, uniform]

/-- Equation (4.7); `H₅ = (A, u)` is the uniform distribution. -/
private theorem adv_viaUnif (hT : IsAcceptanceFunction T) :
    (viaUnif k hT).adv (zGauss (q * β) 0) = adv T (hybridFour k n m q β) (unifLaw n m q) := by
  have lwe (z) : (extLwe k q m (zGauss (q * β) 0) z).mix toUnif = hybridFour k n m q β :=
    extLwe_mix _ _ fun a _ => (volume : Measure UnitAddCircle).map (a, ·)
  have uniform (z) : (extUnif k q m (zGauss (q * β) 0) z).mix toUnif = unifLaw n m q := by
    refine (extUnif_mix _ _ fun a _ => (volume : Measure UnitAddCircle).map (a, ·)).trans ?_
    simp only [PMF.mix_const, unifLaw, unifPair_eq_mix]
  rw [adv, ← lwe (binVec fun _ => false), ← uniform (binVec fun _ => false), hT.integral_mix, hT.integral_mix]
  exact congrArg abs (PMF.ex_pure ..)

/-! ## The lemma -/

/-- BLPRS13 Lemma 4.9; the three terms are the advantages of `𝓑₁`, `𝓑₂` and `𝓑₃`. -/
theorem adv_binary_le (hε : 0 < ε) (hε' : ε < 1 / 2) (hδ : 0 < δ) (hn₀ : 1 ≤ n)
    (hn : k * logb 2 q + 2 * logb 2 (1 / δ) ≤ n) (hβ : √2 * etaBound n ε / q ≤ β) (hγ : γ = √n * β) (hT :
      IsAcceptanceFunction T) :
    adv T (lweLaw m q (binSecret n) (rate β γ)) (unifLaw n m q) ≤
      (viaBin k hT γ).adv (zGauss (q * β) 0) +
      adv (after (widenAll n β) T) (lweLaw m q (anySecret k q) fun _ => γ) (unifLaw k m q) +
      (viaUnif k hT).adv (zGauss (q * β) 0) + 4 * m * ε + δ := by
  rw [adv_viaBin, adv_after_widenAll hT, adv_viaUnif]
  set H₀ := lweLaw m q (binSecret n) (rate β γ)
  set H₁ := hybridOne k n m q β γ
  set H₂ := hybridTwo k n m q β γ
  set H₃ := hybridThree k n m q β γ
  set H₄ := hybridFour k n m q β
  set H₅ := unifLaw n m q
  have hidden : adv T H₁ H₀ ≤ 4 * m * ε := (hT.abs_integral_sub_le_tv ..).trans (tv_hybridOne hε hε' hn₀ hβ hγ)
  have hashed : adv T H₂ H₃ ≤ δ := (hT.abs_integral_sub_le_tv ..).trans (tv_hybridThree hδ hn)
  calc adv T H₀ H₅ ≤ adv T H₀ H₁ + adv T H₁ H₅ := adv_triangle ..
    _ ≤ adv T H₀ H₁ + (adv T H₁ H₂ + adv T H₂ H₅) := by gcongr; exact adv_triangle ..
    _ ≤ adv T H₀ H₁ + (adv T H₁ H₂ + (adv T H₂ H₃ + adv T H₃ H₅)) := by gcongr; exact adv_triangle ..
    _ ≤ adv T H₀ H₁ + (adv T H₁ H₂ + (adv T H₂ H₃ + (adv T H₃ H₄ + adv T H₄ H₅))) := by gcongr; exact adv_triangle ..
    _ ≤ _ := by linarith [adv_comm T H₀ H₁, adv_comm T H₁ H₂]

/-- In the proof of Lemma 4.9: `α' ≤ √(2n) β = α`. -/
theorem Wins.le_adv_rate {ζ : ℝ} (hn : 1 ≤ n) (hβ : 0 < β) (h : Wins T (binSecret n) (√(2 * n) * β) ζ) :
    ζ ≤ adv T (lweLaw m q (binSecret n) (rate β (√n * β))) (unifLaw n m q) := by
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine h.le_adv (fun z => sqrt_pos.2 ?_) fun z hz => ?_
  · have norm_nonneg : (0 : ℝ) ≤ (z ⬝ᵥ z : ℤ) := mod_cast Finset.sum_nonneg fun j _ => mul_self_nonneg (z j)
    positivity
  · obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc β ^ 2 * (binVec z ⬝ᵥ binVec z : ℤ) + (√n * β) ^ 2 ≤ β ^ 2 * n + (√n * β) ^ 2 := by
          gcongr
          exact_mod_cast binVec_dot_self_le z
      _ = (√(2 * n) * β) ^ 2 := by
          rw [mul_pow, mul_pow, sq_sqrt n_pos.le, sq_sqrt (by positivity)]
          ring

/-! ## The trivial reduction -/

/-- The trivial reduction, for one sample: one more coordinate `a₀` with the secret `s₀`, and noise of width `w`. -/
@[expose] noncomputable def pad (s₀ a₀ : ZMod q) (w : ℝ) (x : Pair k q) : Measure (Pair (k + 1) q) :=
  (realGaussian w).map fun e : ℝ => (Fin.cons a₀ x.1, x.2 + ZMod.toAddCircle (a₀ * s₀) + (e : UnitAddCircle))

theorem isRandom_pad (s₀ a₀ : ZMod q) (w : ℝ) : IsRandom (pad (k := k) s₀ a₀ w) := by
  have cons : Measurable fun a : Fin k → ZMod q => (Fin.cons a₀ a : Fin (k + 1) → ZMod q) := measurable_of_countable _
  exact (IsRandom.const _).map₂ ((cons.comp measurable_fst.fst).prodMk (by fun_prop))

/-- The trivial reduction: one uniform `s₀`, and a uniform `a₀` for each sample. -/
@[expose] noncomputable def padAll (w : ℝ) (x : Fin m → Pair k q) : Measure (Fin m → Pair (k + 1) q) :=
  (uniformLaw (ZMod q)).mix fun s₀ => (uniformLaw (Fin m → ZMod q)).mix fun a₀ => .pi fun i => pad s₀ (a₀ i) w (x i)

theorem isRandom_padAll (w : ℝ) : IsRandom (padAll (k := k) (m := m) (q := q) w) :=
  .mix (fun s₀ => .mix (fun a₀ : Fin m → ZMod q => .pi fun i => isRandom_pad s₀ (a₀ i) w) _) _

/-- The sample is enlarged as in Lemma 4.3, with `U = I`, and noise is added. -/
private theorem mix_bind_pad (s₀ : ZMod q) (w : ℝ) (μ : Measure (Pair k q)) [IsProbabilityMeasure μ] :
    ((uniformLaw (ZMod q)).mix fun a₀ => μ.bind (pad s₀ a₀ w)) =
      (((uniformLaw (ZMod q)).mix fun a₀ => μ.map (enlarge 1 s₀ a₀)).prod (Lwe.torusNoise w)).map fun z =>
        (z.1.1, z.1.2 + z.2) := by
  rw [PMF.mix_prod, PMF.map_mix _ _ (by fun_prop)]
  congr 1 with a₀ : 1
  rw [Measure.map_prod_eq_bind _ _ (by fun_prop),
    Measure.bind_map _ (by fun_prop) (Measure.measurable_map_right _ (by fun_prop))]
  congr 1 with x : 1
  rw [Lwe.torusNoise, Measure.map_map (by fun_prop) (by fun_prop)]
  simp [pad, enlarge, Function.comp_def, mul_comm]

private theorem pi_bind_padAll (w : ℝ) (μ : Measure (Pair k q)) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin m => μ).bind (padAll w) =
      (uniformLaw (ZMod q)).mix fun s₀ => .pi fun _ => (uniformLaw (ZMod q)).mix fun a₀ => μ.bind (pad s₀ a₀ w) := by
  have each (s₀) (a₀ : Fin m → ZMod q) : IsRandom fun x : Fin m → Pair k q => .pi fun i => pad s₀ (a₀ i) w (x i) :=
    .pi fun i => isRandom_pad s₀ (a₀ i) w
  have _ (s₀ a₀ : ZMod q) : IsProbabilityMeasure (μ.bind (pad s₀ a₀ w)) := (isRandom_pad ..).isProbabilityMeasure_bind
  unfold padAll
  rw [Measure.bind_mix_comm _ _ fun s₀ => (IsRandom.mix (each s₀) _).measurable]
  congr 1 with s₀ : 1
  rw [Measure.bind_mix_comm _ _ fun a₀ => (each s₀ a₀).measurable, pi_mix, PMF.pi_uniform]
  congr 1 with a₀ : 1
  exact IsRandom.pi_bind (fun i => isRandom_pad s₀ (a₀ i) w) _

private theorem lweLaw_bind_padAll (α w : ℝ) : (lweLaw m q (anySecret k q) fun _ => α).bind (padAll w) =
    lweLaw m q (anySecret (k + 1) q) fun _ => √(α ^ 2 + w ^ 2) := by
  rw [lweLaw_anySecret, lweLaw_anySecret, PMF.bind_mix _ _ (isRandom_padAll w).measurable]
  simp only [pi_bind_padAll, mix_bind_pad]
  rw [PMF.mix_comm, mix_uniformLaw_vecMul isUnit_one]
  simp only [mix_enlarge_lwe isUnit_one, torusSample_prod_map_add]

private theorem unifLaw_bind_padAll (w : ℝ) : (unifLaw k m q).bind (padAll w) = unifLaw (k + 1) m q := by
  simp only [unifLaw, pi_bind_padAll, mix_bind_pad, mix_enlarge_uniformLaw isUnit_one, unifPair_prod_map_add,
    PMF.mix_const]

/-- The trivial reduction from `LWE_(k,m,q,α)` to `LWE_(k+1,m,q,γ)`, `γ² = α² + w²`, incurs no loss. -/
theorem adv_after_padAll (α w : ℝ) {T : (Fin m → Pair (k + 1) q) → ℝ} (hT : IsAcceptanceFunction T) :
    adv (after (padAll w) T) (lweLaw m q (anySecret k q) fun _ => α) (unifLaw k m q) =
      adv T (lweLaw m q (anySecret (k + 1) q) fun _ => √(α ^ 2 + w ^ 2)) (unifLaw (k + 1) m q) := by
  rw [adv_after hT (isRandom_padAll w), lweLaw_bind_padAll, unifLaw_bind_padAll]

/-! ## The reductions as compositions of those of the lemmas -/

variable [NeZero n] [NeZero m]

section
variable (h : n ≤ m) (α : ℝ)

/-- The test that Lemmas 4.8, 4.7 (with `r = α`, `ξ = 2`) and 4.3 make of an algorithm for extended LWE that chooses
the binary vector `z` with the law `ν` and then applies `S z`. -/
@[expose] noncomputable def fromExt (ν : PMF (Fin n → Bool)) (S : (Fin n → Bool) → Ext (k + 1) n q m → ℝ) :
    (Fin m → Pair k q) → ℝ :=
  afterFirst h fun y => ν.expectation fun z =>
    after (hint (binVec z) (binU z) 2 α α) (afterSpread (zGauss (q * (√5 * α)) 0) (binVec z) (S z)) y

/-- The test after the `i`-th reduction. -/
@[expose] noncomputable def afterRed (i : Fin 3) (T : (Fin m → Pair n q) → ℝ) : (Fin m → Pair k q) → ℝ :=
  match i with
  | 0 => fromExt h α (uniformLaw _) fun z => after (toBin (binVec z) (√n * (√5 * α))) T
  | 1 => after (padAll (√(5 * n - 1) * α)) (after (widenAll n (√5 * α)) T)
  | 2 => fromExt h α (.pure fun _ => false) fun _ => after toUnif T

private theorem fromExt_eq {𝒜 : ExtAlg (Fin n → Bool) (k + 1) n q m} (binary : 𝒜.vec = binVec) :
    fromExt h α 𝒜.law 𝒜.test = afterFirst h ((𝒜.spread (zGauss (q * (√5 * α)) 0)).afterHint binU 2 α α) := by
  rw [fromExt, ← binary]
  rfl

omit [NeZero n] [NeZero m] in
private theorem isAccept_afterFirst {T : (Fin n → Pair (k + 1) q) → ℝ} (hT : IsAcceptanceFunction T) :
    IsAcceptanceFunction (afterFirst h T) :=
  .ex (fun c => (hT.comp (measurable_first h c)).ite _) _

theorem isAccept_afterRed (i : Fin 3) (hT : IsAcceptanceFunction T) :
    IsAcceptanceFunction (afterRed (k := k) h α i T) :=
  match i with
  | 0 => isAccept_afterFirst h (((viaBin (k + 1) hT _).spread _).isAccept_afterHint binU 2 α α)
  | 1 => (hT.after (isRandom_widenAll _)).after (isRandom_padAll _)
  | 2 => isAccept_afterFirst h (((viaUnif (k + 1) hT).spread _).isAccept_afterHint binU 2 α α)

end

variable {ε δ α ζ : ℝ}

/-- The loss of Lemmas 4.8, 4.7 (with Claim 4.6) and 4.3. -/
private theorem adv_fromExt (h : n ≤ m) (hε : 0 < ε) (hε' : ε < 1 / 2) (hα : etaBound n ε / q ≤ α)
    {𝒜 : ExtAlg (Fin n → Bool) (k + 1) n q m} (binary : 𝒜.vec = binVec) :
    𝒜.adv (zGauss (q * (√5 * α)) 0) ≤
      m * (adv (fromExt h α 𝒜.law 𝒜.test) (lweLaw m q (anySecret k q) fun _ => α) (unifLaw k m q) + 33 / 2 * ε +
        ∑ p ∈ q.primeFactors, (1 / p : ℝ) ^ (k + 1)) := by
  have α_pos : 0 < α := hα.trans_lt' (div_pos (etaBound_pos hε NeZero.one_le) (by num))
  have width : √(α ^ 2 * 2 ^ 2 + α ^ 2) = √5 * α := by
    rw [show α ^ 2 * 2 ^ 2 + α ^ 2 = 5 * α ^ 2 by ring, sqrt_mul (by norm_num), sqrt_sq α_pos.le]
  set 𝓑 := 𝒜.spread (zGauss (q * (√5 * α)) 0)
  have quality (z) : Quality 2 (𝓑.vec z) (binU z) := congrFun binary z ▸ quality_binU z
  have hint_loss := 𝓑.adv_afterHint quality hε hε' hα hα
  have first_loss := adv_afterFirst h (Lwe.torusNoise α) (𝓑.isAccept_afterHint binU 2 α α)
  rw [width] at hint_loss
  rw [← lweLaw_anySecret] at first_loss
  rw [← 𝒜.adv_spread, fromExt_eq h α binary]
  gcongr
  linarith

/-- The trivial reduction raises the noise rate from `α` to `√(5n) α`. -/
private theorem sqrt_sq_add_pad (hα : 0 ≤ α) : √(α ^ 2 + (√(5 * n - 1) * α) ^ 2) = √n * (√5 * α) :=
  calc √(α ^ 2 + (√(5 * n - 1) * α) ^ 2) = √(n * (5 * α ^ 2)) := by
        rw [mul_pow, sq_sqrt (by num)]
        ring_nf
    _ = _ := by rw [sqrt_mul (by positivity), sqrt_mul (by positivity), sqrt_sq hα]

/-- BLPRS13 Theorem 4.1, the advantages. -/
theorem exists_adv_afterRed (h : n ≤ m) (hε : 0 < ε) (hε' : ε < 1 / 2) (hδ : 0 < δ)
    (hn : (k + 1) * logb 2 q + 2 * logb 2 (1 / δ) ≤ n) (hα : etaBound n ε / q ≤ α) (hT : IsAcceptanceFunction T)
    (hζ : ζ ≤ adv T (lweLaw m q (binSecret n) (rate (√5 * α) (√n * (√5 * α)))) (unifLaw n m q)) :
    ∃ i, (ζ - δ) / (3 * m) - 41 * ε / 2 - ∑ p ∈ q.primeFactors, (1 / p : ℝ) ^ (k + 1) ≤
      adv (afterRed h α i T) (lweLaw m q (anySecret k q) fun _ => α) (unifLaw k m q) := by
  obtain ⟨i, best⟩ := Finite.exists_max fun i =>
    adv (afterRed h α i T) (lweLaw m q (anySecret k q) fun _ => α) (unifLaw k m q)
  refine ⟨i, ?_⟩
  set a := adv (afterRed h α i T) (lweLaw m q (anySecret k q) fun _ => α) (unifLaw k m q)
  set abort := ∑ p ∈ q.primeFactors, (1 / p : ℝ) ^ (k + 1)
  have η_pos : 0 < etaBound n ε / q := div_pos (etaBound_pos hε NeZero.one_le) (by num)
  have smooth : √2 * etaBound n ε / q ≤ √5 * α := by
    rw [mul_div_assoc]
    gcongr
    norm_num
  have via_bin : (viaBin (k + 1) hT (√n * (√5 * α))).adv (zGauss (q * (√5 * α)) 0) ≤ m * (a + 33 / 2 * ε + abort) := by
    refine (adv_fromExt h hε hε' hα rfl).trans ?_
    gcongr
    exact best 0
  have via_unif : (viaUnif (k + 1) hT).adv (zGauss (q * (√5 * α)) 0) ≤ m * (a + 33 / 2 * ε + abort) := by
    refine (adv_fromExt h hε hε' hα rfl).trans ?_
    gcongr
    exact best 2
  have via_widen : adv (after (widenAll n (√5 * α)) T) (lweLaw m q (anySecret (k + 1) q) fun _ => √n * (√5 * α))
      (unifLaw (k + 1) m q) ≤ m * a := by
    rw [← sqrt_sq_add_pad (η_pos.le.trans hα), ← adv_after_padAll _ _ (hT.after (isRandom_widenAll _))]
    exact (best 1).trans (le_mul_of_one_le_left (adv_nonneg ..) (by num))
  have binary := adv_binary_le (k := k + 1) hε hε' hδ NeZero.one_le (mod_cast hn) smooth rfl hT
  have total : ζ - δ ≤ (a + abort + 41 * ε / 2) * (3 * m) :=
    calc ζ - δ ≤ m * (a + 33 / 2 * ε + abort) + m * a + m * (a + 33 / 2 * ε + abort) + 4 * m * ε := by linarith
      _ = (a + 2 / 3 * abort + 37 / 3 * ε) * (3 * m) := by ring
      _ ≤ _ := by
        have abort_nonneg : 0 ≤ abort := by positivity
        gcongr ?_ * _
        linarith
  rwa [sub_le_iff_le_add, sub_le_iff_le_add, div_le_iff₀ (by num)]

/-- BLPRS13 Theorem 4.1, for the random maps. -/
theorem exists_adv_of_wins (h : n ≤ m) (hε : 0 < ε) (hε' : ε < 1 / 2) (hδ : 0 < δ)
    (hn : (k + 1) * logb 2 q + 2 * logb 2 (1 / δ) ≤ n) (hα : etaBound n ε / q ≤ α) (hT : IsAcceptanceFunction T)
    (hW : Wins T (binSecret n) (√(10 * n) * α) ζ) :
    ∃ i, (ζ - δ) / (3 * m) - 41 * ε / 2 - ∑ p ∈ q.primeFactors, (1 / p : ℝ) ^ (k + 1) ≤
      adv (afterRed h α i T) (lweLaw m q (anySecret k q) fun _ => α) (unifLaw k m q) := by
  have α_pos : 0 < α := hα.trans_lt' (div_pos (etaBound_pos hε NeZero.one_le) (by num))
  have width : √(10 * n) * α = √(2 * n) * (√5 * α) := by
    rw [← mul_assoc, ← sqrt_mul (by positivity)]
    ring_nf
  exact exists_adv_afterRed h hε hε' hδ hn hα hT ((width ▸ hW).le_adv_rate NeZero.one_le (by positivity))

end QL.BLPRS
