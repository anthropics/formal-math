/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.MLWE.Data
import QL.P01.MLWE.Lattice
import QL.Lattice.Module.Lines
import QL.Lattice.Module.Ideals
import QL.Prob.Measure.Indep

/-! # Theorem C (c): rounded samples

Proof of Theorem C (c), the laws: for a small `s ≠ 0` half of the coefficients of `A s + e'` are uniform and
independent; conditioning on the value of `(s, e')`. -/

open scoped QL.P01.ModuleLWE

namespace QL.MLWE

open MeasureTheory ProbabilityTheory Ideal Real

public theorem unif_pi {ι δ : Type} [Fintype ι] [MeasurableSpace δ] [Finite δ] [MeasurableSingletonClass δ] :
    unif (ι → δ) = Measure.pi fun _ => unif δ := by
  rw [← uniformOn_pi, Set.pi_univ]

variable {a q d m : ℕ} [NeZero q]

/-- The coefficients of one half of the powers of `ζ` in the entries of a vector over `R_q`. -/
@[expose] public noncomputable def halfOf {n : ℕ} [NeZero n] (low : Bool) (u : Fin m → NegacyclicMod n q) (i : Fin m)
    (j : Half n low) : ZMod q := (u i).coefficients j

omit [NeZero q] in
open Euclid in
/-- Proofs of Theorem C (c) and Lemma 12.13: `nd(𝔞_s) ≤ nd(R sᵢ) ≤ ‖sᵢ‖ ≤ b √n`, by Lemma 11.5 (c). -/
public theorem nd_idealOf_le {s : Fin d → Negacyclic ℤ (2 ^ a)} (hs : s ≠ 0) {b : ℝ}
    (hb : ∀ i j, |((s i).coefficients j : ℝ)| ≤ b) : normalizedDet (idealLat (idealOf q s)) ≤ b * √(2 ^ a : ℕ) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  have hm : s i ∈ idealOf q s := mem_sup_left (subset_span ⟨i, rfl⟩)
  have h := isModLat_idealLat (𝔞 := idealOf q s) fun e => hi (by simpa [e] using hm)
  have hx := embed_mem_idealLat.2 hm
  have h0 : embed (s i) ≠ 0 := fun e => hi (embed_injective (e.trans (map_zero _).symm))
  have e : latticeRank (cyc (zetaIso (2 ^ a)) (embed (s i))) = latticeRank (idealLat (idealOf q s)) := by
    rw [h.rk_cyc hx h0, h.rk_eq, one_mul]
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb i 0)
  calc _ ≤ normalizedDet (cyc (zetaIso (2 ^ a)) (embed (s i))) := h.isLat.nd_le_of_index (h.isSubmod_cyc hx).le e
    _ ≤ ‖embed (s i)‖ := h.nd_cyc_le hx h0
    _ ≤ b * √(2 ^ a : ℕ) := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        calc ‖embed (s i)‖ ^ 2 = ∑ j, |((s i).coefficients j : ℝ)| ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq]
          _ ≤ ∑ _j : Fin (2 ^ a), b ^ 2 := by gcongr with j; exact hb i j
          _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; simp [mul_comm]

/-- For `s ≠ 0` with small coefficients, one half of the coefficients of `A s + e'` are uniform and independent. -/
public theorem hasLaw_halfOf_sample (ha : 1 ≤ a) (hq : q.Prime) {s : Fin d → Negacyclic ℤ (2 ^ a)} (hs : s ≠ 0) {b : ℝ}
    (hb : ∀ i j, |((s i).coefficients j : ℝ)| ≤ b) (hbq : b ≤ √(q / (2 ^ a : ℕ))) (e' : Fin m → Negacyclic ℤ (2 ^ a))
    (low : Bool) :
    HasLaw (fun A : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q) => halfOf low (sample A s e')) (unif _)
    (unif _) := by
  have small : b * √(2 ^ a : ℕ) ≤ √q := by rwa [← le_div_iff₀ (by positivity), ← Real.sqrt_div' _ (by positivity)]
  have entry : HasLaw (fun (w : NegacyclicMod (2 ^ a) q) (j : Half (2 ^ a) low) => w.coefficients j) (unif _) _ :=
    hasLaw_half ha hq (𝔞 := idealOf q s) le_sup_right ((nd_idealOf_le hs hb).trans small) low
  have entries : HasLaw (halfOf low) (unif (Fin m → _))
      (uniformOn {y : Fin m → _ | ∀ i, y i ∈ (idealOf q s).map (Negacyclic.reduceCoefficients q)}) := by
    refine ⟨Measurable.aemeasurable .of_discrete, ?_⟩
    rw [unif_pi, ← entry.map_eq, ← Measure.pi_map_pi fun _ => entry.aemeasurable, ← uniformOn_pi]
    congr 2
    ext; simp
  refine ((hasLaw_unif_equiv (Equiv.addRight (halfOf low (reduceVector q e')))).comp
    (entries.comp (hasLaw_mulVec s))).congr
    (.of_eq (funext fun A => ?_))
  ext i j
  simp [halfOf, sample]

/-- Proof of Theorem C (c): `ŭ = A s + e'` if `s ≠ 0`, and `ŭ = v`, a vector drawn afresh, if `s = 0`. -/
@[expose] public noncomputable def uBreve {n : ℕ} (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q))
    (s : Fin d → Negacyclic ℤ n) (e' : Fin m → Negacyclic ℤ n) (v : Fin m → NegacyclicMod n q) :
    Fin m → NegacyclicMod n q := if s = 0 then v else sample A s e'

/-- Proof of Theorem C (c): the coefficients of one half of the powers of `ζ` in the entries of `ŭ` are uniform, and
these coefficients and `(s, e')` are mutually independent. -/
public theorem hasLaw_halfOf_uBreve (ha : 1 ≤ a) (hq : q.Prime) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Ω → Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q)}
    {s : Ω → Fin d → Negacyclic ℤ (2 ^ a)} {e' : Ω → Fin m → Negacyclic ℤ (2 ^ a)}
    (hX : AEMeasurable (fun x => (s x, e' x)) P) (hA : HasLaw A (unif _) P)
    (hi : IndepFun (fun x => (s x, e' x)) A P) {b : ℝ} (hb : ∀ᵐ x ∂P, ∀ i j, |((s x i).coefficients j : ℝ)| ≤ b)
    (hbq : b ≤ √(q / (2 ^ a : ℕ))) (low : Bool) :
    HasLaw (fun z : Ω × (Fin m → NegacyclicMod (2 ^ a) q) =>
      ((s z.1, e' z.1), halfOf low (uBreve (A z.1) (s z.1) (e' z.1) z.2)))
      ((P.map fun x => (s x, e' x)).prod (unif _)) (P.prod (unif _)) := by
  have joint := (indepFun_iff_hasLaw_prodMk_prod ⟨hX, rfl⟩ hA).1 hi
  have extended := hasLaw_prod_id (ν := unif (Fin m → NegacyclicMod (2 ^ a) q)) joint.aemeasurable
  rw [joint.map_eq] at extended
  refine hasLaw_prodMk_of_ae ((measurePreserving_prodAssoc _ _ _).hasLaw.fun_comp extended)
    (f := fun z w => halfOf low (uBreve w.1 z.1 z.2 w.2)) ?_
  refine (ae_map_iff hX .of_discrete).2 (hb.mono fun x hx => ?_)
  by_cases hs : s x = 0
  · simp only [uBreve, hs, ↓reduceIte]
    refine HasLaw.fun_comp (hasLaw_unif_of_surjective (AddMonoidHom.mk' (halfOf low) fun _ _ => ?_) fun t => ?_)
      measurePreserving_snd.hasLaw
    · ext i j
      simp [halfOf]
    · exact ⟨fun i => ofCoefficients fun j => if h : _ then t i ⟨j, h⟩ else 0, by ext i j; simp [halfOf, j.2]⟩
  · simp only [uBreve, hs, ↓reduceIte]
    exact (hasLaw_halfOf_sample ha hq hs hx hbq (e' x) low).fun_comp measurePreserving_fst.hasLaw

/-! ## Theorem C (c): rounded samples; the norm of `(s, e)`. -/

variable {n q d m : ℕ} [NeZero n]

/-- `χ : ℤ/q → ℤ` applied to each coefficient of a vector over `R_q`. -/
@[expose] public noncomputable def roundBy (χ : ZMod q → ℤ) (v : Fin m → NegacyclicMod n q) : Fin m → Negacyclic ℤ n :=
  fun i => ofCoefficients fun j => χ ((v i).coefficients j)

/-- `e = e' + χ(A s + e')`. -/
@[expose] public noncomputable def roundedErr (χ : ZMod q → ℤ) (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q))
    (s : Fin d → Negacyclic ℤ n) (e' : Fin m → Negacyclic ℤ n) : Fin m → Negacyclic ℤ n :=
  e' + roundBy χ (sample A s e')

variable {Ω : Type} [MeasurableSpace Ω]

/-- The hypotheses of Theorem C (c) on `A`, `s`, `e'` and `χ`. -/
public structure RoundedHyp (P : Measure Ω) (E : ErrParams) (χ : ZMod q → ℤ)
    (A : Ω → Matrix (Fin m) (Fin d) (NegacyclicMod n q))
    (s : Ω → Fin d → Negacyclic ℤ n) (e' : Ω → Fin m → Negacyclic ℤ n) : Prop where
  meas : ∀ p, AEMeasurable (fun x => coef (s x) (e' x) p) P
  /-- the `k n` coefficients of `(s, e')` are independent -/
  indep : iIndepFun (fun p x => coef (s x) (e' x) p) P
  /-- and `A` is independent of them -/
  indepA : IndepFun A (fun x p => coef (s x) (e' x) p) P
  moment_s : ∀ i j, ModuleLattices.Moment P (fun x => (s x i).coefficients j) E.σs
  bound_s : ∀ i j, ∀ᵐ x ∂P, |((s x i).coefficients j : ℝ)| ≤ E.B₀ * E.σs
  small : E.B₀ * E.σs ≤ √(q / n)
  /-- `x = x' + χ(y)`, `y` uniform and independent of `x'`, has `𝔼 x² ≤ σ_e²` -/
  moment_e : ∀ i j, ModuleLattices.Moment (P.prod (unif (ZMod q))) (fun z => (e' z.1 i).coefficients j + χ z.2) E.σe
  /-- and `|x| ≤ B₀ σ_e` -/
  bound_e : ∀ i j, ∀ᵐ z ∂P.prod (unif (ZMod q)), |(((e' z.1 i).coefficients j + χ z.2 : ℤ) : ℝ)| ≤ E.B₀ * E.σe

/-- The coefficient of `(ω s, e' + χ(u))` in an entry `i`, from that of `(s, e')` and that of `u`. -/
noncomputable def mix (ω : ℝ) (χ : ZMod q → ℤ) (i : Fin d ⊕ Fin m) (z : ℤ × ZMod q) : ℝ :=
  i.elim (fun _ => ω * z.1) fun _ => (z.1 + χ z.2 : ℤ)

section

variable [NeZero q] {P : Measure Ω} [IsProbabilityMeasure P] {E : ErrParams} {χ : ZMod q → ℤ}
  {A : Ω → Matrix (Fin m) (Fin d) (NegacyclicMod n q)} {s : Ω → Fin d → Negacyclic ℤ n}
  {e' : Ω → Fin m → Negacyclic ℤ n}

theorem RoundedHyp.moment (h : RoundedHyp P E χ A s e') (i : Fin d ⊕ Fin m) (j : Fin n) :
    let y (z : Ω × ZMod q) := mix E.ω χ i (coef (s z.1) (e' z.1) (i, j), z.2)
    Integrable (y · ^ 2) (P.prod (unif _)) ∧ ∫ z, y z ^ 2 ∂P.prod (unif _) ≤ E.σe ^ 2 ∧
      ∀ᵐ z ∂P.prod (unif _), |y z| ≤ E.B₀ * E.σe := by
  obtain i | i := i
  · have hs := E.σs_pos
    have he := E.σe_pos
    have hω : E.σe = E.ω * E.σs := by simp [ErrParams.ω, hs.ne']
    have hω0 : 0 < E.ω := div_pos he hs
    simp only [mix, Sum.elim_inl, coef]
    refine ⟨?_, ?_, ?_⟩
    · simpa [mul_pow] using ((h.moment_s i j).1.const_mul (E.ω ^ 2)).comp_fst (unif (ZMod q))
    · simp only [mul_pow, hω, integral_const_mul]
      rw [integral_fun_fst fun x => ((s x i).coefficients j : ℝ) ^ 2]
      simpa using mul_le_mul_of_nonneg_left (h.moment_s i j).2 (sq_nonneg _)
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h.bound_s i j)] with z hz
      rw [abs_mul, abs_of_pos hω0, hω, mul_left_comm]
      gcongr
  · exact ⟨(h.moment_e i j).1, (h.moment_e i j).2, h.bound_e i j⟩

/-- With `u` uniform and independent of `(s, e')`, one half of the coefficients of `(ω s, e' + χ(u))` are independent,
with `𝔼 y² ≤ σ_e²` and `|y| ≤ B₀ σ_e`. -/
theorem RoundedHyp.indep_mix (h : RoundedHyp P E χ A s e') (low : Bool) :
    let y (p : (Fin d ⊕ Fin m) × Half n low) (z : Ω × ((Fin d ⊕ Fin m) × Half n low → ZMod q)) :=
      mix E.ω χ p.1 (coef (s z.1) (e' z.1) (p.1, p.2), z.2 p)
    iIndepFun y (P.prod (unif _)) ∧ ∀ p, ∫ z, y p z ^ 2 ∂P.prod (unif _) ≤ E.σe ^ 2 ∧
      ∀ᵐ z ∂P.prod (unif _), |y p z| ≤ E.B₀ * E.σe := by
  rw [unif_pi]
  have hp (p : (Fin d ⊕ Fin m) × Half n low) :=
    (MeasurePreserving.id P).prod (measurePreserving_eval (fun _ => unif (ZMod q)) p)
  refine ⟨(iIndepFun_prod_pi (ν := unif (ZMod q)) (fun p : (Fin d ⊕ Fin m) × Half n low => h.meas (p.1, p.2))
    (h.indep.precomp (g := fun p : (Fin d ⊕ Fin m) × Half n low => (p.1, p.2.1))
      (Function.injective_id.prodMap Subtype.val_injective))).comp (fun p => mix E.ω χ p.1) fun _ => .of_discrete,
    fun p => ?_⟩
  obtain ⟨integrable, moment, bounded⟩ := h.moment p.1 p.2
  exact ⟨((hp p).hasLaw.integral_comp integrable.1).trans_le moment, (hp p).quasiMeasurePreserving.ae bounded⟩

end

variable {a : ℕ} [NeZero q] (ha : 1 ≤ a) (hq : q.Prime) {P : Measure Ω}
  [IsProbabilityMeasure P] {E : ErrParams} {χ : ZMod q → ℤ} {A : Ω → Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q)}
  {s : Ω → Fin d → Negacyclic ℤ (2 ^ a)} {e' : Ω → Fin m → Negacyclic ℤ (2 ^ a)} (hA : HasLaw A (unif _) P)
  (h : RoundedHyp P E χ A s e')
include ha hq hA h

/-- Proof of Theorem C (c): the `k n / 2` coefficients `y` of one half of the powers of `ζ` in the entries of
`(ω s, e' + χ(ŭ))` are independent, with `𝔼 y² ≤ σ_e²` and `|y| ≤ B₀ σ_e`. -/
theorem RoundedHyp.indep_breve (low : Bool) :
    let y (p : (Fin d ⊕ Fin m) × Half (2 ^ a) low) (z : Ω × (Fin m → NegacyclicMod (2 ^ a) q)) : ℝ :=
      weight d m E.ω p.1 * coef (s z.1) (e' z.1 + roundBy χ (uBreve (A z.1) (s z.1) (e' z.1) z.2)) (p.1, p.2)
    iIndepFun y (P.prod (unif _)) ∧ ∀ p, AEMeasurable (y p) (P.prod (unif _)) ∧
      ∫ z, y p z ^ 2 ∂P.prod (unif _) ≤ E.σe ^ 2 ∧ ∀ᵐ z ∂P.prod (unif _), |y p z| ≤ E.B₀ * E.σe := by
  intro y
  let c (c : (Fin d ⊕ Fin m) × Fin (2 ^ a) → ℤ) : (Fin d → Negacyclic ℤ (2 ^ a)) × (Fin m → Negacyclic ℤ (2 ^ a)) :=
    (fun i => ofCoefficients fun j => c (.inl i, j), fun i => ofCoefficients fun j => c (.inr i, j))
  have hc : (c ∘ fun x p => coef (s x) (e' x) p) = fun x => (s x, e' x) := by
    ext <;> simp [c, coef]
  have hX : AEMeasurable (fun x => (s x, e' x)) P :=
    hc ▸ (Measurable.of_discrete (f := c)).comp_aemeasurable (.of_eval h.meas)
  have H := hasLaw_halfOf_uBreve ha hq hX hA (hc ▸ h.indepA.symm.comp .of_discrete measurable_id)
    (ae_all_iff.2 fun i => ae_all_iff.2 (h.bound_s i)) h.small low
  have uniform_coords := hasLaw_unif_of_surjective (α := (Fin d ⊕ Fin m) × Half (2 ^ a) low → ZMod q)
    (β := Fin m → Half (2 ^ a) low → ZMod q) (AddMonoidHom.mk' (fun w i j => w (.inr i, j)) fun _ _ => rfl)
    fun v => ⟨fun p => p.1.elim 0 (fun i => v i p.2), rfl⟩
  have same_law :=
    ((MeasurePreserving.id _).prod (uniform_coords.measurePreserving .of_discrete)).hasLaw.fun_comp (hasLaw_prod_id hX)
  let g (p : (Fin d ⊕ Fin m) × Half (2 ^ a) low)
      (w : ((Fin d → Negacyclic ℤ (2 ^ a)) × (Fin m → Negacyclic ℤ (2 ^ a))) × (Fin m → Half (2 ^ a) low → ZMod q)) :=
    mix E.ω χ p.1 (coef w.1.1 w.1.2 (p.1, p.2), p.1.elim 0 fun i => w.2 i p.2)
  have e : y = fun p z => g p ((s z.1, e' z.1), halfOf low (uBreve (A z.1) (s z.1) (e' z.1) z.2)) := by
    ext ⟨i | i, j⟩ z <;> simp [y, g, mix, weight, coef, roundBy, halfOf]
  have := h.indep_mix low
  rw [show (fun (p : (Fin d ⊕ Fin m) × Half (2 ^ a) low) (z : Ω × ((Fin d ⊕ Fin m) × Half (2 ^ a) low → ZMod q)) =>
      mix E.ω χ p.1 (coef (s z.1) (e' z.1) (p.1, p.2), z.2 p)) =
      fun p z => g p ((s z.1, e' z.1), fun i j => z.2 (.inr i, j)) by ext ⟨i | i, j⟩ z <;> rfl] at this
  rw [e]
  refine ⟨iIndepFun_of_hasLaw same_law H (fun _ => .of_discrete) this.1, fun p =>
    ⟨(Measurable.of_discrete (f := g p)).comp_aemeasurable H.aemeasurable, ?_, ?_⟩⟩
  · have hs {ρ : Measure _} : AEStronglyMeasurable (fun w => g p w ^ 2) ρ := Measurable.of_discrete.aestronglyMeasurable
    exact ((H.integral_comp hs).trans (same_law.integral_comp hs).symm).trans_le (this.2 p).1
  · exact (H.ae_iff (p := fun w => |g p w| ≤ _) .of_discrete).2 ((same_law.ae_iff .of_discrete).1 (this.2 p).2)

/-- Proof of Theorem C (c): Hoeffding's inequality for one half of the coefficients of `(ω s, e' + χ(ŭ))`, which is
`(ω s, e)` if `s ≠ 0`. -/
theorem RoundedHyp.prob_half {η : ℝ} (hη : 0 < η) (low : Bool) :
    P.real {x | s x ≠ 0 ∧
      (1 + η / √2) * ((d + m) * (2 ^ a : ℕ) / 2) * E.σe ^ 2 ≤ ∑ p : (Fin d ⊕ Fin m) × Half (2 ^ a) low,
        (weight d m E.ω p.1 * coef (s x) (roundedErr χ (A x) (s x) (e' x)) (p.1, p.2)) ^ 2} ≤
      exp (-η ^ 2 * ((d + m) * (2 ^ a : ℕ)) / (2 * E.B₀ ^ 4)) := by
  have hc : (Fintype.card ((Fin d ⊕ Fin m) × Half (2 ^ a) low) : ℝ) = (d + m) * (2 ^ a : ℕ) / 2 := by
    have : ((2 ^ a : ℕ) : ℝ) = 2 * Fintype.card (Half (2 ^ a) low) := by exact_mod_cast (card_half ha low).symm
    rw [this, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  obtain ⟨hi, hy⟩ := h.indep_breve ha hq hA low
  have key := prob_sum_sq_ge_of_bounded (fun p => (hy p).1) hi E.σe_pos (one_pos.trans_le E.one_le) hη
    (fun p => (hy p).2.1) fun p => (hy p).2.2
  rw [hc] at key
  refine le_trans ?_ (key.trans_eq (by congr 1; ring))
  refine ((mul_one _).symm.trans (congrArg _ probReal_univ.symm)).le.trans
    ((measureReal_prod_prod ..).ge.trans (measureReal_mono fun z hz => ?_))
  simpa only [Set.mem_ofPred_eq, uBreve, roundedErr, hz.1.1, ↓reduceIte] using hz.1.2

/-- Proof of Theorem C (c): `‖(s, e)‖_ω < ϱ` except with probability `2 exp(-η² k n / (2 B₀⁴)) + Pr[s = 0]`. -/
public theorem prob_radius_le_normW_rounded {γ₀ η ϱ : ℝ} (hk : d + m ≠ 0) (hγ : 0 < γ₀) (hη : 0 < η)
    (hr : SmallRate (2 ^ a) q d m E γ₀ η) (hϱ : IsRadius q d m E.ω γ₀ η ϱ) :
    P.real {x | ϱ ≤ normW E.ω (s x) (roundedErr χ (A x) (s x) (e' x))} ≤
      2 * exp (-η ^ 2 * ((d + m) * (2 ^ a : ℕ)) / (2 * E.B₀ ^ 4)) + P.real {x | s x = 0} := by
  let S (low : Bool) (x : Ω) := ∑ p : (Fin d ⊕ Fin m) × Half (2 ^ a) low,
    (weight d m E.ω p.1 * coef (s x) (roundedErr χ (A x) (s x) (e' x)) (p.1, p.2)) ^ 2
  have hS (x : Ω) : normW E.ω (s x) (roundedErr χ (A x) (s x) (e' x)) ^ 2 = S true x + S false x := by
    simp only [normW_sq, S, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fintype.sum_fiberwise fun j : Fin (2 ^ a) => decide (2 * (j : ℕ) < 2 ^ a), Fintype.sum_bool]
  have low := h.prob_half ha hq hA hη true
  have high := h.prob_half ha hq hA hη false
  refine le_trans (measureReal_mono fun x hx => ?_)
    ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
      ((add_le_add low high).trans_eq (two_mul _).symm)) le_rfl))
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_le] at hn
  refine (lt_radius hk hq.ne_zero hγ hη hr hϱ ?_).not_ge hx
  linarith [hS x, hn.1.1 hn.2, hn.1.2 hn.2]

end QL.MLWE
