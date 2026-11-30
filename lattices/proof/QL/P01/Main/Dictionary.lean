/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.MLWE.Oracle
import QL.Comb.Fun
import QL.P01.MLWE.Lattice
import QL.Num.ZMod.Basic

/-! # From the trusted words of Theorem C to the terms of Section 12 -/

public section

open scoped QL.P01.ModuleLWE

namespace QL.ModuleLattices

open MLWE Real MeasureTheory ProbabilityTheory Matrix

namespace Numbers

variable (x : Numbers)

instance : NeZero x.q := ⟨(two_pos.trans_le x.two_le).ne'⟩

theorem bad_eq : x.bad = 12 * (3 / 2) ^ (x.d + x.m) * log (2 * x.q) * exp (-(x.η / 5) * (2 ^ x.a : ℕ)) := by
  rw [bad]
  congr 2
  ring

variable {x} {σs σe B₀ : ℝ}

/-- The hypotheses on the numbers, from their form in Section 12. -/
theorem Rate.of_params {E : ErrParams} (hω : E.ω = x.ω)
    (large : LargeModulus (2 ^ x.a) x.q x.d x.m E.ω (tZero (2 ^ x.a)))
    (small : SmallRate (2 ^ x.a) x.q x.d x.m E x.γ₀ x.η) : x.Rate E.σs E.σe E.B₀ where
  pos := E.σs_pos
  ratio := hω
  one_le := E.one_le
  large := hω ▸ large
  small := by simpa [SmallRate, ErrParams.rate, ErrParams.σ, σ] using small

/-- The numbers of Definition 12.8. -/
@[expose] def Widths.params (h : x.Widths σs σe B₀) : ErrParams where
  σs; σe; B₀
  σs_pos := h.pos
  σe_pos := (div_pos_iff_of_pos_right h.pos).1 (h.ratio ▸ one_pos.trans_le x.numbers.one_le)
  scaling := h.ratio ▸ ⟨x.numbers.one_le, _, x.numbers.sq⟩
  one_le := h.one_le

theorem Widths.omega (h : x.Widths σs σe B₀) : h.params.ω = x.ω := h.ratio

theorem Widths.numbers (h : x.Widths σs σe B₀) : MLWE.Numbers x.d x.m x.q h.params.ω x.ωsq x.γ₀ x.η :=
  h.omega ▸ x.numbers

theorem LowRate.smallRate (h : x.LowRate σs σe B₀) : SmallRate (2 ^ x.a) x.q x.d x.m h.params x.γ₀ x.η := by
  simpa [SmallRate, ErrParams.rate, ErrParams.σ, Widths.params, σ] using h.small

theorem Rate.largeModulus (h : x.Rate σs σe B₀) :
    LargeModulus (2 ^ x.a) x.q x.d x.m h.params.ω (tZero (2 ^ x.a)) := h.omega ▸ h.large

end Numbers

section Samples

variable {d m n q : ℕ} [NeZero n]

theorem coef_ofRows_pair (s : Rows d n) (e : Rows m n) :
    coef (Negacyclic.ofRows s) (Negacyclic.ofRows e) = allCoeffs s e := by
  funext p
  obtain ⟨_ | _, _⟩ := p <;> exact congrFun (Negacyclic.coefficients_ofCoefficients _) _

variable {A : Rows (m * d) n} {s : Rows d n} {e v : Rows m n} (h : IsModuleSample q A s e v)
include h

theorem modQ_eq_sample :
    reduceVector q (Negacyclic.ofRows v) = MLWE.sample (matOfRows q A) (Negacyclic.ofRows s) (Negacyclic.ofRows e) :=
  (isModuleSample_iff ..).1 h

/-- The error `e = e' + χ(A s + e')` of the rounded samples. -/
theorem ofRows_round (χ : ZMod q → ℤ) :
    Negacyclic.ofRows (e + v.map fun c => χ c) = roundedErr χ (matOfRows q A) (Negacyclic.ofRows s)
    (Negacyclic.ofRows e) := by
  rw [map_add, roundedErr, ← modQ_eq_sample h]
  congr 1
  funext i
  simp only [roundBy, reduceVector, Negacyclic.coefficients_reduce, Negacyclic.coefficients_ofRows]
  rfl

theorem modQ_round (χ : ZMod q → ℤ) : reduceVector q (Negacyclic.ofRows (v + v.map fun c => χ c)) =
    MLWE.sample (matOfRows q A) (Negacyclic.ofRows s)
    (roundedErr χ (matOfRows q A) (Negacyclic.ofRows s) (Negacyclic.ofRows e)) := by
  rw [← ofRows_round h, MLWE.sample, map_add, map_add]
  exact (map_add (Negacyclic.reduceVectorHom q) ..).trans <| (congrArg (· + _) (modQ_eq_sample h)).trans <|
    (add_assoc ..).trans (congrArg _ (map_add (Negacyclic.reduceVectorHom q) ..).symm)

end Samples

section Random

variable {d m n q : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s : Ω → Rows d n} {e : Ω → Rows m n}
  {A : Ω → Fin (m * d) → Fin n → Fin q} {E : ErrParams}

theorem indepFun_matOfRows {A₁ : Ω → Fin (d * d) → Fin n → Fin q}
    (h : IndepFun A₁ (fun ω => (A ω, allCoeffs (s ω) (e ω))) μ) :
    IndepFun (fun ω => matOfRows q (lift (A₁ ω)))
      (fun ω => (matOfRows q (lift (A ω)), Negacyclic.ofRows (s ω), Negacyclic.ofRows (e ω))) μ := by
  let read (p : (Fin (m * d) → Fin n → Fin q) × ((Fin d ⊕ Fin m) × Fin n → ℤ)) :=
    (matOfRows q (lift p.1), Negacyclic.ofRows (.of fun i t => p.2 (.inl i, t)),
      Negacyclic.ofRows (.of fun i t => p.2 (.inr i, t)))
  exact h.comp (measurable_of_countable fun B => matOfRows q (lift B)) (measurable_of_countable read)

variable [NeZero n]

theorem small_iff_indepCoef :
    Small μ s e E.σs E.σe ↔ IndepCoef μ E (Negacyclic.ofRows <| s ·) (Negacyclic.ofRows <| e ·) := by
  refine ⟨fun h => ?_, fun ⟨meas, indep, moment⟩ => ?_⟩
  · constructor <;> simp only [coef_ofRows_pair]
    exacts [h.independent.1, h.independent.2, fun | (.inl i, t) => h.moment_s i t | (.inr i, t) => h.moment_e i t]
  · simp only [coef_ofRows_pair] at meas indep moment
    exact ⟨⟨meas, indep⟩, fun i t => moment (.inl i, t), fun i t => moment (.inr i, t)⟩

alias ⟨Small.indepCoef, Small.of_indepCoef⟩ := small_iff_indepCoef

theorem pZero_eq :
    MLWE.pZero μ E (Negacyclic.ofRows <| s ·) (Negacyclic.ofRows <| e ·) = pZero μ s e E.σs E.σe E.B₀ := by
  simp only [MLWE.pZero, pZero, coef_ofRows_pair, allCoeffs, ErrParams.width, Prod.exists, Sum.exists]
  rfl

variable [NeZero q]

/-- Tables of residues are the matrices over `R_q`. -/
@[expose] noncomputable def tables : (Fin (m * d) → Fin n → Fin q) ≃ Matrix (Fin m) (Fin d) (NegacyclicMod n q) :=
  .ofBijective (fun A => matOfRows q (lift A)) bijective_matOfRows

theorem hasLaw_matOfRows (h : HasLaw A (uniformOn Set.univ) μ) :
    HasLaw (fun ω => matOfRows q (lift (A ω))) (unif _) μ := (hasLaw_unif_equiv tables).comp h

theorem rounded_iff_roundedHyp [IsProbabilityMeasure μ] {χ : ZMod q → ℤ} : Rounded μ A s e χ E.σs E.σe E.B₀ ↔
    RoundedHyp μ E χ (fun ω => matOfRows q (lift (A ω))) (Negacyclic.ofRows <| s ·) (Negacyclic.ofRows <| e ·) := by
  have law {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [Finite α] [MeasurableSingletonClass α]
      [MeasurableSingletonClass β] (f : α ≃ β) := (MeasurePreserving.id μ).prod
    ((hasLaw_unif_equiv f).measurePreserving .of_discrete)
  have up := law (ZMod.finEquiv q).toEquiv
  have down := law (ZMod.finEquiv q).toEquiv.symm
  refine ⟨fun h => ?_, fun ⟨meas, indep, indepA, moment_s, bound_s, small, moment_e, bound_e⟩ => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, h.small, fun i j => ?_, fun i j => ?_⟩ <;>
      simp only [coef_ofRows_pair, Negacyclic.coefficients_ofRows]
    exacts [h.independent.1, h.independent.2, h.independent_A.comp (φ := tables) .of_discrete measurable_id,
      h.moment_s, h.bound_s, by simpa [← ZMod.finEquiv_apply] using (h.moment_e i j).comp down.hasLaw,
      by simpa [← ZMod.finEquiv_apply] using down.quasiMeasurePreserving.ae (h.bound_e i j)]
  · simp only [coef_ofRows_pair, Negacyclic.coefficients_ofRows] at meas indep indepA moment_s bound_s moment_e bound_e
    have back : tables.symm ∘ (fun ω => matOfRows q (lift (A ω))) = A := funext fun ω => tables.symm_apply_apply (A ω)
    exact ⟨⟨meas, indep⟩, back ▸ indepA.comp .of_discrete measurable_id, moment_s, bound_s, small,
      fun i j => by simpa [ZMod.finEquiv_apply] using (moment_e i j).comp up.hasLaw,
      fun i j => by simpa [ZMod.finEquiv_apply] using up.quasiMeasurePreserving.ae (bound_e i j)⟩

alias ⟨Rounded.roundedHyp, Rounded.of_roundedHyp⟩ := rounded_iff_roundedHyp

end Random

/-- Theorem C (b), last sentence. -/
theorem prob_invertible (a d q : ℕ) (hq : 2 ≤ q) :
    let p := (uniformOn Set.univ).real {A₁ : Fin (d * d) → Fin (2 ^ a) → Fin q | IsUnit (matOfRows q (lift A₁))}
    (q.Prime → q ≠ 2 → 1 / 2 ≤ p) ∧ 1 / (8 * √(log (2 * q))) ≤ p := by
  intro p
  have : NeZero q := ⟨by omega⟩
  have same : p = (unif (Matrix (Fin d) (Fin d) (NegacyclicMod (2 ^ a) q))).real {B | IsUnit B} :=
    (hasLaw_unif_equiv tables).measureReal_eq (p := IsUnit) .of_discrete
  rw [same]
  exact ⟨half_le_prob_isUnit, le_prob_isUnit hq⟩

variable {x : Numbers} {σs σe B₀ : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {A : Ω → Fin (x.m * x.d) → Fin x.n → Fin x.q} {s : Ω → Rows x.d x.n} {e u : Ω → Rows x.m x.n}
  (h : x.Rate σs σe B₀) (hA : HasLaw A (uniformOn Set.univ) μ)
include h hA

/-- Theorem C (a), with a filtration oracle. -/
theorem prob_contains (hs : Small μ s e σs σe) (hu : ∀ ω, IsModuleSample x.q (lift (A ω)) (s ω) (e ω) (u ω)) :
    μ.real {ω | ¬(listDecode (matOfRows x.q (lift (A ω))) (reduceVector x.q (Negacyclic.ofRows (u ω))) x.ωsq x.γ₀
      x.η).Sure
      filtAns
      (Contains x.γ₀ (Negacyclic.ofRows (s ω), Negacyclic.ofRows (e ω)))} ≤
      x.bad + exp (-x.η ^ 2 * (x.k * x.n) / B₀ ^ 4) + pZero μ s e σs σe B₀ := by
  have same : pZero μ s e σs σe B₀ = MLWE.pZero μ h.params _ _ := (pZero_eq (E := h.params)).symm
  simp only [modQ_eq_sample (hu _), x.bad_eq, Nat.cast_add, same]
  exact prob_listDecode (E := h.params) (isT0_tZero (NeZero.ne _)) h.numbers (hasLaw_matOfRows hA)
    (hs.indepCoef (E := h.params)) h.largeModulus h.smallRate

/-- Theorem C (c), with a filtration oracle. -/
theorem prob_rounded {χ : ZMod x.q → ℤ} (hn : 2 ≤ x.n) (hq : x.q.Prime) (hs : Rounded μ A s e χ σs σe B₀)
    (hu : ∀ ω, IsModuleSample x.q (lift (A ω)) (s ω) (e ω) (u ω)) :
    μ.real {ω | ¬(listDecode (matOfRows x.q (lift (A ω)))
      (reduceVector x.q (Negacyclic.ofRows (u ω + (u ω).map fun c => χ c)))
      x.ωsq x.γ₀ x.η).Sure filtAns
        (Contains x.γ₀ (Negacyclic.ofRows (s ω), Negacyclic.ofRows (e ω + (u ω).map fun c => χ c)))} ≤
      x.bad + 2 * exp (-x.η ^ 2 * (x.k * x.n) / (2 * B₀ ^ 4)) + μ.real {ω | s ω = 0} := by
  have ha : 1 ≤ x.a := Nat.pos_of_ne_zero fun zero => by simp [Numbers.n, zero] at hn
  have zero_iff (ω) : s ω = 0 ↔ Negacyclic.ofRows (s ω) = 0 :=
    (map_eq_zero_iff _ Negacyclic.ofRows_injective).symm
  simp only [modQ_round (hu _), ofRows_round (hu _), x.bad_eq, Nat.cast_add, zero_iff]
  exact prob_listDecode_rounded h.numbers ha hq (hasLaw_matOfRows hA) (hs.roundedHyp (E := h.params)) h.largeModulus
    h.smallRate

/-- Theorem C (b), with a filtration oracle: part (a) for `-A A₁⁻¹` and `u - A A₁⁻¹ u₁`. -/
theorem prob_secret (hs : Small μ s e σs σe) {A₁ : Ω → Fin (x.d * x.d) → Fin x.n → Fin x.q}
    {s₀ u₁ : Ω → Rows x.d x.n} (hA₁ : HasLaw A₁ (uniformOn Set.univ) μ)
    (hi : IndepFun A₁ (fun ω => (A ω, allCoeffs (s ω) (e ω))) μ)
    (hu₁ : ∀ ω, IsModuleSample x.q (lift (A₁ ω)) (s₀ ω) (s ω) (u₁ ω))
    (hu : ∀ ω, IsModuleSample x.q (lift (A ω)) (s₀ ω) (e ω) (u ω)) {B} (hB : IsUnit (matOfRows x.q (lift B))) :
    (μ[|A₁ ⁻¹' {B}]).real {ω | ¬(listDecode (-(matOfRows x.q (lift (A ω)) * (matOfRows x.q (lift (A₁ ω)))⁻¹))
      (reduceVector x.q (Negacyclic.ofRows (u ω)) - (matOfRows x.q (lift (A ω)) * (matOfRows x.q (lift (A₁ ω)))⁻¹) *ᵥ
        reduceVector x.q (Negacyclic.ofRows (u₁ ω))) x.ωsq x.γ₀ x.η).Sure filtAns
          (Contains x.γ₀ (Negacyclic.ofRows (s ω), Negacyclic.ofRows (e ω)))} ≤
      x.bad + exp (-x.η ^ 2 * (x.k * x.n) / B₀ ^ 4) + pZero μ s e σs σe B₀ := by
  have event : A₁ ⁻¹' {B} = (fun ω => matOfRows x.q (lift (A₁ ω))) ⁻¹' {matOfRows x.q (lift B)} :=
    Set.ext fun _ => tables.injective.eq_iff.symm
  have same : pZero μ s e σs σe B₀ = MLWE.pZero μ h.params _ _ := (pZero_eq (E := h.params)).symm
  simp only [modQ_eq_sample (hu _), modQ_eq_sample (hu₁ _), x.bad_eq, Nat.cast_add, same, event]
  exact prob_listDecode_cond h.numbers (hasLaw_matOfRows hA) (hs.indepCoef (E := h.params)) h.largeModulus h.smallRate
    (hasLaw_matOfRows hA₁) (indepFun_matOfRows hi) _ hB

omit h hA

namespace Numbers

variable {Γ : Ctx} {x : Γ.ι → Numbers}

variable (Γ x) in
/-- The numbers are computed in polynomial time; the degree and the ranks in unary. -/
structure Known : Prop where
  n : PolyU Γ fun i => (x i).n
  d : PolyU Γ fun i => (x i).d
  m : PolyU Γ fun i => (x i).m
  q : Poly Γ fun i => (x i).q
  γ₀ : Poly Γ fun i => (x i).γ₀
  η : Poly Γ fun i => (x i).η
  ωsq : Poly Γ fun i => (x i).ωsq

/-- The matrix `A` has `m d` rows of length `n`; so it gives these numbers in unary. -/
theorem Known.of_matrix {A : ∀ i, Rows ((x i).m * (x i).d) (x i).n} (h : Poly Γ fun i => (x i).data) (hA : Poly Γ A) :
    Known Γ x := by
  have data : Poly Γ fun i => ((x i).n, (x i).d, (x i).m, (x i).q, (x i).γ₀, (x i).η, (x i).ωsq) := h
  have rows : PolyU Γ fun i => (x i).m * (x i).d := by poly
  have row : Poly Γ fun i => A i ⟨0, Nat.mul_pos (x i).one_le_m (x i).one_le_d⟩ := by poly
  refine ⟨?_, .of_le ?_ rows fun i => Nat.le_mul_of_pos_left _ (x i).one_le_m,
    .of_le ?_ rows fun i => Nat.le_mul_of_pos_right _ (x i).one_le_d, ?_, ?_, ?_, ?_⟩ <;> poly

end Numbers

end QL.ModuleLattices
