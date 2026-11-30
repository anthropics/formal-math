/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.LS19.Lattice.Short
import QL.Algebra.Ring.Integers
import QL.Algebra.Ring.Index
import QL.Cited.LS19.Lattice.Spectrum
import QL.NumberField.Order.Embeddings

/-! # Vigilant sets, good ideals and lower bounds for lengths (LS19, Sections 8 and 10) -/

public section

namespace QL.LS

open Module
open scoped ComplexOrder

section Ring

variable {A : Type} [CommRing A]

/-- LS19, Definition 8.4: a set of maximal ideals that sees every minimal prime ideal. -/
structure Vigilant (S : List (Ideal A)) : Prop where
  isMaximal : ∀ 𝔭 ∈ S, 𝔭.IsMaximal
  sees : ∀ 𝔯 ∈ minimalPrimes A, ∃ 𝔭 ∈ S, 𝔯 ≤ 𝔭

/-- LS19, Definition 10.6. -/
structure Good (𝔞 : Ideal A) : Prop where
  finite : Finite (A ⧸ 𝔞)
  ne_top : ∀ 𝔯 ∈ minimalPrimes A, 𝔯 ⊔ 𝔞 ≠ ⊤

private theorem prod_pow_le {S : List (Ideal A)} {𝔭 : Ideal A} (mem : 𝔭 ∈ S) (t : ℕ) : (S.map (· ^ t)).prod ≤ 𝔭 ^ t :=
  Ideal.le_of_dvd (List.dvd_prod (List.mem_map_of_mem mem))

/-- LS19, Lemma 8.2, for the ideals of a domain. -/
theorem mul_lt_of_ne_top [IsDomain A] [IsNoetherianRing A] {𝔞 I : Ideal A} (h𝔞 : 𝔞 ≠ ⊤) (hI : I ≠ ⊥) : 𝔞 * I < I := by
  refine (Ideal.mul_le_right (I := 𝔞)).lt_of_ne fun same => ?_
  obtain ⟨x, hx, kills⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔞 I (IsNoetherian.noetherian I) same.ge
  obtain ⟨y, hy, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain rfl : x = 0 := (mul_eq_zero.1 (kills y hy)).resolve_right ne
  exact h𝔞 ((Ideal.eq_top_iff_one _).2 (by simpa using hx))

/-- LS19, Lemma 8.3, for `I = A` and with the bound `N(𝔭) ≥ 2`. -/
theorem two_pow_le_index [IsDomain A] [IsNoetherianRing A] {l : List (Ideal A)} (proper : ∀ 𝔭 ∈ l, 𝔭 ≠ ⊤)
    (ne : l.prod ≠ ⊥) (finite : l.prod.cardQuot ≠ 0) : 2 ^ l.length ≤ l.prod.cardQuot := by
  induction l with
  | nil => simp
  | cons 𝔭 l ih =>
    rw [List.prod_cons] at ne finite ⊢
    have rest_ne : l.prod ≠ ⊥ := fun e => ne (by rw [e, Ideal.mul_bot])
    have lt := mul_lt_of_ne_top (proper 𝔭 List.mem_cons_self) rest_ne
    have rest := ih (fun 𝔮 h => proper 𝔮 (List.mem_cons_of_mem _ h)) rest_ne
      (ne_zero_of_dvd_ne_zero finite (AddSubgroup.index_dvd_of_le lt.le))
    rw [List.length_cons, pow_succ']
    exact (Nat.mul_le_mul_left 2 rest).trans (two_mul_cardQuot_le lt finite)

/-- The index of `a A` is the absolute value of the norm of `a`. -/
private theorem index_span_singleton [IsDomain A] [Module.Free ℤ A] [Module.Finite ℤ A] {a : A} (ha : a ≠ 0) :
    (Ideal.span {a}).toAddSubgroup.index = (Algebra.norm ℤ a).natAbs := by
  let e := LinearEquiv.toSpanNonzeroSingleton A A a ha
  refine (Submodule.natAbs_det_equiv ((Ideal.span {a}).restrictScalars ℤ) (e.restrictScalars ℤ)).symm.trans ?_
  rw [Algebra.norm_apply]
  congr 2
  exact LinearMap.ext fun x => mul_comm x a

/-- The norm in an order that is a domain of rank `d` is the product of the values of `d` homomorphisms to `ℂ`. -/
private theorem exists_norm_eq_prod [IsDomain A] [CharZero A] [Module.Free ℤ A] [Module.Finite ℤ A]
    (F : Type) [Field F] [Algebra A F] [IsFractionRing A F] :
    ∃ s : Finset (A →+* ℂ), s.card = finrank ℤ A ∧ ∀ a : A, (Algebra.norm ℤ a : ℂ) = ∏ σ ∈ s, σ a := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective A F)
  have : Module.Finite ℚ F := .of_isLocalization ℤ A (nonZeroDivisors ℤ)
  let restrict (σ : F →ₐ[ℚ] ℂ) : A →+* ℂ := σ.toRingHom.comp (algebraMap A F)
  have injective : Function.Injective restrict := fun σ τ h =>
    AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (nonZeroDivisors A) h)
  refine ⟨Finset.univ.image restrict, ?_, fun a => ?_⟩
  · rw [Finset.card_image_of_injective _ injective, Finset.card_univ, AlgHom.card, IsFractionRing.finrank_eq ℤ ℚ A F]
  · rw [Finset.prod_image injective.injOn]
    refine .trans ?_ (Algebra.norm_eq_prod_embeddings ℚ ℂ (algebraMap A F a))
    rw [Algebra.norm_localization ℤ (nonZeroDivisors ℤ)]
    simp

private theorem exists_natCast_mem [Module.Finite ℤ A] {𝔪 : Ideal A} (h : 𝔪.IsMaximal) :
    ∃ m : ℕ, 0 < m ∧ (m : A) ∈ 𝔪 := by
  have under : (𝔪.under ℤ).IsMaximal := inferInstance
  obtain ⟨z, mem, ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Ring.ne_bot_of_isMaximal_of_not_isField under Int.not_isField)
  refine ⟨z.natAbs, Int.natAbs_pos.2 ne, ?_⟩
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  exact abs_by_cases (fun w : ℤ => (w : A) ∈ 𝔪) mem (by simpa using mem)

end Ring

variable {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K]

/-- LS19, Lemma 10.7. -/
theorem good_span_natCast {m : ℕ} (hm : 1 < m) : Good (Ideal.span {(m : order K)}) := by
  refine ⟨finite_quotient_of_natCast_mem (by omega) (Ideal.mem_span_singleton_self _), fun 𝔯 h𝔯 top => ?_⟩
  have := free_quotient h𝔯
  have unit : IsUnit (algebraMap ℤ (order K ⧸ 𝔯) m) := by
    have image := congrArg (Ideal.map (Ideal.Quotient.mk 𝔯)) top
    simpa [Ideal.map_sup, Ideal.map_span, Ideal.map_top] using image
  have norm_unit := unit.map (Algebra.norm ℤ)
  rw [Algebra.norm_algebraMap, isUnit_pow_iff (by exact (quotRank_pos h𝔯).ne'), Int.isUnit_iff] at norm_unit
  omega

/-- A product of powers of the members of a vigilant set is good (proof of LS19, Proposition 17.4). -/
theorem Vigilant.good_prod_pow {S : List (Ideal (order K))} (h : Vigilant S) {t : ℕ} (ht : t ≠ 0) :
    Good (S.map (· ^ t)).prod := by
  constructor
  · choose! m pos mem using fun 𝔭 h𝔭 => exists_natCast_mem (h.isMaximal 𝔭 h𝔭)
    exact finite_quotient_of_natCast_mem (List.prod_pos (List.forall_mem_map.2 fun 𝔭 h𝔭 => pow_pos (pos 𝔭 h𝔭) t))
      (natCast_prod_mem fun 𝔭 h𝔭 => Nat.cast_pow (α := order K) .. ▸ Ideal.pow_mem_pow (mem 𝔭 h𝔭) t)
  · intro 𝔯 h𝔯
    obtain ⟨𝔭, mem, le⟩ := h.sees 𝔯 h𝔯
    exact ne_top_of_le_ne_top (h.isMaximal 𝔭 mem).ne_top
      (sup_le le ((prod_pow_le mem t).trans (Ideal.pow_le_self ht)))

/-- Compare LS19, Proposition 8.5 (i): the norm of `a` in `A / ker ψ` is a product of at most `n` values of `a`. Each
value is bounded by the trace, in place of the arithmetic-geometric mean inequality; this suffices for (ii). -/
private theorem two_pow_le_trace_pow {a : order K} (nonneg : ∀ ψ : K →+* ℂ, 0 ≤ ψ a) {ψ : order K →+* ℂ} (ne : ψ a ≠ 0)
    {l : List (Ideal (order K))} (proper : ∀ 𝔭 ∈ l, RingHom.ker ψ ⊔ 𝔭 ≠ ⊤) (mem : a ∈ l.prod) :
    (2 : ℝ) ^ l.length ≤ max 1 (Algebra.trace ℚ K a : ℝ) ^ rank K := by
  have := RingHom.ker_isPrime ψ
  let π := Ideal.Quotient.mk (RingHom.ker ψ)
  have : CharZero (order K ⧸ RingHom.ker ψ) := ψ.kerLift.charZero
  have : IsNoetherianRing (order K ⧸ RingHom.ker ψ) := .of_finite ℤ _
  obtain ⟨s, card, norm⟩ := exists_norm_eq_prod (A := order K ⧸ RingHom.ker ψ)
    (FractionRing (order K ⧸ RingHom.ker ψ))
  have image_ne : π a ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.1 ne
  have span_le : Ideal.span {π a} ≤ (l.map (Ideal.map π)).prod := by
    simpa using map_list_prod (Ideal.mapHom π) l ▸ Ideal.mem_map_of_mem π mem
  have index_eq := index_span_singleton image_ne
  have index_ne : (Ideal.span {π a}).toAddSubgroup.index ≠ 0 := by
    simpa [index_eq, Algebra.norm_eq_zero_iff] using image_ne
  have index_dvd := AddSubgroup.index_dvd_of_le (H := (Ideal.span {π a}).toAddSubgroup)
    (K := (l.map (Ideal.map π)).prod.toAddSubgroup) span_le
  have index_ge : 2 ^ l.length ≤ (l.map (Ideal.map π)).prod.toAddSubgroup.index := by
    rw [← List.length_map (Ideal.map π)]
    refine two_pow_le_index (List.forall_mem_map.2 fun 𝔭 h top => proper 𝔭 h ?_) (fun bot => image_ne ?_)
      (ne_zero_of_dvd_ne_zero index_ne index_dvd)
    · simpa [π, sup_comm] using congrArg (Ideal.comap π) top
    · simpa [bot] using span_le
  have value (σ : order K ⧸ RingHom.ker ψ →+* ℂ) : ‖σ (π a)‖ ≤ max 1 (Algebra.trace ℚ K a : ℝ) := by
    obtain ⟨φ, extend⟩ := exists_hom_extend (σ.comp π)
    have := map_le_trace nonneg φ
    rw [← Complex.norm_of_nonneg' (nonneg φ), ← Complex.ofReal_ratCast, Complex.real_le_real, extend] at this
    exact le_max_of_le_right this
  calc (2 : ℝ) ^ l.length ≤ (l.map (Ideal.map π)).prod.toAddSubgroup.index := mod_cast index_ge
    _ ≤ (Ideal.span {π a}).toAddSubgroup.index := mod_cast Nat.le_of_dvd index_ne.pos index_dvd
    _ = ∏ σ ∈ s, ‖σ (π a)‖ := by rw [index_eq, ← norm_prod, ← norm, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
    _ ≤ _ := (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun σ _ => value σ).trans ((Finset.prod_const _).trans_le
        (pow_le_pow_right₀ (le_max_left ..) (card ▸ quotRank_le _)))

private theorem exists_herm_mem {L : IdealLattice K} (hL : L.Invertible) {𝔞 𝔟 : Ideal (order K)} {x y : K}
    (hx : x ∈ 𝔞 • L.ideal) (hy : y ∈ 𝔟 • L.ideal) : ∃ a ∈ 𝔞 * 𝔟.map (bar K), (a : K) = L.herm x y := by
  refine Submodule.smul_induction_on hx (fun r hr x hx => ?_) ?_
  · refine Submodule.smul_induction_on hy (fun s hs y hy => ?_) ?_
    · refine ⟨r * bar K s * ⟨_, hL.herm_mem hx hy⟩,
        Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hr (Ideal.mem_map_of_mem _ hs)), ?_⟩
      simp only [IdealLattice.herm, Subring.smul_def, smul_eq_mul, star_mul', Subring.coe_mul, bar_apply, coe_star]
      ring
    · rintro y y' ⟨a, ha, e⟩ ⟨a', ha', e'⟩
      exact ⟨a + a', add_mem ha ha', by simp [e, e', IdealLattice.herm, mul_add, add_mul]⟩
  · rintro x x' ⟨a, ha, e⟩ ⟨a', ha', e'⟩
    exact ⟨a + a', add_mem ha ha', by simp [e, e', IdealLattice.herm, add_mul]⟩

/-- LS19, Proposition 8.5 (ii). -/
theorem Vigilant.long_prod_pow {S : List (Ideal (order K))} (h : Vigilant S) {L : IdealLattice K}
    (hL : L.Invertible) : L.Long (S.map (· ^ (rank K * (rank K + 1)))).prod := by
  intro β hβ ne
  set t := rank K * (rank K + 1) with ht
  obtain ⟨ψ, hψ⟩ : ∃ ψ : K →+* ℂ, ψ β ≠ 0 := by
    by_contra! vanish
    exact ne (ext_hom fun ψ => by rw [vanish, map_zero])
  let ψ' := ψ.comp (order K).subtype
  obtain ⟨𝔭, mem, le⟩ := h.sees _ (ker_mem_minimalPrimes ψ')
  have maximal := h.isMaximal 𝔭 mem
  have le_conj : RingHom.ker ψ' ≤ 𝔭.map (bar K) := fun x hx => by
    have star_mem : star x ∈ RingHom.ker ψ' := by simpa [ψ', map_star_eq] using hx
    simpa using Ideal.mem_map_of_mem (bar K) (le star_mem)
  have in_power : β ∈ 𝔭 ^ t • L.ideal := Submodule.smul_mono_left (prod_pow_le mem t) hβ
  obtain ⟨a, a_mem, ha⟩ := exists_herm_mem hL in_power in_power
  have a_ne : ψ' a ≠ 0 := by
    simpa [ψ', ha, IdealLattice.herm, map_star_eq, hψ] using (hL.pos.inverse.isUnit.map ψ).ne_zero
  have proper : ∀ 𝔮 ∈ List.replicate t 𝔭 ++ .replicate t (𝔭.map (bar K)), RingHom.ker ψ' ⊔ 𝔮 ≠ ⊤ := by
    refine List.forall_mem_append.2 ⟨fun 𝔮 h𝔮 => ?_, fun 𝔮 h𝔮 => ?_⟩
    · rw [List.eq_of_mem_replicate h𝔮, sup_eq_right.2 le]
      exact maximal.ne_top
    · rw [List.eq_of_mem_replicate h𝔮, sup_eq_right.2 le_conj]
      exact Ideal.IsMaximal.ne_top inferInstance
  have bound := two_pow_le_trace_pow (ha ▸ hL.map_herm_self_nonneg β) a_ne proper
    (by simpa [Ideal.map_pow] using a_mem)
  have one_le : (1 : ℝ) ≤ L.inner β β := mod_cast hL.one_le_inner_self (Submodule.smul_le_right hβ) ne
  rw [ha, ← IdealLattice.inner_eq, max_eq_right one_le, List.length_append, List.length_replicate,
    List.length_replicate, show t + t = 2 * (rank K + 1) * rank K by rw [ht]; ring, pow_mul] at bound
  have : Nontrivial K := ⟨_, _, ne⟩
  exact (long_bound_le _).trans (le_of_pow_le_pow_left₀ rank_pos.ne' (by positivity) bound)

end QL.LS
