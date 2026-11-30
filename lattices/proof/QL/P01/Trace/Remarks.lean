/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.Real.Irrational
import QL.NumberField.CM
import QL.NumberField.Selmer
import QL.NumberField.Cyclo.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Polynomial.Selmer
public import QL.P01.Trace.Forms
import QL.NumberField.Real.Span
public import QL.Algebra.RootsOfUnity

/-! # The number of complex conjugations in special fields (Remark 26.4, Example 29.5); further claims of the text -/

public section

namespace QL.NumberFields

open NumberField Module Polynomial

variable {K : Type} [Field K] [NumberField K]

private theorem exists_comp_eq [IsGalois ℚ K] (σ ρ : K →+* ℂ) : ∃ τ : K ≃ₐ[ℚ] K, ∀ x, σ (τ x) = ρ x := by
  obtain ⟨τ, hτ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) σ ρ (Subsingleton.elim _ _)
  exact ⟨τ.symm, fun x => RingHom.congr_fun hτ x⟩

private theorem one_conj [IsTotallyReal K] (σ : K →+* ℂ) (x : K) : σ ((1 : K ≃ₐ[ℚ] K) x) = starRingEnd ℂ (σ x) :=
  (RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal σ)) x).symm

private theorem cm_conj [IsCMField K] (σ : K →+* ℂ) (x : K) :
    σ ((IsCMField.complexConj K).restrictScalars ℚ x) = starRingEnd ℂ (σ x) :=
  IsCMField.complexEmbedding_complexConj K σ x

/-- PAPER. Text after Definition 26.2: totally real fields, CM fields and Galois extensions of `ℚ`. -/
theorem galoisOverReal_of {K : Type} [Field K] [NumberField K] (h : IsTotallyReal K ∨ IsCMField K ∨ IsGalois ℚ K) :
    GaloisOverReal K := by
  refine galoisOverReal_iff.2 fun σ => ?_
  rcases h with h | h | h
  exacts [⟨1, one_conj σ⟩, ⟨_, cm_conj σ⟩, exists_comp_eq σ (ComplexEmbedding.conjugate σ)]

/-- PAPER. Remark 26.4 (b), first clause of the first sentence; the factor for `k = 1` is
`IsShortSet.approximates_of_unique`. -/
theorem conjCount_eq_one_iff {K : Type} [Field K] [NumberField K] [GaloisOverReal K] :
    conjugationCount K = 1 ↔ IsTotallyReal K ∨ IsCMField K := by
  have σ₀ : K →+* ℂ := Classical.choice inferInstance
  refine ⟨fun hk => ?_, fun h => Nat.card_eq_one_iff_unique.2 ⟨⟨fun c c' => Subtype.ext ?_⟩, ⟨conjAt σ₀⟩⟩⟩
  · exact totallyReal_or_cm_of_conj _ (mem_set_of_unique hk (conjAt σ₀))
  · obtain ⟨σ, hσ⟩ := c.2
    obtain ⟨ρ, hρ⟩ := c'.2
    rcases h with h | h
    exacts [(conj_unique hσ (one_conj σ)).trans (conj_unique hρ (one_conj ρ)).symm,
      (conj_unique hσ (cm_conj σ)).trans (conj_unique hρ (cm_conj ρ)).symm]

/-- PAPER. Remark 26.4 (b), second sentence: for `k = 1` the bounds for the form are bounds for the conjugates of
`θ_c`. -/
theorem bounds_of_unique {K : Type} [Field K] [NumberField K] [GaloisOverReal K] (hk : conjugationCount K = 1)
    (c : Conjugation K) {θ : Conjugation K → K} (hθ : c.1 (θ c) = θ c) {a : ℝ}
    (h : ∀ x, a / 3 * canonicalNorm x ^ 2 ≤ traceForm θ x x ∧ traceForm θ x x ≤ a * canonicalNorm x ^ 2) :
    (∀ x y, traceForm θ x y = Algebra.trace ℚ K (θ c * x * c.1 y)) ∧
      ∀ σ : K →+* ℂ, (σ (θ c)).im = 0 ∧ a / 3 ≤ (σ (θ c)).re ∧ (σ (θ c)).re ≤ a := by
  have := (Nat.card_eq_one_iff_unique.1 hk).1
  have single (x y : K) : traceForm θ x y = Algebra.trace ℚ K (θ c * x * c.1 y) := Fintype.sum_subsingleton _ c
  have diagonal (x : K) : (traceForm θ x x : ℝ) = ∑ σ : K →+* ℂ, (σ (θ c)).re * ‖σ x‖ ^ 2 := by
    simp [single, ← realTrace_emb, realTrace_apply, mem_set_of_unique hk c _ x, mul_assoc, Complex.mul_conj',
      ← Complex.ofReal_pow]
  simp only [diagonal, ← norm_emb, RealAlgebra.norm_sq_eq_sum_ev, RealAlgebra.ev_emb, Finset.mul_sum] at h
  refine ⟨single, fun σ => ⟨?_, sub_nonneg.1 ?_, sub_nonneg.1 ?_⟩⟩
  · rw [← Complex.conj_eq_iff_im, ← mem_set_of_unique hk c σ, hθ]
  · exact weight_nonneg (w := fun σ => (σ (θ c)).re - a / 3) (by simp) (fun x => by simpa [sub_mul] using (h x).1) σ
  · exact weight_nonneg (w := fun σ => a - (σ (θ c)).re) (by simp) (fun x => by simpa [sub_mul] using (h x).2) σ

/-- PAPER. Remark 26.4 (b), second sentence: for `k = 1` the pair `(𝔪, b)` of Theorem 26.3 (a) is an ideal lattice. -/
theorem IsScaledForm.isIdealLattice {K : Type} [Field K] [NumberField K] [GaloisOverReal K]
    (hk : conjugationCount K = 1) (c : Conjugation K) {C : ℝ} {𝔪 : FractionalIdealOf K} (h𝔪 : 𝔪 ≠ 0)
    {θ : Conjugation K → K} {a : ℚ} (h : IsScaledForm C 𝔪 θ a) :
    ∃ b : RealAlgebra K →ₗ[ℝ] RealAlgebra K →ₗ[ℝ] ℝ, (∀ x y : K, b (ι₀ x) (ι₀ y) = traceForm θ x y) ∧
      c.IsIdealLattice 𝔪 b := by
  obtain ⟨single, conjugates⟩ := bounds_of_unique hk c (h.fixed c) h.bounds
  have ne : θ c ≠ 0 := fun zero => by
    have lower := (conjugates (Classical.arbitrary _)).2.1
    have pos : (0 : ℝ) < a := Rat.cast_pos.2 h.pos
    rw [zero, map_zero, Complex.zero_re] at lower
    linarith
  obtain ⟨b, value, lattice⟩ := Conjugation.isIdealLattice (t := ι₀ (θ c))
    (c.fixes_iff.2 (c.emb_mem_fixR.2 (c.mem_fix.2 (h.fixed c)))) (ne.isUnit.map _) h𝔪
  refine ⟨b, fun x y => Complex.ofReal_injective ?_, lattice⟩
  rw [value, single, ← realTrace_emb, ofReal_realTrace]
  simp

/-- `Z ≤ 3 log 2n` for `k = 1`: the step to the factor in Remark 26.4 (b), `IsShortSet.approximates_of_unique`. -/
theorem bigZ_le_of_unique {K : Type} [Field K] [NumberField K] (hk : conjugationCount K = 1) :
    conjugationTerm K ≤ 3 * Real.log (2 * finrank ℚ K) := by
  have hn : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have := Real.log_le_log two_pos (show (2 : ℝ) ≤ 2 * finrank ℚ K by linarith)
  have := Real.log_two_gt_d9
  rw [conjugationTerm, hk, Nat.cast_one]
  linarith

/-- A conjugacy class of a finite group `G ≠ 1` has at most `|G|/2` elements: the centralizer of `c` is not trivial. -/
private theorem two_mul_card_conjugatesOf_le {G : Type} [Group G] [Finite G] [Nontrivial G] (c : G) :
    2 * Nat.card (conjugatesOf c) ≤ Nat.card G := by
  have orbit_stabilizer : Nat.card (MulAction.orbit (ConjAct G) c) * Nat.card (MulAction.stabilizer (ConjAct G) c) =
      Nat.card G := by
    rw [← Nat.card_prod, Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) c)]
    rfl
  have orbit_eq : MulAction.orbit (ConjAct G) c = conjugatesOf c := by
    ext g
    rw [ConjAct.mem_orbit_conjAct, conjugatesOf, Set.mem_ofPred_eq, isConj_comm]
  obtain ⟨g, hg, e⟩ : ∃ g : G, g ≠ 1 ∧ g * c * g⁻¹ = c := by
    by_cases h : c = 1
    · exact (exists_ne 1).imp fun g hg => ⟨hg, by simp [h]⟩
    · exact ⟨c, h, by simp⟩
  have : Finite (ConjAct G) := ‹Finite G›
  have : Nontrivial (MulAction.stabilizer (ConjAct G) c) :=
    ⟨⟨ConjAct.toConjAct g, e⟩, 1, fun h => hg (congrArg Subtype.val h)⟩
  rw [← orbit_stabilizer, orbit_eq, mul_comm]
  exact Nat.mul_le_mul_left _ Finite.one_lt_card

/-- PAPER. Remark 26.4 (c): a conjugacy class, and `k ≤ n/2`. The third clause is the step to the factor,
`IsShortSet.approximates_of_isGalois`. -/
theorem conj_of_isGalois {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (hK : finrank ℚ K ≠ 1) :
    (∀ c : Conjugation K, Set.range (Subtype.val : Conjugation K → K ≃ₐ[ℚ] K) = conjugatesOf c.1) ∧
      2 * conjugationCount K ≤ finrank ℚ K ∧ conjugationTerm K ≤ 2 * finrank ℚ K ∧ Nonempty (Conjugation K) := by
  have : GaloisOverReal K := galoisOverReal_of (.inr (.inr ‹_›))
  have one_class (c : Conjugation K) : Set.range (Subtype.val : Conjugation K → K ≃ₐ[ℚ] K) = conjugatesOf c.1 := by
    obtain ⟨σ, rfl⟩ := conjAt_surjective c
    ext g
    refine ⟨?_, fun hg => ?_⟩
    · rintro ⟨c', rfl⟩
      obtain ⟨ρ, rfl⟩ := conjAt_surjective c'
      obtain ⟨τ, hτ⟩ := exists_comp_eq σ ρ
      obtain rfl : σ.comp τ = ρ := RingHom.ext hτ
      exact isConj_iff.2 ⟨τ⁻¹, (conjAt_comp σ τ).symm⟩
    · obtain ⟨τ, rfl⟩ := isConj_iff.1 hg
      exact ⟨_, conjAt_comp σ τ⁻¹⟩
  have hn : 0 < finrank ℚ K := finrank_pos
  have count_le : 2 * conjugationCount K ≤ finrank ℚ K := by
    have c := conjAt (K := K) (Classical.arbitrary _)
    have : Nontrivial (K ≃ₐ[ℚ] K) := Finite.one_lt_card_iff_nontrivial.1 (by rw [IsGalois.card_aut_eq_finrank]; omega)
    have := two_mul_card_conjugatesOf_le c.1
    rwa [← one_class, IsGalois.card_aut_eq_finrank,
      ← Nat.card_congr (Equiv.ofInjective _ Subtype.val_injective)] at this
  refine ⟨one_class, count_le, ?_, ⟨conjAt (Classical.arbitrary _)⟩⟩
  have count_le' : (2 * conjugationCount K : ℝ) ≤ finrank ℚ K := by exact_mod_cast count_le
  have degree_pos : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 hn
  have := Real.log_le_sub_one_of_pos degree_pos
  have := Real.log_two_lt_d9
  rw [conjugationTerm, Real.log_mul two_ne_zero degree_pos.ne']
  linarith

/-- PAPER. Remark 26.4 (d), first sentence (`k = 1`, `rd_K = n`), and the text after Definition 26.2 on the norm. The
field `K = ℚ[x]/(xⁿ + 1)`, `n = 2^a`, is given by the root `ζ = x`. -/
theorem power_of_two {K : Type} [Field K] [NumberField K] {a : ℕ} {ζ : K} (hζ : ζ ^ 2 ^ a = -1)
    (hn : finrank ℚ K = 2 ^ a) :
    GaloisOverReal K ∧ conjugationCount K = 1 ∧ rootDiscr K = 2 ^ a ∧
      ∀ x : Fin (2 ^ a) → ℚ, canonicalNorm (∑ i, x i • ζ ^ (i : ℕ)) = √(2 ^ a) * √(∑ i, (x i : ℝ) ^ 2) := by
  have := isCyclotomic_of_pow hζ hn
  have := galoisOverReal_of (K := K) (.inr (.inr (IsCyclotomicExtension.isGalois {2 ^ (a + 1)} ℚ K)))
  refine ⟨this, conjCount_eq_one_iff.2 ?_, rootDiscr_two_pow K a, fun x => ?_⟩
  · rcases a with _ | a
    · exact .inl (.ofRingEquiv (AlgEquiv.ofBijective (Algebra.ofId ℚ K)
        (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 hn)).toRingEquiv)
    · exact .inr (IsCyclotomicExtension.Rat.isCMField K (S := {2 ^ (a + 1 + 1)}) ⟨_, rfl, by grind⟩)
  · obtain ⟨o, σ, ho, h⟩ := exists_powers (isPrimitiveRoot_of_pow hζ) rfl
    simpa [ho] using h.canonicalNorm_sum x

private theorem cubic_irreducible : Irreducible (X ^ 3 - C 2 : ℚ[X]) := by
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_three fun b hb => ?_
  have h := congrArg (padicValRat 2) hb
  have : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self one_lt_two
  rw [padicValRat.pow (p := 2) (q := b), this] at h
  omega

private theorem card_rootSet_cubic {L : Type} [Field L] [Algebra ℚ L]
    (h : ((X ^ 3 - C 2 : ℚ[X]).map (algebraMap ℚ L)).Splits) : Fintype.card ((X ^ 3 - C 2 : ℚ[X]).rootSet L) = 3 := by
  rw [card_rootSet_eq_natDegree cubic_irreducible.separable h, natDegree_X_pow_sub_C]

private theorem card_real_roots : Fintype.card ((X ^ 3 - C 2 : ℚ[X]).rootSet ℝ) ≤ 1 := by
  refine Fintype.card_le_one_iff.2 fun x y => Subtype.ext ((by decide : Odd 3).pow_injective ?_)
  have hx := (mem_rootSet.1 x.2).2
  have hy := (mem_rootSet.1 y.2).2
  simp only [map_sub, map_pow, aeval_X, aeval_C] at hx hy
  simp only
  linarith

private theorem cubic_gal [IsSplittingField ℚ K (X ^ 3 - C 2)] : Nonempty ((K ≃ₐ[ℚ] K) ≃* Equiv.Perm (Fin 3)) := by
  have hC := card_rootSet_cubic (L := ℂ) (IsAlgClosed.splits _)
  have hR := card_real_roots
  have h := Gal.galActionHom_bijective_of_prime_degree' cubic_irreducible
    (by rw [natDegree_X_pow_sub_C]; exact Nat.prime_three) (by omega) (by omega)
  exact ⟨((IsSplittingField.algEquiv K _).autCongr.trans (MulEquiv.ofBijective _ h)).trans
    (Fintype.equivFinOfCardEq hC).permCongrHom⟩

private theorem cubic_not_isReal [IsSplittingField ℚ K (X ^ 3 - C 2)] (σ : K →+* ℂ) : ¬ ComplexEmbedding.IsReal σ := by
  intro h
  have h1 := (IsSplittingField.splits K (X ^ 3 - C 2 : ℚ[X])).map h.embedding
  rw [Polynomial.map_map, Subsingleton.elim (h.embedding.comp _) (algebraMap ℚ ℝ)] at h1
  have := card_rootSet_cubic h1
  have := card_real_roots
  omega

/-- The facts on the symmetric group on three letters. -/
private theorem perm_three {G : Type} [Group G] (e : G ≃* Equiv.Perm (Fin 3)) :
    (∀ a b : G, orderOf a = 2 → orderOf b = 2 → IsConj a b) ∧
      (∀ a g : G, orderOf a = 2 → g * a = a * g → g = 1 ∨ g = a) ∧ Nat.card {a : G | orderOf a = 2} = 3 := by
  have ho (a : G) : orderOf a = 2 ↔ e a ^ 2 = 1 ∧ e a ≠ 1 := by
    rw [← orderOf_eq_prime_iff, MulEquiv.orderOf_eq]
  refine ⟨fun a b ha hb => ?_, fun a g ha h => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := (by decide : ∀ a b : Equiv.Perm (Fin 3), a ^ 2 = 1 ∧ a ≠ 1 → b ^ 2 = 1 ∧ b ≠ 1 →
      ∃ g, g * a * g⁻¹ = b) _ _ ((ho a).1 ha) ((ho b).1 hb)
    exact isConj_iff.2 ⟨e.symm g, e.injective (by simpa using hg)⟩
  · have := (by decide : ∀ a g : Equiv.Perm (Fin 3), a ^ 2 = 1 ∧ a ≠ 1 → g * a = a * g → g = 1 ∨ g = a) _ (e g)
      ((ho a).1 ha) (by rw [← map_mul, h, map_mul])
    simpa using this
  · refine (Nat.card_congr (e.toEquiv.subtypeEquiv (q := fun b => b ^ 2 = 1 ∧ b ≠ 1) ho)).trans ?_
    rw [Nat.card_eq_fintype_card]
    decide

/-- The permutations of the zeros of `X³ - 2` that the automorphisms of `K` induce. -/
private noncomputable abbrev onZeros (K : Type) [Field K] [NumberField K] :
    (K ≃ₐ[ℚ] K) →* Equiv.Perm ((X ^ 3 - C 2 : ℚ[X]).rootSet K) := MulAction.toPermHom _ _

/-- The zeros generate `K`, and both groups have six elements. -/
private theorem bijective_onZeros [IsSplittingField ℚ K (X ^ 3 - C 2)] (card : Nat.card (K ≃ₐ[ℚ] K) = 6) :
    Function.Bijective (onZeros K) := by
  classical
  refine (Nat.bijective_iff_injective_and_card _).2 ⟨fun τ τ' same => AlgEquiv.coe_toAlgHom_injective ?_, ?_⟩
  · exact AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet K (X ^ 3 - C 2 : ℚ[X])) fun x hx =>
      show τ • x = τ' • x from congrArg Subtype.val (DFunLike.congr_fun same ⟨x, hx⟩ :)
  · rw [card, Nat.card_eq_fintype_card, Fintype.card_perm, card_rootSet_cubic (IsSplittingField.splits K _)]
    rfl

open Classical in
/-- The elements of order two of the symmetric group on three letters are the transpositions. -/
private theorem isSwap_onZeros [IsSplittingField ℚ K (X ^ 3 - C 2)] (inj : Function.Injective (onZeros K))
    (τ : K ≃ₐ[ℚ] K) : (onZeros K τ).IsSwap ↔ orderOf τ = 2 := by
  rw [← orderOf_injective _ inj]
  refine ⟨Equiv.Perm.IsSwap.orderOf, fun two => Equiv.Perm.card_support_eq_two.1 ?_⟩
  have cycle : (onZeros K τ).IsCycle := Equiv.Perm.isCycle_of_prime_order' (two ▸ Nat.prime_two)
    (by rw [two, card_rootSet_cubic (IsSplittingField.splits K _)]; decide)
  rw [← cycle.orderOf, two]

open Classical in
/-- PAPER. Example 29.5; `perm τ` is the permutation of the zeros that `τ` induces. By the last two clauses the three
conjugations fix the three cubic subfields, one each. -/
theorem cubic {K : Type} [Field K] [NumberField K] [IsSplittingField ℚ K (X ^ 3 - C 2)] :
    let perm := MulAction.toPermHom (K ≃ₐ[ℚ] K) ((X ^ 3 - C 2 : ℚ[X]).rootSet K)
    finrank ℚ K = 6 ∧ Nat.card ((X ^ 3 - C 2 : ℚ[X]).rootSet K) = 3 ∧ Function.Bijective perm ∧
      GaloisOverReal K ∧ (∀ σ : K →+* ℂ, ¬ComplexEmbedding.IsReal σ) ∧ (∀ c : Conjugation K, orderOf c.1 = 2) ∧
      Set.range (Subtype.val : Conjugation K → K ≃ₐ[ℚ] K) = {τ | (perm τ).IsSwap} ∧ conjugationCount K = 3 ∧
      (∀ c : Conjugation K, (∃ σ, σ ≠ ComplexEmbedding.conjugate σ ∧ c.set = {σ, ComplexEmbedding.conjugate σ}) ∧
        c.deg = 2) ∧
      Set.range (Conjugation.fix : Conjugation K → _) = {F : IntermediateField ℚ K | finrank ℚ F = 3} ∧
      Function.Injective (Conjugation.fix : Conjugation K → _) := by
  have galois : IsGalois ℚ K := .of_separable_splitting_field cubic_irreducible.separable
  obtain ⟨e⟩ := cubic_gal (K := K)
  obtain ⟨conjugate, centralizer, three⟩ := perm_three e
  have card : Nat.card (K ≃ₐ[ℚ] K) = 6 := by rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]; decide
  have six : finrank ℚ K = 6 := (IsGalois.card_aut_eq_finrank ..).symm.trans card
  have onto := bijective_onZeros card
  have overReal : GaloisOverReal K := galoisOverReal_of (.inr (.inr galois))
  have ne_one (c : Conjugation K) : c.1 ≠ 1 := by
    obtain ⟨σ, rfl⟩ := conjAt_surjective c
    exact fun h => cubic_not_isReal σ (conjAt_eq_one_iff.1 h)
  have order (c : Conjugation K) : orderOf c.1 = 2 := by
    obtain ⟨σ, rfl⟩ := conjAt_surjective c
    exact orderOf_eq_prime (conjugations.sq_eq_one _) (ne_one _)
  have degree (c : Conjugation K) : c.deg = 2 := by rw [c.deg_eq, ite_eq_right (ne_one c)]
  have range_eq : Set.range (Subtype.val : Conjugation K → K ≃ₐ[ℚ] K) = {τ | orderOf τ = 2} := by
    refine Set.Subset.antisymm (by rintro _ ⟨c, rfl⟩; exact order c) fun τ hτ => ?_
    obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
    rw [(conj_of_isGalois (by omega)).1 (conjAt σ)]
    exact conjugate _ _ (order _) hτ
  refine ⟨six, Nat.card_eq_fintype_card.trans (card_rootSet_cubic (IsSplittingField.splits K _)), onto, overReal,
    cubic_not_isReal, order, by simpa only [isSwap_onZeros onto.1] using range_eq, ?_, fun c => ⟨?_, degree c⟩,
    Set.Subset.antisymm ?_ fun F hF => ?_, fun c c' same => ?_⟩
  · rw [← three, ← range_eq]
    exact Nat.card_congr (Equiv.ofInjective _ Subtype.val_injective)
  · obtain ⟨σ, hσ⟩ := c.2
    refine ⟨σ, fun h => cubic_not_isReal σ (ComplexEmbedding.isReal_iff.2 h.symm),
      Set.Subset.antisymm (fun ρ hρ => ?_) ?_⟩
    · obtain ⟨τ, rfl⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) σ ρ (Subsingleton.elim _ _)
      rcases centralizer c.1 τ.symm (order c) (AlgEquiv.ext fun x => σ.injective ((hρ x).trans (hσ _).symm)) with h | h
      · left
        ext x
        simp [h]
      · right
        ext x
        simp [h, hσ]
    · rintro _ (rfl | rfl)
      exacts [hσ, conjugations.conjugate_mem c σ hσ]
  · rintro _ ⟨c, rfl⟩
    have := c.finrank_fix
    rw [degree, six] at this
    change finrank ℚ c.fix = 3
    omega
  · have two : Nat.card F.fixingSubgroup = 2 := by
      have := finrank_mul_finrank ℚ F K
      rw [IsGalois.card_fixingSubgroup_eq_finrank]
      rw [six, show finrank ℚ F = 3 from hF] at this
      omega
    obtain ⟨τ, hτ⟩ := exists_prime_orderOf_dvd_card' (G := F.fixingSubgroup) 2 two.symm.dvd
    rw [← Subgroup.orderOf_coe] at hτ
    obtain ⟨c, hc⟩ : τ.1 ∈ Set.range (Subtype.val : Conjugation K → K ≃ₐ[ℚ] K) := range_eq ▸ hτ
    refine ⟨c, ?_⟩
    change IntermediateField.fixedField (Subgroup.zpowers c.1) = F
    rw [hc, Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 τ.2) (by rw [Nat.card_zpowers, hτ, two]),
      IsGalois.fixedField_fixingSubgroup]
  · have groups := congrArg IntermediateField.fixingSubgroup same
    simp only [Conjugation.fix, IntermediateField.fixingSubgroup_fixedField] at groups
    obtain ⟨m, lt, power⟩ :=
      Finset.mem_image.1 (mem_zpowers_iff_mem_range_orderOf.1 (groups ▸ Subgroup.mem_zpowers c.1))
    rw [order, Finset.mem_range] at lt
    interval_cases m
    exacts [(ne_one c (power.symm.trans (pow_zero _))).elim, Subtype.ext (power.symm.trans (pow_one _))]

/-! ## Further claims of Sections 26.3 and 29 -/

/-- PAPER. Text after Definition 29.6: for the identity `c` the summand is the scaled trace form `Tr(θ_c x y)`. -/
theorem Conjugation.summand_of_eq_one {K : Type} [Field K] [NumberField K] {c : Conjugation K} (hc : c.1 = 1)
    (t x y : RealAlgebra K) :
    ∑ σ, t.ev σ * x.ev σ * y.ev (σ.comp c.1) = realTrace (t * x * y) := by
  simp only [hc, ofReal_realTrace, RealAlgebra.ev_mul]
  rfl

/-- PAPER. Text after Definition 29.6: `θ_c` need not be invertible; `𝟏_c` is not, if `k > 1`. -/
theorem Conjugation.not_isUnit_ind {K : Type} [Field K] [NumberField K] [GaloisOverReal K] (hk : conjugationCount K ≠ 1)
    (c : Conjugation K) : ¬IsUnit c.ind := by
  obtain ⟨c', ne⟩ : ∃ c', c' ≠ c := not_forall.1 fun h => hk (Nat.card_eq_one_iff_exists.2 ⟨c, h⟩)
  obtain ⟨σ, hσ⟩ := conjugations.nonempty c'
  have outside : σ ∉ c.set := fun h => ne ((conjugations.partition σ).unique hσ h)
  exact fun unit => (unit.map (RealAlgebra.evHom σ)).ne_zero ((c.ev_ind σ).trans (Set.indicator_of_notMem outside _))

/-- PAPER. Section 29.3, first sentence: the inner product need not take rational values on `K`; here in the field of
Example 29.5 (the proof takes for `x` a zero of `X³ - 2`). -/
theorem irrational_inner {K : Type} [Field K] [NumberField K] [IsSplittingField ℚ K (X ^ 3 - C 2)] :
    ∃ x : K, Irrational (inner ℝ (ι₀ x : RealAlgebra K) (ι₀ x)) := by
  obtain ⟨x, hx⟩ := Fintype.card_pos_iff.1
    ((card_rootSet_cubic (IsSplittingField.splits K (X ^ 3 - C 2 : ℚ[X]))).symm ▸ three_pos)
  have cube : x ^ 3 = 2 := by simpa [sub_eq_zero] using (mem_rootSet.1 hx).2
  set r : ℝ := 2 ^ ((3 : ℕ)⁻¹ : ℝ)
  have root : r ^ 3 = 2 := Real.rpow_inv_natCast_pow zero_le_two three_ne_zero
  have norm_eq (σ : K →+* ℂ) : ‖σ x‖ = r := (by decide : Odd 3).pow_injective <| by
    simp only [root, ← norm_pow, ← map_pow, cube, map_ofNat, Complex.norm_ofNat]
  have irrational : Irrational (r ^ 2) := by
    refine irrational_nrt_of_notint_nrt 3 4 (by rw [← pow_mul, mul_comm, pow_mul, root]; norm_num) ?_ three_pos
    rintro ⟨y, hy⟩
    have cube_y : y ^ 3 = 4 := by
      rw [← Int.cast_inj (α := ℝ), Int.cast_pow, ← hy, ← pow_mul, mul_comm, pow_mul, root]
      norm_num
    obtain h | h := le_or_gt y 1 <;> nlinarith [sq_nonneg y, sq_nonneg (y - 1), sq_nonneg (y + 1)]
  refine ⟨x, ?_⟩
  rw [real_inner_self_eq_norm_sq, RealAlgebra.norm_sq_eq_sum_ev]
  simpa [norm_eq, Embeddings.card] using irrational.natCast_mul (finrank_pos (R := ℚ) (M := K)).ne'

/-- The Galois closure of `K` over `ℚ`. -/
noncomputable abbrev galoisClosure (K : Type) [Field K] [NumberField K] : IntermediateField ℚ (AlgebraicClosure K) :=
  IntermediateField.normalClosure ℚ K (AlgebraicClosure K)

instance : NumberField (galoisClosure K) where

/-- PAPER. Section 26.3: the Galois closure, of which `K` is a subfield, is Galois over a totally real subfield. -/
theorem galoisOverReal_galoisClosure {K : Type} [Field K] [NumberField K] :
    GaloisOverReal (IntermediateField.normalClosure ℚ K (AlgebraicClosure K)) ∧
      Nonempty (K →ₐ[ℚ] IntermediateField.normalClosure ℚ K (AlgebraicClosure K)) :=
  have : IsAlgClosure ℚ (AlgebraicClosure K) := .ofAlgebraic ℚ K _
  ⟨galoisOverReal_of (.inr (.inr {})), ⟨IsScalarTower.toAlgHom ..⟩⟩

variable (K) in
/-- The degree is at most `n!`, as the Galois group permutes the embeddings of `K` faithfully. -/
theorem finrank_galoisClosure_le : finrank ℚ (galoisClosure K) ≤ (finrank ℚ K).factorial := by
  have : IsAlgClosure ℚ (AlgebraicClosure K) := .ofAlgebraic ℚ K _
  have : IsGalois ℚ (galoisClosure K) := {}
  have generated : IntermediateField.normalClosure ℚ K (galoisClosure K) = ⊤ :=
    (Algebra.IsAlgebraic.isNormalClosure_iff.1 (isNormalClosure_normalClosure (ne := ⟨IsScalarTower.toAlgHom ..⟩))).2
  have faithful : Function.Injective fun g : Gal(galoisClosure K/ℚ) => (AlgEquiv.refl (A₁ := K)).arrowCongr g := by
    refine fun g g' same => AlgEquiv.ext fun y => ?_
    let agree := (AlgHom.equalizer g.toAlgHom g'.toAlgHom).toIntermediateField fun x (hx : g x = g' x) =>
      show g x⁻¹ = g' x⁻¹ by rw [map_inv₀, map_inv₀, hx]
    have all : IntermediateField.normalClosure ℚ K (galoisClosure K) ≤ agree := normalClosure_le_iff.2 fun φ => by
      rintro _ ⟨x, rfl⟩
      exact DFunLike.congr_fun (DFunLike.congr_fun same φ) x
    exact all (generated.ge IntermediateField.mem_top)
  calc _ = Nat.card Gal(galoisClosure K/ℚ) := (IsGalois.card_aut_eq_finrank ..).symm
    _ ≤ Nat.card (Equiv.Perm (K →ₐ[ℚ] galoisClosure K)) := Nat.card_le_card_of_injective _ faithful
    _ ≤ _ := Nat.card_perm.trans_le (Nat.factorial_le (card_algHom_le_finrank ..))

/-- PAPER. Section 26.3: the degree of the Galois closure of a field of degree `n` may be as large as `n!`. -/
theorem exists_finrank_galoisClosure {n : ℕ} (hn : 1 ≤ n) : ∃ (F : Type) (_ : Field F) (_ : NumberField F),
    finrank ℚ F = n ∧ finrank ℚ (IntermediateField.normalClosure ℚ F (AlgebraicClosure F)) = n.factorial := by
  obtain rfl | hn := hn.eq_or_lt
  · exact ⟨ℚ, _, inferInstance, finrank_self ℚ,
      ((finrank_galoisClosure_le ℚ).trans_eq (by simp)).antisymm finrank_pos⟩
  have irreducible : Fact (Irreducible (X ^ n - X - 1 : ℚ[X])) := ⟨X_pow_sub_X_sub_one_irreducible_rat hn.ne'⟩
  let F := AdjoinRoot (X ^ n - X - 1 : ℚ[X])
  have degree : finrank ℚ F = n := by
    rw [(AdjoinRoot.powerBasis irreducible.out.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      (monic_selmer hn ℚ).natDegree_eq]
  have : IsAlgClosure ℚ (AlgebraicClosure F) := .ofAlgebraic ℚ F _
  have : IsGalois ℚ (galoisClosure F) := {}
  refine ⟨F, _, inferInstance, degree, (degree ▸ finrank_galoisClosure_le F).antisymm
    (factorial_le_finrank hn (z := algebraMap F _ (AdjoinRoot.root _)) ?_)⟩
  simpa using congrArg (algebraMap F (galoisClosure F)) (AdjoinRoot.eval₂_root (X ^ n - X - 1 : ℚ[X]))

end QL.NumberFields
