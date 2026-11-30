/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.LinAlg.Finite.FullRank
import QL.Num.Special.Exp
import QL.Comb.Sums
import QL.Num.Series.EulerFunction
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.Algebra.Group.Pi.Units
import QL.LinAlg.Matrix.Cast
import QL.Prob.Uniform.Group
public import QL.Algebra.Negacyclic.Mod
import QL.Algebra.Negacyclic.PowerOfTwo
import QL.NumberField.Cyclo.Primes
public import QL.NumberField.Dedekind.Primes
public import PaperDefs.Common.Probability
public import Mathlib.RingTheory.Trace.Defs

/-! # Paper 2, proof of Lemma 10.8: `M / p M` is free over `𝒪 / p 𝒪`, and uniform elements generate it -/

public section

namespace QL.P02

open Matrix Polynomial Finset UniqueFactorizationMonoid

/-! ## Uniform elements generate a free module -/

section
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}

/-- The rows of `A` generate `R^d`. -/
@[expose] def Generates (A : Matrix (Fin d) (Fin d) R) : Prop := A.vecMul.Surjective

theorem generates_iff {A : Matrix (Fin d) (Fin d) R} : Generates A ↔ IsUnit A := vecMul_surjective_iff_isUnit

/-- The images of uniform elements are uniform. -/
private theorem pr_generates_map [Fintype R] [Fintype S] {φ : R →+* S} (hφ : Function.Surjective φ) :
    (PMF.uniformOfFintype (Matrix (Fin d) (Fin d) R)).prob {A | Generates (A.map φ)} =
      (PMF.uniformOfFintype (Matrix (Fin d) (Fin d) S)).prob {A | Generates A} := by
  rw [← PMF.map_uniform_of_surjective φ.mapMatrix.toAddMonoidHom fun A =>
    ⟨A.map (Function.surjInv hφ), by ext; exact Function.surjInv_eq ..⟩, PMF.pr_map]
  rfl

/-- Nakayama's lemma. -/
private theorem Generates.of_map [IsLocalRing R] [Nontrivial S] {φ : R →+* S} (hφ : Function.Surjective φ)
    {A : Matrix (Fin d) (Fin d) R} (h : Generates (A.map φ)) : Generates A := fun v => by
  have le : RingHom.ker φ ≤ Ideal.jacobson ⊥ :=
    (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top φ)).trans (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (N := LinearMap.range A.vecMulLinear) (N' := ⊤)
    Module.Finite.fg_top le (fun v _ => ?_) (Submodule.mem_top (x := v))
  obtain ⟨c, hc⟩ := h (φ ∘ v)
  obtain ⟨c, rfl⟩ := hφ.comp_left c
  refine Submodule.mem_sup.2 ⟨c ᵥ* A, ⟨c, rfl⟩, v - c ᵥ* A, ?_, add_sub_cancel ..⟩
  rw [pi_eq_sum_univ' (v - c ᵥ* A)]
  refine sum_mem fun i _ => Submodule.smul_mem_smul ?_ trivial
  rw [RingHom.mem_ker, Pi.sub_apply, map_sub, RingHom.map_vecMul, sub_eq_zero]
  exact (congrFun hc i).symm

/-- Over a product of fields `F i`, elements generate if and only if their images do; and the images of uniform
elements are uniform and independent. -/
theorem pr_generates [Fintype R] {ι : Type} [Fintype ι] {F : ι → Type} [∀ i, Field (F i)] (φ : ∀ i, R →+* F i)
    (onto : ∀ y : ∀ i, F i, ∃ c, ∀ i, φ i c = y i) (unit : ∀ c, (∀ i, φ i c ≠ 0) → IsUnit c) :
    (PMF.uniformOfFintype (Matrix (Fin d) (Fin d) R)).prob {A | Generates A} =
      ∏ i, ∏ j ∈ range d, (1 - ((Nat.card (F i) : ℝ) ^ (j + 1))⁻¹) := by
  simp only [generates_iff, PMF.pr_uniform_natCard]
  exact Matrix.card_isUnit_div_eq_prod φ onto unit d

/-- `𝒪 / 2 𝒪` is a local ring with a residue field of two elements. -/
theorem exists_residue_two (a : ℕ) : ∃ φ : Negacyclic (ZMod 2) (2 ^ a) →+* ZMod 2, Function.Surjective φ ∧
    IsLocalRing (Negacyclic (ZMod 2) (2 ^ a)) := by
  let φ : Negacyclic (ZMod 2) (2 ^ a) →+* ZMod 2 := AdjoinRoot.lift (RingHom.id _) 1 (by simp; rfl)
  have nilpotent (c) (hc : φ c = 0) : IsNilpotent c := by
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective c
    obtain ⟨g, rfl⟩ : X - C 1 ∣ f := dvd_iff_isRoot.2 (by simpa [φ] using hc)
    refine ⟨2 ^ a, ?_⟩
    rw [← map_pow, mul_pow, sub_pow_char_pow, map_one, one_pow, CharTwo.sub_eq_add, map_mul, AdjoinRoot.mk_self,
      zero_mul]
  have unit (c) (hc : φ c ≠ 0) : IsUnit c := by
    simpa using (nilpotent (1 - c) (by simpa using (by decide : ∀ x : ZMod 2, x ≠ 0 → 1 - x = 0) _ hc)).isUnit_one_sub
  have onto : Function.Surjective φ := ZMod.ringHom_surjective φ
  have nontrivial : Nontrivial (Negacyclic (ZMod 2) (2 ^ a)) := onto.nontrivial
  exact ⟨φ, onto, .of_isUnit_or_isUnit_one_sub_self fun c =>
    (em' (φ c = 0)).imp (unit c) fun zero => (nilpotent c zero).isUnit_one_sub⟩

/-- Proof of Lemma 10.8, `p = 2`: the probability is `∏ (1 - 2^(-i))`. -/
theorem pr_generates_two (a d : ℕ) :
    (PMF.uniformOfFintype (Matrix (Fin d) (Fin d) (Negacyclic (ZMod 2) (2 ^ a)))).prob {A | Generates A} =
      ∏ i ∈ range d, (1 - ((2 : ℝ) ^ (i + 1))⁻¹) := by
  obtain ⟨φ, onto, _⟩ := exists_residue_two a
  have nakayama (A : Matrix (Fin d) (Fin d) (Negacyclic (ZMod 2) (2 ^ a))) : Generates A ↔ Generates (A.map φ) :=
    ⟨fun h => generates_iff.2 ((generates_iff.1 h).map φ.mapMatrix), .of_map onto⟩
  simp only [nakayama]
  rw [pr_generates_map onto]
  simp only [generates_iff, PMF.pr_uniform_natCard]
  exact (Matrix.card_isUnit_div (F := ZMod 2) d).trans (by rw [Nat.card_zmod, Nat.cast_ofNat])

/-- For odd `p`, `𝒪 / p 𝒪` is a product of `N / f` fields with `p^f` elements, `f` the order of `p` modulo `2 N`. -/
theorem exists_fields {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (a : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → Type) (_ : ∀ i, Field (F i)),
      Nonempty (Negacyclic (ZMod p) (2 ^ a) ≃+* ∀ i, F i) ∧ Fintype.card ι = 2 ^ a / orderOf (p : ZMod (2 * 2 ^ a)) ∧
        ∀ i, Nat.card (F i) = p ^ orderOf (p : ZMod (2 * 2 ^ a)) := by
  obtain ⟨product, count⟩ := primesOf_odd (a := a) hp h2
  have (𝔭 : primesOf (Negacyclic ℤ (2 ^ a)) p) := isMaximal_of_mem_primesOf 𝔭.2
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime pairwise_isCoprime_primesOf, iInf_subtype'] at product
  exact ⟨primesOf _ p, inferInstance, fun 𝔭 => _ ⧸ 𝔭.1, fun 𝔭 => Ideal.Quotient.field _,
    ⟨((Negacyclic.quotEquiv _ p).symm.trans (Ideal.quotEquivOfEq product.symm)).trans
      (Ideal.quotientInfRingEquivPiQuotient _ (pairwise_isCoprime_primesOf.subtype ..))⟩,
    (Fintype.card_coe _).trans count, fun 𝔭 => absNorm_eq_pow_orderOf hp h2 𝔭.2⟩

/-- Proof of Lemma 10.8, `p` odd: `p^f ≥ 2 N + 1`, and the probability of failure is at most
`N / f ∑ p^(-f i) ≤ N / f · 1 / (p^f - 1) ≤ 1 / 2`. -/
theorem pr_not_generates_le {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (a d : ℕ) :
    (PMF.uniformOfFintype (Matrix (Fin d) (Fin d) (Negacyclic (ZMod p) (2 ^ a)))).prob {A | Generates A}ᶜ ≤ 1 / 2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨ι, _, F, _, ⟨e⟩, card, cardF⟩ := exists_fields hp h2 a
  have pow_eq := pow_orderOf_eq (m := 2 * 2 ^ a) hp.pos
  have quot_pos := orderQuot_pos hp.one_lt (coprime_two_mul_two_pow a hp h2)
  set f := orderOf (p : ZMod (2 * 2 ^ a))
  have field_large : (2 * 2 ^ a : ℝ) ≤ p ^ f - 1 :=
    le_sub_iff_add_le.2 (mod_cast pow_eq ▸ Nat.succ_le_succ (Nat.le_mul_of_pos_right _ quot_pos))
  have one_lt : (1 : ℝ) < p ^ f := sub_pos.1 (field_large.trans_lt' (by positivity))
  rw [PMF.pr_compl, pr_generates (fun i => (Pi.evalRingHom F i).comp e) (fun y => ⟨e.symm y, by simp⟩)
    fun c h => (MulEquiv.isUnit_map e).1 (Pi.isUnit_iff.2 fun i => (h i).isUnit)]
  simp only [cardF, Nat.cast_pow, ← prod_product']
  calc _ ≤ ∑ x ∈ univ ×ˢ range d, (((p : ℝ) ^ f) ^ (x.2 + 1))⁻¹ :=
        sub_le_comm.1 (Finset.one_sub_sum_le_prod_one_sub (fun _ _ => by positivity)
          fun _ _ => inv_le_one_of_one_le₀ (one_le_pow₀ one_lt.le))
    _ = (2 ^ a / f : ℕ) * ∑ j ∈ range d, (((p : ℝ) ^ f) ^ (j + 1))⁻¹ := by
        rw [sum_product' _ _ fun _ j => (((p : ℝ) ^ f) ^ (j + 1))⁻¹, sum_const, card_univ, card, nsmul_eq_mul]
    _ ≤ (2 ^ a / f : ℕ) * (1 / (p ^ f - 1)) := by grw [Real.sum_inv_pow_succ_le one_lt d, one_div]
    _ ≤ 2 ^ a * (1 / (2 * 2 ^ a)) := by gcongr; exact_mod_cast Nat.div_le_self (2 ^ a) f
    _ = 1 / 2 := by field

theorem quarter_lt_pr_generates {a p d : ℕ} [Fact p.Prime] :
    1 / 4 < (PMF.uniformOfFintype (Matrix (Fin d) (Fin d) (Negacyclic (ZMod p) (2 ^ a)))).prob {A | Generates A} := by
  by_cases h2 : p = 2
  · subst h2
    have share : 0.28 < ∏ i ∈ range d, (1 - ((2 : ℝ) ^ (i + 1))⁻¹) :=
      lt_trans (by norm_num) (Real.lt_prod_one_sub_inv_pow le_rfl d)
    exact lt_trans (by norm_num) (share.trans_eq (by convert (pr_generates_two a d).symm))
  · have fails := pr_not_generates_le h2 a d
    rw [PMF.pr_compl] at fails
    linarith

/-- A subgroup of index prime to `q` maps onto `G / q G`. -/
theorem exists_sub_nsmul_mem {G : Type} [AddCommGroup G] {H : AddSubgroup G} {q : ℕ} (h : H.index.Coprime q) (v : G) :
    ∃ w, v - q • w ∈ H := by
  obtain ⟨x, y, e⟩ := Nat.isCoprime_iff_coprime.2 h
  refine ⟨y • v, ?_⟩
  have bezout : v - q • y • v = x • H.index • v := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, eq_sub_of_add_eq e, sub_smul, one_smul, mul_comm]
  exact bezout ▸ H.zsmul_mem (H.nsmul_index_mem v) x

end

/-! ## `M / p M` is free -/

open Module

variable {N k : ℕ}

/-- A nonzero element of `𝒪` divides a nonzero integer. -/
theorem exists_mul_eq_intCast {a : ℕ} {c : Negacyclic ℤ (2 ^ a)} (hc : c ≠ 0) :
    ∃ (c' : Negacyclic ℤ (2 ^ a)) (r : ℤ), r ≠ 0 ∧ c * c' = r := by
  obtain ⟨r, hr, c', e⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) c).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hc)
  exact ⟨c', r, hr, e.symm⟩

theorem ne_zero_of_isCoprime {p : ℕ} (hp : p.Prime) {t : ℤ} (h : IsCoprime t p) : t ≠ 0 := fun e =>
  hp.one_lt.ne' (by simpa [e, isCoprime_zero_left, Int.isUnit_iff_natAbs_eq] using h)

theorem cast_ne_zero_of_isCoprime {p : ℕ} [Fact p.Prime] {t : ℤ} (h : IsCoprime t p) : (t : ZMod p) ≠ 0 :=
  ((ZMod.coe_int_isUnit_iff_isCoprime ..).2 h.symm).ne_zero

/-- After inverting the integers prime to `p`, a finitely generated torsion-free `𝒪`-module has a basis. -/
theorem exists_local_basis {a p : ℕ} (hp : p.Prime) (M : Type) [AddCommGroup M] [Module (Negacyclic ℤ (2 ^ a)) M]
    [Module.Finite (Negacyclic ℤ (2 ^ a)) M] [IsTorsionFree (Negacyclic ℤ (2 ^ a)) M] :
    ∃ (r : ℕ) (e : Fin r → M), LinearIndependent (Negacyclic ℤ (2 ^ a)) e ∧
      ∀ v, ∃ t : ℤ, IsCoprime t p ∧ t • v ∈ Submodule.span (Negacyclic ℤ (2 ^ a)) (Set.range e) := by
  have prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have isPrime : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime prime.ne_zero).2 prime
  let S := Algebra.algebraMapSubmonoid (Negacyclic ℤ (2 ^ a)) (Ideal.span {(p : ℤ)}).primeCompl
  have hS : S ≤ nonZeroDivisors _ := map_le_nonZeroDivisors_of_injective _ (FaithfulSMul.algebraMap_injective _ _)
    (Ideal.primeCompl_le_nonZeroDivisors _)
  have domain : IsDomain (Localization S) := IsLocalization.isDomain_localization hS
  have dedekind : IsDedekindDomain (Localization S) := IsLocalization.isDedekindDomain _ hS _
  have principal : IsPrincipalIdealRing (Localization S) :=
    IsDedekindDomain.isPrincipalIdealRing_localization_over_prime (Negacyclic ℤ (2 ^ a)) (Ideal.span {(p : ℤ)})
      (by simpa using hp.ne_zero)
  obtain ⟨r, b⟩ := basisOfFiniteTypeTorsionFree' (R := Localization S) (M := LocalizedModule S M)
  let f := LocalizedModule.mkLinearMap S M
  have f_injective : Function.Injective f := (IsLocalizedModule.injective_iff_isRegular S f).2 fun c =>
    (IsRegular.of_ne_zero (nonZeroDivisors.ne_zero (hS c.2))).isSMulRegular
  choose e he using fun i => IsLocalizedModule.surj S f (b i)
  let u i := (IsLocalization.map_units (Localization S) (e i).2).unit
  have numerators : ⇑(b.unitsSMul u) = f ∘ fun i => (e i).1 := funext fun i => by
    rw [Basis.unitsSMul_apply, Function.comp_apply, ← he, Units.smul_def, IsUnit.unit_spec, algebraMap_smul,
      Submonoid.smul_def]
  have injective : Function.Injective (algebraMap _ (Localization S)) := IsLocalization.injective _ hS
  refine ⟨r, fun i => (e i).1, .of_comp f (numerators ▸ ?_), fun v => ?_⟩
  · exact (b.unitsSMul u).linearIndependent.restrict_scalars (by simpa [← Algebra.algebraMap_eq_smul_one])
  · obtain ⟨⟨_, t, ht, rfl⟩, multiple⟩ := multiple_mem_span_of_mem_localization_span S (Localization S)
      (Set.range (b.unitsSMul u)) (f v) (by rw [Basis.span_eq]; trivial)
    rw [numerators, Set.range_comp, ← Submodule.map_span] at multiple
    obtain ⟨w, hw, image⟩ := multiple
    refine ⟨t, (prime.irreducible.coprime_iff_not_dvd.2 fun h => ht (Ideal.mem_span_singleton.2 h)).symm, ?_⟩
    rw [Submonoid.smul_def, ← map_smul] at image
    rw [← algebraMap_smul (Negacyclic ℤ (2 ^ a)), ← f_injective image]
    exact hw

/-- The matrix with the rows `x^j g_i`, in row coordinates. -/
@[expose] def rowOrbit {S : Type} [CommRing S] (N : ℕ) (X : Matrix (Fin k) (Fin k) S) {r : ℕ} (g : Fin r → Fin k → S) :
    Matrix (Fin r × Fin N) (Fin k) S := of fun i => g i.1 ᵥ* X ^ (i.2 : ℕ)

theorem vecMul_orbit {S : Type} [CommRing S] [NeZero N] {X : Matrix (Fin k) (Fin k) S} (hX : X ^ N = -1) {r : ℕ}
    (g : Fin r → Fin k → S) (c : Fin r → Negacyclic S N) :
    (fun i => (c i.1).coefficients i.2) ᵥ* rowOrbit N X g = ∑ i, g i ᵥ* Negacyclic.eval S hX (c i) := by
  rw [vecMul_eq_sum, Fintype.sum_prod_type]
  simp only [Negacyclic.eval_eq, vecMul_sum, vecMul_smul]
  rfl

theorem vecMul_orbit_ofCoef {S : Type} [CommRing S] [NeZero N] {X : Matrix (Fin k) (Fin k) S} (hX : X ^ N = -1) {r : ℕ}
    (g : Fin r → Fin k → S) (c : Fin r × Fin N → S) :
    c ᵥ* rowOrbit N X g = ∑ i, g i ᵥ* Negacyclic.eval S hX (Negacyclic.ofCoefficients fun j => c (i, j)) := by
  simpa only [Negacyclic.coefficients_ofCoefficients] using
    vecMul_orbit hX g fun i => Negacyclic.ofCoefficients fun j => c (i, j)

theorem rowOrbit_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (X : Matrix (Fin k) (Fin k) R) {r : ℕ}
    (g : Fin r → Fin k → R) : (rowOrbit N X g).map φ = rowOrbit N (X.map φ) fun i j => φ (g i j) := by
  ext i j
  have image := RingHom.map_vecMul φ (X ^ (i.2 : ℕ)) (g i.1) j
  rwa [← RingHom.mapMatrix_apply, map_pow] at image

/-- `ℤ^k` with the action of `𝒪` by `X`. -/
private def RowModule {X : Matrix (Fin k) (Fin k) ℤ} (_ : X ^ N = -1) : Type := Fin k → ℤ

private instance {X : Matrix (Fin k) (Fin k) ℤ} (hX : X ^ N = -1) : AddCommGroup (RowModule hX) := Pi.addCommGroup

private noncomputable instance {X : Matrix (Fin k) (Fin k) ℤ} (hX : X ^ N = -1) :
    Module (Negacyclic ℤ N) (RowModule hX) where
  smul c v := (v : Fin k → ℤ) ᵥ* Negacyclic.eval ℤ hX c
  one_smul v := (congrArg _ (map_one _)).trans (vecMul_one v)
  mul_smul c d v := show (v : Fin k → ℤ) ᵥ* Negacyclic.eval ℤ hX (c * d) =
      ((v : Fin k → ℤ) ᵥ* Negacyclic.eval ℤ hX d) ᵥ* Negacyclic.eval ℤ hX c by
    rw [mul_comm, map_mul]; exact (vecMul_vecMul ..).symm
  smul_zero _ := zero_vecMul _
  smul_add _ _ _ := add_vecMul ..
  add_smul c d v := (congrArg _ (map_add _ c d)).trans (vecMul_add ..)
  zero_smul v := (congrArg _ (map_zero _)).trans (vecMul_zero v)

/-- A family `e` of `k / 2^a` elements that generates `M = ℤ^k` over `𝒪` after inverting the integers prime to `p`. -/
theorem exists_orbit {a p : ℕ} (hp : p.Prime) {X : Matrix (Fin k) (Fin k) ℤ} (hX : X ^ 2 ^ a = -1) :
    ∃ (r : ℕ) (e : Fin r → Fin k → ℤ), r * 2 ^ a = k ∧
      ∀ v : Fin k → ℤ, ∃ t : ℤ, IsCoprime t p ∧ ∃ c, c ᵥ* rowOrbit (2 ^ a) X e = t • v := by
  have finite_int : Module.Finite ℤ (RowModule hX) := inferInstanceAs (Module.Finite ℤ (Fin k → ℤ))
  have free_int : IsTorsionFree ℤ (RowModule hX) := inferInstanceAs (IsTorsionFree ℤ (Fin k → ℤ))
  have finite : Module.Finite (Negacyclic ℤ (2 ^ a)) (RowModule hX) := .of_restrictScalars_finite ℤ _ _
  have torsionFree : IsTorsionFree (Negacyclic ℤ (2 ^ a)) (RowModule hX) := .of_smul_eq_zero fun c v h => by
    by_contra! ne
    obtain ⟨c', r, hr, e⟩ := exists_mul_eq_intCast ne.1
    refine ne.2 ((smul_eq_zero_iff_right hr).1 ?_)
    rw [← Int.cast_smul_eq_zsmul (Negacyclic ℤ (2 ^ a)), ← e, mul_comm, mul_smul, h, smul_zero]
  obtain ⟨r, e, indep, spans⟩ := exists_local_basis (a := a) hp (RowModule hX)
  have reach (v : Fin k → ℤ) : ∃ t : ℤ, IsCoprime t p ∧ ∃ c, c ᵥ* rowOrbit (2 ^ a) X e = t • v := by
    obtain ⟨t, ht, mem⟩ := spans v
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 mem
    exact ⟨t, ht, _, (vecMul_orbit hX e c).trans hc⟩
  refine ⟨r, e, le_antisymm ?_ ?_, reach⟩
  · have rows_indep : LinearIndependent ℤ (rowOrbit (2 ^ a) X e).row := by
      refine vecMul_injective_iff.1 ((injective_iff_map_eq_zero (rowOrbit (2 ^ a) X e).vecMulLinear).2 fun c hc => ?_)
      have zero := Fintype.linearIndependent_iff.1 indep _ ((vecMul_orbit_ofCoef hX e c).symm.trans hc)
      exact funext fun i => congrFun (Negacyclic.ofCoefficients_eq_zero.1 (zero i.1)) i.2
    simpa using rows_indep.fintype_card_le_finrank
  · choose t ht c hc using fun l => reach (Pi.single l 1)
    have images : ⇑(rowOrbit (2 ^ a) X e).vecMulLinear ∘ c = fun l => t l • (Pi.single l 1 : Fin k → ℤ) :=
      funext hc
    have coefs_indep : LinearIndependent ℤ c := by
      refine .of_comp (rowOrbit (2 ^ a) X e).vecMulLinear (images ▸ Fintype.linearIndependent_iff.2 fun g hg l => ?_)
      simpa [Finset.sum_apply, Pi.single_apply, ne_zero_of_isCoprime hp (ht l)] using congrFun hg l
    simpa using coefs_indep.fintype_card_le_finrank

/-- In the coordinates of a basis of `M`: for a field `F` in which the integers prime to `p` are nonzero (`𝔽_p`, `ℝ`),
`M ⊗ F` is free of rank `k / N` over `𝒪 ⊗ F`. -/
theorem exists_free {a p : ℕ} (hp : p.Prime) {X : Matrix (Fin k) (Fin k) ℤ} (hX : X ^ 2 ^ a = -1) (F : Type) [Field F]
    (hF : ∀ t : ℤ, IsCoprime t p → (t : F) ≠ 0) : ∃ (r : ℕ) (e : Fin r → Fin k → ℤ), r * 2 ^ a = k ∧
      ∀ hY : X.map (Int.cast : ℤ → F) ^ 2 ^ a = -1,
        Function.Bijective fun c : Fin r → Negacyclic F (2 ^ a) =>
          ∑ i, (fun j => (e i j : F)) ᵥ* Negacyclic.eval F hY (c i) := by
  obtain ⟨r, e, hr, reach⟩ := exists_orbit hp hX
  let φ := Int.castRingHom F
  let E := rowOrbit (2 ^ a) (X.map φ) fun i j => φ (e i j)
  choose t ht w hw using fun l => reach (Pi.single l 1)
  have unit_vector (l) : ((t l : F)⁻¹ • φ ∘ w l) ᵥ* E = Pi.single l 1 := funext fun j => by
    simp only [E, smul_vecMul, ← rowOrbit_map, Pi.smul_apply, ← RingHom.map_vecMul, hw]
    by_cases same : j = l <;> simp [φ, same, hF _ (ht l)]
  have onto : Function.Surjective E.vecMulLinear := fun v =>
    ⟨∑ l, v l • (t l : F)⁻¹ • φ ∘ w l, by
      simp only [map_sum, map_smul _ (v _), vecMulLinear_apply, unit_vector, ← pi_eq_sum_univ' v]⟩
  have injective : Function.Injective E.vecMulLinear :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hr])).2 onto
  refine ⟨r, e, hr, fun hY => ⟨fun c c' same => ?_, fun v => ?_⟩⟩
  · have coefs := injective ((vecMul_orbit hY _ c).trans (same.trans (vecMul_orbit hY _ c').symm))
    exact funext fun i => Negacyclic.ext fun j => congrFun coefs (i, j)
  · obtain ⟨c, rfl⟩ := onto v
    exact ⟨_, (vecMul_orbit_ofCoef hY _ c).symm⟩

/-- The trace of the multiplication by `c` on a free module of rank `r` is `r` times the trace of `c`. -/
theorem trace_smul_pi {R S : Type} [Field R] [CommRing S] [Algebra R S] [Module.Finite R S] (r : ℕ) (c : S) :
    LinearMap.trace R (Fin r → S) (DistribSMul.toLinearMap R _ c) = r * Algebra.trace R S c := by
  have blocks : DistribSMul.toLinearMap R (Fin r → S) c =
      ∑ i, LinearMap.single R (fun _ => S) i ∘ₗ Algebra.lmul R S c ∘ₗ LinearMap.proj i := by
    ext1 i
    ext1 x
    ext j
    simp [Pi.single_apply, Finset.sum_apply]
  have block (i : Fin r) : LinearMap.trace R _
      (LinearMap.single R (fun _ => S) i ∘ₗ Algebra.lmul R S c ∘ₗ LinearMap.proj i) = Algebra.trace R S c := by
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, LinearMap.proj_comp_single_same, LinearMap.comp_id,
      Algebra.trace_apply]
  simp only [blocks, map_sum, block, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

section
variable {S : Type} [CommRing S] [NeZero N] {Y : Matrix (Fin k) (Fin k) S} (hY : Y ^ N = -1) {r : ℕ}
  (e : Fin r → Fin k → S)

/-- The families `(∑_l a_il e_l)_i`. -/
private noncomputable def combine : Matrix (Fin r) (Fin r) (Negacyclic S N) →+ Fin r → Fin k → S where
  toFun A i := ∑ l, e l ᵥ* Negacyclic.eval S hY (A i l)
  map_zero' := by ext; simp
  map_add' A B := by ext1; simp [vecMul_add, Finset.sum_add_distrib]

variable {e} (onto : (rowOrbit N Y e).vecMul.Surjective)
include onto

/-- If `e` generates and `A` is invertible, then `A e` generates. -/
private theorem Generates.combine {A : Matrix (Fin r) (Fin r) (Negacyclic S N)} (hA : Generates A) :
    (rowOrbit N Y (combine hY e A)).vecMul.Surjective := fun v => by
  obtain ⟨c, rfl⟩ := onto v
  obtain ⟨d, hd⟩ := hA fun l => Negacyclic.ofCoefficients fun j => c (l, j)
  refine ⟨_, (vecMul_orbit hY _ d).trans (.trans ?_ (vecMul_orbit_ofCoef hY e c).symm)⟩
  change ∑ i, (∑ l, e l ᵥ* Negacyclic.eval S hY (A i l)) ᵥ* _ = _
  simp only [sum_vecMul, vecMul_vecMul, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← vecMul_sum, ← map_sum, ← congrFun hd l]
  simp [vecMul, dotProduct, mul_comm]

end

/-- Uniform elements generate a free module over `𝒪 / p 𝒪` with probability greater than `1/4`. -/
theorem quarter_lt_pr_orbit {a p r : ℕ} [Fact p.Prime] {Y : Matrix (Fin k) (Fin k) (ZMod p)} (hY : Y ^ 2 ^ a = -1)
    {e : Fin r → Fin k → ZMod p}
    (free : Function.Bijective fun c : Fin r → Negacyclic (ZMod p) (2 ^ a) =>
      ∑ i, e i ᵥ* Negacyclic.eval (ZMod p) hY (c i)) :
    1 / 4 < (PMF.uniformOfFintype (Fin r → Fin k → ZMod p)).prob {g | (rowOrbit (2 ^ a) Y g).vecMul.Surjective} := by
  have onto : (rowOrbit (2 ^ a) Y e).vecMul.Surjective := fun v =>
    have ⟨c, hc⟩ := free.2 v
    ⟨_, (vecMul_orbit hY e c).trans hc⟩
  have families : Function.Bijective (combine hY e) := free.comp_left
  rw [← PMF.map_uniform_of_bijective families, PMF.pr_map]
  exact quarter_lt_pr_generates.trans_le (PMF.pr_mono _ fun A hA => Generates.combine hY onto hA)

end QL.P02
