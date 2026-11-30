/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Three.Forms
public import QLStatement.P01.Lemmas.Three.Modules
import QL.Close.Short.FP
import QL.P01.Decode.Trusted
import QL.P01.Exact.Query
public import QL.Host.Stacks.Plain
import QL.P01.Data.PolyZGiven
public import QL.P01.WeylLattice.Duality
import QL.P01.Lemmas.LatticeOver
import QL.NumberField.RealSubfield.PrimeTwo

/-! # The trusted statements of Section 15 -/

public section

namespace QL

open Matrix NumberField Module Polynomial
open scoped Kronecker

variable (k : ℕ)

/-! ## The rings `𝓞_N`, `N = 2^k` (Lemmas 15.2 and 15.3) -/

/-- PAPER. P01 Lemma 15.2 (a). -/
theorem trace_basis : (∃ b : Basis (Fin (2 ^ k)) ℤ (ON k), ∀ j, (b j : EN k) = theta k j) ∧
    (∀ i j : Fin (2 ^ k), i ≠ j → tr (theta k i * theta k j) = 0) ∧ tr (theta k 0 ^ 2) = 1 ∧
    (∀ j, 1 ≤ j → j < 2 ^ k → tr (theta k j ^ 2) = 2) ∧ (∀ j (v : Place (EN k)), |v (theta k j)| ≤ 2) ∧
    Set.range (fun x : ON k => tr (x : EN k)) = Set.range (Int.cast : ℤ → ℚ) := by
  refine ⟨⟨thetaInt k, by simp⟩, fun i j ne => (tr_theta_mul k i j).trans (ite_eq_right ne), by simp [tr_one],
    fun j pos lt => ?_, fun j v => abs_theta_le v j, Set.Subset.antisymm ?_ ?_⟩
  · simpa [sq, thetaSq, Nat.ne_of_gt pos] using tr_theta_mul k ⟨j, lt⟩ ⟨j, lt⟩
  · rintro _ ⟨x, rfl⟩
    exact (exists_tr_eq_int x.isIntegral_coe).imp fun _ => Eq.symm
  · rintro _ ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    simp only [map_intCast]
    rw [← zsmul_one, map_zsmul, tr_one, zsmul_one]

/-- PAPER. P01 Lemma 15.2 (b). -/
theorem trace_dual : (∃ b : Basis (Fin (2 ^ k)) ℤ (sharp (EN k) : Submodule (ON k) (EN k)),
      ∀ j, (b j : EN k) = if j.1 = 0 then theta k 0 else theta k j / 2) ∧
    1 ≤ sharp (EN k) ∧ sharp (EN k) ≤ .spanSingleton _ (1 / 2) ∧ .spanSingleton _ 4 * sharp (EN k) ^ 2 ≤ 1 := by
  refine ⟨?_, fun x hx => mem_sharp_of_isIntegral (isIntegral_iff_mem_one.2 hx), fun x hx => ?_, ?_⟩
  · have sq_ne (j : ℕ) : (thetaSq j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (thetaSq_pos j).ne'
    have mem (j : Fin (2 ^ k)) : (thetaSq j : ℚ)⁻¹ • theta k j ∈ sharp (EN k) := mem_sharp_iff_coord.2 fun i =>
      ⟨if j = i then 1 else 0, by
        rw [← tr_mul_theta, smul_mul_assoc, map_smul, tr_theta_mul]
        split_ifs <;> simp [sq_ne]⟩
    have indep : LinearIndependent ℤ fun j => (⟨_, mem j⟩ : (sharp (EN k) : Submodule (ON k) (EN k))) :=
      .of_comp ((Submodule.subtype _).restrictScalars ℤ) (((linearIndependent_theta k).units_smul
        fun j => .mk0 _ (inv_ne_zero (sq_ne j))).restrict_scalars' ℤ)
    refine ⟨.mk indep fun x _ => ?_, fun j => ?_⟩
    · choose z hz using mem_sharp_iff_coord.1 x.2
      refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨z, Subtype.ext ?_⟩
      rw [← ofCoord_coord (x : EN k), ofCoord]
      simp [← Int.cast_smul_eq_zsmul ℚ, ← hz, smul_smul, mul_comm (thetaSq _ : ℚ), sq_ne]
    · rw [Basis.mk_apply]
      split_ifs with zero <;> simp [thetaSq, zero, Rat.smul_def, div_eq_inv_mul]
  · exact (FractionalIdeal.mem_spanSingleton _).2 ⟨⟨2 * x, isIntegral_two_mul_of_mem_sharp hx⟩,
      show 2 * x * (1 / 2) = x by ring⟩
  · rw [sq, ← mul_assoc]
    refine FractionalIdeal.mul_le.2 fun _ hx y hy => ?_
    obtain ⟨x, mem, rfl⟩ := FractionalIdeal.mem_singleton_mul.1 hx
    exact isIntegral_iff_mem_one.1 (mul_assoc 4 x y ▸ isIntegral_four_mul mem hy)

/-- PAPER. P01 Lemma 15.3, first sentence: `C_N` is the monic polynomial of degree `N` with
`C_N(y + y⁻¹) = y^N + y^(-N)`. -/
theorem cN_spec : (cN ℤ k).Monic ∧ (cN ℤ k).natDegree = 2 ^ k ∧
    ∀ p : ℤ[X], (∀ y : ℚ, y ≠ 0 → aeval (y + y⁻¹) p = y ^ 2 ^ k + y⁻¹ ^ 2 ^ k) ↔ p = cN ℤ k := by
  have value {y : ℚ} (ne : y ≠ 0) : aeval (y + y⁻¹) (cN ℤ k) = y ^ 2 ^ k + y⁻¹ ^ 2 ^ k :=
    aeval_chebyshevC (mul_inv_cancel₀ ne) (inv_mul_cancel₀ ne) _
  refine ⟨monic_cN ℤ k, natDegree_cN ℤ k, fun p => ⟨fun h => ?_, fun e _ ne => e ▸ value ne⟩⟩
  refine map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _) (eq_of_infinite_eval_eq _ _
    (Set.infinite_of_not_bddAbove fun ⟨c, above⟩ => ?_))
  have pos : 0 < |c| + 1 := by positivity
  have large := above (a := |c| + 1 + (|c| + 1)⁻¹) (by simp only [Set.mem_ofPred_eq, eval_map_algebraMap, h _ pos.ne',
    value pos.ne'])
  linarith [le_abs_self c, inv_pos.2 pos]

/-- PAPER. P01 Lemma 15.3, the assertions. -/
theorem prime_above_two : minpoly ℚ (theta k 1) = (cN ℤ k).map (Int.castRingHom ℚ) ∧
    Algebra.norm ℚ (2 - theta k 1) = ((cN ℤ k).eval 2 : ℤ) ∧ (cN ℤ k).eval 2 = 2 ∧
    (prime2 k).IsPrime ∧ Nonempty (ON k ⧸ prime2 k ≃+* ZMod 2) :=
  ⟨(minpoly_theta_one k).trans (map_cN ..).symm, by rw [eval_two_cN, norm_two_sub_theta, Int.cast_two], eval_two_cN ..,
    Ideal.IsMaximal.isPrime inferInstance, nonempty_quotient_prime2 k⟩

/-! ## Integral forms (Definition 15.8, Lemma 15.9) -/

namespace HermitianLattice.IsIntegralForm

variable {k} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- PAPER. P01 Definition 15.8: `|φ|_h` is the least `x ≥ 0` with `φ ≤ x h` at every place. -/
theorem isLeast_opNorm {M : HermitianLattice (EN k) ι} {φ} (_ : M.IsIntegralForm φ) :
    IsLeast {x | 0 ≤ x ∧ ∀ v, M.IsAtMostAt v (φ.map v) (x • M.metric.gram v)} (M.formOperatorNorm φ) :=
  ⟨⟨opNorm_nonneg, M.leAt_opNorm φ⟩, fun _ hx => opNorm_le hx.1 hx.2⟩

/-- PAPER. P01 Lemma 15.9 (a), for `M` of full rank in its coordinates; `h'` is the metric `φ`. -/
theorem slopes {M : HermitianLattice (EN k) ι} [M.Full] {φ} (h : M.IsIntegralForm φ) :
    (∀ Y (le : Y ≤ M.carrierModule) (Ω : Place (EN k) → ℝ), Y ≠ ⊥ →
      (∀ v, (M.sublattice Y le).IsAtMostAt v (φ.map v) (Real.exp (Ω v) • M.metric.gram v)) →
        (∃ h' : Metric (EN k) ι, h'.Over φ ∧ h'.degree Y ≤ 0) ∧ 2 * M.metric.submoduleSlope Y ≤ mean Ω) ∧
    2 * M.muMax ≤ Real.log (M.formOperatorNorm φ) := by
  refine ⟨fun Y le Ω ne bound =>
    ⟨⟨_, Metric.over_ofE φ h.totPos, h.deg_ofE_nonpos le⟩, h.two_mul_mu_le le ne bound⟩, ?_⟩
  refine (mul_le_mul_of_nonneg_left h.muMax_le zero_le_two).trans_eq ?_
  exact (EReal.coe_mul 2 _).symm.trans (congrArg _ (mul_div_cancel₀ _ two_ne_zero))

/-- PAPER. P01 Lemma 15.9 (b). -/
theorem products [DecidableEq κ] {δ : ℕ} {M : HermitianLattice (EN k) (Fin δ)} {M' : HermitianLattice (EN k) κ} {φ φ'}
    (h : M.IsIntegralForm φ) (h' : M'.IsIntegralForm φ') (g : ℕ) :
    (M.tensor M').IsIntegralForm (φ ⊗ₖ φ') ∧ (M.wedge g).IsIntegralForm (compound g φ) ∧
      (M.tensor M').formOperatorNorm (φ ⊗ₖ φ') ≤ M.formOperatorNorm φ * M'.formOperatorNorm φ' ∧
      (M.wedge g).formOperatorNorm (compound g φ) ≤ M.formOperatorNorm φ ^ g ∧ ∀ Y (le : Y ≤ M.carrierModule),
        (M.sublattice Y le).IsIntegralForm φ :=
  ⟨h.tensor h', h.wedge g, h.opNorm_tensor_le h', h.opNorm_wedge_le g, fun _ => h.sub⟩

end HermitianLattice.IsIntegralForm

/-! ## Weyl modules and weak duality (Lemma 15.11, Theorem 15.12) -/

section
variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] {δ : ℕ}

/-- PAPER. P01 Lemma 15.11 (a); the bijection `e` is the permutation of the factors. -/
theorem weylLattice_add [Algebra 𝕜 ℂ] [StarModule 𝕜 ℂ] (U : HermitianLattice E (Fin δ) 𝕜) [U.Full] (ν ν' : Shape δ) :
    let T := (weylLattice ν U).tensor (weylLattice ν' U); let e := Tab.addEquiv ν ν'
    (∃ W : T.Saturated, ∀ y, y ∈ W.1 ↔ y ∘ e ∈ (weylLattice (ν + ν') U).carrierModule) ∧
      (∀ v, (weylLattice (ν + ν') U).metric.gram v = (T.metric.gram v).submatrix e e) ∧
      ∀ v p, IsUnitFlag (ν + ν').len (U.metric.gram v) p →
        ∃ a b, IsUnitFlag ν.len (U.metric.gram v) a ∧ IsUnitFlag ν'.len (U.metric.gram v) b ∧ p = tensorOfTwo a b ∘ e :=
  ⟨(exists_sat_weylLattice_add ν ν').1, (exists_sat_weylLattice_add ν ν').2,
    fun v _ => IsUnitFlag.exists_tensorOfTwo (U.metric.posDef v)⟩

/-- PAPER. P01 Lemma 15.11 (b). The module `flagLine (m • ω g) fun _ => W` is `(∧^g W)^(⊗ m)`. -/
theorem flagLine_spec [AllPlaces E 𝕜] (U : HermitianLattice E (Fin δ) 𝕜) [U.Full] :
    (∀ (ν : Shape δ) (W : ℕ → U.Saturated), IsFlagFor ν W → let L := weylLattice ν U
      L.IsSaturated (flagLine ν W) ∧ moduleRank (flagLine ν W) = 1 ∧
        (∃ p, IsFlagTensor ν.len p ∧ .span E (flagLine ν W : Set (Tab ν → E)) = Submodule.span E {p}) ∧
        L.metric.degree (flagLine ν W) = ∑ g ∈ .Icc 1 δ, ν.mult g * U.metric.degree (W g).1) ∧
    ∀ (m g : ℕ) (W : U.Saturated), moduleRank W.1 = g → let L := weylLattice (m • Shape.ω δ g) U
      let Y := flagLine (m • Shape.ω δ g) fun _ => W
      L.IsSaturated Y ∧ moduleRank Y = 1 ∧ L.metric.degree Y = m * U.metric.degree W.1 := by
  refine ⟨fun ν W flag => ⟨flag.isSat, flag.rk_flagLine, ?_, flag.deg_flagLine.trans (ν.eval_eq _)⟩,
    fun m g W rank => ⟨(isFlagFor_const m rank).isSat, (isFlagFor_const m rank).rk_flagLine, deg_flagLine_const m rank⟩⟩
  obtain ⟨p, tensor, -, line⟩ := flag.exists_line
  refine ⟨p, tensor, line ▸ (HermitianLattice.span_intersection _ _).trans (inf_eq_right.2 ?_)⟩
  exact (Submodule.span_singleton_le_iff_mem _ _).2 (span_weylLattice.ge (Submodule.subset_span tensor))

end

variable {k} in
/-- PAPER. P01 Theorem 15.12. A unit flag vector at `v` is real if it lies in `𝒯_ν(U)_v` (Definition 15.10). -/
theorem weak_duality_sum {δ : ℕ} {U : HermitianLattice (EN k) (Fin δ)} [U.Full] {ν : Shape δ} {φ} {W : ℕ → U.Saturated}
    (integral : (weylLattice ν U).IsIntegralForm φ) (chain : IsFlagFor ν W) :
    (∀ Ω : Place (EN k) → ℝ, (∀ v, ∀ p ∈ (U.word ν.len).fiber v, IsUnitFlag ν.len (U.metric.gram v) (fun A => p A) →
      p ⬝ᵥ φ.map v *ᵥ p ≤ Real.exp (Ω v)) → 2 * ∑ g ∈ .Icc 1 δ, ν.mult g * U.metric.degree (W g).1 ≤ mean Ω) ∧
    2 * ∑ g ∈ .Icc 1 δ, ν.mult g * U.metric.degree (W g).1 ≤ Real.log ((weylLattice ν U).formOperatorNorm φ) := by
  simpa only [Shape.eval_eq, HermitianLattice.fiber_eq_top, Submodule.mem_top, true_imp_iff]
    using weak_duality_weylLattice integral chain

end QL

namespace QL.HermitianLattice

variable {k r : ℕ}

/-- PAPER. P01 Lemma 15.5, for `M ≠ 0`. -/
theorem determinants (M : HermitianLattice (EN k) (Fin r)) (h0 : M.carrierModule ≠ ⊥) : M.Determinants :=
  ⟨⟨M.metric.emb.toAddMonoidHom, M.metric.realizes_emb, M.metric.realizes_emb.isLat M.finitelyGenerated,
    finrank_EN k ▸ M.metric.rk_euclid, M.metric.covol_eq_exp M.finitelyGenerated,
    M.metric.nd_euclid M.finitelyGenerated h0, one_le_cDict k, cDict_lt k⟩,
    fun _ hx ne => ⟨M.neg_mean_log_le_deg_line hx ne, M.metric.mean_log_normAt_le ne⟩⟩

end QL.HermitianLattice

/-! ## Lemma 15.7 on the machine -/

namespace QL.ModuleLattices

open Machine

private theorem sameLattice {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} {n k l δ : ℕ} {M : HermitianLattice (EN l) (Fin δ)} {φ}
    (h : Euclid.IsModLat n k Λ ζ) (o : IsLatticeOver n Λ ζ M φ) : SameLattice n k Λ M φ where
  group := o.imageZ_mod
  norm := o.realizes
  filtration Y s chain := by
    obtain ⟨rfl, term_eq⟩ := M.eq_term_iff.2 ⟨chain.toIsFlag, chain.semistable, chain.falls⟩
    obtain ⟨len, terms⟩ := o.term_eq h
    exact (Euclid.isCanonical_iff h.isLat).2 ⟨len, fun i hi => term_eq i hi ▸ terms i⟩
  rank := ⟨o.rk_mul h, (o.rk_eq h).2⟩
  over rational := (o.exists_over rational).imp fun G over => ⟨over, fun a x y => by
    simp only [tr_eq_mean, map_mul, ← over.bilinearAt_eq, o.inner_smul]⟩

/-- Lemma 15.7, for one program of the trusted machine. -/
theorem exists_modulesOverRing : ∃ᵈ (s : Source) (C : ℕ), ModulesOverRing s.plain C := by
  have query := Poly.filtQuery (Poly.given (x := ModuleLattice.data))
  have degree := query.un_filtQuery_n ModuleLattice.valid ModuleLattice.one_le_k
  obtain ⟨s, C, runs⟩ := (Feas.overText degree (FiltQuery.poly_q query) ModuleLattice.valid).exists_fp
    fun Λ => fun _ => ((Given.Valid.plain_overText Λ.valid).out ..).1
  exact ⟨s, C, fun _ _ _ _ _ _ _ _ h => ⟨⟨_, exists_isLatticeOver h⟩, fun _ _ _ _ => sameLattice h⟩,
    _, runs C le_rfl, fun Λ _ acts => ⟨_, fun _ => rfl,
      Given.Valid.isLatticeOver Λ.valid ⟨Λ.isGram, latOf_top, fun x => (acts x).symm⟩⟩⟩

end QL.ModuleLattices
