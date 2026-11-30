/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Absolute.SymDet
import QL.Analysis.Asymp.Tactic.Rules
import QL.P01.Major.SpecialShapes
import QL.P01.MaxSlope.Main
import QL.P01.Lemmas.Dictionary
public import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.Combinatorics.Pigeonhole
import QL.Lattice.Hermitian.Isometry
public import QLStatement.P01.Lemmas.Three.Row
import QL.P01.Shape.Dominance
import QL.NumberField.Ideal.Basic
import QL.Lattice.Hermitian.Filtration.Canonical
import QL.LinAlg.Tensor.Family

/-! # Symmetric and divided powers (Remark 25.18, third item; text after Definition 15.10)

The symmetric power carries the quotient metric. The divided power `D_m U` is `Hom(Sym^m U^∨, 𝓞)`, the first definition
in ABW82, Section I.4. -/

public section

namespace QL

open NumberField Matrix Filter Asymptotics Shape TensorProduct

variable {E : Type} [Field E] {ι : Type} [Fintype ι] [DecidableEq ι] {m δ : ℕ}

private theorem symMat_tensorOfFamily_perm {S : Type} [CommRing S] (σ : Equiv.Perm (Fin m)) (x : Fin m → ι → S) :
    symMat S ι m *ᵥ tensorOfFamily (fun j => x (σ j)) = symMat S ι m *ᵥ tensorOfFamily x := funext fun s =>
  (Fintype.sum_equiv (σ.symm.arrowCongr (.refl ι)) _ _ fun w => congrArg₂ (· * ·)
    ((symMat_apply ..).trans (.trans (by rw [← symOf_eq_iff.2 ⟨σ, rfl⟩]; rfl) (symMat_apply ..).symm))
      (Equiv.prod_comp σ fun j => x j (w j)).symm).symm

/-- The monomials are independent as functions on `ℤ^ι`. -/
private theorem eq_zero_of_monomials [CharZero E] {a : Sym ι m → E}
    (h : ∀ t : ι → ℤ, ∑ s, a s * (s.1.map fun i => (t i : E)).prod = 0) (s : Sym ι m) : a s = 0 := by
  let χ (s : Sym ι m) : (ι → ℤ) →* E :=
    ⟨⟨fun t => (s.1.map fun i => (t i : E)).prod, by simp⟩, fun _ _ => by simp [Multiset.prod_map_mul]⟩
  have inj : Function.Injective χ := fun s s' e => Subtype.ext (Multiset.ext.2 fun i => by
    have count (s : Sym ι m) : χ s (Pi.mulSingle i 2) = (2 ^ s.1.count i : ℕ) := by
      simpa [χ, Finset.prod_multiset_map_count, Pi.mulSingle_apply, apply_ite] using
        fun h : i ∉ s => ((congrArg (2 ^ ·) (Multiset.count_eq_zero.2 h)).trans (pow_zero _)).symm
    exact Nat.pow_right_injective le_rfl (Nat.cast_injective ((count s).symm.trans (e ▸ count s'))))
  exact Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom _ E).comp χ inj) a
    (funext fun t => (Finset.sum_apply ..).trans (h t)) s

private theorem eq_one_of_mul_eq_one [CharZero E] {n : ℕ} {a : E} (ha : IsIntegral ℤ a) (h : n * a = 1) : n = 1 := by
  have integral : IsIntegral ℤ (algebraMap ℚ E (n : ℚ)⁻¹) := by simpa [← eq_inv_of_mul_eq_one_right h]
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_algebraMap_iff.1 integral)
  have unit : (n : ℤ) * z = 1 := by
    rw [eq_intCast] at hz
    exact_mod_cast (congrArg _ hz).trans (mul_inv_cancel₀ (Nat.cast_ne_zero.2 fun e : n = 0 => by simp [e] at h))
  exact_mod_cast Int.eq_one_of_mul_eq_one_right n.cast_nonneg unit

private theorem sqAt_of_diagonal {κ : Type} [Fintype κ] [DecidableEq κ] {h : Metric E κ ℂ} {v : Place E ℂ}
    {d : κ → ℝ} (hd : h.gram v = diagonal fun i => (d i : ℂ)) (x : κ → E) :
    h.squaredNormAt v x = ∑ i, d i * ‖v (x i)‖ ^ 2 := by
  simp only [Metric.squaredNormAt, Metric.squaredNormOver, Metric.form_eq, hd, dotProduct, mulVec_diagonal, map_sum,
    Complex.sq_norm, Complex.normSq_apply]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

variable [NumberField E]

instance (U : HermitianLattice E ι ℂ) [U.Full] (m : ℕ) : (U.symPow m).Full :=
  inferInstanceAs ((U.tpow m).pushForward _ _).Full

/-- A lattice of integral vectors whose coordinates have norm at most `c` has `μ_max ≤ log c`: the successive quotients
of the chain that the coordinates cut out embed into `𝓞`. -/
private theorem muMax_le_of_integral {κ : Type} [Fintype κ] (M : HermitianLattice E κ ℂ) {c : ℝ} (hc : 0 < c)
    (hM : M.carrierModule ≤ directSumOfIdeals fun _ => 1)
    (hn : ∀ v (x : κ → E) i, ‖v (x i)‖ ^ 2 ≤ c ^ 2 * M.metric.squaredNormAt v x) :
    M.muMax ≤ Real.log c := by
  let := LinearOrder.lift' _ (Fintype.equivFin κ).injective
  let A (i : κ) : Matrix Unit κ E := of fun _ => Pi.single i 1
  have hA (i y) : A i *ᵥ y = fun _ => y i := by ext; simp [A, mulVec]
  let O := HermitianLattice.free (.std : Metric E Unit ℂ)
  refine M.muMax_eq_iSup.trans_le (iSup₂_le fun W hW => EReal.coe_le_coe_iff.2 ?_)
  have h0 : W.asLattice.carrierModule ≠ ⊥ := mt Sat.eq_bot_iff.2 hW
  have no_common_zero (x) (_ : x ∈ W.asLattice.carrierModule) (h : ∀ i, A i *ᵥ x = 0) : x = 0 :=
    funext fun i => congrFun ((hA i x).symm.trans (h i)) ()
  have rk_mul_mu : W.asLattice.rank * W.asLattice.slopeOfLattice ≤ W.asLattice.deg :=
    (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (moduleRank_eq_zero_iff.not.2 h0))).le
  obtain ⟨i, N, h, le, ne, slope⟩ := HermitianLattice.exists_quot_ge A W.asLattice no_common_zero rk_mul_mu h0
  have bounded : N.OpLe (A i) O.metric fun _ => c := (N.opLe_iff fun _ => hc.le).2 fun v y _ => by
    refine le_of_eq_of_le ?_ (h ▸ hn v y i)
    simp [O, hA, HermitianLattice.free, HermitianLattice.ofIdeals, Metric.squaredNormAt, Metric.squaredNormOver,
      Metric.form_eq, Metric.std, dotProduct, Complex.sq_norm, Complex.normSq_apply]
  have integral : imageUnder (A i) N.carrierModule ≤ O.carrierModule := by
    rintro _ ⟨y, hy, rfl⟩
    have hy : y ∈ directSumOfIdeals fun _ => 1 := hM (W.2.le (le hy))
    exact Set.mem_of_eq_of_mem (hA i y) (mem_directSumOfIdeals.2 fun _ => mem_directSumOfIdeals.1 hy i)
  have nonzero : imageUnder (A i) N.carrierModule ≠ ⊥ := fun e => ne (top_unique fun x hx => ⟨hx, e.le ⟨x, hx, rfl⟩⟩)
  have image := N.mu_quotient_le_mu_imageUnder (fun _ => hc) bounded ne
  have line := O.mu_le_muMax integral nonzero
  rw [HermitianLattice.muMax_of_rk_one (O.rk_eq_card.trans Fintype.card_unit), HermitianLattice.deg_free_std,
    EReal.coe_le_coe_iff] at line
  rw [mean_const] at image
  exact slope.trans (image.trans (add_le_of_nonpos_left line))

private theorem muMax_free_nonpos : (HermitianLattice.free (.std : Metric E ι ℂ)).muMax ≤ (0 : ℝ) := by
  refine Real.log_one ▸ muMax_le_of_integral _ one_pos le_rfl fun v x i => ?_
  rw [sqAt_of_diagonal (d := fun _ => 1) (by simp [HermitianLattice.free, HermitianLattice.ofIdeals, Metric.std])]
  simpa using Finset.single_le_sum (f := fun i => ‖v (x i)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem tpow_free (m : ℕ) : (HermitianLattice.free (.std : Metric E ι ℂ)).tpow m = .free .std := by
  refine HermitianLattice.ext
    ((IsPseudoBasis.pi fun _ => isPseudoBasis_directSumOfIdeals fun _ => one_ne_zero).eq_imageUnder.trans ?_)
    (Metric.ext (funext fun v => Matrix.ext fun a b => ?_))
  · refine (congrArg₂ imageUnder (Matrix.ext fun _ _ => ?_)
      (by simp [HermitianLattice.free, HermitianLattice.ofIdeals])).trans (imageUnder_one _)
    simp [tensorOfFamily, Pi.single_apply, one_apply, Finset.prod_ite_zero, funext_iff]
  · simp [HermitianLattice.pi, Metric.pi, tensorMatrixOfFamily, HermitianLattice.free, HermitianLattice.ofIdeals,
      Metric.std, one_apply, Finset.prod_ite_zero, funext_iff]

/-- The monomials are orthogonal, of squared norms `1 / symCount s`. -/
theorem gram_symPow (m : ℕ) (v : Place E ℂ) :
    ((HermitianLattice.free (.std : Metric E ι ℂ)).symPow m).metric.gram v =
      diagonal fun s => (((symCount s : ℝ)⁻¹ : ℝ) : ℂ) := by
  have gram_eq : ((HermitianLattice.free (.std : Metric E ι ℂ)).tpow m).metric.gram v = 1 :=
    tpow_free (E := E) (ι := ι) m ▸ rfl
  refine (Metric.gram_pushForward _ (symMat_surjective m) v).trans (inv_eq_left_inv ?_)
  rw [gram_eq, inv_one, Matrix.mul_one, symMat_map, symMat_conjTranspose, symMat_mul_transpose, diagonal_mul_diagonal,
    ← diagonal_one]
  simp [(symCount_pos _).ne']

theorem symPow_le (m : ℕ) :
    ((HermitianLattice.free (.std : Metric E ι ℂ)).symPow m).carrierModule ≤ directSumOfIdeals fun _ => 1 := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_directSumOfIdeals.2 fun s => isIntegral_iff_mem_one.1 (IsIntegral.sum _ fun w _ => ?_)
  refine .mul ?_ (HermitianLattice.mem_free.1 ((congrArg HermitianLattice.carrierModule (tpow_free m)).le hx) w)
  change IsIntegral ℤ (ite ..)
  split_ifs
  exacts [isIntegral_one, isIntegral_zero]

theorem single_mem_symPow {m : ℕ} (s : Sym ι m) :
    Pi.single s 1 ∈ ((HermitianLattice.free (.std : Metric E ι ℂ)).symPow m).carrierModule := by
  obtain ⟨w, rfl⟩ := symOf_surjective m s
  exact ⟨Pi.single w 1,
    (congrArg HermitianLattice.carrierModule (tpow_free m)).ge
    (single_mem_directSumOfIdeals (FractionalIdeal.one_mem_one _)),
    symMat_mulVec_single w⟩

/-- A monomial with the most words spans a line of large degree; all coordinates have norm at most `δ^(m/2)`. -/
private theorem muMax_symPow_bounds [Nonempty ι] (m : ℕ) :
    (∃ Y : ((HermitianLattice.free (.std : Metric E ι ℂ)).symPow m).Saturated, moduleRank Y.1 = 1 ∧
      m / 2 * Real.log (Fintype.card ι) - Fintype.card ι / 2 * Real.log (m + 1) ≤
        ((HermitianLattice.free (.std : Metric E ι ℂ)).symPow m).metric.degree Y.1) ∧
    ((HermitianLattice.free (.std : Metric E ι ℂ)).symPow m).muMax ≤ (m / 2 * Real.log (Fintype.card ι) : ℝ) := by
  set M := (HermitianLattice.free (.std : Metric E ι ℂ)).symPow m
  have words_pos : (0 : ℝ) < Fintype.card ι ^ m := by positivity
  have count_pos (s : Sym ι m) : (0 : ℝ) < symCount s := Nat.cast_pos.2 (symCount_pos s)
  constructor
  · have : Nonempty (Sym ι m) := ⟨symOf fun _ => Classical.arbitrary ι⟩
    have card_pos : (0 : ℝ) < Fintype.card (Sym ι m) := by positivity
    obtain ⟨s, hs⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card (f := (symOf : (Fin m → ι) → Sym ι m))
      (b := (Fintype.card ι ^ m / Fintype.card (Sym ι m) : ℝ)) (by simp [mul_div_cancel₀ _ card_pos.ne'])
    have ne : (Pi.single s 1 : Sym ι m → E) ≠ 0 := fun e => by simpa using congrFun e s
    have deg_ge := M.neg_mean_log_le_deg_line (single_mem_symPow s) ne
    have rk_eq := M.rk_line (Submodule.subset_span (single_mem_symPow s)) ne
    have log_norm (v) : Real.log (M.metric.normAt v (Pi.single s 1)) = -Real.log (symCount s) / 2 := by
      rw [eq_div_iff two_ne_zero, mul_comm, ← Nat.cast_ofNat, ← Real.log_pow, M.metric.normAt_sq,
        sqAt_of_diagonal (gram_symPow m v), ← Real.log_inv]
      simp [Pi.single_apply, apply_ite v, apply_ite norm]
    refine ⟨M.line (Pi.single s 1), rk_eq, ?_⟩
    have log_count := Real.log_le_log (div_pos words_pos card_pos) hs
    have log_card := Real.log_le_log card_pos (Nat.cast_le.2 (card_sym_le (ι := ι) m))
    rw [Real.log_div words_pos.ne' card_pos.ne', Real.log_pow] at log_count
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_succ] at log_card
    simp only [log_norm, mean_const] at deg_ge
    change _ ≤ Real.log (symCount s) at log_count
    linarith
  · refine (muMax_le_of_integral M (Real.sqrt_pos.2 words_pos) (symPow_le m) fun v x s => ?_).trans_eq ?_
    · rw [Real.sq_sqrt words_pos.le, sqAt_of_diagonal (gram_symPow m v), ← div_le_iff₀' words_pos]
      refine le_trans ?_ (Finset.single_le_sum (f := fun s => (symCount s : ℝ)⁻¹ * ‖v (x s)‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ s))
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (count_pos s) (mod_cast symCount_le s)
    · rw [Real.log_sqrt words_pos.le, Real.log_pow, div_mul_eq_mul_div]

theorem log_succ_isLittleO : (fun m : ℕ => Real.log (m + 1)) =o[atTop] fun m : ℕ => (m : ℝ) := by asymp

/-- PAPER. Remark 25.18, third item, last sentence: `μ_max(Sym^m 𝓞^δ) = (m / 2) log δ + o(m)`, for `ℤ^δ` and for its
extensions. -/
theorem HermitianLattice.exists_muMax_symPow_eq (hδ : 1 ≤ δ) : ∃ r : ℕ → ℝ, (r =o[atTop] fun m : ℕ => (m : ℝ)) ∧
    ∀ m : ℕ, ((HermitianLattice.free (.std : Metric E (Fin δ) ℂ)).symPow m).muMax = (m / 2 * Real.log δ + r m : ℝ) := by
  have : Nonempty (Fin δ) := ⟨⟨0, hδ⟩⟩
  have monomial (m : ℕ) : Nonempty (Sym (Fin δ) m) := ⟨symOf fun _ => this.some⟩
  choose μ muMax_eq using fun m => ((HermitianLattice.free (.std : Metric E (Fin δ) ℂ)).symPow m).exists_muMax_eq
    (Fintype.card_pos.trans_eq (HermitianLattice.rk_eq_card _).symm)
  refine ⟨fun m => μ m - m / 2 * Real.log δ, ?_, fun m => by rw [muMax_eq, add_sub_cancel]⟩
  refine IsBigO.trans_isLittleO (.of_norm_le fun m => ?_) (log_succ_isLittleO.const_mul_left (δ / 2))
  obtain ⟨⟨Y, hY, lower⟩, upper⟩ := muMax_symPow_bounds (E := E) (ι := Fin δ) m
  replace lower := (EReal.coe_le_coe_iff.2 lower).trans (HermitianLattice.deg_line_le_muMax _ hY)
  rw [muMax_eq, EReal.coe_le_coe_iff, Fintype.card_fin] at lower upper
  rw [Real.norm_of_nonpos (sub_nonpos.2 upper)]
  linarith

/-- PAPER. Remark 25.18, third item, last sentence: no such bound holds for the symmetric powers if `δ ≥ 2`. For
`U = 𝓞^δ` and all large `m` the bound for the lines and the bound for the maximal slope both fail. -/
theorem HermitianLattice.eventually_lt_symPow (hδ : 2 ≤ δ) : let U : HermitianLattice E (Fin δ) ℂ := .free .std
    ∀ᶠ m : ℕ in atTop,
      (∃ Y : (U.symPow m).Saturated, QL.moduleRank Y.1 = 1 ∧ (m • ω δ 1).eval U.polygon <
        (U.symPow m).metric.degree Y.1) ∧
      ((m • ω δ 1).eval U.polygon + Real.log (U.symPow m).rank / 2 : ℝ) < (U.symPow m).muMax := by
  intro U
  have : Nonempty (Fin δ) := ⟨⟨0, by omega⟩⟩
  have polygon_le : U.polygon 1 ≤ 0 := EReal.coe_le_coe_iff.1
    ((U.degree.polygon_one (by rw [U.degree_rk_top, U.rk_eq_card, Fintype.card_fin]; omega)).trans_le muMax_free_nonpos)
  obtain ⟨r, small, muMax_eq⟩ := HermitianLattice.exists_muMax_symPow_eq (E := E) (one_le_two.trans hδ)
  have log_pos : 0 < Real.log δ / 4 := by positivity [Real.log_pos (show (1 : ℝ) < δ from mod_cast hδ)]
  have room : ∀ᶠ m : ℕ in atTop, δ / 2 * Real.log (m + 1) < Real.log δ / 4 * m := by asymp
  filter_upwards [room, small.bound log_pos] with m room small
  have eval_le : (m • ω δ 1).eval U.polygon ≤ 0 := by
    rw [eval_smul, eval_ω_of_pos one_pos (by omega)]
    exact mul_nonpos_of_nonneg_of_nonpos m.cast_nonneg polygon_le
  have linear : 0 ≤ Real.log δ / 4 * m := by positivity
  constructor
  · obtain ⟨Y, hY, lower⟩ := (muMax_symPow_bounds (E := E) (ι := Fin δ) m).1
    rw [Fintype.card_fin] at lower
    exact ⟨Y, hY, by linarith⟩
  · have : Nonempty (Sym (Fin δ) m) := ⟨symOf fun _ => this.some⟩
    have log_rk_le := Real.log_le_log (by positivity) (Nat.cast_le.2 (card_sym_le (ι := Fin δ) m))
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_succ, Fintype.card_fin] at log_rk_le
    rw [Real.norm_natCast] at small
    rw [muMax_eq, EReal.coe_lt_coe_iff, HermitianLattice.rk_eq_card]
    linarith [neg_le_of_abs_le small]

/-! ### `L_(m,1)` is the divided power and not the symmetric power -/

section Mathlib

variable {R S M κ : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M] [Fintype κ]
  [DecidableEq κ]

/-- The map `x_1 ⋯ x_m ↦ ℓ(x_1) ⋯ ℓ(x_m)` on Mathlib's symmetric power, in the basis of the monomials. -/
private theorem exists_symMap (ℓ : M →ₗ[R] κ → S) (m : ℕ) : ∃ f : Sym[R]^m M →ₗ[R] Sym κ m → S,
    ∀ x : Fin m → M, f (⨂ₛ[R] j, x j) = symMat S κ m *ᵥ tensorOfFamily fun j => ℓ (x j) := by
  let F := (symMat S κ m).mulVecLin.restrictScalars R ∘ₗ PiTensorProduct.lift (.pi fun w =>
    (MultilinearMap.mkPiAlgebra R (Fin m) S).compLinearMap fun j => .proj (w j) ∘ₗ ℓ)
  have hF (x) : F (PiTensorProduct.tprod _ x) = symMat S κ m *ᵥ tensorOfFamily fun j => ℓ (x j) :=
    congrArg (symMat S κ m).mulVec (PiTensorProduct.lift.tprod x)
  let f : Sym[R]^m M →ₗ[R] Sym κ m → S :=
    { AddCon.lift (addConGen (SymmetricPower.Rel R (Fin m) M)) F.toAddMonoidHom (AddCon.addConGen_le.2 (by
        rintro _ _ ⟨σ, x⟩
        exact (hF x).trans ((symMat_tensorOfFamily_perm σ _).symm.trans (hF _).symm))) with
      map_smul' a z := AddCon.induction_on z fun t => F.map_smul a t }
  exact ⟨f, hF⟩

/-- For a split injection `s` this map is injective. -/
private theorem injective_symMap {s : M →ₗ[R] κ → R} {p : (κ → R) →ₗ[R] M} (hs : p ∘ₗ s = .id)
    {f : Sym[R]^m M →ₗ[R] Sym κ m → R}
    (hf : ∀ x : Fin m → M, f (⨂ₛ[R] j, x j) = symMat R κ m *ᵥ tensorOfFamily fun j => s (x j)) :
    Function.Injective f := by
  choose g hg using symOf_surjective (ι := κ) m
  let G := (Pi.basisFun R (Sym κ m)).constr R fun r => ⨂ₛ[R] j, p (Pi.single (g r j) 1)
  refine Function.LeftInverse.injective (g := G) (LinearMap.congr_fun (g := .id) (f := G ∘ₗ f)
    (LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ..) fun x => ?_))
  have expand (j) : x j = ∑ i, s (x j) i • p (Pi.single i 1) := by
    simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ']
    exact (LinearMap.congr_fun hs _).symm
  change G (f (⨂ₛ[R] j, x j)) = SymmetricPower.tprod R x
  rw [hf, pi_eq_sum_univ' (tensorOfFamily _), mulVec_sum, map_sum]
  conv_rhs => rw [funext expand, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  obtain ⟨σ, expand⟩ := symOf_eq_iff.1 (hg (symOf w))
  rw [mulVec_smul, symMat_mulVec_single, map_smul, ← Pi.basisFun_apply, Module.Basis.constr_basis,
    MultilinearMap.map_smul_univ, expand]
  exact congrArg _ (SymmetricPower.tprod_equiv σ fun j => p (Pi.single (w j) 1))

end Mathlib

/-- PAPER. Remark 25.18, third item: `HermitianLattice.symPow` is the symmetric power of the module. -/
theorem HermitianLattice.exists_equiv_symPow (U : HermitianLattice E ι ℂ) (m : ℕ) :
    ∃ e : Sym[𝓞 E]^m U.carrierModule ≃ₗ[𝓞 E] (U.symPow m).carrierModule,
    ∀ x : Fin m → U.carrierModule,
    (e (⨂ₛ[𝓞 E] j, x j) : Sym ι m → E) = symMat E ι m *ᵥ tensorOfFamily fun j => (x j : ι → E) := by
  have := Module.Finite.iff_fg.2 U.finitelyGenerated
  have := projective_of_fg U.finitelyGenerated
  obtain ⟨f, hf⟩ := exists_symMap U.carrierModule.subtype m
  have hinj : Function.Injective f := by
    obtain ⟨n, p, s, -, -, hs⟩ := Module.Finite.exists_comp_eq_id_of_projective (𝓞 E) U.carrierModule
    obtain ⟨A, hA⟩ := U.exists_matrix ((Algebra.linearMap _ E).compLeft _ ∘ₗ s)
    obtain ⟨f', hf'⟩ := exists_symMap s m
    choose c hc using fun r =>
      (mem_range_symMat (y := (symMat E (Fin n) m * tensorMatrixOfFamily fun _ : Fin m => A) r)).2
      fun σ w => congrFun (symMat_tensorOfFamily_perm σ fun j => A.col (w j)) r
    have commutes : (Algebra.linearMap _ E).compLeft _ ∘ₗ f' = (of c).mulVecLin.restrictScalars (𝓞 E) ∘ₗ f := by
      refine LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ..) fun x => funext fun r => ?_
      change algebraMap _ E (f' (⨂ₛ[𝓞 E] j, x j) r) = c r ⬝ᵥ f (⨂ₛ[𝓞 E] j, x j)
      rw [hf, hf', dotProduct_mulVec, ← mulVec_transpose, show _ *ᵥ c r = _ from hc r, RingHom.map_mulVec, symMat_map]
      refine (congrArg (_ *ᵥ · <| r) ?_).trans (congrFun (mulVec_mulVec ..) r)
      simp [tensorMatrixOfFamily_mulVec_tensorOfFamily, ← hA, tensorOfFamily_apply, funext_iff]
    have coe_f' (z r) : algebraMap _ E (f' z r) = c r ⬝ᵥ f z := congrFun (LinearMap.congr_fun commutes z) r
    exact fun z z' h => injective_symMap hs hf' (funext fun r => RingOfIntegers.coe_injective (by
      rw [coe_f', coe_f', h]))
  refine ⟨(LinearEquiv.ofInjective f hinj).trans (.ofEq _ _ ?_), hf⟩
  rw [LinearMap.range_eq_map, ← SymmetricPower.span_tprod_eq_top, Submodule.map_span]
  refine .trans ?_ (Submodule.map_span _ _).symm
  congr 1
  ext z
  exact ⟨by rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨_, ⟨_, fun j => (x j).2, rfl⟩, (hf x).symm⟩,
    by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨_, ⟨fun j => ⟨x j, hx j⟩, rfl⟩, hf _⟩⟩

namespace HermitianLattice

/-- `L_(m,1)(U)` in the coordinates of `U^(⊗ m)`. -/
noncomputable abbrev weylRow (U : HermitianLattice E (Fin δ) ℂ) (hδ : 0 < δ) (m : ℕ) :
    HermitianLattice E (Fin m → Fin δ) ℂ :=
  (weylLattice (m • ω δ 1) U).reindex (letters hδ m).symm

private theorem weylRow_eq (U : HermitianLattice E (Fin δ) ℂ) (hδ : 0 < δ) (m : ℕ) : U.weylRow hδ m =
    ((U.tpow m).saturatedCut (LinearMap.range (symMat E (Fin δ) m)ᵀ.mulVecLin)).asLattice := by
  refine HermitianLattice.ext (Submodule.ext fun y => ?_)
    (Metric.ext (funext fun v => Matrix.ext ((HermitianLattice.weyl_row hδ U m).2 v)))
  rw [mem_reindex, (HermitianLattice.weyl_row hδ U m).1, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  exact and_congr .rfl mem_range_symMat.symm

/-- After Definition 15.10: `L_(m,1)` is the `m`-th divided power `(Sym^m U^∨)^∨` of `U`; the transpose of the
projection `(U^∨)^(⊗ m) → Sym^m U^∨` maps it isometrically onto `L_(m,1)`. -/
theorem isIsometryOnto_weylRow (U : HermitianLattice E (Fin δ) ℂ) [U.Full] (hδ : 0 < δ) (m : ℕ) :
    (U.dual.symPow m).dual.IsIsometryOnto (symMat E (Fin δ) m)ᵀ (U.weylRow hδ m) := by
  have dual_eq : (U.dual.symPow m).dual = (U.tpow m).pull _ (injective_transpose_mulVec (symMat_surjective m)) := by
    refine ((U.dual.tpow m).dual_pushForward _).trans ?_
    simp only [dual_pi, dual_dual]
  rw [dual_eq, weylRow_eq]
  exact ⟨imageUnder_pull ..,
    fun v x _ => ((U.tpow m).metric.squaredNormAt_pullBack _
      (injective_transpose_mulVec (symMat_surjective m)) v x).symm⟩

private theorem exists_one_lt_symCount (hδ : 2 ≤ δ) (hm : 2 ≤ m) : ∃ s : Sym (Fin δ) m, 1 < symCount s := by
  obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le' hδ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  refine ⟨symOf (Pi.single 0 1), Finset.one_lt_card.2 ⟨Pi.single 0 1, by simp, Pi.single 0 1 ∘ Equiv.swap 0 1,
    by simpa using symOf_eq_iff.2 ⟨_, rfl⟩, fun e => by simpa using congrFun e 0⟩⟩

/-- After Definition 15.10: in general `L_(m,1)` is not the symmetric power. For `U = 𝓞^δ` with `δ, m ≥ 2` the two
lattices have different degrees, so that they are not isometric. -/
theorem not_isometric_symPow (hδ : 2 ≤ δ) (hm : 2 ≤ m) :
    ((free (.std : Metric E (Fin δ) ℂ)).weylRow (by omega) m).deg < 0 ∧
      0 < ((free (.std : Metric E (Fin δ) ℂ)).symPow m).deg ∧
      ¬((free (.std : Metric E (Fin δ) ℂ)).weylRow (by omega) m).Isometric
        ((free (.std : Metric E (Fin δ) ℂ)).symPow m) := by
  set U := free (.std : Metric E (Fin δ) ℂ)
  have self_dual : U.dual = U :=
    HermitianLattice.ext ((dualModule_directSumOfIdeals fun _ => one_ne_zero).trans (by simp [U, free, ofIdeals]))
    (Metric.ext (funext fun v => by simp [U, dual, free, ofIdeals, Metric.dualMetric, Metric.std]))
  have free_sym : U.symPow m = free (U.symPow m).metric :=
    HermitianLattice.ext (le_antisymm (symPow_le m) fun x hx => by
    rw [pi_eq_sum_univ' x]
    exact Submodule.sum_mem _ fun s _ => (U.symPow m).carrierModule.smul_mem
      (⟨x s, isIntegral_iff_mem_one.2 (mem_directSumOfIdeals.1 hx s)⟩ : 𝓞 E) (single_mem_symPow s)) rfl
  have deg_pos : 0 < (U.symPow m).deg := by
    obtain ⟨s, hs⟩ := exists_one_lt_symCount hδ hm
    rw [free_sym, deg_free]
    simp only [U, gram_symPow, det_diagonal, ← Complex.ofReal_prod, RCLike.re_to_complex, Complex.ofReal_re, mean_const,
      Finset.prod_inv_distrib, Real.log_inv, neg_neg]
    exact half_pos (Real.log_pos
      (mod_cast hs.trans_le (Finset.single_le_prod (fun s _ => symCount_pos s) (Finset.mem_univ s))))
  have deg_eq := Isometric.deg_eq ⟨_, U.isIsometryOnto_weylRow (by omega) m⟩
  simp only [deg_dual, self_dual] at deg_eq
  exact ⟨by linarith, deg_pos, fun h => by linarith [h.deg_eq]⟩

/-- PAPER. P01, after Definition 15.10: in general `L_(m,1)`, the lattice of the symmetric tensors (`weyl_row`), is not
the symmetric power. For `U = 𝓞^δ` with `δ, m ≥ 2` no isomorphism of the two modules commutes with the action of
integral matrices. -/
theorem not_natural_symPow {δ m : ℕ} (hδ : 2 ≤ δ) (hm : 2 ≤ m) : let U := free (.std : Metric E (Fin δ) ℂ)
    ¬∃ f : ((pi fun _ : Fin m => U).saturatedCut
      (LinearMap.range (symMat E (Fin δ) m)ᵀ.mulVecLin)).asLattice.carrierModule ≃ₗ[𝓞 E]
        (U.symPow m).carrierModule,
      ∀ (γ : Matrix (Fin δ) (Fin δ) ℤ) y y' x, y'.1 = (tensorMatrixOfFamily fun _ => γ.map (↑)) *ᵥ y.1 →
        (f y).1 = symMat E _ m *ᵥ x → (f y').1 = symMat E _ m *ᵥ (tensorMatrixOfFamily fun _ => γ.map (↑)) *ᵥ x := by
  rintro U ⟨f, hf⟩
  obtain ⟨s, hs⟩ := exists_one_lt_symCount hδ hm
  obtain ⟨w₀, rfl⟩ := symOf_surjective m s
  obtain ⟨y, hy⟩ := f.surjective ⟨_, single_mem_symPow (symOf w₀)⟩
  obtain ⟨hi, z, hz⟩ := y.2
  replace hi := mem_free.1 ((congrArg HermitianLattice.carrierModule (tpow_free m)).le hi)
  let b : Fin m → Fin δ := fun _ => ⟨0, by omega⟩
  have power_mem :
      Pi.single b 1 ∈
        ((U.tpow m).saturatedCut (LinearMap.range (symMat E (Fin δ) m)ᵀ.mulVecLin)).asLattice.carrierModule :=
    ⟨(congrArg HermitianLattice.carrierModule (tpow_free m)).ge
      (single_mem_directSumOfIdeals (FractionalIdeal.one_mem_one _)), mem_range_symMat.2 fun σ w => by
        simp [Pi.single_apply, b, funext_iff, σ.forall_congr_right (q := fun j => w j = ⟨0, by omega⟩)]⟩
  have collapse (t : Fin δ → ℤ) (x : (Fin m → Fin δ) → E) :
      (tensorMatrixOfFamily fun _ => (of fun a i => if a = ⟨0, by omega⟩ then t i else 0).map (↑)) *ᵥ x =
        (∑ w, x w * ∏ j, (t (w j) : E)) • Pi.single b 1 := by
    ext a
    simp [tensorMatrixOfFamily, mulVec, dotProduct, apply_ite Int.cast, Finset.prod_ite_zero, Pi.single_apply, b,
      funext_iff, mul_comm]
  have integral := isIntegral_iff_mem_one.2 (mem_directSumOfIdeals.1 (symPow_le m (f ⟨_, power_mem⟩).2) (symOf b))
  have product (t : Fin δ → ℤ) : (∑ w, y.1 w * ∏ j, (t (w j) : E)) * (f ⟨_, power_mem⟩).1 (symOf b) = ∏ j,
      (t (w₀ j) : E) := by
    let c : 𝓞 E := ⟨∑ w, y.1 w * ∏ j, (t (w j) : E), IsIntegral.sum _ fun w _ => (hi w).mul
      (IsIntegral.prod _ fun j _ => isIntegral_intCast (t (w j)))⟩
    have := congrFun (hf _ y (c • ⟨_, power_mem⟩) (Pi.single w₀ 1) (.symm (collapse t _))
      (by rw [hy, symMat_mulVec_single])) (symOf b)
    rw [collapse, map_smul, mulVec_smul, symMat_mulVec_single] at this
    exact this.trans (by simp [Pi.single_apply])
  generalize (f ⟨_, power_mem⟩).1 (symOf b) = κ at integral product
  have coefficient := eq_zero_of_monomials (a := κ • symMat E _ m *ᵥ y.1 - Pi.single (symOf w₀) 1) (fun t => by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, prod_symOf fun i => (t i : E), ← product, Pi.smul_apply,
      smul_eq_mul, mulVec, dotProduct, symMat_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, sub_eq_zero]
    exact Finset.sum_congr rfl fun w _ => by simp [← prod_symOf fun i => (t i : E), mul_comm, mul_assoc]) (symOf w₀)
  rw [← hz, mulVecLin_apply, mulVec_mulVec, symMat_mul_transpose, Pi.sub_apply, Pi.smul_apply, mulVec_diagonal,
    Pi.single_eq_same, sub_eq_zero, smul_eq_mul, mul_left_comm] at coefficient
  exact hs.ne' (eq_one_of_mul_eq_one (integral.mul (symMat_transpose_mulVec z w₀ ▸ (hz ▸ hi w₀ :))) coefficient)

end HermitianLattice

end QL
