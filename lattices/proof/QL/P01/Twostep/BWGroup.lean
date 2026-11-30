/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Eight.Isometry.Discr
import QL.P01.Twostep.BarnesWall
import QL.P01.Twostep.Order
import QL.P01.Pair.Signs
import Mathlib.LinearAlgebra.Matrix.Bilinear
import QL.P01.Twostep.Pauli
public import QL.P01.Twostep.Basic
import QL.LinAlg.Tensor.Two
import QL.LinAlg.Tensor.Family

/-! # The group `P(L'_l, L_l)` (Corollary 41.6, Theorem 31.7 (c)) -/

public section

namespace QL.BW

open Matrix Pair
open scoped Pointwise

variable {l : ℕ}

theorem isPair : IsPair (form l) (lat l) (lat' l) :=
  ⟨posDef_form, inferInstance, inferInstance, bw_parts.le, inferInstance⟩

private theorem pauli_le : pauli l ≤ Tw (form l) (lat' l) (lat l) := by
  refine (Subgroup.closure_le _).2 fun g hg => ?_
  have h := bw_group.sub_one (Subgroup.subset_closure hg)
  obtain ⟨i, σ, hσ, e⟩ := hg
  have symm : σᵀ = σ := by rcases hσ with rfl | rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [σx, σz]
  refine (mem_Tw bw_parts.le).2 ⟨isIsometry_of_sq ?_ (e ▸ slot_mul_self hσ i) (act_le_iff.2 fun y hy => ?_), h⟩
  · simp [form, e, ← slot_apply, transpose_slot, symm]
  · simpa [sub_mulVec] using add_mem (bw_parts.le (h.1 (mulVec_mem_act hy))) hy

private theorem absIrr_Tw (hl : 1 ≤ l) : AbsIrr (Tw (form l) (lat' l) (lat l)) :=
  ⟨inferInstance, top_unique ((bw_span hl).2.ge.trans (Submodule.span_mono (Set.image_mono pauli_le)))⟩

private theorem order (hl : 1 ≤ l) : TwOrder (form l) (lat' l) (lat l) :=
  twostep_order isPair (by simpa using Nat.pow_le_pow_right two_pos hl) (absIrr_Tw hl)

private theorem Tw_eq (hl : 1 ≤ l) : Tw (form l) (lat' l) (lat l) = pauli l := by
  have := (order hl).extraspecial.finite
  refine (Subgroup.eq_of_le_of_card_ge pauli_le ?_).symm
  simp [(order hl).card, (bw_span hl).1]

/-- `L'_l = ½ (1 + 𝖩) X ⊇ X^♯`. -/
private theorem lat'_eq (hl : 1 ≤ l) :
    lat' l = act ((1 / 2 : ℚ) • (1 + J l)) (lat l) ∧ sharp (form l) (lat l) ≤ lat' l := by
  refine ⟨?_, by rw [sharp_lat.2]; split_ifs; exacts [le_rfl, bw_parts.le]⟩
  ext y
  have : y ∈ lat' l ↔ (2 : ℤ) • y ∈ (2 : ℤ) • lat' l :=
    ⟨Submodule.smul_mem_pointwise_smul _ _ _, fun h => by
      obtain ⟨x, hx, e⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).1 h
      exact smul_right_injective _ two_ne_zero e ▸ hx⟩
  rw [this, ← bw_group.one_add hl, mem_act, mem_act]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [smul_mulVec, one_div, inv_smul_eq_iff₀ two_ne_zero, two_smul, two_smul]

/-- Proof of 41.6, end: if `L'_l = X^♯` and `p ∈ 𝔅(X, X)`, then `z = 1 - 2p` lies in `O^♯(X)`, and `z = ±1`. -/
private theorem eq_zero_or_one (hl : 1 ≤ l) (dual : lat' l = sharp (form l) (lat l)) {p : Matrix (Idx l) (Idx l) ℚ}
    (hp : p ∈ BB (form l) (lat l) (lat l)) : p = 0 ∨ p = 1 := by
  obtain ⟨idem, selfAdjoint, maps⟩ := hp
  have maps_dual : ∀ y ∈ lat' l, p *ᵥ y ∈ lat' l := fun y hy => by
    rw [dual, mem_sharp] at hy ⊢
    intro x hx
    obtain ⟨n, e⟩ := hy _ (maps x hx)
    exact ⟨n, by
      rw [← e, bilin_apply, bilin_apply, mulVec_mulVec, ← selfAdjoint, ← mulVec_mulVec, dotProduct_mulVec y,
        vecMul_transpose]⟩
  have sq : (1 - 2 • p) * (1 - 2 • p) = 1 := one_sub_mul_self idem
  have even {L : Submodule ℤ (Idx l → ℚ)} (hL : ∀ y ∈ L, p *ᵥ y ∈ L) : act (1 - 2 • p - 1) L ≤ (2 : ℤ) • L :=
    act_le_iff.2 fun y hy => by
      convert Submodule.smul_mem_pointwise_smul _ (2 : ℤ) L (neg_mem (hL y hy)) using 1
      simp [two_smul, add_mulVec, neg_mulVec]
  have isometry : IsIsometry (form l) (lat' l) (form l) (lat' l) (1 - 2 • p) :=
    isIsometry_of_sq (by simp [two_smul, sub_mul, mul_sub, add_mul, mul_add, selfAdjoint]) sq <|
      act_le_iff.2 fun y hy => by
        simpa [two_smul, sub_mulVec, add_mulVec] using sub_mem hy (add_mem (maps_dual y hy) (maps_dual y hy))
  have mem : (⟨_, _, sq, sq⟩ : GL (Idx l) ℚ) ∈ Tw (form l) (lat' l) (lat l) := (mem_Tw bw_parts.le).2
    ⟨isometry, (even maps_dual).trans bw_parts.two_smul_le, (even maps).trans (smul_mono_right _ bw_parts.le)⟩
  refine ((order hl).eq_or mem (even maps_dual) (even maps)).imp (fun e => ?_) fun e => ?_
  · have plus : 1 - 2 • p = 1 := congrArg Units.val e
    linear_combination (norm := module) (-1 / 2 : ℚ) • plus
  · have minus : 1 - 2 • p = -1 := congrArg Units.val e
    linear_combination (norm := module) (-1 / 2 : ℚ) • minus

/-- For even `l`: `L'_l = X^♯`, `O^♯(X) = E`, and `X` is indecomposable. -/
private theorem of_even (hl : 1 ≤ l) (he : Even l) : lat' l = sharp (form l) (lat l) ∧ Osh (form l) (lat l) = pauli l ∧
    (form l).bilin.IsIndecomposable (lat l) := by
  have dual : lat' l = sharp (form l) (lat l) := by rw [sharp_lat.2, ite_eq_left he]
  refine ⟨dual, by rw [Osh, ← dual, Tw_eq hl], fun h0 => ?_, fun Q hQ => ?_⟩
  · exact one_ne_zero (ext_of_lattice (L := lat l) (g₁ := (1 : Matrix (Idx l) (Idx l) ℚ)) (g₂ := 0) (by simp [h0]))
  have hX : IsPair (form l) (lat l) (lat l) := ⟨posDef_form, inferInstance, inferInstance, le_rfl, inferInstance⟩
  obtain ⟨p, hp, rfl⟩ := hX.levelTwo.summands.surjOn ⟨hQ, hQ.le⟩
  obtain rfl | rfl := eq_zero_or_one hl dual hp <;> simp [act]

/-- PAPER. Corollary 41.6. -/
theorem cor_bw (hl : 2 ≤ l) : Group l :=
  have pos : 1 ≤ l := one_le_two.trans hl
  ⟨Tw_eq pos, absIrr_Tw pos, (lat'_eq pos).1, (lat'_eq pos).2, of_even pos⟩

/-- The matrices `± σ_z^c`. -/
private def signs (l : ℕ) : ℤˣ × Multiplicative (Idx l) →* Matrix (Idx l) (Idx l) ℚ where
  toFun s := (s.1 : ℚ) • xz 0 s.2.toAdd
  map_one' := by simp [xz, tensorMatrixOfFamily_one]
  map_mul' s t := by simp [xz_mul, smul_smul, mul_comm]

private theorem signs_injective : Function.Injective (signs l).toHomUnits := fun ⟨s, c⟩ ⟨s', c'⟩ h => by
  have h : (s : ℚ) • xz 0 c.toAdd = (s' : ℚ) • xz 0 c'.toAdd := congrArg Units.val h
  obtain ⟨⟩ := linearIndependent_xz.eq_of_smul_apply_eq_smul_apply _ _ (0, c.toAdd) (0, c'.toAdd) (by simp) h
  simpa [Units.val_inj] using linearIndependent_xz.smul_left_injective (0, c.toAdd) h

/-- PAPER. In Definition 41.4: `E` is an extraspecial `2`-group, of order `2^(1+2l)` (`bw_span`) and of type `+`: it has
an elementary abelian subgroup of order `2^(1+l)`. -/
theorem isExtraspecial_pauli (hl : 1 ≤ l) : IsExtraspecial 2 (pauli l) ∧
    ∃ A ≤ pauli l, Nat.card A = 2 ^ (1 + l) ∧ ∀ g ∈ A, g * g = 1 := by
  refine ⟨Tw_eq hl ▸ (order hl).extraspecial, (signs l).toHomUnits.range, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨s, c⟩, rfl⟩
    refine (mem_pauli hl).2 ⟨0, c.toAdd, (Int.units_eq_one_or s).imp ?_ ?_⟩ <;> rintro rfl <;> simp [signs]
  · rw [← Nat.card_congr (MonoidHom.ofInjective signs_injective).toEquiv]
    simp [pow_add]
  · rintro _ ⟨⟨s, c⟩, rfl⟩
    have sq : c * c = 1 := funext fun i => CharTwo.add_self_eq_zero (R := ZMod 2) (c.toAdd i)
    rw [← map_mul, Prod.mk_mul_mk, Int.units_mul_self, sq]
    exact map_one _

/-- `½ (1 + 𝖩)` is an isometry of `X` onto `L'_l` with twice the form of `X`. -/
theorem isIsometry_half (hl : 1 ≤ l) :
    IsIsometry (form l) (lat l) ((2 : ℚ) • form l) (lat' l) ((1 / 2 : ℚ) • (1 + J l)) := by
  refine ⟨?_, (lat'_eq hl).1.symm⟩
  simp only [form, transpose_smul, transpose_add, transpose_one, transpose_J hl, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.one_mul, mul_add, add_mul, neg_mul, J_mul_J hl]
  module

/-- The discriminant group `X^♯/X`. -/
abbrev Disc {ι : Type} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℚ) (X : Submodule ℤ (ι → ℚ)) : Type :=
  sharp S X ⧸ X.submoduleOf (sharp S X)

private theorem card_disc {ι : Type} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℚ) (X : Submodule ℤ (ι → ℚ)) :
    Nat.card (Disc S X) = X.toAddSubgroup.relIndex (sharp S X).toAddSubgroup := rfl

/-- Isometric lattices are integral together and have isomorphic discriminant groups. -/
theorem disc_equiv {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {S : Matrix ι ι ℚ}
    {S' : Matrix ι' ι' ℚ} {X : Submodule ℤ (ι → ℚ)} {X' : Submodule ℤ (ι' → ℚ)} [X'.IsLattice ℚ] (hS : S.PosDef) {φ}
    (hφ : IsIsometry S X S' X' φ) : (X ≤ sharp S X ↔ X' ≤ sharp S' X') ∧ Nonempty (Disc S X ≃+ Disc S' X') := by
  obtain ⟨ψ, e, e'⟩ := hφ.exists_inv hS
  have hφ' := hφ.sharp hS
  have inj : Function.Injective (φ.mulVecLin.restrictScalars ℤ) := fun x y h => by
    simpa [e] using congrArg (ψ *ᵥ ·) h
  refine ⟨by rw [← hφ'.onto, ← hφ.onto, act, act, Submodule.map_le_map_iff_of_injective inj], ⟨?_⟩⟩
  refine (Submodule.Quotient.equiv _ _
    ((Submodule.equivMapOfInjective _ inj _).trans (.ofEq _ _ hφ'.onto)) (le_antisymm ?_ fun y hy => ?_)).toAddEquiv
  · rintro _ ⟨x, hx, rfl⟩
    exact hφ.mulVec_mem hx
  · exact ⟨⟨_, (hφ'.inv e e').mulVec_mem y.2⟩, (hφ.inv e e').mulVec_mem hy, Subtype.ext (by
      change φ *ᵥ ψ *ᵥ y.1 = _; simp [e'])⟩

/-- For even `l` the lattice `X` of Corollary 41.6 has `X^♯/X ≅ 𝔽₂^(n/2)`. -/
theorem disc_even (hl : 2 ≤ l) (he : Even l) : Nonempty (Disc (form l) (lat l) ≃+ (Fin (2 ^ l / 2) → ZMod 2)) := by
  have hc := card_disc (form l) (lat l)
  have dual := ((cor_bw hl).even he).1
  rw [← dual, bw_parts.index (by omega)] at hc
  have : Finite (Disc (form l) (lat l)) := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
  let _ : Module (ZMod 2) (Disc (form l) (lat l)) := AddCommGroup.zmodModule fun x => by
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact bw_parts.two_smul_le (by
      simpa [two_smul] using Submodule.smul_mem_pointwise_smul y (2 : ℤ) _ (dual ▸ hy))
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at hc
  exact ⟨(LinearEquiv.ofFinrankEq (R := ZMod 2) _ _ (by simpa using hc)).toAddEquiv⟩

/-- `X` with the form `S` is isometric to a Barnes-Wall lattice of rank `2^l` with a positive multiple of the standard
form. -/
@[expose] def IsBW {ι : Type} [Fintype ι] (l : ℕ) (S : Matrix ι ι ℚ) (X : Submodule ℤ (ι → ℚ)) : Prop :=
  ∃ c : ℚ, 0 < c ∧ ∃ Λ ∈ ({lat l, lat' l} : Set _), ∃ φ, IsIsometry (c • 1) Λ S X φ

/-- The order of the discriminant group determines the scaling. -/
private theorem eq_one_of_card_disc {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : Matrix ι ι ℚ}
    {X : Submodule ℤ (ι → ℚ)} [X.IsLattice ℚ] (hS : S.PosDef) {c : ℚ} (hc : 0 < c) (h₁ : X ≤ sharp S X)
    (h₂ : X ≤ sharp (c • S) X) (h : Nat.card (Disc (c • S) X) = Nat.card (Disc S X)) : c = 1 := by
  obtain ⟨e, he⟩ := exists_isBasis (L := X) rfl
  have scaled : gramOn (c • S).bilin e = c • gramOn S.bilin e := by ext; simp
  have det := Eight.det_gram (hS.smul hc) h₂ he
  have same : Eight.discr (c • S) X = Eight.discr S X :=
    (Eight.relIndex_eq_discr (hS.smul hc) h₂).symm.trans (h.trans (Eight.relIndex_eq_discr hS h₁))
  rw [scaled, det_smul, Eight.det_gram hS h₁ he, same,
    mul_eq_right₀ (Nat.cast_pos.2 (Eight.discr_pos hS)).ne'] at det
  exact (pow_eq_one_iff_of_nonneg hc.le (by simp)).1 det

theorem absIrr_map_conj {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    {G : Subgroup (GL ι ℚ)} (hG : AbsIrr G) {φ : Matrix ι' ι ℚ} {ψ : Matrix ι ι' ℚ} (e : ψ * φ = 1) (e' : φ * ψ = 1) :
    AbsIrr (G.map (conj φ ψ e e').toMonoidHom) := by
  let f : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι' ι' ℚ := (mulLinearMap ℚ).flip ψ ∘ₗ mulLinearMap ℚ φ
  have onto : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 fun Y =>
    ⟨ψ * Y * φ, by simp [f, Matrix.mul_assoc, e', ← Matrix.mul_assoc φ ψ]⟩
  constructor
  · obtain ⟨i⟩ := hG.pos
    by_contra! h
    simpa [mul_apply] using congrFun₂ e i i
  · rw [← onto, ← Submodule.map_top, ← hG.span, Submodule.map_span, Subgroup.coe_map, Set.image_image, Set.image_image]
    rfl

/-- Every Barnes-Wall lattice is isometric to `L_l` with a positive multiple of the form. -/
private theorem IsBW.exists_lat {ι : Type} [Fintype ι] {S : Matrix ι ι ℚ} {X : Submodule ℤ (ι → ℚ)} (h : IsBW l S X)
    (hl : 1 ≤ l) : ∃ c : ℚ, 0 < c ∧ ∃ φ, IsIsometry (c • form l) (lat l) S X φ := by
  obtain ⟨c, hc, Λ, rfl | rfl, φ, hφ⟩ := h
  · exact ⟨c * 2 ^ ((l + 1) / 2), by positivity, φ, by simpa [form, smul_smul] using hφ⟩
  · have h := isIsometry_half hl
    refine ⟨c * 2 ^ ((l + 1) / 2) / 2, by positivity, _, hφ.mul ⟨?_, h.onto⟩⟩
    rw [← h.form, ← Matrix.smul_mul, ← Matrix.mul_smul, form, smul_smul, smul_smul]
    congr 3; field_simp

/-- For even `l` every Barnes-Wall lattice can be scaled as in Theorem 31.7 (c). -/
theorem IsBW.exists_scale {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℚ} {X : Submodule ℤ (ι → ℚ)}
    [X.IsLattice ℚ] (h : IsBW l S X) (hl : 2 ≤ l) (he : Even l) :
    ∃ c : ℚ, 0 < c ∧ X ≤ sharp (c • S) X ∧ Nonempty (Disc (c • S) X ≃+ (Fin (2 ^ l / 2) → ZMod 2)) := by
  obtain ⟨c, hc, φ, hφ⟩ := h.exists_lat (by omega)
  have scaled : IsIsometry (form l) (lat l) (c⁻¹ • S) X φ := inv_smul_smul₀ hc.ne' (form l) ▸ hφ.smul c⁻¹
  obtain ⟨integral, ⟨d⟩⟩ := disc_equiv posDef_form scaled
  obtain ⟨d'⟩ := disc_even hl he
  exact ⟨c⁻¹, inv_pos.2 hc, integral.1 sharp_lat.1, ⟨d.symm.trans d'⟩⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℚ} {X : Submodule ℤ (ι → ℚ)} [X.IsLattice ℚ] {j : ℕ}
  (hj : 1 ≤ j) (h : IsBW (2 * j) S X) (hX : X ≤ sharp S X) (hd : Nonempty (Disc S X ≃+ (Fin (4 ^ j / 2) → ZMod 2)))
include hj h hX hd

/-- The lattices in Theorem 31.7 (c) are isometric to the lattice `X` of Corollary 41.6. -/
theorem IsBW.exists_isometry : ∃ φ, IsIsometry (form (2 * j)) (lat (2 * j)) S X φ := by
  obtain ⟨c, hc, φ, hφ⟩ := h.exists_lat (by omega)
  obtain ⟨e, ⟨d₀⟩⟩ := disc_equiv ((posDef_form (l := 2 * j)).smul hc) hφ
  obtain ⟨d⟩ := hd
  obtain ⟨d'⟩ := disc_even (l := 2 * j) (by omega) (even_two_mul j)
  obtain rfl : c = 1 := eq_one_of_card_disc posDef_form hc sharp_lat.1 (e.2 hX) <| by
    rw [Nat.card_congr (d₀.trans d).toEquiv, Nat.card_congr d'.toEquiv, pow_mul]; rfl
  exact ⟨φ, one_smul ℚ (form _) ▸ hφ⟩

/-- Part (c) of Theorem 31.7: the elements of `O^♯(X)` span `End X_ℚ` for the Barnes-Wall lattices of rank
`n = 4^j ≥ 4`, scaled so that `X` is integral and `X^♯/X ≅ 𝔽₂^(n/2)`. -/
theorem absIrr_Osh : AbsIrr (Osh S X) := by
  obtain ⟨φ, hφ⟩ := h.exists_isometry hj hX hd
  obtain ⟨ψ, e, e'⟩ := hφ.exists_inv posDef_form
  rw [Osh, ← map_conj_Tw (hφ.sharp posDef_form) hφ.onto e e']
  refine absIrr_map_conj ?_ e e'
  have group := cor_bw (l := 2 * j) (by omega)
  exact (group.even (even_two_mul j)).1 ▸ group.irr

/-- These lattices are `2`-modular. -/
theorem two_modular : ∃ φ, IsIsometry S X ((2 : ℚ) • S) (sharp S X) φ := by
  obtain ⟨φ, hφ⟩ := h.exists_isometry hj hX hd
  obtain ⟨ψ, e, e'⟩ := hφ.exists_inv posDef_form
  have h' : IsIsometry ((2 : ℚ) • form _) (lat' _) ((2 : ℚ) • S) (sharp S X) φ :=
    ((cor_bw (l := 2 * j) (by omega)).even (even_two_mul j)).1 ▸ (hφ.sharp posDef_form).smul 2
  exact ⟨_, (h'.mul (isIsometry_half (by omega))).mul (hφ.inv e e')⟩

end

/-- PAPER. After Theorem 31.7: the Barnes-Wall lattices of rank `2 · 4^j` are unimodular in a suitable scaling. -/
theorem unimodular (ho : Odd l) : sharp (form l) (lat l) = lat l ∧ sharp ((2 : ℚ) • form l) (lat' l) = lat' l := by
  have h : sharp (form l) (lat l) = lat l := by rw [sharp_lat.2, ite_eq_right (Nat.not_even_iff_odd.2 ho)]
  have hφ := isIsometry_half ho.pos
  exact ⟨h, by rw [← (hφ.sharp posDef_form).onto, h, hφ.onto]⟩

/-- PAPER. After Theorem 31.7, "such as `E₈`": `L₃` is an even unimodular lattice of rank `8`. -/
theorem even_unimodular_three : Fintype.card (Idx 3) = 8 ∧ sharp (form 3) (lat 3) = lat 3 ∧
    ∀ x ∈ lat 3, ∃ n : ℤ, quad (form 3) x = 2 * n := by
  refine ⟨by simp, (unimodular (by decide)).1, fun x hx => ?_⟩
  have e := isBasis_lat (l := 3).spannedLattice_eq
  replace hx := e.ge hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨s, rfl⟩ := h
    refine ⟨1 + wt s % 2, ?_⟩
    revert s
    decide +kernel
  | zero => exact ⟨0, by simp [quad]⟩
  | add x y hx hy h h' =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := h'
    obtain ⟨c, hc⟩ := mem_sharp.1 (sharp_lat.1 (e.le hx)) y (e.le hy)
    exact ⟨a + c + b, by rw [quad_add posDef_form.isSymm, ha, hb, hc]; push_cast; ring⟩
  | smul c x _ h =>
    obtain ⟨a, ha⟩ := h
    exact ⟨c ^ 2 * a, by rw [← Int.cast_smul_eq_zsmul ℚ, quad_smul_vec, ha]; push_cast; ring⟩

end QL.BW
