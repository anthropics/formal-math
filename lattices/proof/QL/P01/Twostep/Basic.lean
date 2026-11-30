/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Pair.Basic
public import QLStatement.P01.PartFive

/-! # The groups `P(L, X)` and `O^♯(X)` (Definition 31.6, Section 41.1) -/

public section

namespace QL.Pair

open Matrix
open scoped Pointwise

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {S : Matrix ι ι ℚ} {S' : Matrix ι' ι' ℚ} {L X : Submodule ℤ (ι → ℚ)}
  {L' X' : Submodule ℤ (ι' → ℚ)} {φ : Matrix ι' ι ℚ}

theorem nn_le_nn_smul (c : ℤ) (L N : Submodule ℤ (ι → ℚ)) : nn L N ≤ nn (c • L) (c • N) := by
  rintro Y hY _ ⟨y, hy, rfl⟩
  exact ⟨_, hY y hy, (mulVec_smul Y c y).symm⟩

theorem IsIsometry.smul (hφ : IsIsometry S L S' L' φ) (c : ℚ) : IsIsometry (c • S) L (c • S') L' φ :=
  ⟨by rw [Matrix.mul_smul, Matrix.smul_mul, hφ.form], hφ.onto⟩

theorem conj_mul [DecidableEq ι] {ψ : Matrix ι ι' ℚ} (e : ψ * φ = 1) (A B : Matrix ι ι ℚ) :
    φ * A * ψ * (φ * B * ψ) = φ * (A * B) * ψ := by
  simp [Matrix.mul_assoc, ← Matrix.mul_assoc ψ, e]

variable [DecidableEq ι] [DecidableEq ι'] {G : Subgroup (GL ι ℚ)} {h : GL ι ℚ}

/-- A map that is self-adjoint, maps `L` into itself and is its own inverse is an isometry of `L`. -/
theorem isIsometry_of_sq {g : Matrix ι ι ℚ} (h : gᵀ * S = S * g) (h2 : g * g = 1) (hL : act g L ≤ L) :
    IsIsometry S L S L g :=
  ⟨by rw [h, Matrix.mul_assoc, h2, Matrix.mul_one], le_antisymm hL fun y hy =>
    ⟨g *ᵥ y, hL (mulVec_mem_act hy), by simp [h2]⟩⟩

theorem mem_Tw (hXL : X ≤ L) :
    h ∈ Tw S L X ↔ h ∈ Orth S L ∧ act (h.val - 1) L ≤ X ∧ act (h.val - 1) X ≤ (2 : ℤ) • L := by
  rw [← mem_nn_iff_act, ← mem_nn_iff_act]
  exact and_congr_right fun _ => and_congr_right fun _ => by rw [inf_eq_left.2 hXL]

/-- PAPER. In Definition 31.6: `P(L, X)` consists of the isometries of `L` that map `X` onto itself and act trivially on
`L/X` and on `X/(X ∩ 2L)`. -/
theorem mem_Tw_iff_trivial (hXL : X ≤ L) : h ∈ Tw S L X ↔ IsIsometry S L S L h.val ∧ act h.val X = X ∧
    (∀ y ∈ L, h.val *ᵥ y - y ∈ X) ∧ ∀ x ∈ X, h.val *ᵥ x - x ∈ X ⊓ (2 : ℤ) • L := by
  have key {h : GL ι ℚ} (hh : h ∈ Tw S L X) {x} (hx : x ∈ X) : h.val *ᵥ x ∈ X := by
    simpa [sub_mulVec] using X.add_mem (hh.2.1 x (hXL hx)) hx
  refine ⟨fun hh => ⟨hh.1, le_antisymm (act_le_iff.2 fun _ => key hh) fun x hx => ⟨_, key (inv_mem hh) hx, by simp⟩,
    fun y hy => ?_, fun x hx => ⟨?_, ?_⟩⟩, fun ⟨iso, _, onL, onX⟩ => ⟨iso, fun y hy => ?_, fun x hx => ?_⟩⟩
  · simpa [sub_mulVec] using hh.2.1 y hy
  · simpa [sub_mulVec] using hh.2.1 x (hXL hx)
  · exact by simpa only [sub_mulVec, one_mulVec, SetLike.mem_coe] using hh.2.2 x ⟨hx, hXL hx⟩
  · simpa [sub_mulVec] using onL y hy
  · simpa only [sub_mulVec, one_mulVec, SetLike.mem_coe] using (onX x hx.1).2

/-- PAPER. After Definition 31.6: `O^♯(X)` is contained in the kernel of the action of `O(X)` on `X^♯/X`. -/
theorem isIsometry_of_mem_Osh (hX : X ≤ sharp S X) (hh : h ∈ Osh S X) :
    IsIsometry S X S X h.val ∧ ∀ y ∈ sharp S X, h.val *ᵥ y - y ∈ X :=
  have ⟨iso, onto, trivial, _⟩ := (mem_Tw_iff_trivial hX).1 hh
  ⟨⟨iso.form, onto⟩, trivial⟩

/-- PAPER. After Definition 31.6: for a unimodular lattice `O^♯(X)` is the principal congruence subgroup of level `2` of
`O(X)`. -/
theorem mem_Osh_of_unimodular (hX : sharp S X = X) :
    h ∈ Osh S X ↔ IsIsometry S X S X h.val ∧ ∀ x ∈ X, h.val *ᵥ x - x ∈ (2 : ℤ) • X := by
  rw [Osh, hX, mem_Tw_iff_trivial le_rfl]
  exact and_congr_right fun iso => ⟨fun ⟨_, _, even⟩ x hx => (even x hx).2, fun even =>
    have mem x hx := Submodule.smul_le_self_of_tower (2 : ℤ) X (even x hx)
    ⟨iso.onto, mem, fun x hx => ⟨mem x hx, even x hx⟩⟩⟩

/-- PAPER. After Definition 31.6: for a unimodular lattice the kernel of the action on `X^♯/X` is `O(X)`. -/
theorem sub_mem_of_unimodular (hX : sharp S X = X) (hh : IsIsometry S X S X h.val) :
    ∀ y ∈ sharp S X, h.val *ᵥ y - y ∈ X :=
  fun _ hy => sub_mem (hh.mulVec_mem (hX.le hy)) (hX.le hy)

/-- PAPER. After Definition 31.6: `O^♯(X)` need not be equal to this kernel: the swap of the coordinates of the
unimodular lattice `ℤ²`. -/
theorem exists_notMem_Osh : sharp 1 ℤ^2 = integerVectors _ ∧
    ∃ h : GL (Fin 2) ℚ, IsIsometry 1 (integerVectors _) 1 (integerVectors _) h.val ∧ h ∉ Osh 1 (integerVectors _) := by
  have e : sharp 1 ℤ^2 = integerVectors _ := by rw [sharp_std .one, inv_one, act_one]
  have sq : (!![0, 1; 1, 0] : Matrix _ _ ℚ) * !![0, 1; 1, 0] = 1 := by simp [one_fin_two]
  have le : act !![0, 1; 1, 0] ℤ^2 ≤ integerVectors _ := act_le_iff.2 fun y hy i => by
    fin_cases i
    exacts [by simpa [mulVec, dotProduct] using hy 1, by simpa [mulVec, dotProduct] using hy 0]
  refine ⟨e, ⟨_, _, sq, sq⟩, isIsometry_of_sq (by ext i j; fin_cases i <;> fin_cases j <;> simp) sq le, fun mem => ?_⟩
  obtain ⟨x, hx, ex⟩ := ((mem_Osh_of_unimodular e).1 mem).2 _ (single_mem_integerVectors 1)
  obtain ⟨n, hn⟩ := hx 0
  have : (2 * n : ℚ) = 1 := by simpa [hn] using congrFun ex 0
  norm_cast at this
  omega

/-- PAPER. After Definition 41.1: only the scalars commute with all elements of a group that acts absolutely
irreducibly. -/
theorem AbsIrr.eq_smul_one (hG : AbsIrr G) {Y : Matrix ι ι ℚ} (hY : ∀ g ∈ G, g.val * Y = Y * g.val) :
    ∃ c : ℚ, Y = c • 1 := by
  have all : ⊤ ≤ (Subalgebra.centralizer ℚ {Y}).toSubmodule :=
    hG.span.ge.trans (Submodule.span_le.2 (Set.forall_mem_image.2 fun g hg _ e => e ▸ (hY g hg).symm))
  obtain ⟨c, rfl⟩ := mem_range_scalar_of_commute_single (M := Y) fun _ _ _ => (all trivial Y rfl).symm
  exact ⟨c, by rw [scalar_apply, smul_one_eq_diagonal]⟩

/-- A set of matrices that spans all matrices leaves no subspace invariant but `0` and the whole space. -/
theorem eq_bot_or_top_of_span {K : Type} [Field K] {s : Set (Matrix ι ι K)} (hs : Submodule.span K s = ⊤)
    {W : Submodule K (ι → K)} (hW : ∀ g ∈ s, ∀ w ∈ W, g *ᵥ w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  refine or_iff_not_imp_left.2 fun h => top_le_iff.1 fun v _ => ?_
  obtain ⟨w, hw, h0⟩ := W.ne_bot_iff.1 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  have all : ⊤ ≤ W.comap ((mulVecBilin K K).flip w) := hs.ge.trans (Submodule.span_le.2 fun g hg => hW g hg w hw)
  simpa [vecMulVec_mulVec, show w i ≠ 0 from hi] using all (x := vecMulVec v (Pi.single i (w i)⁻¹)) trivial

/-- A group that acts absolutely irreducibly leaves no subspace invariant but `0` and `V`. -/
theorem AbsIrr.eq_bot_or_top (hG : AbsIrr G) {W : Submodule ℚ (ι → ℚ)} (hW : ∀ g ∈ G, ∀ w ∈ W, g.val *ᵥ w ∈ W) :
    W = ⊥ ∨ W = ⊤ :=
  eq_bot_or_top_of_span hG.span (by rintro _ ⟨g, hg, rfl⟩; exact hW g hg)

/-- Conjugation by a map `φ` with the inverse `ψ`. -/
@[expose] def conj (φ : Matrix ι' ι ℚ) (ψ : Matrix ι ι' ℚ) (e : ψ * φ = 1) (e' : φ * ψ = 1) : GL ι ℚ ≃* GL ι' ℚ where
  toFun g := ⟨φ * g.val * ψ, φ * g.inv * ψ, by rw [conj_mul e, g.val_inv, Matrix.mul_one, e'],
    by rw [conj_mul e, g.inv_val, Matrix.mul_one, e']⟩
  invFun g := ⟨ψ * g.val * φ, ψ * g.inv * φ, by rw [conj_mul e', g.val_inv, Matrix.mul_one, e],
    by rw [conj_mul e', g.inv_val, Matrix.mul_one, e]⟩
  left_inv g := Units.ext (by simp [Matrix.mul_assoc, e, ← Matrix.mul_assoc ψ])
  right_inv g := Units.ext (by simp [Matrix.mul_assoc, e', ← Matrix.mul_assoc φ])
  map_mul' g g' := Units.ext (conj_mul e _ _).symm

theorem conj_mem_Tw (hφ : IsIsometry S L S' L' φ) (hX : act φ X = X') {ψ : Matrix ι ι' ℚ}
    (e : ψ * φ = 1) (e' : φ * ψ = 1) (hh : h ∈ Tw S L X) : conj φ ψ e e' h ∈ Tw S' L' X' := by
  have hψ := hφ.inv e e'
  have hX' {x} (hx : x ∈ X') : ψ *ᵥ x ∈ X := by
    obtain ⟨z, hz, rfl⟩ := mem_act.1 (hX.ge hx)
    simpa [e] using hz
  have moved (y) : ((conj φ ψ e e' h).val - 1) *ᵥ y = φ *ᵥ (h.val - 1) *ᵥ ψ *ᵥ y := by
    simp [conj, Matrix.mul_sub, Matrix.sub_mul, e', Matrix.mul_assoc]
  refine ⟨(hφ.mul hh.1).mul hψ, fun y hy => moved y ▸ hX.le (mulVec_mem_act (hh.2.1 _ (hψ.mulVec_mem hy))),
    fun y hy => ?_⟩
  obtain ⟨z, hz, ez⟩ := hh.2.2 _ ⟨hX' hy.1, hψ.mulVec_mem hy.2⟩
  exact ⟨_, hφ.mulVec_mem hz, by rw [moved, ← ez]; exact (mulVec_smul φ (2 : ℤ) z).symm⟩

/-- `φ P(L, X) φ⁻¹ = P(L', X')` for an isometry `φ : L → L'` with `φ X = X'`. -/
theorem map_conj_Tw (hφ : IsIsometry S L S' L' φ) (hX : act φ X = X') {ψ : Matrix ι ι' ℚ}
    (e : ψ * φ = 1) (e' : φ * ψ = 1) :
    (Tw S L X).map (conj φ ψ e e').toMonoidHom = Tw S' L' X' := by
  refine le_antisymm (by rintro _ ⟨h, hh, rfl⟩; exact conj_mem_Tw hφ hX e e' hh) fun h hh => ?_
  exact ⟨_, conj_mem_Tw (hφ.inv e e') (by rw [← hX, ← act_mul, e, act_one]) e' e hh,
    (conj φ ψ e e').apply_symm_apply h⟩

/-- PAPER. Part (c) of Proposition 41.2; `ψ` is `φ⁻¹`. -/
theorem schur (hG : AbsIrr (Tw S L X)) {κ : Type} {g : κ → GL ι ℚ}
    (hg : Subgroup.closure (insert (-1) (Set.range g)) = Tw S L X) (hφ : IsIsometry S L S' L' φ) (hX : act φ X = X')
    {ψ : Matrix ι ι' ℚ} (e : ψ * φ = 1) (e' : φ * ψ = 1) : (∀ i, ∃ h ∈ Tw S' L' X', h.val = φ * (g i).val * ψ) ∧
      ∀ T : Matrix ι' ι ℚ, (∀ i, T * (g i).val = φ * (g i).val * ψ * T) ↔ ∃ c : ℚ, T = c • φ := by
  refine ⟨fun i => ⟨_, conj_mem_Tw hφ hX e e' (hg.le (Subgroup.subset_closure (.inr ⟨i, rfl⟩))), rfl⟩,
    fun T => ⟨fun hT => ?_, ?_⟩⟩
  · obtain ⟨c, hc⟩ := hG.eq_smul_one (Y := ψ * T) fun k hk => by
      change Commute k.val (ψ * T)
      induction hg.ge hk using Subgroup.closure_induction with
      | mem _ h =>
        obtain rfl | ⟨i, rfl⟩ := h
        · exact .neg_one_left _
        · simp [Commute, SemiconjBy, Matrix.mul_assoc, hT, ← Matrix.mul_assoc ψ, e]
      | one => exact .one_left _
      | mul a b ha hb h h' => exact (h (hg.le ha)).mul_left (h' (hg.le hb))
      | inv a ha h => exact (h (hg.le ha)).units_inv_left
    exact ⟨c, by simpa [← Matrix.mul_assoc, e'] using congrArg (φ * ·) hc⟩
  · rintro ⟨c, rfl⟩ i
    simp [Matrix.mul_assoc, e]

end QL.Pair
