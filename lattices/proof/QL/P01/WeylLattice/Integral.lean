/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.WeylLattice.Products
import QL.P01.Weyl.Dim
import QL.P01.Weyl.Decomp
public import QL.P01.WeylLattice.Basic
import QL.P01.Weyl.Tab
import QL.NumberField.Ideal.Basic
import QL.NumberField.Place.Span

/-! # Natural maps keep the lattices; the filtration of `B = 𝒯(U) ∩ X(E)`; the norms of its maps (Section 20.2) -/

public section

namespace QL

open Matrix NumberField

variable {E : Type} [Field E] {δ : ℕ} {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ] [NumberField E] {𝕜 : Type} [RCLike 𝕜] {U : HermitianLattice E (Fin δ) 𝕜} {ρ : Rep δ ι}
  {ρ' : Rep δ κ} {ν ν' : Shape δ}

section Modules

variable {T : Submodule (𝓞 E) (ι → E)}

/-- PAPER. After Definition 20.4: the formulas of an elementary natural map define an `𝓞`-linear map between the
corresponding tensor products of exterior powers of `U`. -/
theorem IsElementary.mapsTo {U : HermitianLattice E (Fin δ) 𝕜} [U.Full] {d : ι → ℕ} {d' : κ → ℕ}
    {A : Matrix (Word δ d') (Word δ d) ℤ} (h : IsElementary δ d d' A) :
    (U.word d).MapsTo (A.map Int.cast) (U.word d') := fun _ =>
  (h.isEquivariant E).mulVec_mem (carries_word d) (carries_word d')

/-- PAPER. After Definition 20.4: the projections `pr_ν` need not preserve the lattices. For `ν = 2 ω_1` an integral
`pr_ν` would be the identity, of trace `4 > dim V_ν`. -/
theorem exists_not_mapsTo_pr (E : Type) [Field E] [NumberField E] :
    ∃ (ν : Shape 2) (U : HermitianLattice E (Fin 2)), U.Full ∧
    ¬(U.word ν.len).MapsTo ((pr ν).map Rat.cast) (U.word ν.len) := by
  let ν := 2 • Shape.ω 2 1
  refine ⟨ν, .free .std, inferInstance, fun h => ?_⟩
  have integral_iff {x : Tab ν → E} :
      x ∈ ((HermitianLattice.free (.std : Metric E _)).word ν.len).carrierModule ↔ ∀ A, IsIntegral ℤ (x A) := by
    change x ∈ wordMod _ (fun _ => directSumOfIdeals _) ↔ _
    simp [wordMod_idealPi, mem_directSumOfIdeals, idealPow, isIntegral_iff_mem_one]
  have integer (A B) : ∃ z : ℤ, pr ν A B = z := by
    have := integral_iff.1 (h (Pi.single B 1) (integral_iff.2 fun A => by
      rw [Pi.single_apply]
      split_ifs
      exacts [isIntegral_one, isIntegral_zero])) A
    rw [mulVec_single_one, col_apply, map_apply, ← eq_ratCast (algebraMap ℚ E),
      isIntegral_algebraMap_iff, IsIntegrallyClosed.isIntegral_iff] at this
    exact this.imp fun _ => Eq.symm
  have diagonal (A B) (hB : B ≠ A) : pr ν A B = 0 := by
    have e := congrFun₂ (pr_mul_self ν) A A
    nth_rw 2 [← pr_transpose] at e
    obtain ⟨z, hz⟩ := integer A A
    have := Finset.add_le_sum (f := fun C => pr ν A C * pr ν A C) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ A)
      (Finset.mem_univ B) hB.symm
    rw [show ∑ C, pr ν A C * pr ν A C = _ from e, hz] at this
    have le_sq : (z : ℚ) ≤ z * z := by exact_mod_cast Int.le_self_sq z |>.trans_eq (sq z)
    exact mul_self_eq_zero.1 (le_antisymm (by linarith) (mul_self_nonneg _))
  have ones (A) : pr ν A A = 1 := by
    have e := congrFun (projOf_mulVec (wordVal_mem_VW (d := ν.len) (of fun _ _ => (1 : ℚ)))) A
    have hx (B : Tab ν) : wordVal ν.len (of fun _ _ => (1 : ℚ)) B = 1 := Finset.prod_eq_one fun i _ => by
      have : Subsingleton (Fin (ν.len i)) := Fin.subsingleton_iff_le_one.2 (Shape.len_smul_ω one_le_two i).le
      exact det_eq_elem_of_subsingleton _ ⟨0, ν.len_pos i⟩
    simpa [mulVec, dotProduct, hx, Fintype.sum_eq_single A (diagonal A), ← pr.eq_1] using e
  have e := trace_projOf (V ν ℚ)
  have dim_le : dimV ν ≤ 3 := dimV_smul_ω_le 2 1
  have card_eq : Fintype.card (Tab ν) = 4 := by
    have hc : ν.cols = 2 := (Shape.cols_smul _ _).trans (by rw [Shape.cols_ω one_pos one_le_two])
    rw [Fintype.card_pi]
    simp only [← Nat.card_eq_fintype_card, Set.powersetCard.card,
      show ∀ i, ν.len i = 1 from Shape.len_smul_ω one_le_two]
    simp [hc]
  simp only [trace, diag_apply, ← pr.eq_1, ones, Finset.sum_const, Finset.card_univ, card_eq, ← dimV.eq_1] at e
  have : 4 = dimV ν := by exact_mod_cast (show (4 : ℚ) = dimV ν by simpa using e)
  omega

/-- PAPER. After Definition 20.5: `𝒯(U)` for `𝒯 = 𝒯' ⊗ 𝒯''` is `𝒯'(U) ⊗ 𝒯''(U)`. -/
theorem mem_word_sum_iff [U.Full] (d : ι → ℕ) (d' : κ → ℕ) (x : Word δ d × Word δ d' → E) :
    x ∘ Word.sumEquiv d d' ∈ (U.word (Sum.elim d d')).carrierModule ↔
      x ∈ ((U.word d).tensor (U.word d')).carrierModule :=
  (((carries_word d).kron (carries_word d')).mem_iff reindex_sumEquiv x).symm

/-- PAPER. After Definition 20.5: `𝒯(U)` for `𝒯 = ⨂_j 𝒯_(μ j)` is the tensor product of the lattices `𝒯_(μ j)(U)`. -/
theorem mem_word_sigma_iff [U.Full] {J : Type} [Fintype J] [DecidableEq J] (μ : J → Shape δ)
    (x : (∀ j, Tab (μ j)) → E) :
    x ∘ Word.sigmaEquiv (fun j => (μ j).len) ∈ (U.word fun p : Σ j, Fin (μ j).cols => (μ p.1).len p.2).carrierModule ↔
      x ∈ tensorSpanOfFamily fun j => (U.word (μ j).len).carrierModule :=
  ((Rep.Carries.pi fun j => carries_word (μ j).len).mem_iff (reindex_sigmaEquiv _) x).symm

/-! ### The filtration of `B` -/

variable {𝒜 : Type} [LinearOrder 𝒜] {lam : 𝒜 → Shape δ} {X : Submodule ℚ (ι → ℚ)}
  {R : ∀ α, Matrix (Tab (lam α)) ι ℚ} {π : ∀ α, Matrix (Tab (lam α)) ι ℤ}

omit [Fintype ι] [DecidableEq ι] [NumberField E] in
theorem mem_modIn {x : ι → E} : x ∈ modIn T X ↔ x ∈ T ∧ x ∈ extQ E X := Iff.rfl

omit [DecidableEq ι] in
theorem mem_modLE {α : 𝒜} {x : ι → E} :
    x ∈ modLE T X R α ↔ x ∈ modIn T X ∧ ∀ α' > α, (R α').map Rat.cast *ᵥ x = 0 := by
  rw [mem_modIn, extQ_filLE, mem_filLE]
  exact and_congr_right fun h => and_iff_right h.2

omit [DecidableEq ι] in
theorem mem_modLT {α : 𝒜} {x : ι → E} :
    x ∈ modLT T X R α ↔ x ∈ modIn T X ∧ ∀ α' ≥ α, (R α').map Rat.cast *ᵥ x = 0 := by
  rw [mem_modIn, extQ_filLT, filLT, Submodule.mem_inf, mem_filLE]
  refine and_congr_right fun h => ⟨fun h' α' hα => ?_, fun h' => ⟨⟨h.2, fun α' hα => h' α' hα.le⟩, h' α le_rfl⟩⟩
  obtain rfl | hα := hα.eq_or_lt
  exacts [h'.2, h'.1.2 α' hα]

omit [DecidableEq ι] in
theorem modLE_mono : Monotone (modLE T X R) := fun _ _ h _ hx =>
  mem_modLE.2 ⟨hx.1, fun β hβ => (mem_modLE.1 hx).2 β (h.trans_lt hβ)⟩

omit [DecidableEq ι] in
theorem modLE_of_isTop {α : 𝒜} (h : IsTop α) : modLE T X R α = modIn T X :=
  Submodule.ext fun _ => mem_modLE.trans (and_iff_left fun β hβ => (hβ.not_ge (h β)).elim)

omit [DecidableEq ι] in
theorem modLT_eq_modLE {α α' : 𝒜} (h : α' ⋖ α) : modLT T X R α = modLE T X R α' := by
  ext
  simp only [mem_modLT, mem_modLE, ge_iff_le, gt_iff_lt,
    fun β => (⟨h.lt.trans_le, h.ge_of_gt⟩ : α ≤ β ↔ α' < β)]

namespace IsWeylFil

variable {d : τ → ℕ} {e : Word δ d ≃ ι} (h : IsWeylFil ρ e X lam R π)

include h in
theorem modLT_of_isBot {α : 𝒜} (hα : IsBot α) : modLT T X R α = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hx => h.eq_zero hx.1.2 fun β => (mem_modLT.1 hx).2 β (hα β)

/-- PAPER. Equation 20.3: `R_α` maps `B_(≤ α)` to `L_λ(α)(U)`, with kernel `B_(< α)`. The module `T` is `𝒯(U)`. -/
theorem integral [U.Full] (h : IsWeylFil ρ e X lam R π) (hT : ∀ x, x ∈ T ↔ x ∘ e ∈ (U.word d).carrierModule) (α : 𝒜)
    {x : ι → E} (hx : x ∈ modLE T X R α) :
    (R α).map Rat.cast *ᵥ x ∈ (weylLattice (lam α) U).carrierModule ∧
      ((R α).map Rat.cast *ᵥ x = 0 ↔ x ∈ modLT T X R α) := by
  refine ⟨⟨?_, extQ_VW.le (Hom.mulVec_mem (h.hom α) x)⟩, ?_⟩
  · have natural := (h.elementary α).mapsTo _ ((hT x).1 hx.1.1)
    rw [← submatrix_map, submatrix_mulVec_equiv, Function.comp_assoc, e.self_comp_symm] at natural
    exact h.agree_ext α (extQ_filLE (F := E) X R α ▸ hx.2) ▸ natural
  · rw [mem_modIn, extQ_filLT, filLT, ← extQ_filLE]
    exact ⟨fun h0 => ⟨hx.1, hx.2, h0⟩, fun h0 => h0.2.2⟩

/-- After (20.3): `R_α` maps `B_(≤ α)` onto a submodule of finite index of `L_λ(α)(U)`. -/
theorem relIndex_ne_zero [U.Full] (h : IsWeylFil ρ e X lam R π) (hT : ∀ x, x ∈ T ↔ x ∘ e ∈ (U.word d).carrierModule)
    (α : 𝒜) :
    (imageUnder ((R α).map Rat.cast) (modLE T X R α)).toAddSubgroup.relIndex
      (weylLattice (lam α) U).carrierModule.toAddSubgroup ≠
      0 := by
  have le : imageUnder ((R α).map Rat.cast) (modLE T X R α) ≤ (weylLattice (lam α) U).carrierModule :=
    fun _ ⟨_, hx, e⟩ => e ▸ (h.integral hT α hx).1
  refine (relIndex_ne_zero_iff (weylLattice (lam α) U).finitelyGenerated le).2
    ((moduleRank_mono le).antisymm (Submodule.finrank_mono (Submodule.span_le.2 fun y hy => ?_)))
  obtain ⟨x, hx, rfl⟩ := (h.map_filLE α).ge hy.2
  obtain ⟨n, hn, hx'⟩ := exists_nsmul_mem (X := T) (x := x) (((carries_word d).reindex h.reindex hT).span_eq.ge trivial)
  have hx'' := Submodule.smul_mem _ (n : E) hx
  refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hn : (n : E) ≠ 0)).1 (Submodule.subset_span
    ⟨_, ⟨⟨hx', extQ_mono inf_le_left hx''⟩, hx''⟩, mulVec_smul ..⟩)

/-- PAPER. After (20.3): the `B_(≤ α)` form a filtration of `B` (from `B_(< α) = 0` for the least `α` to `B`; `B_(< α)`
is the preceding term), whose successive quotients are isomorphic to submodules of finite index of the `L_λ(α)(U)`. -/
theorem filtration [U.Full] (h : IsWeylFil ρ e X lam R π) (hT : ∀ x, x ∈ T ↔ x ∘ e ∈ (U.word d).carrierModule) :
    Monotone (modLE T X R) ∧ (∀ α, IsTop α → modLE T X R α = modIn T X) ∧
    (∀ α, IsBot α → modLT T X R α = ⊥) ∧ (∀ α α', α' ⋖ α → modLT T X R α = modLE T X R α') ∧
    ∀ α, ∃ Y ≤ (weylLattice (lam α) U).carrierModule,
      Y.toAddSubgroup.relIndex (weylLattice (lam α) U).carrierModule.toAddSubgroup ≠ 0 ∧
      Nonempty ((modLE T X R α ⧸ (modLT T X R α).submoduleOf (modLE T X R α)) ≃ₗ[𝓞 E] Y) := by
  refine ⟨modLE_mono, fun _ => modLE_of_isTop, fun _ => h.modLT_of_isBot, fun _ _ => modLT_eq_modLE, fun α => ?_⟩
  let f := (((R α).map (Rat.cast : ℚ → E)).mulVecLin.restrictScalars (𝓞 E)).domRestrict (modLE T X R α)
  have hk : (modLT T X R α).submoduleOf (modLE T X R α) = LinearMap.ker f :=
    Submodule.ext fun x => (h.integral hT α x.2).2.symm
  refine ⟨_, ?_, h.relIndex_ne_zero hT α, ⟨(Submodule.quotEquivOfEq _ _ hk).trans
    (f.quotKerEquivRange.trans (.ofEq _ _ (LinearMap.range_domRestrict _ _)))⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (h.integral hT α hx).1

end IsWeylFil

end Modules

/-! ### The norms of the maps at a place -/

namespace HermitianLattice

variable {B : HermitianLattice E ι 𝕜} {X : Submodule ℚ (ι → ℚ)} {R : Matrix κ ι ℚ}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [NumberField E] in
private theorem map_map_embedding (v : Place E 𝕜) :
    (R.map (Rat.cast : ℚ → E)).map v = R.map Rat.cast := by
  ext
  simp

private theorem stdNorm_le_iff_sq {E : Type} [Field E] (h : Metric E (Fin δ) 𝕜) (hX : ρ.Invariant X)
    (hR : IsEquivariant ρ ρ' R) (v : Place E 𝕜) {c : ℝ} (hc : 0 ≤ c) : stdNorm X R ≤ c ↔ ∀ x ∈ extQ 𝕜 X,
      (h.rep ρ').squaredNormOver v ((R.map Rat.cast).map v *ᵥ x) ≤ c ^ 2 * (h.rep ρ).squaredNormOver v x := by
  rw [map_map_embedding, stdNorm_le_iff hc]
  exact (hR.form_le_iff hX (h.posDef v) _).symm

/-- A rational equivariant map has at every place at most its norm for the standard inner products. -/
theorem opLe_stdNorm {h : Metric E (Fin δ) 𝕜} (hB : B.metric = h.rep ρ) (hX : ρ.Invariant X) (hBX : B.span ≤ extQ E X)
    (hR : IsEquivariant ρ ρ' R) : B.OpLe (R.map Rat.cast) (h.rep ρ') fun _ => stdNorm X R := by
  refine (B.opLe_iff fun _ => stdNorm_nonneg ..).2 fun v x hx => ?_
  rw [hB, Metric.squaredNormAt, atPlace_mulVec]
  refine (stdNorm_le_iff_sq h hX hR v (stdNorm_nonneg ..)).1 le_rfl _ (mem_extQ_iff.2 ?_)
  rw [← map_map_embedding v, ← atPlace_mulVec, mem_extQ_iff.1 (hBX (Submodule.subset_span hx))]

/-- After (20.3): `‖R‖` for the standard inner products is also the norm at every place. -/
theorem mapNorm_eq_stdNorm {h : Metric E (Fin δ) 𝕜} (hB : B.metric = h.rep ρ) (hX : ρ.Invariant X)
    (hBX : B.span = extQ E X) (hR : IsEquivariant ρ ρ' R) (v : Place E 𝕜) :
    B.operatorNorm (R.map Rat.cast) (h.rep ρ') v = stdNorm X R := by
  refine le_antisymm ((B.opLe_iff_operatorNorm_le fun _ => stdNorm_nonneg ..).1 (opLe_stdNorm hB hX hBX.le hR) v)
    ((stdNorm_le_iff_sq h hX hR v (B.operatorNorm_nonneg v)).2 fun x hx => ?_)
  rw [← hB]
  refine (B.opLe_iff_fiber B.operatorNorm_nonneg).1 B.opLe_operatorNorm v x (extQ_le_iff.2 (fun y hy => ?_) hx)
  convert atPlace_mem_spanAt (hBX.ge (ratCast_mem_extQ hy)) v using 2
  simp

end HermitianLattice

namespace DecompHyp

variable {𝒜 : Type} [LinearOrder 𝒜] {lam : 𝒜 → Shape δ}
  {R : ∀ α, Matrix (Tab (lam α)) (Tab ν × Tab ν') ℚ} {π : ∀ α, Matrix (Tab (lam α)) (Tab ν × Tab ν') ℤ}
  (hd : DecompHyp ν ν' lam R π)

include hd in
/-- Proposition 20.6 (c), any place: `|R_α x|_v = Π_α^(1/2) |x|_v` on `I_α`. -/
theorem normR_mulVec {E : Type} [Field E] (h : Metric E (Fin δ) 𝕜) (v : Place E 𝕜) {α : 𝒜} {x : Tab ν × Tab ν' → 𝕜}
    (hx : x ∈ piece 𝕜 R α) : (h.word (lam α).len).normOver v ((R α).map Rat.cast *ᵥ x) =
      √(pieceNorm R α) * ((h.word ν.len).kron (h.word ν'.len)).normOver v x := by
  have e := hd.form_mulVec (h.posDef v) hx
  rw [← RCLike.ofReal_ratCast] at e
  rw [← h.rep_wordRep, ← h.rep_wordRep, ← h.rep_wordRep, ← h.rep_kron, Metric.normOver, Metric.normOver,
    ← Real.sqrt_mul (Rat.cast_pos.2 (hd.pieceNorm_pos α)).le]
  exact congrArg _ ((congrArg RCLike.re e).trans (RCLike.re_ofReal_mul ..))

/-- Theorem 20.16 (b): the norm of `R_α` on `L_ν(U) ⊗ L_ν'(U)` at every place. -/
theorem mapNorm_eq (hd : DecompHyp ν ν' lam R π) [U.Full] (α : 𝒜) (v : Place E 𝕜) :
    ((weylLattice ν U).tensor (weylLattice ν' U)).operatorNorm
    ((R α).map Rat.cast) (weylLattice (lam α) U).metric v = √(pieceNorm R α) := by
  rw [← hd.stdNorm_eq, weylLattice_h, ← Metric.rep_wordRep]
  refine HermitianLattice.mapNorm_eq_stdNorm (B := (weylLattice ν U).tensor (weylLattice ν' U))
    (by rw [Metric.rep_kron, Metric.rep_wordRep, Metric.rep_wordRep]; rfl) invariant_VV ?_ (hd.hom α).1 v
  refine (congrArg (fun X => Submodule.span E (SetLike.coe X)) (tensor_weylLattice (U := U))).trans
    ((HermitianLattice.span_intersection _ _).trans ?_)
  rw [HermitianLattice.Full.span_eq, top_inf_eq, extQ_VV]

end DecompHyp

end QL
