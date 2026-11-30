/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartThree
public import PaperDetails.Common.ProgramCode
public import PaperDefs.Common.Circuits
public import PaperDetails.Common.Letters
public import QLStatement.Base.Model.Quantum
public import QLStatement.Base.Registers.Distance
public import QLStatement.Base.Model.Complexity
public import QLStatement.Base.Data.Members
public import QLStatement.Base.Number.NumberField
public import QLStatement.Base.Registers.Qubits
public import QL.P01.Lemmas.Trusted.Tensor
import QL.P01.Weyl.Product
import QL.P01.Weyl.Dim
import QL.P01.Weyl.Irreducible

/-! # Paper 1, Theorem 20.16 in the words of `PaperDetails` -/

public section

namespace QL.P01

open Matrix Shape
open scoped Kronecker

variable {δ : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Rep δ ι} {X : Submodule ℚ (ι → ℚ)}

theorem isDominatedBy_iff {x x' : Fin δ → ℕ} : IsDominatedBy x x' ↔ Dom x x' := by
  have all (y : Fin δ → ℕ) : psum y δ = ∑ a, y a := by simp [psum]
  rw [IsDominatedBy, Dom, all, all]
  rfl

theorem isMapTo_of_mem {lam : Shape δ} {A : Matrix (Tab lam) ι ℚ} (h : A ∈ HomTo ρ X lam) :
    IsMapTo ρ.mat X lam.len A :=
  have values (x : ι → ℚ) : A *ᵥ x ∈ V lam ℚ := by
    rw [← h.2.2, ← mulVec_mulVec]
    exact projOf_mulVec_mem ..
  have adjoint (y : Tab lam → ℚ) : Aᵀ *ᵥ y ∈ X := by
    rw [← (Hom.transpose h).2.2, ← mulVec_mulVec]
    exact projOf_mulVec_mem ..
  ⟨fun γ unit => (h.1 γ unit).trans (congrArg (· * A) (mat_wordRep ..)), values, adjoint⟩

section
variable {τ τ' : Type} [Fintype τ] [DecidableEq τ] [Fintype τ'] [DecidableEq τ'] {d : τ → ℕ} {d' : τ' → ℕ}
  {A : Matrix (Word δ d') (Word δ d) ℤ}

private theorem of_layer (h : IsLayer δ d d' A) : IsElementary δ d d' A := by
  induction h with
  | comul a b => exact .comultiplication a b
  | wedge a b => exact .product a b
  | tensor _ _ left right => exact left.tensor right
  | @perm _ _ _ _ _ _ d d' σ =>
    convert IsElementary.permutation (δ := δ) σ.equiv σ.len_eq using 1
    ext B C
    have moved (i : {i // d i ≠ 0}) : (σ.word δ C (σ.equiv i)).1 = (C i).1 := by
      simp only [Matching.word, Equiv.coe_fn_mk, (σ.equiv i).2, dite_false, IndexSubset.cast]
      exact congrArg (fun i : {i // d i ≠ 0} => (C i).1) (σ.equiv.symm_apply_apply i)
    refine if_congr ⟨fun (same : B = _) i => by rw [same, moved], fun same => Word.ext fun j => ?_⟩ rfl rfl
    by_cases zero : d' j = 0
    · exact (Finset.card_eq_zero.1 ((B j).card.trans zero)).trans
        (Finset.card_eq_zero.1 ((σ.word δ C j).card.trans zero)).symm
    · obtain ⟨i, e⟩ := σ.equiv.surjective ⟨j, zero⟩
      obtain rfl : (σ.equiv i).1 = j := congrArg Subtype.val e
      exact (same i).trans (moved i).symm

private theorem of_composite (h : IsComposite δ d d' A) : IsElementary δ d d' A := by
  induction h with
  | layer h => exact of_layer h
  | mul _ _ second first => exact second.composition first

theorem isElementary_of (h : QL.IsElementary δ d d' A) : IsElementary δ d d' A :=
  h.elim of_composite fun h => neg_neg A ▸ (of_composite h).sign

end

/-- A weak Weyl filtration, along any bijection of the index sets that preserves the order. -/
theorem _root_.QL.IsWeylFil.plain {τ 𝒜 ℬ : Type} [Fintype τ] [DecidableEq τ] {d : τ → ℕ} {e : Word δ d ≃ ι}
    [LinearOrder 𝒜] [LinearOrder ℬ] [Finite ℬ] {lam : 𝒜 → Shape δ} {R p} (h : IsWeylFil ρ e X lam R p) (f : ℬ ≃o 𝒜) :
    IsWeakWeylFiltration ρ.mat X e (· < ·) (fun β => (lam (f β)).len) (fun β => R (f β))
      fun β => (p (f β)).map (↑) where
  finite := ‹_›
  order := inferInstance
  maps β := isMapTo_of_mem (h.hom _)
  elementary β := ⟨_, isElementary_of (h.elementary _), rfl⟩
  decomposition y mem := by
    obtain ⟨y, rfl⟩ := (Equiv.piCongrLeft (fun α => Tab (lam α) → ℚ) f.toEquiv).symm.surjective y
    obtain ⟨x, ⟨hx, values⟩, unique⟩ := h.existsUnique y (f.surjective.forall.2 mem)
    exact ⟨x, ⟨hx, fun β => values _⟩, fun x' hx' => unique x' ⟨hx'.1, f.surjective.forall.2 hx'.2⟩⟩
  integrality β x hx zero := h.agree _ x (mem_filLE.2 ⟨hx, f.surjective.forall.2 fun β' lt => by
    rw [show (R (f β')).map (Rat.cast : ℚ → ℚ) = R (f β') from rfl]
    exact zero β' (f.lt_iff_lt.1 lt)⟩)

theorem pairAction_eq (ν ν' : Shape δ) : pairAction ν ν' = (pairRep ν ν').mat := funext fun γ => by
  rw [Rep.mat_kron, mat_wordRep, mat_wordRep]
  rfl

private theorem pathProduct_eq {ν ν' : Shape δ} (α : Path ν ν') : pathProduct ν α.tab = ν.pathNorm α.tab :=
  Finset.prod_congr rfl fun i _ => by
    simp only [pieriNorm, dd, coe_addVec (α.dominant.2 i i.2.le)]
    rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem heq_cast {lam lam' : Shape δ} (same : lam = lam') (A : Matrix (Tab lam') ι ℚ) :
    A.submatrix (Tab.cast same) id ≍ A := by
  subst same
  rfl

private theorem projected {ν ν' lam : Shape δ} (p : Matrix (Tab lam) (Tab ν × Tab ν') ℤ) (R : Matrix (Tab lam) _ ℚ) :
    ∀ x ∈ VV ν ν' ℚ, ∀ y ∈ V lam ℚ, y ⬝ᵥ (p.map (↑) - R - (restrictProj ν ν' p - R)) *ᵥ x = 0 := fun x hx y hy => by
  have fixed : (pr ν ⊗ₖ pr ν') *ᵥ x = x := projOf_VV (ν := ν) (ν' := ν') ▸ projOf_mulVec hx
  have left : y ᵥ* pr lam = y := by
    rw [← mulVec_transpose, pr, transpose_projOf]
    exact projOf_mulVec hy
  rw [sub_sub_sub_cancel_right, sub_mulVec, restrictProj, ← mulVec_mulVec, fixed, ← mulVec_mulVec, dotProduct_sub,
    dotProduct_mulVec y (pr _), left, sub_self]

private theorem scalar {lam : Shape δ} {A : Matrix (Tab lam) ι ℚ} (h : A ∈ HomTo ρ X lam) :
    ∀ y ∈ V lam ℚ, (A * Aᵀ) *ᵥ y = homInner A A • y := fun y hy => by
  rw [HomTo.mul_transpose h h, smul_mulVec, pr, projOf_mulVec hy]

private instance : CanLift (Fin δ → ℕ) (Shape δ) (⇑) Antitone := ⟨fun ν shape => ⟨⟨ν, shape⟩, rfl⟩⟩

/-- The tableaux as paths. -/
private def path {ν ν' : Shape δ} : DominantTableau ν ν' ≃ Path ν ν' :=
  ⟨fun P => ⟨P.1, P.2⟩, fun α => ⟨α.tab, α.dominant⟩, fun _ => rfl, fun _ => rfl⟩

@[reducible] private noncomputable def order (ν ν' : Shape δ) : LinearOrder (DominantTableau ν ν') :=
  .lift' path path.injective

attribute [local instance] order

private def pathIso {ν ν' : Shape δ} : DominantTableau ν ν' ≃o Path ν ν' := ⟨path, Iff.rfl⟩

private theorem pathMap_eq {l : ℕ} {c : Fin l → ℕ} {ν lam : Shape δ} {P : Word δ c}
    (shapes : ∀ i ≤ l, Antitone (⇑ν + P.pwt i)) (last : ⇑lam = ⇑ν + P.wt) : pathMap lam ν P = QL.pathMap ν lam P := by
  induction l generalizing ν with
  | zero =>
    obtain rfl : lam = ν := DFunLike.coe_injective (last.trans (by simp [Word.wt]))
    ext B p
    classical
    have value : QL.pathMap lam lam P B p = if B = p.1 then 1 else 0 := dite_eq_left rfl
    rw [value, pathMap, of_apply]
    refine if_congr ⟨fun same => Word.ext fun i => ?_, fun same => congrArg column same⟩ rfl rfl
    have entry (A : Tableau lam) : column A i.rev = (A i).1 :=
      (dite_eq_left i.rev.2).trans (congrArg (fun j => (A j).1) i.rev_rev)
    exact (entry B).symm.trans ((congrFun same _).trans (entry p.1))
  | succ l ih =>
    have first : Antitone (⇑ν + indicatorVector (P 0).1) := by
      simpa [Finset.filter_eq', Word.pwt] using shapes 1 (by omega)
    have next : ν.addVec (indicatorVector (P 0).1) = ⟨_, first⟩ := DFunLike.coe_injective (coe_addVec first)
    have tail := ih (ν := ⟨_, first⟩) (c := Fin.tail c) (P := fun j => P j.succ)
      (fun i le => by
        have later := shapes (i + 1) (by omega)
        rwa [Word.pwt_succ_tail, ← add_assoc] at later)
      (last.trans (by rw [Word.wt, Fin.sum_univ_succ, ← add_assoc]; rfl))
    ext B p
    have along (μ : Shape δ) (same : μ = ⟨_, first⟩) : pathMap lam ν P B p = ∑ M : Tab μ,
        QL.pathMap μ lam (c := Fin.tail c) (fun j => P j.succ) B (M, fun j => p.2 j.succ) *
          QL.pieriMap ν μ (P 0) M (p.1, p.2 0) := by
      rw [same, ← tail]
      rfl
    exact along _ next

private theorem π_eq {ν ν' : Shape δ} (α : DominantTableau ν ν') : pathMap α.shape ν α.1 = (path α).π :=
  pathMap_eq (lam := (path α).shape) α.2.2 rfl

private theorem components (ν ν' : Shape δ) : ArePathComponents ν ν' fun α => (path α).R := by
  refine ⟨fun μ => projOf (flagSpan δ (columnLength μ) ℚ), fun μ => isProj_projOf _, fun α => ?_⟩
  intro projected earlier
  have tilde (P : Path ν ν') (same : P.shape = (path α).shape) : projected P.tab = pathTilde ν (path α).shape P.tab :=
    congrArg (restrictProj ν ν' (μ := (path α).shape))
      (pathMap_eq (lam := (path α).shape) P.dominant.2 (congrArg DFunLike.coe same.symm))
  have below : earlier = homBelow ν (path α).shape α.1 := by
    refine .trans (congrArg (Submodule.span ℚ) (Set.ext fun A => ⟨?_, ?_⟩)) (span_pathTilde_below (path α))
    · rintro ⟨P, same, before, rfl⟩
      have same' : (path P).shape = (path α).shape := DFunLike.coe_injective same
      exact ⟨path P, ⟨same', before⟩, (tilde _ same').symm⟩
    · rintro ⟨P, ⟨same, before⟩, rfl⟩
      exact ⟨path.symm P, congrArg DFunLike.coe same, before, (tilde P same).symm⟩
  obtain ⟨rest, orthogonal⟩ := pathR_spec ν (path α).shape α.1
  rw [below]
  refine ⟨(tilde (path α) rfl).symm ▸ rest, fun A mem => ?_⟩
  exact (HomTo.mul_transpose ((decompHyp_path ν ν').hom (path α)) mem.1).trans
    ((congrArg (· • _) (orthogonal A mem)).trans (zero_smul ..))

private theorem filtration {ν ν' : Shape δ} (ne : ν' ≠ 0) : IsWeakWeylFiltration (pairAction ν ν') (pairSpace ν ν' ℚ)
    (Word.sumEquiv ν.len ν'.len) (· < ·) (fun α : DominantTableau ν ν' => columnLength α.shape) (fun α => (path α).R)
    fun α => (path α).π.map (↑) := by
  have := Finite.of_equiv _ (path (ν := ν) (ν' := ν')).symm
  rw [pairAction_eq]
  exact (Tensor.product ν ne).2.plain pathIso

private theorem norms {ν ν' : Shape δ} (ne : ν' ≠ 0) (α : Path ν ν') :
    ∃ Pα : ℚ, (∀ y ∈ V α.shape ℚ, (α.R * α.Rᵀ) *ᵥ y = Pα • y) ∧ operatorNormOn (pairSpace ν ν' ℝ) α.R ^ 2 = Pα ∧
      Pα ≤ pathProduct ν α.tab ∧ operatorNormOn (pairSpace ν ν' ℝ) α.R ^ 2 ≤ dimensionProduct ν := by
  obtain ⟨norm, le, bound⟩ := Tensor.product_norms ne α
  have same : operatorNormOn (pairSpace ν ν' ℝ) α.R = stdNorm (VV ν ν' ℚ) α.R := by
    rw [stdNorm, extQ_VV]
    rfl
  rw [same]
  exact ⟨pieceNorm Path.R α, scalar ((Tensor.product ν ne).1.hom α), norm, le.trans_eq (pathProduct_eq α).symm, bound⟩

theorem theorem_20_16 : Theorem_20_16 := by
  intro δ ν ν' shape shape' ne
  lift ν to Shape δ using shape
  lift ν' to Shape δ using shape'
  have ne' : ν' ≠ 0 := fun zero => ne (congrArg DFunLike.coe zero)
  have hypotheses := (Tensor.product ν ne').1
  obtain ⟨shapes, number⟩ := Tensor.product_shapes ν ne'
  intro naturalMap
  rw [show naturalMap = fun α => (path α).π.map (↑) from funext fun α => congrArg (Matrix.map · _) (π_eq α)]
  refine ⟨order ν ν', fun α => (path α).R, fun α α' => Path.lt_iff.trans (or_congr_right (and_congr_left'
    DFunLike.coe_fn_eq.symm)), components ν ν', filtration ne', fun α => ⟨?_, fun α' other => ?_⟩,
    fun x hx zero => ?_, fun α α' le other => ?_, fun α => ?_, fun α => ⟨?_, ?_⟩, ?_, fun α => norms ne' (path α)⟩
  · exact hypotheses.ne_zero (path α)
  · exact hypotheses.orth (path α) (path α') (path.injective.ne other)
  · exact hypotheses.eq_zero x hx (path.surjective.forall.2 zero)
  · exact hypotheses.lt_of_lt (path α) (path α')
      (lt_of_le_of_ne (isDominatedBy_iff.1 le) fun same => other (congrArg DFunLike.coe same))
  · refine ⟨_, Submodule.span_mono ?_ (hypotheses.triangular (path α)), projected (path α).π (path α).R⟩
    rintro _ ⟨α'', later, same, rfl⟩
    exact ⟨path.symm α'', later, congrArg DFunLike.coe same.symm, heq_cast same _⟩
  · exact isDominatedBy_iff.2 (shapes (path α)).1
  · exact (shapes (path α)).2
  · exact (Nat.card_congr path).trans_le (Nat.card_eq_fintype_card.trans_le number)

/-- The index set is not empty: it holds the tableau with the columns `[c_i]`. -/
example (ν ν' : Shape δ) : Nonempty (DominantTableau ν ν') :=
  have ⟨_, _, paths, _⟩ :=
    HermitianLattice.exists_filtration_tensor (HermitianLattice.free (.std : Metric ℚ (Fin δ) ℝ)) ν ν'
  paths.map path.symm

end QL.P01
