/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Weyl.Product
import QL.P01.Weyl.Irreducible
import QL.LinAlg.Tensor.Two
import QL.P01.Shape.Dominance
import QL.P01.Weyl.Standard
import QL.P01.Weyl.Dim

/-! # The bound `𝖽(ν)` for the norms of the maps `R_α` (Remark 20.17) -/

public section

namespace QL.Remarks

open Matrix Finset Shape

open scoped Kronecker

variable {δ : ℕ} {ν ν' lam : Shape δ}

private theorem vecMul_kronecker {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι × κ → ℚ) (X : Matrix ι ι ℚ)
    (Y : Matrix κ κ ℚ) : ofPairs (w ᵥ* (X ⊗ₖ Y)) = Xᵀ * ofPairs w * Y := by
  rw [← mulVec_transpose, ← kroneckerMap_transpose, ofPairs_kronecker_mulVec, transpose_transpose]

/-- An equivariant map from `V_ν ⊗ V_ν'` to a line is a pairing `M`, and `M Mᵀ` is equivariant. -/
private theorem pairing_mem (h : ∀ B : Tab lam, B = top lam) {R : Matrix (Tab lam) (Tab ν × Tab ν') ℚ}
    (hR : R ∈ PairHom ν ν' lam) :
    ofPairs (R (top lam)) * (ofPairs (R (top lam)))ᵀ ∈ HomTo (tabRep ν) (V ν ℚ) ν := by
  have row (X : Matrix (Tab lam) (Tab lam) ℚ) {κ : Type} (Y : Matrix (Tab lam) κ ℚ) :
      (X * Y) (top lam) = X (top lam) (top lam) • Y (top lam) :=
    funext fun _ => Fintype.sum_eq_single _ fun B hB => (hB (h B)).elim
  have scales (γ) (hγ : IsUnit γ) : ((tabRep ν).mat γ)ᵀ * ofPairs (R (top lam)) * (tabRep ν').mat γ =
      (tabRep lam).mat γ (top lam) (top lam) • ofPairs (R (top lam)) := by
    have commutes := congrFun (hR.1 γ hγ) (top lam)
    rw [row, Rep.mat_kron, mul_apply_eq_vecMul] at commutes
    rw [← vecMul_kronecker, commutes]
    generalize (tabRep lam).mat γ (top lam) (top lam) = d
    rfl
  have vanishes := congrFun hR.2.1 (top lam)
  rw [projOf_VV, mul_apply_eq_vecMul] at vanishes
  have onV := vecMul_kronecker (R (top lam)) (pr ν) (pr ν')
  rw [vanishes, pr_transpose] at onV
  generalize ofPairs (R (top lam)) = M at scales onV
  replace onV : pr ν * M = M := by rw [onV, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pr_mul_self]
  refine ⟨fun γ hγ => ?_, ?_, ?_⟩
  · have left := congrArg transpose (scales γ hγ)
    have right := scales γᵀ ((isUnit_transpose γ).2 hγ)
    rw [Rep.mat_transpose, Rep.mat_transpose, Rep.mat_transpose, transpose_transpose, transpose_apply] at right
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_smul] at left
    have character_ne_zero : (tabRep lam).mat γ (top lam) (top lam) ≠ 0 := fun h0 => by
      have inverse := congrFun (row ((tabRep lam).mat γ) ((tabRep lam).mat γ⁻¹)) (top lam)
      rw [← Rep.mat_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det γ).1 hγ), Rep.mat_one, h0, zero_smul,
        one_apply_eq] at inverse
      exact one_ne_zero inverse
    refine smul_right_injective _ character_ne_zero ?_
    beta_reduce
    rw [← Matrix.smul_mul, ← Matrix.smul_mul, ← right, ← Matrix.mul_smul, ← Matrix.mul_smul, ← left]
    simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← transpose_projOf, ← transpose_mul, ← pr, onV]
  · rw [← Matrix.mul_assoc, ← pr, onV]

/-- For a map to a line, `⟨R, R⟩` is the trace of the scalar `M Mᵀ` on `V_ν`. -/
private theorem homInner_eq (h : ∀ B : Tab lam, B = top lam) {R : Matrix (Tab lam) (Tab ν × Tab ν') ℚ}
    (hR : R ∈ PairHom ν ν' lam) : homInner R R = (∑ B, R (top lam) (top ν, B) ^ 2) * dimV ν := by
  have traces := congrArg trace (Hom.eq_smul_pr (pairing_mem h hR))
  rw [trace_smul, pr, trace_projOf, ← dimV] at traces
  simp only [trace, diag_apply, mul_apply, transpose_apply, ofPairs_apply, smul_eq_mul] at traces
  simp only [homInner, mul_apply, transpose_apply, Fintype.sum_prod_type, sq, traces]

/-- If `α` is the only tableau of its weight, then `R_α(𝗉_ν ⊗ e_B)` has the coordinate `1` or `0` at `𝗉_λ`. -/
private theorem R_top (α : Path ν ν') (h : ∀ Q : Tab ν', Q.wt = α.tab.wt → Q = α.tab) (B : Tab ν') :
    α.R (top _) (top ν, B) = if B = α.tab then 1 else 0 := by
  have other (B) (hB : B ≠ α.tab) : α.R (top _) (top ν, B) = 0 := by_contra fun h0 => hB (h B <| by
    have weight : (top α.shape).wt = (top ν).wt + B.wt := α.R_mem.1.wt_eq h0
    rw [wt_top, wt_top] at weight
    exact (add_left_cancel weight).symm)
  obtain ⟨-, -, own, -⟩ := α.eq_R_iff.1 rfl
  rw [tauB, tauTop_eq, Fintype.sum_eq_single α.tab fun B hB => by rw [other B hB, zero_mul], bVec_self α.dominant.1,
    Int.cast_one, mul_one] at own
  split_ifs with hB
  exacts [hB ▸ own, other B hB]

/-- PAPER. Remark 20.17, first sentence: the tableau `α` all of whose entries are `δ` is `ν`-dominant, it is the only
one with `λ(α) = l ω_δ`, and `Π_α = dim V_ν`. -/
theorem pieceNorm_eq_dimV (hδ : 2 ≤ δ) {l : ℕ} (_hl : 1 ≤ l) : ∃ α : Path (l • ω δ (δ - 1)) (l • ω δ 1),
    (∀ i, ∀ a ∈ (α.tab i).1, a.1 + 1 = δ) ∧ (∀ β : Path (l • ω δ (δ - 1)) (l • ω δ 1), β.shape = l • ω δ δ ↔ β = α) ∧
      pieceNorm Path.R α = dimV (l • ω δ (δ - 1)) := by
  let z : Fin δ := ⟨δ - 1, by omega⟩
  have last (a : Fin δ) : a = z ↔ ¬a.1 < δ - 1 := by
    have := a.2
    simp only [Fin.ext_iff, z]
    omega
  have columns : (l • ω δ 1).cols = l := by rw [cols_smul, cols_ω one_pos (by omega), mul_one]
  let P : Tab (l • ω δ 1) := fun i => ⟨{z}, (len_smul_ω (by omega) i).symm⟩
  have weight (a) : P.wt a = if a = z then l else 0 := by simp [Word.wt, P, indicatorVector, columns]
  have only (Q : Tab (l • ω δ 1)) (hQ : ∀ a ≠ z, Q.wt a = 0) : Q = P := Word.ext fun i =>
    eq_of_subset_of_card_le (fun a ha => mem_singleton.2 <| by_contra fun h => by
      have absent : Q.wt a = 0 := hQ a h
      rw [Word.wt, Finset.sum_apply, sum_eq_zero_iff] at absent
      simpa [indicatorVector, ha] using absent i (mem_univ i)) ((P i).card.trans (Q i).card.symm).le
  have dominant : Word.Dominant (l • ω δ (δ - 1)) P := by
    refine ⟨(Word.semistandard_iff_colLE (Shape.monotone_len _)).2 fun _ _ _ => .refl _, fun i _ a b hab => ?_⟩
    have part_le (a) : P.pwt i a ≤ P.wt a := by
      rw [Word.pwt, Word.wt, Finset.sum_apply, Finset.sum_apply]
      exact sum_le_sum_of_subset (subset_univ _)
    obtain rfl | hne := hab.eq_or_lt
    · exact le_rfl
    · have ha : a.1 < δ - 1 := by omega
      refine (Nat.add_le_add_left (part_le b) _).trans (le_trans ?_ (Nat.le_add_right _ _))
      by_cases hb : b.1 < δ - 1 <;> simp [weight, last, ha, hb]
  have shape : Path.shape ⟨P, dominant⟩ = l • ω δ δ := Shape.ext fun a => by
    simp only [Path.coe_shape, weight, last, Pi.add_apply, Shape.coe_smul, Pi.smul_apply, ω_apply, smul_eq_mul, a.2]
    split_ifs <;> simp_all
  refine ⟨⟨P, dominant⟩, fun i a ha => ?_,
    fun β => ⟨fun h => Path.tab_injective (only _ fun a ha => ?_), fun h => h ▸ shape⟩, ?_⟩
  · rw [mem_singleton.1 ha]
    simp only [z]
    omega
  · simpa [Path.coe_shape, not_not.1 (mt (last a).2 ha)] using congrFun (congrArg DFunLike.coe h) a
  · rw [pieceNorm, homInner_eq (R := Path.R ⟨P, dominant⟩) ?_ (Path.R_mem ⟨P, dominant⟩)]
    · simp [R_top ⟨P, dominant⟩ fun Q hQ => only Q fun a ha => by rw [hQ, weight, ite_eq_right ha]]
    · rw [shape]
      have full (A : Tab (l • ω δ δ)) i : (A i).1 = univ :=
        eq_univ_of_card _ ((A i).card.trans ((len_smul_ω le_rfl i).trans (Fintype.card_fin δ).symm))
      exact fun B => Word.ext fun i => (full _ i).trans (full _ i).symm

section OneColumn

variable (hc : ν.cols ≤ 1)
include hc

private theorem pr_eq_one : pr ν = 1 := by
  rw [pr, Submodule.eq_top_of_finrank_eq (S := V ν ℚ), projOf_top]
  rw [← dimV, dimV_eq_card, Module.finrank_fintype_fun_eq_card]
  exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ i j _ => by omega)

private theorem wt_injective {A B : Tab ν} (h : A.wt = B.wt) : A = B := Word.ext fun i => eps_injective <| by
  have : Subsingleton (Fin ν.cols) := Fin.subsingleton_iff_le_one.2 hc
  rwa [Word.wt, Word.wt, Fintype.sum_subsingleton _ i, Fintype.sum_subsingleton _ i] at h

/-- By Pieri's formula an equivariant map `V_ν ⊗ V_ν' → V_λ` is a multiple of the Pieri map if `ν` has one column. -/
private theorem swap_eq {S : Tab ν} (hS : Word.Dominant ν' S) (hl : ⇑lam = ⇑ν' + S.wt)
    {A : Matrix (Tab lam) (Tab ν × Tab ν') ℚ} (hA : A ∈ PairHom ν ν' lam) :
    A = A (top lam) (S, top ν') • (pathW ν' lam S).submatrix id Prod.swap := by
  have swapped : A.submatrix id Prod.swap ∈ HomTo ((tabRep ν').kron (tabRep ν)) (tensorSpan (V ν' ℚ) ⊤) lam := by
    refine ⟨hA.1.submatrix (Rep.reindex_prodComm ..) (.refl _), ?_, congrArg (submatrix · id Prod.swap) hA.2.2⟩
    have onX := hA.2.1
    rw [projOf_VV, pr_eq_one hc] at onX
    rw [projOf_tensorSpan, projOf_top, ← pr]
    ext B p
    refine Eq.trans ?_ (congrFun (congrFun onX B) p.swap)
    rw [mul_apply, mul_apply, ← (Equiv.prodComm _ _).sum_comp]
    exact sum_congr rfl fun q _ => congrArg (A B q * ·) (mul_comm _ _)
  have difference := sub_mem swapped (Submodule.smul_mem _ (A (top lam) (S, top ν')) (pathW_mem hS))
  suffices A.submatrix id Prod.swap - A (top lam) (S, top ν') • pathW ν' lam S = 0 from
    congrArg (submatrix · id Prod.swap) (sub_eq_zero.1 this)
  refine by_contra fun h0 => ?_
  obtain ⟨highest, mem⟩ := HomTo.isHighest_top difference h0
  refine highest.ne_zero (eq_zero_of_fix_of_top (ρ := tabRep ν) (fun T => ?_) highest.fix fun T => ?_)
  · exact col_mem_of_mem_tensorSpan mem T
  · by_cases hT : T = S
    · simp [hT, pathW_top_self hS hl]
    · refine highest.mem _ fun weight => hT (wt_injective hc (add_left_cancel (a := ⇑ν') ?_))
      rw [← hl, ← weight, ← wt_top ν']
      rfl

/-- The number `Π_α` if `ν` has one column. -/
private theorem pieceNorm_eq (α : Path ν ν') {S : Tab ν} (hS : Word.Dominant ν' S) (hl : ⇑α.shape = ⇑ν' + S.wt) :
    pieceNorm Path.R α = (α.π (top _) (S, top ν') : ℚ) ^ 2 * ν'.pathNorm S := by
  have multiple := swap_eq hc hS hl (pathR_mem α.dominant rfl)
  have multiple' := swap_eq hc hS hl (pathTilde_mem α.dominant rfl)
  have entry : pathTilde ν α.shape α.tab (top _) (S, top ν') = α.π (top _) (S, top ν') := by
    have column := congrFun (mulVec_single_one (pathTilde ν α.shape α.tab) (S, top ν')) (top _)
    conv_lhs at column => rw [← tensorOfTwo_single, pathTilde, restrictProj, ← mulVec_mulVec, ← mulVec_mulVec,
      kronecker_mulVec_tensorOfTwo, pr_eq_one hc, one_mulVec, ← hw, pr_mulVec_hw, hw, tensorOfTwo_single,
        mulVec_single_one]
    refine column.symm.trans ?_
    change pr _ (top _) ⬝ᵥ _ = _
    rw [← transpose_mulVec_hw (pr _), pr_transpose, pr_mulVec_hw, hw, single_one_dotProduct]
    rfl
  have linear (z : ℚ) (A : Matrix (Tab α.shape) (Tab ν × Tab ν') ℚ) : tauB (z • A) α.tab = z * tauB A α.tab := by
    simp [tauB, tauTop, smul_mulVec]
  obtain ⟨-, -, tauR, -⟩ := α.eq_R_iff.1 rfl
  have tauTilde := tauB_pathTilde_self α.dominant α.coe_shape
  rw [Path.R, multiple, linear] at tauR
  rw [multiple', linear, entry] at tauTilde
  have norm := congrFun (congrFun (pathW_mul_transpose hS hl) (top _)) (top _)
  rw [Matrix.smul_apply, pr_top_top, smul_eq_mul, mul_one] at norm
  rw [pieceNorm, Path.R, multiple, mul_right_cancel₀ (right_ne_zero_of_mul_eq_one tauR) (tauR.trans tauTilde.symm),
    ← norm, homInner, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, smul_eq_mul, sq,
    mul_apply, mul_apply, ← (Equiv.prodComm _ _).sum_comp]
  rfl

end OneColumn

/-- An entry of `π_(μ,S)` is `±1` if the columns of `B` arise from those of `M` by a distribution of `T`. -/
private theorem pieriMap_sq {c : ℕ} {μ μ' : Shape δ} {S T : IndexSubset δ c} (h : ⇑μ' = ⇑μ + indicatorVector S.1)
    {B : Tab μ'} {M : Tab μ} (D : Word δ (pieriLen μ S.1)) (hd : ∀ k, Disjoint (M.col k.1) (D k).1)
    (hu : ∀ k, M.col k.1 ∪ (D k).1 = B.col k)
    (hw : (Pairwise fun k k' => Disjoint (D k).1 (D k').1) ∧ univ.biUnion (fun k => (D k).1) = T.1) :
    pieriMap μ μ' S B (M, T) ^ 2 = 1 := by
  rw [pieriMap, Matrix.smul_apply, smul_eq_mul, mul_pow, sq_eq_one_iff.2 (pieriRaw_top h), one_mul, sq,
    pieriRaw_mul_self D hd hu (wedgeAll_ne_zero_iff.2 hw)]

/-- An entry of `π_P` for two columns is `±1` if it passes through a single tableau `M`. -/
private theorem pathMap_sq {c : Fin 2 → ℕ} {P Q : Word δ c} {μ : Shape δ} (h₁ : ⇑μ = ⇑ν + indicatorVector (P 0).1)
    (h₂ : ⇑lam = ⇑μ + indicatorVector (P 1).1) (hc : μ.cols ≤ 1) {B : Tab lam} {A : Tab ν} (M : Tab μ)
    (hM : A.wt + indicatorVector (Q 0).1 = M.wt) (e₀ : pieriMap ν μ (P 0) M (A, Q 0) ^ 2 = 1)
    (e₁ : pieriMap μ lam (P 1) B (M, Q 1) ^ 2 = 1) : pathMap ν lam P B (A, Q) ^ 2 = 1 := by
  obtain rfl : ν.addVec (indicatorVector (P 0).1) = μ :=
    DFunLike.coe_injective ((coe_addVec (h₁ ▸ μ.antitone)).trans h₁.symm)
  obtain rfl : (ν.addVec (indicatorVector (P 0).1)).addVec (indicatorVector (P 1).1) = lam :=
    DFunLike.coe_injective ((coe_addVec (h₂ ▸ lam.antitone)).trans h₂.symm)
  have twoSteps : pathMap ν _ P B (A, Q) =
      ∑ M : Tab (ν.addVec (indicatorVector (P 0).1)),
        pieriMap _ _ (P 1) B (M, Q 1) * pieriMap ν _ (P 0) M (A, Q 0) := by
    refine sum_congr rfl fun M _ => congrArg (· * _) ((Fintype.sum_eq_single B fun B' hB => ?_).trans ?_)
    · exact mul_eq_zero_of_left ((dite_eq_left rfl).trans (ite_eq_right hB.symm)) _
    · exact (congrArg (· * _) ((dite_eq_left rfl).trans (ite_eq_left rfl))).trans (one_mul _)
  rw [twoSteps, Fintype.sum_eq_single M fun M' hM' => mul_eq_zero_of_right _ (by_contra fun h0 => hM' (wt_injective hc
    ((wt_eq_of_pieriMap_ne_zero h₁ (p := (A, Q 0)) h0).trans hM))), mul_pow, e₀, e₁, mul_one]

/-- The shape `ν' = (2,2,2,1,1,1,0,0)`. -/
private def second : Shape 8 := ⟨![2, 2, 2, 1, 1, 1, 0, 0], by decide⟩

/-- The tableau `α`. -/
private def tableau : Tab second := fun i =>
  ⟨if i.1 = 0 then {3, 4, 5} else {0, 1, 2, 3, 6, 7}, show card _ = _ by revert i; decide +kernel⟩

/-- The set `S` with `λ(α) = ν' + ε_S`. -/
private def strip : Tab (ω 8 3) := fun i => ⟨{3, 6, 7}, show card _ = _ by revert i; decide +kernel⟩

/-- The column through which `π_α` maps `e_S ⊗ 𝗉_ν'` to `± 𝗉_λ(α)`. -/
private def middle : Tab (ω 8 6) := fun i => ⟨{0, 1, 2, 3, 6, 7}, show card _ = _ by revert i; decide +kernel⟩

private theorem dominant_tableau : Word.Dominant (ω 8 3) tableau := by
  have h : ∀ i j : Fin second.cols, i.1 + 1 = j.1 →
      ∀ g < 9, psum (indicatorVector (tableau i).1) g ≤ psum (indicatorVector (tableau j).1) g := by
    decide +kernel
  refine ⟨(Word.semistandard_iff_colLE (Shape.monotone_len _)).2 fun i j e => colLE_iff_psum.2 fun g => ?_,
    by decide +kernel⟩
  rcases le_total 8 g with hg | hg
  · simpa only [psum_of_le _ hg, psum_of_le _ le_rfl] using h i j e 8 (by omega)
  · exact h i j e g (by omega)

private theorem dominant_strip : Word.Dominant second strip := by decide +kernel

private theorem dimV_eq : dimV (ω 8 3) = 56 := by
  have weyl := dimV_mul_factorial (ω 8 3)
  rw [show (ω 8 3).ddProd = (56 * ∏ k ∈ range 8, k.factorial : ℕ) by decide +kernel, Nat.cast_inj] at weyl
  exact Nat.eq_of_mul_eq_mul_right (by positivity) weyl

private theorem entry_sq : Path.π ⟨tableau, dominant_tableau⟩ (top _) (strip, top second) ^ 2 = 1 := by
  refine pathMap_sq (c := second.len) (μ := ω 8 6) (by decide +kernel) (by decide +kernel) (by decide +kernel) middle ?_
    (pieriMap_sq (by decide +kernel) (fun k => ⟨if k.1 = 0 then {0, 1, 2} else ∅, show card _ = _ from ?_⟩) ?_ ?_ ?_)
    (pieriMap_sq (by decide +kernel) (fun k => ⟨if k.1 = 0 then {4, 5} else {0, 1, 2, 3}, show card _ = _ from ?_⟩)
      ?_ ?_ ?_)
  all_goals
    simp -failIfUnchanged only [Pairwise]
    decide +kernel +revert

/-- PAPER. Remark 20.17, second sentence, for `ν' = (2,2,2,1,1,1,0,0)` and the `ν`-dominant tableau
`α = ({4,5,6}, {1,2,3,4,7,8})`; here the entries are numbered from 0. -/
theorem pieceNorm_gt_dimV : ∃ α : Path (ω 8 3) ⟨![2, 2, 2, 1, 1, 1, 0, 0], by decide⟩,
    List.ofFn (fun i => (α.tab i).1) = [{3, 4, 5}, {0, 1, 2, 3, 6, 7}] ∧ pieceNorm Path.R α = 288 / 5 ∧
      dimV (ω 8 3) = 56 ∧ (dimV (ω 8 3) : ℚ) < pieceNorm Path.R α := by
  have norm : pieceNorm Path.R (⟨tableau, dominant_tableau⟩ : Path _ _) = 288 / 5 := by
    rw [pieceNorm_eq (by decide +kernel) _ dominant_strip (by decide +kernel), ← Int.cast_pow, entry_sq,
      show second.pathNorm strip = 288 / 5 by decide +kernel, Int.cast_one, one_mul]
  exact ⟨_, by decide +kernel, norm, dimV_eq, lt_of_lt_of_eq (by rw [dimV_eq]; norm_num) norm.symm⟩

end QL.Remarks
