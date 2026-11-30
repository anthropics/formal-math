/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Weyl.LR
import QL.P01.Weyl.Irreducible
import QL.LinAlg.Tensor.Two
import QL.P01.Shape.Dominance
import QL.P01.Weyl.Tab
import QL.Comb.Fun
public import QL.P01.Weyl.Word
import QL.LinAlg.Tensor.Shuffle

/-! # The norms of the Pieri maps (Lemma 20.12 (b))

The number `κ(μ, S)` is defined in `QL.P01.Weyl.LR`. -/

public section

namespace QL

/-! ## Proof of Lemma 20.12 (b), Step 1: reduction to `δ = max S`

Here `δ = m + k`, and `m` is the number `i_0` of the text. -/

namespace Pieri

open Matrix Finset

open scoped Kronecker

variable {m k c : ℕ} {R R' : Type*} [CommRing R] [CommRing R'] {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### The action of `GL_(i_0)` -/

/-- The matrix that acts as `γ` on the span of `e_1, …, e_(i_0)` and trivially on the other `e_a`. -/
abbrev fixRest (k : ℕ) (γ : Matrix (Fin m) (Fin m) R) : Matrix (Fin (m + k)) (Fin (m + k)) R := blk γ 1

private theorem fixRest_map (f : R →+* R') (γ : Matrix (Fin m) (Fin m) R) :
    (fixRest k γ).map f = fixRest k (γ.map f) := by
  simp [blk, ← submatrix_map, fromBlocks_map]

private theorem fixRest_diagonal (z : Fin m → R) : fixRest k (diagonal z) = diagonal (Fin.append z 1) := by
  rw [fixRest, ← diagonal_one, blk_diagonal]
  rfl

private theorem fixRest_unit (a b : Fin m) (t : R) :
    fixRest k (1 + single a b t) = 1 + single (a.castAdd k) (b.castAdd k) t := by
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp [blk, one_apply, single, Fin.castAdd_ne_natAdd, (Fin.castAdd_ne_natAdd _ _).symm]

private theorem res_map (ρ : Rep (m + k) ι) (γ : Matrix (Fin m) (Fin m) R) :
    (ρ.mat (fixRest k (genMat m ℤ))).map (evalAt γ) = ρ.mat (fixRest k γ) := by
  rw [← ρ.mat_map, fixRest_map, genMat_map_evalAt]

/-- The restriction of a representation of `GL_δ` to `GL_(i_0)`. -/
@[expose] noncomputable def res (ρ : Rep (m + k) ι) : Rep m ι where
  coef := ρ.mat (fixRest k (genMat m ℤ))
  wt i a := ρ.wt i (a.castAdd k)
  map_mul γ γ' := by simp only [res_map, ← ρ.mat_mul]; simp [blk, fromBlocks_multiply]
  map_diagonal z := by simp [res_map, fixRest_diagonal, Rep.mat_diagonal, Fin.prod_univ_add]
  map_transpose γ := by simp only [res_map, ← ρ.mat_transpose]; simp [blk, fromBlocks_transpose]

theorem mat_res (ρ : Rep (m + k) ι) (γ : Matrix (Fin m) (Fin m) R) : (res ρ).mat γ = ρ.mat (fixRest k γ) :=
  res_map ρ γ

private theorem deriv_res (ρ : Rep (m + k) ι) (a b : Fin m) :
    (res ρ).deriv a b = ρ.deriv (a.castAdd k) (b.castAdd k) := by
  rw [Rep.deriv, mat_res, fixRest_unit, Rep.deriv]

/-! ### The space `∧^c ℝ^(i_0)` -/

/-- A subset of `[i_0]` as a subset of `[δ]`. -/
@[expose] def up (k : ℕ) (S : IndexSubset m c) : IndexSubset (m + k) c :=
  ⟨S.1.map (Fin.castAddEmb k), (card_map _).trans S.2⟩

private theorem emb_up (S : IndexSubset m c) (r : Fin c) : (up k S).increasingList r = (S.increasingList r).castAdd k :=
  DFunLike.congr_fun (IndexSubset.emb_map (Fin.castAddOrderEmb k) S) r

private theorem up_injective : Function.Injective (up k : IndexSubset m c → _) := fun _ _ h =>
  Subtype.ext (map_injective _ (congrArg Subtype.val h))

/-- The inclusion of `∧^c ℝ^(i_0)` into `∧^c ℝ^δ`. -/
@[expose] noncomputable def incl (m k c : ℕ) : Matrix (IndexSubset (m + k) c) (IndexSubset m c) ℝ :=
  compound c ((1 : Matrix _ _ ℝ).submatrix id (Fin.castAdd k))

private theorem incl_apply (T : IndexSubset (m + k) c) (S : IndexSubset m c) :
    incl m k c T S = if T = up k S then 1 else 0 := by
  rw [← one_apply, ← compound_one, incl, compound_apply, compound_apply]
  congr 1
  ext r s
  exact congrArg ((1 : Matrix _ _ ℝ) (T.increasingList r)) (emb_up (k := k) S s).symm

private theorem isEquivariant_incl : IsEquivariant (colRep m c) (res (colRep (m + k) c)) (incl m k c) := fun γ _ => by
  rw [mat_res, mat_colRep, mat_colRep, incl, ← compound_mul, ← compound_mul]
  congr 1
  ext i j
  induction i using Fin.addCases <;> simp [mul_apply, one_apply, blk, (Fin.castAdd_ne_natAdd _ _).symm]

/-- Step 1: `ε_ab` annihilates `∧^c ℝ^(i_0)` for `b > i_0`. -/
theorem deriv_mul_incl {a b : Fin (m + k)} (hb : m ≤ b) :
    ((colRep (m + k) c).deriv a b).map (Int.cast : ℤ → ℝ) * incl m k c = 0 := by
  ext W S
  simp only [mul_apply, incl, ← wedge_col]
  refine (congrFun (deriv_colRep_mulVec _) W).trans
    ((Finset.sum_apply ..).trans (sum_eq_zero fun s _ => det_eq_zero_of_row_eq_zero s fun r => ?_))
  have : b ≠ (S.increasingList s).castAdd k := fun h => by
    have := congrArg Fin.val h
    simp at this
    omega
  simp [single_mulVec, this]

/-! ### The exterior multiplication by `e_(i_0+1) ∧ … ∧ e_(h_i)` -/

/-- `μ⁻ = (μ_1, …, μ_(i_0))`. -/
@[expose] def init (μ : Shape (m + k)) : Shape m := ⟨fun a => μ (a.castAdd k), fun _ _ h => μ.antitone h⟩

variable (μ : Shape (m + k))

private theorem init_apply (a : Fin m) : init μ a = μ (a.castAdd k) := rfl

private theorem cols_init_le : (init μ).cols ≤ μ.cols :=
  Shape.colLen_eq_zero.1 (card_eq_zero.2 (filter_eq_empty_iff.2 fun _ _ => (μ.le_cols _).not_gt))

/-- The set `{i_0 + 1, …, h_i}`, empty unless `h_i > i_0` (here `j = i - 1`, and the indices start at 0). -/
@[expose] def tail (j : ℕ) : Finset (Fin (m + k)) := {a | m ≤ a.1 ∧ a.1 < μ.colLen j}

/-- Step 1: the exterior multiplication of the factors `∧^(h_i)` by `e_(i_0+1) ∧ … ∧ e_(h_i)`. -/
@[expose] noncomputable def mult : Matrix (Tab μ) (Tab (init μ)) ℝ :=
  of fun B A => ∏ j : Fin μ.cols, (shuffle ((A.col j).map (Fin.castAddEmb k)) (tail μ j) (B.col j) : ℝ)

private theorem lt_of_mem_tail {S : Finset (Fin m)} {j : ℕ} :
    ∀ s ∈ S.map (Fin.castAddEmb k), ∀ t ∈ tail μ j, s < t := by
  simp only [mem_map, tail, mem_filter_univ]
  rintro _ ⟨s, -, rfl⟩ t ht
  exact s.2.trans_le ht.1

private theorem disjoint_tail (S : Finset (Fin m)) (j : ℕ) : Disjoint (S.map (Fin.castAddEmb k)) (tail μ j) :=
  disjoint_left.2 fun s hs ht => (lt_of_mem_tail μ s hs s ht).false

private theorem col_top (j : ℕ) : (top μ).col j = ((top (init μ)).col j).map (Fin.castAddEmb k) ∪ tail μ j := by
  ext a
  simp only [mem_union, mem_map, tail, mem_filter_univ, Tab.mem_col_top, Shape.lt_colLen_iff, Shape.row_coe, init_apply]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) a
  · simp [a.2.not_ge]
  · refine ⟨fun h => .inr ⟨Nat.le_add_right .., h⟩, fun h => h.elim (fun ⟨b, hb, e⟩ => e ▸ hb) (·.2)⟩

/-- The tableau with the columns `A_i ∪ {i_0 + 1, …, h_i}`. -/
private noncomputable def lift (A : Tab (init μ)) : Tab μ := ((μ.padMatching le_rfl).word _).symm fun j =>
  ⟨(A.col j).map (Fin.castAddEmb k) ∪ tail μ j, by
    refine Eq.trans ?_ ((top μ).card_col j)
    rw [col_top, card_union_of_disjoint (disjoint_tail ..),
      card_union_of_disjoint (disjoint_tail ..), card_map, card_map, Tab.card_col, Tab.card_col]⟩

variable {μ}

private theorem eq_lift_iff {A : Tab (init μ)} {B : Tab μ} :
    B = lift μ A ↔ ∀ j : Fin μ.cols, (A.col j).map (Fin.castAddEmb k) ∪ tail μ j = B.col j := by
  rw [lift, Equiv.eq_symm_apply, funext_iff]
  simp only [Subtype.ext_iff, Shape.padMatching_word, eq_comm]

private theorem mult_apply (B : Tab μ) (A : Tab (init μ)) : mult μ B A = if B = lift μ A then 1 else 0 := by
  have e (j : ℕ) : shuffle ((A.col j).map (Fin.castAddEmb k)) (tail μ j) (B.col j) =
      if (A.col j).map (Fin.castAddEmb k) ∪ tail μ j = B.col j then 1 else 0 := by
    rw [shuffle, prod_eq_one fun s hs => prod_eq_one fun t ht => ite_eq_left (lt_of_mem_tail μ s hs t ht)]
    simp only [disjoint_tail, true_and]
  simp [mult, e, eq_lift_iff, prod_ite_zero]

private theorem lift_injective : Function.Injective (lift μ) := fun A A' h => by
  refine ((init μ).padMatching (cols_init_le μ)).word m |>.injective (Word.ext fun j => ?_)
  have e := (eq_lift_iff.1 h j).trans (eq_lift_iff.1 rfl j).symm
  rw [Shape.padMatching_word, Shape.padMatching_word]
  refine map_injective (Fin.castAddEmb k) ?_
  rw [← union_sdiff_cancel_right (disjoint_tail μ (A.col j) j), ← e, union_sdiff_cancel_right (disjoint_tail ..)]

private theorem wt_eq_sum {δ n : ℕ} {ν : Shape δ} (hn : ν.cols ≤ n) (A : Tab ν) :
    A.wt = ∑ j : Fin n, indicatorVector (A.col j) := by
  rw [← show _ = A.wt from (ν.padMatching hn).reindex.wt A]
  simp only [wordRep, Word.wt, Shape.padMatching_word]

private theorem wt_lift (A : Tab (init μ)) : (lift μ A).wt = Fin.append A.wt fun a => μ (a.natAdd m) := by
  ext a
  conv_rhs => rw [← wt_top μ]
  simp only [wt_eq_sum le_rfl (ν := μ), wt_eq_sum (cols_init_le μ), ← eq_lift_iff.1 rfl, col_top]
  induction a using Fin.addCases with | _ a => simp [indicatorVector, tail, Fin.castAdd_ne_natAdd, a.2.not_ge]

/-- Step 1: the exterior multiplication is isometric. -/
theorem transpose_mult_mul : (mult μ)ᵀ * mult μ = 1 := by
  ext A A'
  simp [mul_apply, mult_apply, one_apply, lift_injective.eq_iff, eq_comm]

/-- Step 1: the exterior multiplication commutes with `GL_(i_0)`. -/
theorem isEquivariant_mult : IsEquivariant (tabRep (init μ)) (res (tabRep μ)) (mult μ) := fun γ _ => by
  have column {N n : ℕ} (j : ℕ) :
      (of fun (W : IndexSubset (m + k) N) (S : IndexSubset m n) => (shuffle (up k S).1 (tail μ j) W.1 : ℝ)) *
      compound n γ = compound N (fixRest k γ) * of fun W S => (shuffle (up k S).1 (tail μ j) W.1 : ℝ) := by
    ext W S
    let T : IndexSubset (m + k) #(tail μ j) := ⟨tail μ j, rfl⟩
    have fixesTail (T') : compound _ (fixRest k γ) T' T = if T' = T then 1 else 0 := by
      rw [← one_apply, ← compound_one, compound_apply, compound_apply]
      congr 1
      ext r s
      obtain ⟨b, hb⟩ : ∃ b : Fin k, T.increasingList s = b.natAdd m := by
        have := (mem_filter.1 (T.increasingList_mem s)).2.1
        exact ⟨⟨T.increasingList s - m, by omega⟩, Fin.ext (by simp; omega)⟩
      rw [submatrix_apply, submatrix_apply, hb, ← submatrix_one_equiv finSumFinEquiv.symm, ← fromBlocks_one]
      generalize T'.increasingList r = a
      refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;> simp [blk, -fromBlocks_one]
    have keepsHead (S') :
        compound n (fixRest k γ) S' (up k S) = ∑ S₀, if S' = up k S₀ then compound n γ S₀ S else 0 := by
      simpa [mul_apply, incl_apply, mat_res, mat_colRep] using (congrFun₂ (isEquivariant_incl.mul_mat γ) S' S).symm
    refine Eq.trans ?_ (sum_shuffle_mul_compound (fixRest k γ) (up k S) T W)
    simp only [fixesTail, keepsHead, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, mul_sum]
    rw [sum_comm]
    simp [mul_apply, T]
  have product : mult μ =
      (of fun (B : Word _ fun j : Fin μ.cols => μ.colLen j) (A : Word _ fun j : Fin μ.cols => (init μ).colLen j) =>
      ∏ j : Fin μ.cols, (of fun W S => (shuffle (up k S).1 (tail μ j) W.1 : ℝ)) (B j) (A j)).submatrix
      ((μ.padMatching le_rfl).word _) (((init μ).padMatching (cols_init_le μ)).word _) := by
    ext
    simp [mult, up, Shape.padMatching_word]
  rw [product, mat_res, (μ.padMatching le_rfl).reindex.mat_eq, ((init μ).padMatching (cols_init_le μ)).reindex.mat_eq,
    submatrix_mul_equiv, submatrix_mul_equiv, mat_wordRep, mat_wordRep]
  refine congrArg (Matrix.submatrix · _ _)
    ((tensorMatrixOfFamily_mul ..).trans (.trans ?_ (tensorMatrixOfFamily_mul ..).symm))
  exact congrArg _ (funext fun _ => column ..)

/-- Step 1: the exterior multiplication maps `𝗉_(μ⁻)` to `𝗉_μ`. -/
theorem mult_mulVec_hw : mult μ *ᵥ hw (init μ) ℝ = hw μ ℝ := by
  ext B
  rw [hw, mulVec_single_one, col_apply, mult_apply, ← eq_lift_iff.2 fun j => (col_top μ j).symm, hw, Pi.single_apply]

/-- `V⁻`, the span of the orbit of `𝗉_μ` under `GL_(i_0)`. -/
@[expose] noncomputable def orbitSpan (μ : Shape (m + k)) : Submodule ℝ (Tab μ → ℝ) :=
  Submodule.span ℝ {x | ∃ γ : Matrix (Fin m) (Fin m) ℝ, IsUnit γ ∧ x = (res (tabRep μ)).mat γ *ᵥ hw μ ℝ}

/-- Step 1: the exterior multiplication maps `V_(μ⁻)(ℝ^(i_0))` onto `V⁻`. -/
theorem map_mult_V : (V (init μ) ℝ).map (mult μ).mulVecLin = orbitSpan μ := by
  have e (γ) : mult μ *ᵥ wordVal (init μ).len γ = (res (tabRep μ)).mat γ *ᵥ hw μ ℝ := by
    rw [wordVal_eq_mulVec_hw, ← mat_wordRep, isEquivariant_mult.mulVec_mat, mult_mulVec_hw]
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)) (Submodule.span_le.2 ?_)
  · rintro _ ⟨z, γ, hγ, rfl⟩
    exact Submodule.smul_mem _ z (Submodule.mem_comap.2 (Submodule.subset_span ⟨γ, hγ, e γ⟩))
  · rintro _ ⟨γ, -, rfl⟩
    exact ⟨_, wordVal_mem_VW γ, e γ⟩

private theorem orbitSpan_le : orbitSpan μ ≤ V μ ℝ := Submodule.span_le.2 <| by
  rintro _ ⟨γ, -, rfl⟩
  exact mat_res (tabRep μ) γ ▸ invariant_VW.mulVec_mem _ hw_mem_V

/-- Step 1: for a weight `σ` of `V⁻` and `g ≥ i_0` the first `g` coordinates of `σ` have the same sum as those of
`μ`. -/
theorem psum_wt_eq {x : Tab μ → ℝ} (hx : x ∈ orbitSpan μ) {B : Tab μ} (hB : x B ≠ 0) {g : ℕ} (hg : m ≤ g) :
    psum B.wt g = psum μ g := by
  obtain ⟨y, -, rfl⟩ := map_mult_V.ge hx
  obtain ⟨A, -, hA⟩ := exists_ne_zero_of_sum_ne_zero hB
  obtain rfl : B = lift μ A := by_contra fun h => hA (by simp [mult_apply, h])
  have e (a : Fin m) : a.1 < g := a.2.trans_le hg
  simpa [psum, sum_filter, Fin.sum_univ_add, wt_lift, e, init_apply] using (Tab.dom_wt A).sum_eq

/-- Step 1: `ε_ab` annihilates `V⁻` for `a < b` and `b > i_0`, by (20.1): `g = max {a, i_0} < b` shows that
`σ + ε_a - ε_b` is not at most `μ`. -/
theorem deriv_mulVec_orbitSpan {a b : Fin (m + k)} (hab : a < b) (hb : m ≤ b) {x : Tab μ → ℝ} (hx : x ∈ orbitSpan μ) :
    ((tabRep μ).deriv a b).map Int.cast *ᵥ x = 0 := by
  refine funext fun B' => sum_eq_zero fun B _ => mul_eq_zero.2 (or_iff_not_imp_right.2 fun hB => ?_)
  refine Int.cast_eq_zero.2 (by_contra fun h0 => ?_)
  let g := max (a.1 + 1) m
  have moved := congrArg (psum · g) (Rep.wt_of_deriv_ne_zero hab.ne h0)
  have gains : psum (Pi.single a 1) g = 1 := by simp [g, psum, Pi.single_apply]
  have keeps : psum (Pi.single b 1) g = 0 := by simp [g, psum, Pi.single_apply, hab, hb]
  have same : psum ((tabRep μ).wt B) g = psum μ g := psum_wt_eq hx hB (le_max_right ..)
  simp only [psum_add, gains, keeps, same] at moved
  exact (Nat.lt_succ_of_le ((Tab.dom_wt B').1 g)).ne moved

/-! ### The vector `ŵ⁻` -/

/-- `V⁻ ⊗ ∧^c ℝ^(i_0)`. -/
@[expose] noncomputable def orbitCol (c : ℕ) (μ : Shape (m + k)) : Submodule ℝ (Tab μ × IndexSubset (m + k) c → ℝ) :=
  tensorSpan (orbitSpan μ) (LinearMap.range (incl m k c).mulVecLin)

variable {μ' : Shape (m + k)} {S : IndexSubset m c}

theorem coe_init (h : ⇑μ' = ⇑μ + indicatorVector (up k S).1) : ⇑(init μ') = ⇑(init μ) + indicatorVector S.1 :=
  funext fun a => (congrFun h (a.castAdd k)).trans (by simp [init_apply, indicatorVector, up])

private theorem isometric_kron (x y : Tab (init μ) × IndexSubset m c → ℝ) :
    (mult μ ⊗ₖ incl m k c) *ᵥ x ⬝ᵥ (mult μ ⊗ₖ incl m k c) *ᵥ y = x ⬝ᵥ y := by
  have e : (incl m k c)ᵀ * incl m k c = 1 := by
    ext S S'
    simp [mul_apply, incl_apply, one_apply, up_injective.eq_iff, eq_comm]
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ← kroneckerMap_transpose, ← mul_kronecker_mul,
    transpose_mult_mul, e, one_kronecker_one, one_mulVec]

/-- Step 1: by Pieri's formula there is a highest weight vector `ŵ⁻` for `GL_(i_0)`, of norm one and weight `μ'`, in
`V⁻ ⊗ ∧^c ℝ^(i_0)`; it is the image of the vector `ŵ` for `(μ⁻, S)`. -/
theorem hatMinus_spec (h : ⇑μ' = ⇑μ + indicatorVector (up k S).1) {w}
    (hw : w = (mult μ ⊗ₖ incl m k c) *ᵥ hat (coe_init h)) :
    w ∈ orbitCol c μ ∧ (res (colPairRep μ c)).IsHighest (init μ') w ∧ w ⬝ᵥ w = 1 ∧
      w ∈ (colPairRep μ c).weightSpace ℝ μ' := by
  obtain ⟨mem, highest, unit⟩ := hat_spec (coe_init h)
  have norm : w ⬝ᵥ w = 1 := by rw [hw, isometric_kron, unit]
  refine ⟨?_, ?_, norm, fun p hp => ?_⟩
  · exact hw ▸ kronecker_mulVec_mem (fun x hx => map_mult_V.le ⟨x, hx, rfl⟩) (fun y _ => ⟨y, rfl⟩) mem
  · have e : IsEquivariant (colPairRep (init μ) c) (res (colPairRep μ c)) (mult μ ⊗ₖ incl m k c) := fun γ hγ => by
      rw [isEquivariant_mult.kronecker isEquivariant_incl γ hγ, mat_res, Rep.mat_kron, Rep.mat_kron, mat_res, mat_res]
    exact hw ▸ e.isHighest highest fun e => by simp [hw, e] at norm
  · refine hw ▸ sum_eq_zero fun q _ => mul_eq_zero.2 (or_iff_not_imp_left.2 fun h0 => highest.mem q fun e => hp ?_)
    replace h0 : mult μ p.1 q.1 * incl m k c p.2 q.2 ≠ 0 := h0
    rw [mult_apply, incl_apply, mul_ne_zero_iff, ite_ne_right_iff, ite_ne_right_iff] at h0
    change p.1.wt + indicatorVector p.2.1 = _
    rw [h0.1.1, h0.2.1, wt_lift]
    ext a
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simpa [indicatorVector, up, init_apply] using congrFun (show q.1.wt + indicatorVector q.2.1 = _ from e) a
    · simp [h, indicatorVector, up, Fin.castAdd_ne_natAdd]

/-- Step 1: it is a highest weight vector for `GL_δ` as well. -/
theorem isHighest_of_res {w : Tab μ × IndexSubset (m + k) c → ℝ} (hm : w ∈ orbitCol c μ)
    (hw : (res (colPairRep μ c)).IsHighest (init μ') w) (hw' : w ∈ (colPairRep μ c).weightSpace ℝ μ') :
    (colPairRep μ c).IsHighest μ' w := by
  refine Rep.isHighest_iff_deriv.2 ⟨hw.ne_zero, hw', fun a b hab => ?_⟩
  rcases lt_or_ge b.1 m with hb | hb
  · exact (Rep.isHighest_iff_deriv.1 hw).2.2 ⟨a, (Fin.lt_def.1 hab).trans hb⟩ ⟨b, hb⟩ hab ▸ by rw [deriv_res]; rfl
  refine (Submodule.span_le (p := LinearMap.ker (mulVecLin _))).2 ?_ hm
  rintro _ ⟨x, hx, _, ⟨y, rfl⟩, rfl⟩
  have derivation : ((colPairRep μ c).deriv a b).map (Int.cast : ℤ → ℝ) =
      ((tabRep μ).deriv a b).map Int.cast ⊗ₖ 1 + 1 ⊗ₖ ((colRep _ c).deriv a b).map Int.cast := by
    rw [deriv_kron]
    ext
    simp [one_apply, apply_ite (Int.cast : ℤ → ℝ)]
  change _ *ᵥ tensorOfTwo x (_ *ᵥ y) = 0
  rw [derivation, add_mulVec, kronecker_mulVec_tensorOfTwo, kronecker_mulVec_tensorOfTwo, deriv_mulVec_orbitSpan hab hb
    hx,
    mulVec_mulVec y _ (incl m k c), mulVec_mulVec y _ (incl m k c), deriv_mul_incl hb, zero_mulVec]
  simp

/-- Proof of 20.12 (b), Step 1: `ŵ⁻ = ± ŵ`, and `κ(μ, S) = κ(μ⁻, S)`. -/
theorem kappa_up (h : ⇑μ' = ⇑μ + indicatorVector (up k S).1) : kappa h = kappa (coe_init h) := by
  obtain ⟨mem, highest, norm, weight⟩ := hatMinus_spec h rfl
  have inside : orbitCol c μ ≤ VCol μ c ℝ := Submodule.span_mono fun _ ⟨x, hx, y, _, e⟩ => ⟨x, orbitSpan_le hx, y,
      trivial, e⟩
  have e : incl m k c *ᵥ Pi.single S 1 = Pi.single (up k S) 1 := by
    ext
    simp [incl_apply, Pi.single_apply]
  rw [kappa_eq h (inside mem) (isHighest_of_res mem highest weight) norm, ← e, ← mult_mulVec_hw,
    ← kronecker_mulVec_tensorOfTwo, isometric_kron, kappa]

theorem pieriNorm_eq {δ : ℕ} (μ : Shape δ) (S : Finset (Fin δ)) : μ.pieriNorm S =
    ∏ a, ∏ b, if a < b ∧ a ∉ S ∧ b ∈ S then (μ.dd a b : ℚ) / (μ.dd a b - 1) else 1 := by
  rw [Shape.pieriNorm, ← filter_mem_eq_inter.trans (univ_inter Sᶜ), prod_filter]
  refine prod_congr rfl fun a _ => ?_
  by_cases ha : a ∈ S
  · simp [ha]
  · rw [ite_eq_left (mem_compl.2 ha), ← prod_filter]
    exact prod_congr (by ext; simp [ha, and_comm]) fun _ _ => rfl

/-- Proof of 20.12 (b), Step 1: the same holds for `Π_S(μ)`, whose factors have `a < b ≤ i_0`. -/
theorem pieriNorm_up (μ : Shape (m + k)) (S : IndexSubset m c) : μ.pieriNorm (up k S).1 = (init μ).pieriNorm S.1 := by
  have e' (i : Fin m) (j : Fin k) : ¬j.natAdd m < i.castAdd k := by simp [Fin.lt_def]; omega
  have e'' (i j : Fin m) : i.castAdd k < j.castAdd k ↔ i < j := Iff.rfl
  simp [pieriNorm_eq, Fin.prod_univ_add, up, Shape.dd, init_apply, Fin.castAdd_ne_natAdd, e', e'']

end Pieri

/-! ## Steps 2 and 3, and the induction -/

section PieriNorm

open Matrix Finset Pieri

open scoped Kronecker

variable {δ c c' : ℕ} {μ μ' : Shape δ} {S : IndexSubset δ c}

private theorem isHighest_hw_head (h : c ≤ δ) :
    (colPairRep μ c).IsHighest (⇑μ + indicatorVector (head h).1) (tensorOfTwo (hw μ ℝ) (Pi.single (head h) 1)) := by
  refine ⟨fun e => by simpa [tensorOfTwo, hw] using congrFun e (top μ, head h), fun p hp => ?_, fun n hn => ?_⟩
  · rw [hw, tensorOfTwo_single, Pi.single_eq_of_ne fun e => hp (by rw [e, ← wt_top μ]; rfl)]
  · rw [Rep.mat_kron, kronecker_mulVec_tensorOfTwo, isHighest_hw.fix n hn, mat_colRep,
      compound_mulVec_head (g := n) (fun i j hij => hn.2 j i hij),
      prod_eq_one (f := fun i : Fin c => n _ _) fun i _ => hn.1 _, one_smul]

private theorem tensorOfTwo_hw_mem (y : IndexSubset δ c → ℝ) : tensorOfTwo (hw μ ℝ) y ∈ VCol μ c ℝ :=
  Submodule.subset_span ⟨_, hw_mem_V, y, trivial, rfl⟩

private theorem trace_prR (μ : Shape δ) : (prR μ).trace = dimV μ := by
  rw [Matrix.trace_eq_finrank ⟨pr_mulVec_mem_V, fun _ => mem_V_iff.1⟩, finrank_V]

/-! ### Step 2: passage to the complement of `S` -/

private theorem eq_head (H : IndexSubset δ δ) : H = head le_rfl := Subsingleton.elim ..

/-- Step 2: `V_μ ⊗ ∧^δ = V_(μ + ω_δ)`. -/
private theorem exists_reindex (μ : Shape δ) (hδ : 0 < δ) : ∃ e : Tab (μ + .ω δ δ) ≃ Tab μ × IndexSubset δ δ,
    (tabRep _).Reindex (colPairRep μ δ) e ∧ (VCol μ δ ℝ).map (LinearMap.funLeft ℝ ℝ e) = V (μ + .ω δ δ) ℝ := by
  let σ := (μ + .ω δ δ).matching (Sum.elim μ.len fun _ : Unit => δ) fun g hg => by
    rw [Shape.mult_add, ← μ.card_len_eq hg, Shape.mult_ω hδ le_rfl]
    simp only [card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, @eq_comm _ g]
    rfl
  let e := ((σ.word δ).symm.trans (Word.sumEquiv _ _)).trans ((Equiv.refl _).prodCongr (Word.uniqueEquiv _))
  have he (x : Matrix (Fin δ) (Fin δ) ℝ) (B) : wordVal (μ + .ω δ δ).len x B = wordVal μ.len x (e B).1 * x.det := by
    obtain ⟨B, rfl⟩ := (σ.word δ).surjective B
    simp only [e, Matching.wordVal_word, Equiv.trans_apply, Equiv.symm_apply_apply]
    refine (Fintype.prod_sum_type _).trans (congrArg₂ (· * ·) rfl ((Fintype.prod_unique _).trans ?_))
    refine (congrArg (wedge _) (eq_head _)).trans ((congrFun (wedge_col_castLE le_rfl x) _).trans ?_)
    rw [col_apply, compound_apply, increasingList_head]
    rfl
  refine ⟨e, (σ.reindex.symm.trans reindex_sumEquiv).trans ((Rep.Reindex.refl _).kron reindex_uniqueEquiv),
    le_antisymm (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)) (Submodule.span_le.2 ?_)⟩
  · rintro _ ⟨x, hx, y, -, rfl⟩
    have h := (Submodule.span_le (p := (V (μ + .ω δ δ) ℝ).comap (LinearMap.funLeft ℝ ℝ fun B => (e B).1))).2 (by
      rintro _ ⟨z, γ, hγ, rfl⟩
      exact Submodule.subset_span ⟨z / γ.det, γ, hγ, funext fun B => by
        simp [he, ((isUnit_iff_isUnit_det γ).1 hγ).ne_zero, mul_comm (wordVal ..), ← mul_assoc]⟩) hx
    refine Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (funext fun B => ?_) (Submodule.smul_mem _ (y (head le_rfl)) h))
    simp [tensorOfTwo_apply, eq_head (e B).2, mul_comm]
  · rintro _ ⟨z, γ, -, rfl⟩
    exact Submodule.smul_mem _ z ⟨tensorOfTwo _ fun _ => γ.det,
      Submodule.subset_span ⟨_, wordVal_mem_VW γ, _, trivial, rfl⟩,
      funext fun B => (he γ B).symm⟩

/-- Schur's lemma (Isotypic components) on `V_μ ⊗ ∧^δ = V_(μ + ω_δ)`. -/
private theorem exists_eq_smul (hδ : 0 < δ) {M : Matrix (Tab μ × IndexSubset δ δ) (Tab μ × IndexSubset δ δ) ℝ}
    (hM : IsEquivariant (colPairRep μ δ) (colPairRep μ δ) M) : ∃ s : ℝ, ∀ x ∈ VCol μ δ ℝ, M *ᵥ x = s • x := by
  obtain ⟨e, he, hV⟩ := exists_reindex μ hδ
  refine ⟨_, fun x hx => e.surjective.injective_comp_right
    (Eq.trans ?_ ((hM.submatrix he he).mulVec_eq_smul (hV.le ⟨x, hx, rfl⟩)))⟩
  rw [submatrix_mulVec_equiv]
  exact congrArg (fun y => (M *ᵥ y) ∘ e) (funext fun p => by simp)

/-- `Φ_A`, where `Φ(y) = ∑_A Φ_A(y) ⊗ e_A`. -/
private def slice (Φ : Matrix (Tab μ × IndexSubset δ c) (Tab μ') ℝ) (A : IndexSubset δ c) : Matrix (Tab μ) (Tab μ') ℝ :=
  of fun T => Φ (T, A)

/-- `Ψ : V_μ' ⊗ ∧^(δ-c) → V_μ ⊗ ∧^δ`, the composition of `Φ ⊗ 1` and the exterior product of the last two factors. -/
private noncomputable def psiMap (c' : ℕ) (Φ : Matrix (Tab μ × IndexSubset δ c) (Tab μ') ℝ) :
    Matrix (Tab μ × IndexSubset δ δ) (Tab μ' × IndexSubset δ c') ℝ :=
  (1 ⊗ₖ (wedgeMat δ c c' δ).map Int.cast) * (Φ ⊗ₖ 1).submatrix (Equiv.prodAssoc ..).symm (Equiv.refl _)

variable {Φ : Matrix (Tab μ × IndexSubset δ c) (Tab μ') ℝ}

private theorem isEquivariant_psiMap (hΦ : IsIso μ μ' c Φ) :
    IsEquivariant (colPairRep μ' c') (colPairRep μ δ) (psiMap c' Φ) :=
  (IsEquivariant.one.kronecker (isEquivariant_wedgeMat ℝ c c' δ)).mul
    ((hΦ.equivariant.kronecker .one).submatrix (.refl _) (Rep.reindex_prodAssoc ..).symm)

/-- The complement of a set. -/
private abbrev IndexSubset.co (hc : c + c' = δ) : IndexSubset δ c' ≃ IndexSubset δ c :=
  Set.powersetCard.compl (hc.trans (Fintype.card_fin δ).symm)

/-- Step 2: `Ψ(y ⊗ e_B) = ± Φ_(Bᶜ)(y) ⊗ e_[δ]`. -/
private theorem exists_psiMap_apply (hc : c + c' = δ) : ∃ z : IndexSubset δ c' → ℝ, (∀ B, z B * z B = 1) ∧
    ∀ T H y B, psiMap c' Φ (T, H) (y, B) = z B * slice Φ (IndexSubset.co hc B) T y := by
  refine ⟨fun B => shuffle B.1ᶜ B.1 univ, fun B => ?_, fun T H y B => ?_⟩
  · beta_reduce
    exact_mod_cast shuffle_mul_self disjoint_compl_left ((union_comm ..).trans (union_compl _))
  · have e : psiMap c' Φ (T, H) (y, B) = ∑ A : IndexSubset δ c, shuffle A.1 B.1 univ * Φ (T, A) y := by
      simp [psiMap, wedgeMat, mul_apply, Fintype.sum_prod_type, one_apply, IndexSubset.coe_eq_univ]
    rw [e, Fintype.sum_eq_single (IndexSubset.co hc B) fun A hA => mul_eq_zero_of_left (Int.cast_eq_zero.2
      (by_contra fun h => hA (Subtype.ext (eq_compl_iff_isCompl.2 ⟨(shuffle_ne_zero_iff.1 h).1,
        codisjoint_iff.2 (shuffle_ne_zero_iff.1 h).2⟩)))) _]
    rfl

/-- Step 2: `ΨΨ*` has trace `∑_A Tr Φ_A Φ_A* = Tr Φ*Φ = N_μ'`. -/
private theorem trace_psiMap (hc : c + c' = δ) (hΦ : IsIso μ μ' c Φ) :
    (psiMap c' Φ * (psiMap c' Φ)ᵀ).trace = dimV μ' := by
  obtain ⟨z, hz, e⟩ := exists_psiMap_apply (Φ := Φ) hc
  calc _ = ∑ A, (slice Φ A * (slice Φ A)ᵀ).trace := by
        simp only [trace, diag_apply, mul_apply, transpose_apply, Fintype.sum_prod_type, e, mul_mul_mul_comm (z _), hz,
          one_mul, ← (IndexSubset.co hc).sum_comp]
        rw [sum_comm, Fintype.sum_eq_single (head le_rfl) fun H hH => (hH (eq_head H)).elim]
        exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
    _ = (Φᵀ * Φ).trace := by
        rw [trace_mul_comm]
        simp only [trace, diag_apply, mul_apply, transpose_apply, Fintype.sum_prod_type]
        exact sum_comm
    _ = _ := by rw [hΦ.isometric, trace_prR]

/-- Step 2: `ΨΨ*` is the scalar `N_μ' / N_μ`. -/
private theorem psiMap_mul_transpose (hδ : 0 < δ) (hc : c + c' = δ) (hΦ : IsIso μ μ' c Φ) :
    psiMap c' Φ * (psiMap c' Φ)ᵀ = ((dimV μ' : ℝ) / dimV μ) • prR μ ⊗ₖ 1 := by
  obtain ⟨s, scalar⟩ := exists_eq_smul hδ ((isEquivariant_psiMap (c' := c') hΦ).mul (isEquivariant_psiMap hΦ).transpose)
  have onV : prR μ ⊗ₖ 1 * psiMap c' Φ = psiMap c' Φ := by
    obtain ⟨z, -, entry⟩ := exists_psiMap_apply (Φ := Φ) hc
    ext ⟨T, H⟩ ⟨y, B⟩
    have := congrFun (mem_VCol_iff.1 (hΦ.mem (Pi.single y 1))) (T, IndexSubset.co hc B)
    simp only [mul_apply, Fintype.sum_prod_type, entry, slice, of_apply]
    rw [mulVec_single_one, col_apply] at this
    rw [← this]
    simp [mulVec, dotProduct, Fintype.sum_prod_type, one_apply, mul_sum, mul_left_comm, Unique.eq_default H]
  have symmetric : (prR μ ⊗ₖ (1 : Matrix (IndexSubset δ δ) (IndexSubset δ δ) ℝ))ᵀ = prR μ ⊗ₖ 1 := by
    rw [← kroneckerMap_transpose, prR_transpose, transpose_one]
  have isScalar : psiMap c' Φ * (psiMap c' Φ)ᵀ = s • prR μ ⊗ₖ 1 := ext_iff_mulVec.2 fun x => by
    rw [smul_mulVec, ← scalar _ (mem_VCol_iff.2 (by
      rw [mulVec_mulVec, ← mul_kronecker_mul, prR, ← Rat.coe_castHom, ← Matrix.map_mul, pr_mul_self, Matrix.mul_one])),
      mulVec_mulVec, Matrix.mul_assoc, ← symmetric, ← transpose_mul, onV]
  have traces := trace_psiMap hc hΦ
  rw [isScalar, trace_smul, trace_kronecker, trace_prR, trace_one, Fintype.card_eq_one_iff.2 ⟨_, eq_head⟩, Nat.cast_one,
    mul_one] at traces
  rw [isScalar, ← traces, smul_eq_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 (dimV_pos μ).ne')]

/-- Step 2: `μ + ω_δ = μ' + ε_(Sᶜ)`. -/
private theorem coe_add_ω {S : Finset (Fin δ)} (h : ⇑μ' = ⇑μ + indicatorVector S) :
    ⇑(μ + .ω δ δ) = ⇑μ' + indicatorVector Sᶜ := by
  funext a
  by_cases ha : a ∈ S <;> simp [h, indicatorVector, ha, a.2]

/-- Proof of 20.12 (b), Step 2: `κ(μ, S) = κ(μ', Sᶜ) N_μ' / N_μ`, by means of `u = Ψ*(𝗉_μ ⊗ e_[δ])`. -/
private theorem kappa_compl (hδ : 0 < δ) (h : ⇑μ' = ⇑μ + indicatorVector S.1) :
    kappa h = kappa (S := (⟨S.1ᶜ, rfl⟩ : IndexSubset δ #S.1ᶜ)) (coe_add_ω h) * (dimV μ' / dimV μ) := by
  have hc : c + #S.1ᶜ = δ := by rw [card_compl, S.card, Fintype.card_fin, Nat.add_sub_cancel' S.le]
  have hΦ := isIso_iso h
  let u := (psiMap #S.1ᶜ (iso h))ᵀ *ᵥ tensorOfTwo (hw μ ℝ) (Pi.single (head le_rfl) 1)
  have norm : u ⬝ᵥ u = dimV μ' / dimV μ := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, psiMap_mul_transpose hδ hc hΦ, smul_mulVec,
      mem_VCol_iff.1 (tensorOfTwo_hw_mem _), smul_dotProduct, tensorOfTwo_hw_dotProduct]
    simp [tensorOfTwo, hw]
  have mem : u ∈ VCol μ' _ ℝ := mem_VCol_iff.2 <| by
    rw [mulVec_mulVec, ← prR_transpose, ← transpose_one, kroneckerMap_transpose, ← transpose_mul, psiMap,
      Matrix.mul_assoc, ← submatrix_id_id (prR μ' ⊗ₖ 1), ← Equiv.coe_refl, submatrix_mul_equiv, ← mul_kronecker_mul,
      hΦ.mul_prR, Matrix.mul_one]
    rfl
  have highest : (colPairRep μ' _).IsHighest ⇑(μ + .ω δ δ) u := by
    have := (isEquivariant_psiMap hΦ).transpose.isHighest (isHighest_hw_head le_rfl) fun e : u = 0 =>
      (div_pos (Nat.cast_pos.2 (dimV_pos μ')) (Nat.cast_pos.2 (dimV_pos μ))).ne' (by rw [← norm, e, zero_dotProduct])
    convert this using 1
    ext a
    simp [indicatorVector, IndexSubset.coe_eq_univ, a.2]
  have inner : (tensorOfTwo (hw μ' ℝ) (Pi.single (⟨S.1ᶜ, rfl⟩ : IndexSubset δ #S.1ᶜ) 1) ⬝ᵥ u) ^ 2 =
      (tensorOfTwo (hw μ ℝ) (Pi.single S 1) ⬝ᵥ hat h) ^ 2 := by
    obtain ⟨z, hz, e⟩ := exists_psiMap_apply (Φ := iso h) hc
    rw [tensorOfTwo_hw_dotProduct, tensorOfTwo_hw_dotProduct, hat, hw, mulVec_single_one]
    simp only [u, hw, tensorOfTwo_single, mulVec_single_one, col_apply, transpose_apply, e, mul_pow, sq (z _), hz,
      one_mul]
    exact congrArg (fun A => iso h (top μ, A) (top μ') ^ 2) (Subtype.ext (compl_compl _))
  rw [← norm, kappa_mul _ mem highest, inner, kappa]

/-! ### Step 3: induction -/

section
variable {S : Finset (Fin δ)} (h : ⇑μ' = ⇑μ + indicatorVector S)
include h

private theorem dd_add_eps (a b : Fin δ) : (μ'.dd a b : ℚ) = μ.dd a b + indicatorVector S a - indicatorVector S b := by
  simp only [Shape.dd, h, Pi.add_apply]
  push_cast
  ring

/-- Step 3, first formula: `𝖽_ab(μ') = 𝖽_ab + 1` for `a ∈ S`, `b ∉ S`. -/
private theorem one_div_pieriNorm_compl : 1 / μ'.pieriNorm Sᶜ =
    ∏ a, ∏ b, if a < b ∧ a ∈ S ∧ b ∉ S then (μ.dd a b : ℚ) / (μ.dd a b + 1) else 1 := by
  simp only [pieriNorm_eq, one_div, ← prod_inv_distrib, dd_add_eps h, mem_compl, not_not]
  refine prod_congr rfl fun a _ => prod_congr rfl fun b _ => ?_
  split_ifs with hab
  · simp [indicatorVector, hab]
  · exact inv_one

/-- Step 3, second formula, by Weyl's dimension formula. -/
private theorem dimV_div_dimV : (dimV μ' : ℚ) / dimV μ =
    (∏ a, ∏ b, if a < b ∧ a ∈ S ∧ b ∉ S then ((μ.dd a b : ℚ) + 1) / μ.dd a b else 1) *
      ∏ a, ∏ b, if a < b ∧ a ∉ S ∧ b ∈ S then ((μ.dd a b : ℚ) - 1) / μ.dd a b else 1 := by
  have e (ν : Shape δ) : (dimV ν : ℚ) = ∏ a, ∏ b, if a < b then (ν.dd a b : ℚ) / ((b : ℚ) - a) else 1 := by
    simp only [dimV_eq_prod, ← prod_filter, filter_lt_eq_Ioi]
  simp only [e, ← prod_mul_distrib, ← prod_div_distrib, dd_add_eps h]
  refine prod_congr rfl fun a _ => prod_congr rfl fun b _ => ?_
  by_cases hab : a < b
  · have h₁ : (μ.dd a b : ℚ) ≠ 0 := Int.cast_ne_zero.2 (μ.dd_pos hab).ne'
    have h₂ : (b : ℚ) - a ≠ 0 := sub_ne_zero.2 (Nat.cast_lt.2 hab).ne'
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
      simp [hab, ha, hb, indicatorVector, h₁, h₂, div_div_div_cancel_right₀]
  · simp [hab]

/-- Step 3: the product of the two is `1 / Π_S(μ)`. -/
private theorem one_div_pieriNorm : 1 / μ'.pieriNorm Sᶜ * (dimV μ' / dimV μ) = 1 / μ.pieriNorm S := by
  rw [one_div_pieriNorm_compl h, dimV_div_dimV h]
  simp only [pieriNorm_eq, one_div, ← prod_inv_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun a _ => prod_congr rfl fun b _ => ?_
  by_cases hab : a < b
  · have h₁ : (0 : ℚ) < μ.dd a b := Int.cast_pos.2 (μ.dd_pos hab)
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [hab, ha, hb]
    field_simp
  · simp [hab]

end

/-- Proof of 20.12 (b): for `S = ∅` both `κ(μ, S)` and `Π_S(μ)` are `1`. -/
private theorem kappa_of_empty (h : ⇑μ' = ⇑μ + indicatorVector S.1) (empty : S.1 = ∅) :
    kappa h = 1 ∧ μ.pieriNorm S.1 = 1 := by
  obtain rfl : c = 0 := by rw [← S.card, empty, card_empty]
  obtain rfl : S = head δ.zero_le := Subtype.ext (empty.trans (card_eq_zero.1 (IndexSubset.card _)).symm)
  rw [kappa_eq h (tensorOfTwo_hw_mem _) (h.symm ▸ isHighest_hw_head δ.zero_le) (by simp [hw, tensorOfTwo_single]),
    empty]
  simp [hw, tensorOfTwo_single, Shape.pieriNorm]

/-- A set of indices below `i_0` is a subset of `[i_0]`. -/
private theorem exists_up_eq {m k : ℕ} {S : IndexSubset (m + k) c} (below : ∀ a ∈ S.1, a.1 < m) :
    ∃ T : IndexSubset m c, up k T = S := by
  have image : (S.1.preimage _ (Fin.castAddEmb k).injective.injOn).map (Fin.castAddEmb k) = S.1 := by
    ext a
    simpa using ⟨fun ⟨b, hb, e⟩ => e ▸ hb, fun ha => ⟨⟨a, below a ha⟩, ha, rfl⟩⟩
  exact ⟨⟨_, (card_map _).symm.trans (image ▸ S.card)⟩, Subtype.ext image⟩

/-- Step 3: if `δ = i_0 ∈ S`, then `δ ∉ Sᶜ`, so that `max Sᶜ < i_0`. -/
private theorem sup_compl_lt {m k : ℕ} {T : IndexSubset m c} (pos : 0 < m) (max : (up k T).1.sup (·.1 + 1) = m) :
    T.1ᶜ.sup (·.1 + 1) < m := by
  have nonempty : (up k T).1.Nonempty := nonempty_iff_ne_empty.2 fun empty => by simp [empty] at max; omega
  obtain ⟨_, mem, attained⟩ := exists_mem_eq_sup (up k T).1 nonempty (·.1 + 1)
  obtain ⟨last, inside, rfl⟩ := mem_map.1 mem
  have value : last.1 + 1 = m := attained.symm.trans max
  refine (Finset.sup_lt_iff pos).2 fun a outside => ?_
  have other : a.1 ≠ last.1 := fun same => mem_compl.1 outside (Fin.ext same ▸ inside)
  omega

/-- Proof of 20.12 (b): `κ(μ, S) = 1 / Π_S(μ)`, by induction on `i_0 = max S`, simultaneously for all `δ` and `μ`. -/
private theorem kappa_eq_one_div (h : ⇑μ' = ⇑μ + indicatorVector S.1) : kappa h = 1 / μ.pieriNorm S.1 := by
  induction max : S.1.sup (·.1 + 1) using Nat.strong_induction_on generalizing δ c with | h m ih =>
  have below (a) (ha : a ∈ S.1) : a.1 < m := (le_sup (f := (·.1 + 1)) ha).trans_eq max
  rcases m.eq_zero_or_pos with rfl | pos
  · obtain ⟨one, one'⟩ := kappa_of_empty h (eq_empty_of_forall_notMem fun a ha => Nat.not_lt_zero _ (below a ha))
    rw [one, one', Rat.cast_one, div_one]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (max ▸ Finset.sup_le fun a _ => a.2 : m ≤ δ)
  obtain ⟨T, rfl⟩ := exists_up_eq below
  rw [kappa_up h, pieriNorm_up, kappa_compl pos, ih _ (sup_compl_lt pos max) _ rfl]
  simpa using congrArg (Rat.cast : ℚ → ℝ) (one_div_pieriNorm (coe_init h))

/-- PAPER. Lemma 20.12 (b): `W_(μ,S) W_(μ,S)*` is the scalar `Π_S(μ)`. -/
theorem pieriW_mul_transpose (h : ⇑μ' = ⇑μ + indicatorVector S.1) :
    pieriW μ μ' S * (pieriW μ μ' S)ᵀ = μ.pieriNorm S.1 • pr μ' :=
  pieriW_mul_transpose_of_kappa h (kappa_eq_one_div h)

end PieriNorm

end QL
