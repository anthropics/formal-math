/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartThree
public import QLStatement.P01.Three.Maps
public import QLStatement.Base.Lattice.Hull
public import QLStatement.Base.Number.Quotients
public import QLStatement.Base.Math.Ring
public import QLStatement.Base.Model.Complexity
public import PaperDetails.Common.ProgramCode
public import PaperDefs.Common.Circuits
public import QLStatement.Base.Model.Quantum
public import QLStatement.Base.Registers.Distance
import QL.Papers.P01.Tensor
import QL.P01.Square.Pieces
import QL.P01.Square.Cauchy
import QL.P01.Square.Theorem
import QL.P01.Square.Alpha
import QL.P01.Weyl.Decomp
import QL.LinAlg.Tensor.Two
import QL.LinAlg.Tensor.Family

/-! # Paper 1, Theorem 21.2 in the words of `PaperDetails` -/

public section

namespace QL.P01

open Matrix Shape Square NumberField
open scoped Kronecker

variable {δ g m : ℕ} {hg : g ∈ Set.Ioo 0 δ} {F : Type} [Field F]

private theorem flagSpan_eq {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) : flagSpan δ d F = VW δ d F := rfl

/-! ## The index set -/

/-- The lengths of the columns. -/
private def index (α : Alpha hg m) : SquareIndex δ g m :=
  ⟨fun i => ⟨α.sh.colLen i, Nat.lt_succ_of_le (α.colLen_le i)⟩, fun _ _ le => α.sh.colLen_antitone le⟩

private theorem shape_index (α : Alpha hg m) : (index α).shape = α.nu := funext fun a => by
  let σ := α.nu.matching _ α.card_lens_eq
  have columns : Finset.card {j | a < α.nu.len j} = α.nu a :=
    (card_rev _ (a < α.nu.colLen ·)).trans ((α.nu.card_lt_colLen le_rfl a).trans (α.nu.row_coe a))
  refine .trans (Finset.card_bij (fun i hi => (σ.equiv ⟨i, (Finset.mem_filter.1 hi).2.ne_bot⟩).1) (fun i hi => ?_)
    (fun i _ j _ e => congrArg Subtype.val (σ.equiv.injective (Subtype.ext e))) fun j hj => ?_) columns
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (σ.len_eq _).symm ▸ (Finset.mem_filter.1 hi).2⟩
  · obtain ⟨i, hi⟩ := σ.equiv.surjective ⟨j, (Finset.mem_filter.1 hj).2.ne_bot⟩
    have long : a < α.lens i := σ.len_eq i ▸ hi ▸ (Finset.mem_filter.1 hj).2
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, long⟩, congrArg Subtype.val hi⟩

private theorem size_index (α : Alpha hg m) : (index α).size = α.size :=
  (Fin.sum_univ_eq_sum_range α.sh.colLen m).trans (α.sh.size_eq_sum_colLen α.cols_le).symm

private theorem before_index {α β : Alpha hg m} : (index α).Before (index β) ↔ α < β := by
  rw [SquareIndex.Before, size_index, size_index, shape_index, shape_index, Alpha.lt_iff]

private theorem index_bijective : Function.Bijective (index (hg := hg) (m := m)) := by
  refine ⟨fun α β e => Alpha.nu_injective (DFunLike.coe_injective (by rw [← shape_index, e, shape_index])),
    fun c => ?_⟩
  let κ : Shape m := ⟨fun i => c.1 i, fun i j le => c.2 i j le⟩
  have few : κ.cols ≤ min g (δ - g) := by
    unfold cols Shape.row extendByZero
    split
    exacts [Nat.le_of_lt_succ (c.1 _).2, Nat.zero_le _]
  have fits : κ.cols ≤ δ := by omega
  refine ⟨⟨κ.conjTo δ, mem_Aset.2 ⟨?_, ?_⟩⟩, Subtype.ext (funext fun i => Fin.ext ?_)⟩
  · exact (row_conjTo fits 0).trans_le (κ.colLen_le 0)
  · exact (row_conjTo fits _).trans (colLen_eq_zero.2 few)
  · exact (colLen_conjTo fits i).trans (κ.row_coe i)

private theorem index_induction (hg : g ∈ Set.Ioo 0 δ) {p : SquareIndex δ g m → Prop}
    (h : ∀ α : Alpha hg m, p (index α)) (c) : p c :=
  have ⟨α, e⟩ := (index_bijective (hg := hg)).2 c
  e ▸ h α

/-! ## The maps -/

variable (δ g m F) in
private noncomputable abbrev power : Submodule F ((Fin m → IndexSubset δ g) → F) := VW δ (fun _ : Fin m => g) F

variable (δ g m) in
private noncomputable abbrev both : Matrix (PairIndex δ g m) (PairIndex δ g m) ℚ :=
  projOf (power δ g m ℚ) ⊗ₖ projOf (power δ g m ℚ)

private noncomputable def maps (c : SquareIndex δ g m) : Matrix (TensorIndex δ c.columns) (PairIndex δ g m) ℚ :=
  projOf (VW δ c.columns ℚ) * c.exchange * both δ g m

private theorem areSquareMaps : AreSquareMaps (maps (δ := δ) (g := g) (m := m)) :=
  ⟨_, by rw [flagSpan_eq]; exact isProj_projOf _, fun _ => ⟨_, by rw [flagSpan_eq]; exact isProj_projOf _, rfl⟩⟩

private noncomputable def pairs (hg : g ∈ Set.Ioo 0 δ) (m : ℕ) :
    PairIndex δ g m ≃ Tab (m • ω δ g) × Tab (m • ω δ g) :=
  (powEquiv hg m).prodCongr (powEquiv hg m)

/-- The basis of `𝒯_ν(α)`. -/
private noncomputable def tabs (α : Alpha hg m) : TensorIndex δ (index α).columns ≃ Tab α.nu := α.tabEquiv

private theorem both_eq (hg : g ∈ Set.Ioo 0 δ) :
    both δ g m = (pr (m • ω δ g) ⊗ₖ pr (m • ω δ g)).submatrix (pairs hg m) (pairs hg m) := by
  rw [both, power, ((m • ω δ g).matching _ (card_const_eq hg m)).projOf_VW]
  rfl

private theorem proj_index (α : Alpha hg m) :
    projOf (VW δ (index α).columns ℚ) = (pr α.nu).submatrix (tabs α) (tabs α) :=
  (α.nu.matching _ α.card_lens_eq).projOf_VW

private theorem exchange_index (α : Alpha hg m) :
    (index α).exchange = (α.pi.map Int.cast).submatrix (tabs α) (pairs hg m) := by
  ext B p
  change _ = ((∏ i : Fin m, piC δ g (α.sh.colLen i)
    (α.tabEquiv.symm (α.tabEquiv B) (.inl i), α.tabEquiv.symm (α.tabEquiv B) (.inr i))
    ((powEquiv hg m).symm (powEquiv hg m p.1) i, (powEquiv hg m).symm (powEquiv hg m p.2) i) : ℤ) : ℚ)
  erw [α.tabEquiv.symm_apply_apply B, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

private theorem maps_index (α : Alpha hg m) : maps (index α) = α.R.submatrix (tabs α) (pairs hg m) := by
  rw [maps, proj_index, exchange_index, both_eq hg, Alpha.R, ← submatrix_mul_equiv _ _ _ (pairs hg m),
    ← submatrix_mul_equiv _ _ _ (tabs α)]

private noncomputable def norm (c : SquareIndex δ g m) (hg : g ∈ Set.Ioo 0 δ) : ℚ :=
  pieceNorm Alpha.R ((Equiv.ofBijective _ (index_bijective (hg := hg))).symm c)

private theorem norm_index (α : Alpha hg m) : norm (index α) hg = pieceNorm Alpha.R α :=
  congrArg (pieceNorm Alpha.R) (Equiv.ofBijective_symm_apply_apply _ index_bijective α)

section
variable (hg)
include hg

private theorem norm_pos (c : SquareIndex δ g m) : 0 < norm c hg := by
  induction c using index_induction hg with | _ α
  exact norm_index α ▸ (decompHyp hg m).pieceNorm_pos α

private theorem mul_self (c : SquareIndex δ g m) : maps c * (maps c)ᵀ = norm c hg • projOf (VW δ c.columns ℚ) := by
  induction c using index_induction hg with | _ α
  rw [maps_index, proj_index, norm_index, transpose_submatrix, submatrix_mul_equiv, (decompHyp hg m).mul_transpose]
  rfl

private theorem mul_other {c c' : SquareIndex δ g m} (ne : c ≠ c') : maps c * (maps c')ᵀ = 0 := by
  induction c using index_induction hg
  induction c' using index_induction hg
  rw [maps_index, maps_index, transpose_submatrix, submatrix_mul_equiv,
    (decompHyp hg m).orth _ _ fun e => ne (congrArg index e)]
  rfl

private theorem sum_maps : ∑ c : SquareIndex δ g m, (norm c hg)⁻¹ • ((maps c)ᵀ * maps c) = both δ g m := by
  rw [← (index_bijective (hg := hg)).sum_comp, both_eq hg, ← (decompHyp hg m).sum_proj]
  ext p q
  simp only [maps_index, norm_index, transpose_submatrix, submatrix_mul_equiv, submatrix_apply, Matrix.sum_apply,
    Matrix.smul_apply]

private theorem exchange_mul {c c' : SquareIndex δ g m} (le : ¬c.Before c') :
    c.exchange * (maps c')ᵀ = maps c * (maps c')ᵀ := by
  induction c using index_induction hg
  induction c' using index_induction hg
  rw [maps_index, maps_index, exchange_index, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    (decompHyp hg m).natural_mul_transpose (not_lt.1 (mt before_index.2 le))]

private theorem equivariant (c : SquareIndex δ g m) (γ : Matrix (Fin δ) (Fin δ) ℚ) (unit : IsUnit γ) :
    maps c * (wordMat (fun _ : Fin m => g) γ ⊗ₖ wordMat (fun _ : Fin m => g) γ) = wordMat c.columns γ * maps c := by
  induction c using index_induction hg with | _ α
  have source : wordMat (fun _ : Fin m => g) γ ⊗ₖ wordMat (fun _ : Fin m => g) γ =
      ((pairRep _ _).mat γ).submatrix (pairs hg m) (pairs hg m) := by
    rw [Rep.mat_kron, mat_wordRep]
    let σ := (m • ω δ g).matching _ (card_const_eq hg m)
    exact Matrix.ext fun p q => (congrArg₂ (· * ·) (σ.wordMat_word γ p.1 q.1) (σ.wordMat_word γ p.2 q.2)).symm
  have target : wordMat (index α).columns γ = ((tabRep α.nu).mat γ).submatrix (tabs α) (tabs α) := by
    rw [mat_wordRep]
    exact Matrix.ext fun A B => ((α.nu.matching _ α.card_lens_eq).wordMat_word γ A B).symm
  rw [maps_index, source, target, submatrix_mul_equiv, submatrix_mul_equiv, α.R_mem.1 γ unit]

private theorem swap_maps (c : SquareIndex δ g m) : (maps c).submatrix id Prod.swap = (-1 : ℚ) ^ c.size • maps c := by
  induction c using index_induction hg with | _ α
  rw [maps_index, size_index]
  exact congrArg (·.submatrix (tabs α) (pairs hg m)) α.R_swap

end

private theorem both_mul (c : SquareIndex δ g m) : both δ g m * (maps c)ᵀ = (maps c)ᵀ := by
  rw [maps, transpose_mul, ← Matrix.mul_assoc, both, ← projOf_tensorSpan, transpose_projOf, projOf_mul_self]

private theorem proj_mul (c : SquareIndex δ g m) : projOf (VW δ c.columns ℚ) * maps c = maps c := by
  rw [maps, ← Matrix.mul_assoc, ← Matrix.mul_assoc, projOf_mul_self]

section
variable [CharZero F]

private theorem mem_square {x : PairIndex δ g m → F} : x ∈ squareSpace δ g m F ↔ (both δ g m).map (↑) *ᵥ x = x := by
  rw [squareSpace, flagSpan_eq, ← extQ_VW, ← extQ_tensorSpan, mem_extQ_iff, projOf_tensorSpan]

private theorem mem_flag {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {y : TensorIndex δ d → F} :
    y ∈ flagSpan δ d F ↔ (projOf (VW δ d ℚ)).map (↑) *ᵥ y = y := by
  rw [flagSpan_eq, ← extQ_VW, mem_extQ_iff]

private theorem adjoint_mem (c : SquareIndex δ g m) (y : TensorIndex δ c.columns → F) :
    (maps c)ᵀ.map (↑) *ᵥ y ∈ squareSpace δ g m F := by
  rw [mem_square, mulVec_mulVec, ← Rat.coe_castHom, ← Matrix.map_mul, both_mul]

private theorem maps_mem (c : SquareIndex δ g m) (x : PairIndex δ g m → F) :
    (maps c).map (↑) *ᵥ x ∈ flagSpan δ c.columns F := by
  rw [mem_flag, mulVec_mulVec, ← Rat.coe_castHom, ← Matrix.map_mul, proj_mul]

variable (hg)
include hg

private theorem maps_adjoint (c : SquareIndex δ g m) {y : TensorIndex δ c.columns → F}
    (hy : y ∈ flagSpan δ c.columns F) : (maps c).map (↑) *ᵥ (maps c)ᵀ.map (↑) *ᵥ y = (norm c hg : F) • y := by
  conv_rhs => rw [← mem_flag.1 hy, ← smul_mulVec]
  rw [mulVec_mulVec, ← Rat.coe_castHom, ← Matrix.map_mul, mul_self hg]
  congr 1
  ext
  simp

private theorem maps_other {c c' : SquareIndex δ g m} (ne : c ≠ c') (y : TensorIndex δ c'.columns → F) :
    (maps c).map (↑) *ᵥ (maps c')ᵀ.map (↑) *ᵥ y = 0 := by
  rw [mulVec_mulVec, ← Rat.coe_castHom, ← Matrix.map_mul, mul_other hg ne, Matrix.map_zero _ (map_zero _),
    zero_mulVec]

private theorem sum_parts {x : PairIndex δ g m → F} (hx : x ∈ squareSpace δ g m F) :
    ∑ c, (norm c hg : F)⁻¹ • (maps c)ᵀ.map (↑) *ᵥ (maps c).map (↑) *ᵥ x = x := by
  refine Eq.trans ?_ (mem_square.1 hx)
  simp only [← sum_maps hg, mulVec_mulVec, ← Rat.coe_castHom, ← Matrix.map_mul, ← smul_mulVec, ← Matrix.sum_mulVec]
  congr 1
  ext
  simp [Matrix.sum_apply]

/-- A form is the sum of its components, and of nothing else. -/
private theorem components (f : PairIndex δ g m → F) (u : ∀ c : SquareIndex δ g m, TensorIndex δ c.columns → F) :
    (∀ x ∈ squareSpace δ g m F, f ⬝ᵥ x = ∑ c, u c ⬝ᵥ (maps c).map (↑) *ᵥ x) ↔
      ∀ c : SquareIndex δ g m, ∀ y ∈ flagSpan δ c.columns F, u c ⬝ᵥ y = f ⬝ᵥ (maps c)ᵀ.map (↑) *ᵥ y / norm c hg := by
  have unit (c : SquareIndex δ g m) : (norm c hg : F) ≠ 0 := Rat.cast_ne_zero.2 (norm_pos hg c).ne'
  refine ⟨fun sum c y hy => ?_, fun parts x hx => ?_⟩
  · rw [sum _ (adjoint_mem c y), Finset.sum_eq_single c (fun c' _ ne => by rw [maps_other hg ne, dotProduct_zero])
      (by simp), maps_adjoint hg c hy, dotProduct_smul, smul_eq_mul, mul_div_cancel_left₀ _ (unit c)]
  · conv_lhs => rw [← sum_parts hg hx, dotProduct_sum]
    exact Finset.sum_congr rfl fun c _ => by
      rw [parts c _ (maps_mem c x), dotProduct_smul, smul_eq_mul, div_eq_inv_mul]

end

private theorem elementary (c : SquareIndex δ g m) :
    ∃ A, IsElementary δ (Sum.elim (fun _ : Fin m => g) fun _ : Fin m => g) c.columns A ∧
      c.exchange.submatrix id (Equiv.sumPiEquivProdPi _) = A.map (↑) := by
  have factors : Function.Bijective fun p : Σ _ : Fin m, Unit ⊕ Unit =>
      (Sum.map (fun _ => p.1) (fun _ => p.1) p.2 : Fin m ⊕ Fin m) :=
    (Fintype.bijective_iff_surjective_and_card _).2
      ⟨Sum.rec (fun i => ⟨⟨i, .inl ()⟩, rfl⟩) fun i => ⟨⟨i, .inr ()⟩, rfl⟩, by simp [mul_two]⟩
  have product : ElemIn (Word.sumEquiv (fun _ : Fin m => g) fun _ : Fin m => g) (.refl (Word δ c.columns))
      (of fun B p => ∏ i : Fin m, piC δ g (c.1 i) (B (.inl i), B (.inr i)) (p.1 i, p.2 i)) :=
    (QL.IsElementary.pi fun i : Fin m => isElementary_piC (δ := δ)
      ((Nat.le_of_lt_succ (c.1 i).2).trans (min_le_left ..))).of_bijective
      factors factors (by rintro ⟨_, _ | _⟩ <;> rfl) (by rintro ⟨_, _ | _⟩ <;> rfl) fun _ _ => rfl
  exact ⟨_, isElementary_of product, rfl⟩

private theorem order (hg : g ∈ Set.Ioo 0 δ) : IsStrictTotalOrder (SquareIndex δ g m) SquareIndex.Before where
  trichotomous c c' later earlier := by
    induction c using index_induction hg with | _ α
    induction c' using index_induction hg with | _ β
    exact congrArg index (le_antisymm (not_lt.1 (mt before_index.2 earlier)) (not_lt.1 (mt before_index.2 later)))
  irrefl c := by
    induction c using index_induction hg with | _ α
    exact mt before_index.1 (lt_irrefl α)
  trans c c' c'' := by
    induction c using index_induction hg with | _ α
    induction c' using index_induction hg with | _ β
    induction c'' using index_induction hg with | _ γ
    exact fun h h' => before_index.2 ((before_index.1 h).trans (before_index.1 h'))

theorem theorem_21_2a : Theorem_21_2a := fun δ g m pos lt _ => by
  have hg : g ∈ Set.Ioo 0 δ := ⟨pos, lt⟩
  have parts {x} (hx : x ∈ squareSpace δ g m ℚ) : ∑ c, (norm c hg)⁻¹ • (maps c)ᵀ *ᵥ maps c *ᵥ x = x := by
    simpa only [map_ratCast_self, Rat.cast_id] using sum_parts hg hx
  have same (c : SquareIndex δ g m) y (hy : y ∈ flagSpan δ c.columns ℚ) : maps c *ᵥ (maps c)ᵀ *ᵥ y = norm c hg • y := by
    simpa only [map_ratCast_self, Rat.cast_id] using maps_adjoint hg c hy
  have zero x (hx : x ∈ squareSpace δ g m ℚ) (killed : ∀ c, maps c *ᵥ x = 0) : x = 0 := by
    simpa [killed] using (parts hx).symm
  have adjoint c y : (maps c)ᵀ *ᵥ y ∈ squareSpace δ g m ℚ := by simpa only [map_ratCast_self] using adjoint_mem c y
  refine ⟨maps, areSquareMaps,
    ⟨inferInstance, order hg, fun c => ⟨equivariant hg c, fun x => ?_, adjoint c⟩, elementary,
    fun y hy => existsUnique_of_exists_of_unique ⟨∑ c, (norm c hg)⁻¹ • (maps c)ᵀ *ᵥ y c,
      sum_mem fun c _ => Submodule.smul_mem _ _ (adjoint c _), fun c => ?_⟩ fun x x' hx hx' => ?_,
    fun c x hx killed => ?_⟩, fun c => ?_, fun _ _ => mul_other hg, zero, fun c c' ne below => ?_, fun c c' e => ?_,
    (norm · hg), fun c => ⟨norm_pos hg c, same c⟩, fun F _ _ => ⟨?_, components hg⟩⟩
  · simpa only [map_ratCast_self] using maps_mem (F := ℚ) c x
  · rw [mulVec_sum, Finset.sum_eq_single c (fun c' _ ne => by
      rw [mulVec_smul, mulVec_mulVec, mul_other hg ne.symm, zero_mulVec, smul_zero]) (by simp), mulVec_smul,
      same c _ (hy c), inv_smul_smul₀ (norm_pos hg c).ne']
  · exact sub_eq_zero.1 (zero _ (sub_mem hx.1 hx'.1) fun c => by rw [mulVec_sub, hx.2, hx'.2, sub_self])
  · rw [← parts hx, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    by_cases later : c.Before c'
    · simp [killed c' later]
    · rw [mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec _ (maps c), exchange_mul hg later]
  · induction c using index_induction hg with | _ α
    rw [maps_index]
    exact fun e => (decompHyp hg m).ne_zero α
      (by simpa using congrArg (·.submatrix (tabs α).symm (pairs hg m).symm) e)
  · induction c using index_induction hg with | _ α
    induction c' using index_induction hg with | _ β
    rw [shape_index, shape_index] at below
    refine before_index.2 (Alpha.lt_of_nu_lt (lt_of_le_of_ne ⟨below.1, ?_⟩ fun e =>
      ne (congrArg index (Alpha.nu_injective e).symm)))
    rw [psum_of_le _ le_rfl, psum_of_le _ le_rfl]
    exact below.2
  · induction c using index_induction hg with | _ α
    induction c' using index_induction hg with | _ β
    rw [shape_index, shape_index] at e
    rw [Alpha.nu_injective (DFunLike.coe_injective e)]
  · rintro c c' ne _ ⟨y, -, rfl⟩ _ ⟨y', -, rfl⟩
    rw [mulVecLin_apply, mulVecLin_apply, transpose_map, mulVec_transpose, ← dotProduct_mulVec, maps_other hg ne,
      dotProduct_zero]

/-! ## The Cartan component -/

/-- The empty partition. -/
private abbrev empty (δ g m : ℕ) : SquareIndex δ g m := ⟨0, fun _ _ _ => le_rfl⟩

private theorem index_bot : index (⊥ : Alpha hg m) = empty δ g m :=
  Subtype.ext (funext fun i => Fin.ext (colLen_eq_zero.2 (by simp)))

private theorem mem_cartan {t : Tab (m • ω δ g) × Tab (m • ω δ g) → F} :
    t ∘ pairs hg m ∈ cartanSpace δ g m F ↔ t ∈ Vsq (m • ω δ g) F := by
  let e : (Fin m ⊕ Fin m → IndexSubset δ g) ≃ _ := (Equiv.sumArrowEquivProdArrow _ _ _).trans (pairs hg m)
  have flag (x : Matrix (Fin δ) (Fin δ) F) : tensorOfTwo (wordVal _ x) (wordVal _ x) ∘ e = wordVal (fun _ => g) x :=
    funext fun A => (congrArg₂ (· * ·) (Matching.wordVal_word ..) (Matching.wordVal_word ..)).trans
      (Fintype.prod_sum_type fun i => wedge (fun r => x.col (r.castLE (A i).le)) (A i)).symm
  change t ∘ e ∈ flagSpan δ _ F ↔ _
  rw [flagSpan_eq, Vsq_eq_span]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have back := (Submodule.span_le (p := .comap (LinearMap.funLeft F F e.symm) (.span F
      {z | ∃ y, QL.IsFlagTensor (m • ω δ g).len y ∧ z = tensorOfTwo y y}))).2 ?_ h
    · simpa [LinearMap.funLeft, Function.comp_assoc] using back
    rintro _ ⟨z, x, unit, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, map_smul, ← flag]
    refine Submodule.smul_mem _ z (Submodule.subset_span ⟨_, ⟨1, x, unit, (one_smul ..).symm⟩, ?_⟩)
    exact funext fun p => congrArg (tensorOfTwo _ _) (e.apply_symm_apply p)
  · refine (Submodule.span_le (p := .comap (LinearMap.funLeft F F e) (VW δ (fun _ => g) F))).2 ?_ h
    rintro _ ⟨_, ⟨z, x, unit, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨z * z, x, unit, funext fun A =>
      (mul_mul_mul_comm ..).trans (congrArg _ (congrFun (flag x) A))⟩

private theorem mem_piece (α : Alpha hg m) {t : Tab (m • ω δ g) × Tab (m • ω δ g) → F} :
    t ∘ pairs hg m ∈ squarePiece maps F (index α) ↔ t ∈ piece F Alpha.R α := by
  have image (y : Tab α.nu → F) : (maps (index α))ᵀ.map Rat.cast *ᵥ (y ∘ (tabs α)) =
      (α.Rᵀ.map Rat.cast *ᵥ y) ∘ pairs hg m := by
    rw [maps_index, transpose_submatrix, ← submatrix_map, submatrix_mulVec_equiv, Function.comp_assoc,
      Equiv.self_comp_symm, Function.comp_id]
  have flag (y : Tab α.nu → F) : y ∘ (tabs α) ∈ flagSpan δ (index α).columns F ↔ y ∈ V α.nu F := by
    rw [flagSpan_eq]
    exact Matching.comp_mem_VW _
  refine ⟨fun ⟨y, hy, e⟩ => ?_, fun ⟨y, hy, e⟩ => ⟨_, (flag y).2 hy, (image y).trans (congrArg (· ∘ _) e)⟩⟩
  obtain ⟨y, rfl⟩ := (tabs α).injective.surjective_comp_right' (fun _ => 0) y
  exact ⟨y, (flag y).1 hy, (pairs hg m).surjective.injective_comp_right ((image y).symm.trans e)⟩

private theorem piece_empty [CharZero F] (hg : g ∈ Set.Ioo 0 δ) :
    (squarePiece maps F (empty δ g m) : Set _) = cartanSpace δ g m F := Set.ext fun x => by
  obtain ⟨t, rfl⟩ := (pairs hg m).injective.surjective_comp_right' (fun _ => 0) x
  rw [← index_bot (hg := hg), SetLike.mem_coe, mem_piece, mem_cartan, piece_bot]

/-- `R_∅` is the projection onto `I_∅`, as `π_∅` is the identity. -/
private theorem maps_empty (hg : g ∈ Set.Ioo 0 δ) (B p) : maps (empty δ g m) B p =
    projOf (squarePiece maps ℚ (empty δ g m)) (fun i => B (.inl i), fun i => B (.inr i)) p := by
  let e : TensorIndex δ (empty δ g m).columns ≃ PairIndex δ g m := Equiv.sumPiEquivProdPi _
  let σ : Matching (fun _ : Fin m ⊕ Fin m => g) (empty δ g m).columns := .ofEquiv (.refl _) (by rintro (i | i) <;> rfl)
  have space (y) : y ∈ VW δ (empty δ g m).columns ℚ ↔ y ∘ e.symm ∈ squarePiece maps ℚ (empty δ g m) := by
    rw [← SetLike.mem_coe (p := squarePiece ..), piece_empty hg, ← σ.comp_mem_VW, ← flagSpan_eq]
    refine iff_of_eq (congrArg (· ∈ flagSpan δ _ ℚ) (funext fun A => congrArg y (Word.ext ?_)))
    rintro (i | i) <;> exact Matching.ofEquiv_word ..
  have identity : (empty δ g m).exchange = (1 : Matrix _ _ ℚ).submatrix e id := by
    ext B p
    have factors := Finset.prod_congr (s₁ := Finset.univ) rfl fun (i : Fin m) _ =>
      congrFun₂ (piC_zero (δ := δ) (g := g)) (B (.inl i), B (.inr i)) (p.1 i, p.2 i)
    refine (congrArg Int.cast factors).trans ?_
    simp only [one_apply, Finset.prod_ite_zero, Finset.prod_const_one, submatrix_apply, id, Int.cast_ite, Int.cast_one,
      Int.cast_zero]
    exact if_congr ⟨fun h => Prod.ext (funext fun i => congrArg Prod.fst (h i (Finset.mem_univ i)))
      (funext fun i => congrArg Prod.snd (h i (Finset.mem_univ i))), fun h i _ => h ▸ rfl⟩ rfl rfl
  have inside : projOf (squarePiece maps ℚ (empty δ g m)) * both δ g m =
      projOf (squarePiece maps ℚ (empty δ g m)) := by
    refine transpose_injective ?_
    rw [transpose_mul, both, ← projOf_tensorSpan, transpose_projOf, transpose_projOf, projOf_mul_eq_iff]
    intro x
    obtain ⟨y, -, e⟩ := projOf_mulVec_mem (squarePiece maps ℚ (empty δ g m)) x
    simpa only [← e, squareSpace, flagSpan_eq, power, mulVecLin_apply] using adjoint_mem (empty δ g m) y
  rw [maps, projOf_eq_submatrix space, identity, submatrix_mul_equiv, Matrix.mul_one,
    ← submatrix_id_id (both δ g m), ← Equiv.coe_refl, submatrix_mul_equiv, inside]
  rfl

theorem theorem_21_2b : Theorem_21_2b := fun δ g m pos lt _ => by
  have hg : g ∈ Set.Ioo 0 δ := ⟨pos, lt⟩
  refine ⟨maps, areSquareMaps, fun F _ _ => ⟨fun c x _ y _ => ?_, piece_empty hg⟩, _, isProj_projOf _, maps_empty hg⟩
  have swapped := submatrix_mulVec_equiv ((maps c).map (Rat.cast : ℚ → F)) (tensorOfTwo x y) id (Equiv.prodComm _ _)
  rw [submatrix_map, Equiv.coe_prodComm, swap_maps hg] at swapped
  refine Eq.trans (congrArg _ (funext fun p => mul_comm ..)) (swapped.symm.trans ?_)
  rw [← smul_mulVec]
  congr 1
  ext
  simp

/-! ## The orbit of the highest weight vector -/

private theorem mem_power {E κ : Type} [Field E] [Fintype κ] {d : κ → ℕ} (pos : 0 < g) (const : ∀ j, d j = g)
    (σ : Matching (fun _ : Fin m => g) d) (X : Submodule (𝓞 E) (Fin δ → E)) {y : Word δ d → E} :
    y ∘ σ.word δ ∈ tensorPowerSpan (exteriorPowerModule g X) m ↔ y ∈ wordMod d fun _ => X := by
  obtain rfl : d = fun _ => g := funext const
  let φ : Fin m ≃ κ := ((Equiv.subtypeUnivEquiv fun _ => pos.ne').symm.trans σ.equiv).trans
    (Equiv.subtypeUnivEquiv fun _ => pos.ne')
  have pure (x : κ → IndexSubset δ g → E) : tensorOfFamily x ∘ σ.word δ = tensorOfFamily (x ∘ φ) := funext fun A =>
    (φ.prod_comp _).symm.trans (Finset.prod_congr rfl fun i _ =>
      congrArg (x (φ i)) (Subtype.ext (σ.word_apply A ⟨i, pos.ne'⟩)))
  refine ⟨fun h => ?_, apply_mem_of_mem_multiSpan (LinearMap.funLeft (𝓞 E) E (σ.word δ)) fun x hx =>
    Set.mem_of_eq_of_mem (pure x) (mem_multiSpan fun i => hx (φ i))⟩
  have back := apply_mem_of_mem_multiSpan (LinearMap.funLeft (𝓞 E) E (σ.word δ).symm)
    (P := wordMod (fun _ => g) fun _ => X) (fun x hx => ?_) h
  · simpa [LinearMap.funLeft, Function.comp_assoc] using back
  have again : tensorOfFamily (x ∘ φ.symm) ∘ σ.word δ = tensorOfFamily x := by
    simpa [Function.comp_assoc] using pure (x ∘ φ.symm)
  have member : tensorOfFamily (x ∘ φ.symm) ∈ wordMod (fun _ => g) fun _ => X := mem_multiSpan
    fun j => hx (φ.symm j)
  simpa [← again, LinearMap.funLeft, Function.comp_assoc] using member

theorem theorem_21_2c : Theorem_21_2c := fun δ g m pos lt one E _ _ U full y _ ne square => by
  have hg : g ∈ Set.Ioo 0 δ := ⟨pos, lt⟩
  obtain ⟨y, rfl⟩ := (powEquiv hg m).injective.surjective_comp_right' (fun _ => 0) y
  obtain ⟨W, z, w, rank, nonzero, mem, power, line⟩ :=
    exists_line_eq hg one U (y := y) (fun e => ne (e ▸ rfl)) ((mem_cartan (hg := hg)).1 square)
  refine ⟨W, z, w, rank, nonzero, mem, funext power, Submodule.ext fun x => ?_⟩
  obtain ⟨x, rfl⟩ := (powEquiv hg m).injective.surjective_comp_right' (fun _ => 0) x
  have modules X : x ∘ powEquiv hg m ∈ tensorPowerSpan (exteriorPowerModule g X) m ↔
      x ∈ wordMod (m • ω δ g).len fun _ => X :=
    mem_power pos (len_smul_ω lt.le) _ X
  rw [modules, ← line, Submodule.mem_inf, Submodule.mem_inf, modules, Submodule.restrictScalars_mem, flagSpan_eq,
    Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
  refine and_congr (and_congr .rfl (Matching.comp_mem_VW _)) (.trans (exists_congr fun a => ?_)
    Submodule.mem_span_singleton.symm)
  exact (powEquiv hg m).surjective.injective_comp_right.eq_iff (a := a • y)

/-- The maps `R_α` are those of the library. -/
theorem AreSquareMaps.killed_iff [CharZero F] {R} (h : AreSquareMaps R) (y : Tab (m • ω δ g) → F) :
    (∀ c : SquareIndex δ g m, c ≠ .empty → Even c.size →
      (R c).map (↑) *ᵥ tensorOfTwo (y ∘ powEquiv hg m) (y ∘ powEquiv hg m) = 0) ↔
      ∀ α : Alpha hg m, α ≠ ⊥ → Even α.size → α.R.map Rat.cast *ᵥ tensorOfTwo y y = 0 := by
  obtain rfl : R = maps := by
    obtain ⟨_, left, right⟩ := h
    refine funext fun c => ?_
    obtain ⟨_, onto, e⟩ := right c
    rw [e, ← left.projOf_eq, ← onto.projOf_eq]
    rfl
  rw [(index_bijective (hg := hg)).2.forall]
  refine forall_congr' fun α => imp_congr (not_congr ?_) (imp_congr (by rw [size_index]) ?_)
  · exact (iff_of_eq (congrArg _ index_bot.symm)).trans index_bijective.1.eq_iff
  · rw [maps_index, ← submatrix_map, submatrix_mulVec_equiv]
    refine .trans (iff_of_eq ?_) ((tabs α).surjective.injective_comp_right.eq_iff (b := 0))
    congr 3
    exact funext fun p => by simp [pairs, tensorOfTwo_apply]

/-- The set `𝒜_m` has more than one member. -/
example : Nontrivial (SquareIndex 2 1 1) := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩

/-- The hypotheses of (c) on `y` are met by a highest weight vector. -/
example (le : g ≤ δ) : ∃ y ∈ flagSpan δ (fun _ : Fin m => g) F, y ≠ 0 ∧ tensorOfTwo y y ∈ cartanSpace δ g m F := by
  refine ⟨wordVal _ 1, Submodule.subset_span ⟨1, 1, isUnit_one, (one_smul ..).symm⟩, fun zero => ?_,
    Submodule.subset_span
      ⟨1, 1, isUnit_one, .trans (funext fun A => by rw [Fintype.prod_sum_type]; rfl) (one_smul ..).symm⟩⟩
  simpa using (wordVal_one (d := fun _ : Fin m => g) fun _ => le).symm.trans zero

end QL.P01
