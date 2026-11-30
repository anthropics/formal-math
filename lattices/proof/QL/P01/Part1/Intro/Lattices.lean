/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Sieve.Group.Signs
public import QLStatement.Base.Lattice.Realized
public import QLStatement.P01.Data.Lattices
import QL.Algo.Lattice.Given.Basic
import QL.P01.Part1Summands
import QL.P01.LongCircuits.Bridge

/-! # Lattices without coordinates; integral lattices and sublattices of `ℤ^κ` -/

public section

namespace QL.RatLat

open LinearMap.BilinForm
open Matrix Submodule

/-! ## Lattices without coordinates (Definition 1.2), and the dictionary to coordinates -/

section
variable {V V' : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V'] {ι : Type}

variable {b : RatForm V} {b' : RatForm V'} {Λ P : Submodule ℤ V} {e e' : ι → V}

/-- PAPER. Definition 1.2: `b(Λ, Λ) ⊆ ℤ`, that is, `Λ ⊆ Λ♯`. -/
theorem integral_iff_le_dual : b.IsIntegralOn Λ ↔ Λ ≤ b.dualLattice Λ :=
  ⟨IsIntegralOn.le_dualLattice, fun h _ hx => (mem_dualLattice.1 (h hx)).2⟩

theorem norm_eq_one_iff {y : V} : norm b y = 1 ↔ b y y = 1 := by
  rw [norm, Real.sqrt_eq_one]; norm_cast

/-- PAPER. Definition 1.2: the sum in the definition of a summand is direct. -/
theorem disjoint_perp (hb : IsInner b) (P : Submodule ℤ V) : Disjoint P (b.perp P) :=
  disjoint_iff.2 (eq_bot_of_le_perp hb.isAnisotropic inf_le_left inf_le_right)

/-! ### Coordinates -/

variable [Fintype ι]

theorem vec_ratV (u : ι → ℤ) : vec e (ratV u) = Fintype.linearCombination ℤ e u := by
  simp [Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]

theorem mem_sub {Q : Submodule ℤ (ι → ℤ)} {y : V} : y ∈ sub e Q ↔ ∃ u ∈ Q, vec e (ratV u) = y := by
  simp only [vec_ratV]; rfl

theorem form_vec (x y : ι → ℚ) : b (vec e x) (vec e y) = (gramOn b e).bilin x y := (sesq_gramOn ..).symm

theorem sub_eq_img (Q : Submodule ℤ (ι → ℤ)) : sub e Q = linearImage (vec e) (Pair.ratL Q) :=
  (congrArg Q.map (LinearMap.ext vec_ratV)).symm.trans (map_comp ..)

section

variable (h : IsBasis e Λ ℚ)
include h

theorem _root_.QL.IsBasis.vec_injective : Function.Injective (vec e) :=
  h.indep.fintypeLinearCombination_injective

theorem _root_.QL.IsBasis.sub_top : sub e ⊤ = Λ :=
  (Submodule.map_top _).trans ((Fintype.range_linearCombination ..).trans h.spannedLattice_eq)

theorem _root_.QL.IsBasis.mem_iff_vec {y : V} : y ∈ Λ ↔ ∃ u, vec e (ratV u) = y := by simp [← h.sub_top, mem_sub]

theorem _root_.QL.IsBasis.mem_space {y : V} : y ∈ linearSpan Λ ℚ ↔ ∃ x, vec e x = y := by
  rw [h.linearSpan_eq, ← Fintype.range_linearCombination]; rfl

theorem _root_.QL.IsBasis.card_eq_rank : Fintype.card ι = rank Λ := by
  rw [rank, h.linearSpan_eq, finrank_span_eq_card h.indep]

theorem _root_.QL.IsBasis.vec_mem_sub {Q : Submodule ℤ (ι → ℤ)} {u : ι → ℤ} : vec e (ratV u) ∈ sub e Q ↔ u ∈ Q :=
  mem_sub.trans ⟨fun ⟨_, hv, e⟩ => ratV_injective (h.vec_injective e) ▸ hv, fun hu => ⟨u, hu, rfl⟩⟩

/-- The subgroups of `Λ` are the subgroups of `ℤ^ι`. -/
theorem _root_.QL.IsBasis.bijOn_sub : Set.BijOn (sub e) Set.univ {P | P ≤ Λ} := by
  refine ⟨fun Q _ => h.sub_top ▸ map_mono le_top, fun Q _ Q' _ same => Submodule.ext fun u => ?_, fun P hP => ?_⟩
  · rw [← h.vec_mem_sub, same, h.vec_mem_sub]
  · have le_range : P ≤ LinearMap.range (Fintype.linearCombination ℤ e) := fun _ hy => h.mem_iff.1 (hP hy)
    exact ⟨_, trivial, map_comap_eq_self le_range⟩

omit h in
/-- PAPER. Definition 1.2: the form is integral if and only if its Gram matrix on a basis has integer entries. -/
theorem IsBasis.integral_iff (h : IsBasis e Λ ℚ) : b.IsIntegralOn Λ ↔ ∃ G, gramOn b e = ratM G := by
  refine ⟨fun hi => ?_, fun ⟨G, hG⟩ x hx y hy => ?_⟩
  · choose G hG using fun i j => hi _ (h.mem i) _ (h.mem j)
    exact ⟨of G, Matrix.ext hG⟩
  · obtain ⟨u, rfl⟩ := h.mem_iff_vec.1 hx
    obtain ⟨v, rfl⟩ := h.mem_iff_vec.1 hy
    exact ⟨_, by rw [form_vec, hG]; exact bilin_map ..⟩

theorem _root_.QL.IsBasis.coe_coord (u : ι → ℤ) : (h.toBasis.equivFun.symm u : V) = vec e (ratV u) :=
  (h.coe_point u).trans (vec_ratV u).symm

variable [DecidableEq ι]

section
variable {Λ' : Submodule ℤ V'} {e' : ι → V'} (h' : IsBasis e' Λ' ℚ)

/-- `U` is the matrix of `f`. -/
@[expose] def _root_.QL.IsBasis.IsMatrix (f : Λ' ≃+ Λ) (U : Matrix ι ι ℤ) : Prop :=
  ∀ u, f (h'.toBasis.equivFun.symm u) = h.toBasis.equivFun.symm (U *ᵥ u)

theorem _root_.QL.IsBasis.exists_isMatrix (f : Λ' ≃+ Λ) : ∃ U, IsUnit U.det ∧ h.IsMatrix h' f U := by
  let g := h'.toBasis.equivFun.symm ≪≫ₗ f.toIntLinearEquiv ≪≫ₗ h.toBasis.equivFun
  refine ⟨LinearMap.toMatrix' g.toLinearMap, ?_, fun u => ?_⟩
  · rw [LinearMap.det_toMatrix']
    exact g.isUnit_det'
  · rw [LinearMap.toMatrix'_mulVec]
    exact (h.toBasis.equivFun.symm_apply_apply _).symm

theorem _root_.QL.IsBasis.exists_of_isUnit {U : Matrix ι ι ℤ} (hU : IsUnit U.det) : ∃ f, h.IsMatrix h' f U := by
  let g := U.toLinearEquiv' (U.invertibleOfIsUnitDet hU)
  exact ⟨(h'.toBasis.equivFun ≪≫ₗ g ≪≫ₗ h.toBasis.equivFun.symm).toAddEquiv,
    fun u => congrArg (h.toBasis.equivFun.symm <| U *ᵥ ·) (h'.toBasis.equivFun.apply_symm_apply u)⟩

theorem _root_.QL.IsBasis.isometry_iff {f : Λ' ≃+ Λ} {U : Matrix ι ι ℤ} (hU : h.IsMatrix h' f U) :
    Isometry b' b f ↔ (ratM U)ᵀ * gramOn b e * ratM U = gramOn b' e' := by
  have image (u v) : b (f (h'.toBasis.equivFun.symm u)) (f (h'.toBasis.equivFun.symm v)) =
      ((ratM U)ᵀ * gramOn b e * ratM U).bilin (ratV u) (ratV v) := by
    rw [hU, hU, h.coe_coord, h.coe_coord, form_vec, castVec_mulVec, castVec_mulVec]
    exact Pair.isFormMap_mulVecLin rfl ..
  have source (u v) : b' (h'.toBasis.equivFun.symm u) (h'.toBasis.equivFun.symm v) =
      (gramOn b' e').bilin (ratV u) (ratV v) := by
    rw [h'.coe_coord, h'.coe_coord, form_vec]
  refine ⟨fun hf => Matrix.ext fun i j => ?_, fun hf x y => ?_⟩
  · have entry : ((ratM U)ᵀ * gramOn b e * ratM U).bilin (ratV (Pi.single i 1)) (ratV (Pi.single j 1)) =
        (gramOn b' e').bilin (ratV (Pi.single i 1)) (ratV (Pi.single j 1)) := by rw [← image, ← source, hf]
    simpa only [castVec_single, map_one, bilin_apply, single_one_dotProduct, mulVec_single_one, col_apply] using entry
  · obtain ⟨u, rfl⟩ := h'.toBasis.equivFun.symm.surjective x
    obtain ⟨v, rfl⟩ := h'.toBasis.equivFun.symm.surjective y
    rw [image, source, hf]

omit h in
/-- PAPER. Definition 1.2: two lattices are isometric if and only if their Gram matrices are equivalent under
`GL(ℤ)`. -/
theorem IsBasis.exists_isometry_iff (h : IsBasis e Λ ℚ) (h' : IsBasis e' Λ' ℚ) : (∃ f : Λ' ≃+ Λ, Isometry b' b f) ↔
    ∃ U : Matrix ι ι ℤ, IsUnit U.det ∧ (ratM U)ᵀ * gramOn b e * ratM U = gramOn b' e' := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨U, unit, hU⟩ := h.exists_isMatrix h' f
    exact ⟨U, unit, (h.isometry_iff h' hU).1 hf⟩
  · rintro ⟨U, unit, equivalent⟩
    obtain ⟨f, hU⟩ := h.exists_of_isUnit h' unit
    exact ⟨f, (h.isometry_iff h' hU).2 equivalent⟩

end

omit h in
/-- PAPER. Definition 1.2: the Gram determinant does not depend on the basis. -/
theorem IsBasis.det_gram_eq (h : IsBasis e Λ ℚ) (h' : IsBasis e' Λ ℚ) :
    gramDet b e' = gramDet b e := by
  unfold gramDet
  obtain ⟨U, hU, equivalent⟩ := (IsBasis.exists_isometry_iff h h').1 ⟨.refl _, fun _ _ => rfl⟩
  have det_sq : (U.det : ℚ) ^ 2 = 1 := by exact_mod_cast Int.isUnit_sq hU
  rw [← equivalent, det_mul, det_mul, det_transpose, det_map_ringHom, eq_intCast, mul_right_comm, ← sq, det_sq,
    one_mul]

end

/-- PAPER. Definition 1.2: every lattice has a basis, with as many members as its rank. -/
theorem exists_isBasis (h : Λ.FG) : ∃ e : Fin (rank Λ) → V, IsBasis e Λ ℚ := by
  have : Module.Finite ℤ Λ := Module.Finite.iff_fg.2 h
  have : IsAddTorsionFree V := .of_isTorsionFree ℚ V
  have hc := isBasis_rat_iff.2 (isBasis_of_basis (Module.finBasis ℤ Λ))
  rw [← hc.card_eq_rank, Fintype.card_fin]
  exact ⟨_, hc⟩

/-- PAPER. Definition 1.2: the space of a lattice is finite-dimensional. -/
theorem finiteDimensional_space (h : Λ.FG) : FiniteDimensional ℚ (linearSpan Λ ℚ) := by
  obtain ⟨e, he⟩ := exists_isBasis h
  rw [he.linearSpan_eq]
  exact .span_of_finite ℚ (Set.finite_range e)

/-- PAPER. After Theorem 1.4: every lattice becomes integral when its form is multiplied by a suitable positive
integer. -/
theorem exists_integral_smul (h : Λ.FG) : ∃ a : ℕ, 0 < a ∧ ((a : ℚ) • b).IsIntegralOn Λ := by
  obtain ⟨e, he⟩ := exists_isBasis h
  have den_pos : 0 < (gramOn b e).den := Nat.pos_of_ne_zero (gramOn b e).den_ne_zero
  have cleared : ratM (gramOn b e).num = ((gramOn b e).den : ℚ) • gramOn b e :=
    (inv_smul_eq_iff₀ (Nat.cast_pos.2 den_pos).ne').1 (gramOn b e).inv_denom_smul_num
  exact ⟨_, den_pos, (IsBasis.integral_iff he).2 ⟨_, cleared.symm⟩⟩

/-- `Λ♯` spans `Λ_ℚ`. -/
theorem space_dual (h : Λ.FG) : linearSpan (b.dualLattice Λ) ℚ = linearSpan Λ ℚ := by
  obtain ⟨a, ha, hi⟩ := exists_integral_smul (b := b) h
  refine le_antisymm (span_le.2 fun _ hy => hy.1) (span_le.2 fun y hy => ?_)
  have multiple : (a : ℚ) • y ∈ b.dualLattice Λ := mem_dualLattice.2
    ⟨smul_mem _ _ (subset_span hy), fun u hu => by simpa using hi y hy u hu⟩
  exact (smul_mem_iff _ (Nat.cast_ne_zero.2 ha.ne')).1 (subset_span multiple)

theorem rank_dual (h : Λ.FG) : rank (b.dualLattice Λ) = rank Λ := by rw [rank, space_dual h, rank]

/-- PAPER. Definition 1.2: every positive definite rational matrix is the Gram matrix of a lattice. -/
theorem exists_gram_eq [DecidableEq ι] {S : Matrix ι ι ℚ} (hS : S.PosDef) :
    ∃ (b : RatForm (ι → ℚ)) (Λ : Submodule ℤ (ι → ℚ)) (e : ι → ι → ℚ), IsInner b ∧ IsBasis e Λ ℚ ∧ gramOn b e = S := by
  exact ⟨S.bilin, _, Pi.basisFun ℚ ι, hS.isInner, isBasis_spannedLattice (Pi.basisFun ℚ ι).linearIndependent,
    Matrix.ext fun i j => by simp [bilin_apply]⟩

/-- PAPER. Definition 1.2: the lattices are the Euclidean lattices with rational inner products; each of the two kinds
has the Gram matrices of the other. -/
theorem euclid :
    (∀ {r : ℕ} {e : Fin r → V}, IsInner b → IsBasis e Λ ℚ → ∃ v : Fin r → EuclideanSpace ℝ (Fin r),
      IsGram (gramOn b e) v ∧ Euclid.IsDiscreteLattice (latOf v ⊤)) ∧
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {L : Submodule ℤ E},
      Euclid.IsDiscreteLattice L → (∀ x ∈ L, ∀ y ∈ L, ∃ q : ℚ, inner ℝ x y = (q : ℝ)) →
      ∃ (r : ℕ) (v : Fin r → E) (b : RatForm (Fin r → ℚ)) (Λ : Submodule ℤ (Fin r → ℚ)) (e : Fin r → Fin r → ℚ),
        IsInner b ∧ IsBasis e Λ ℚ ∧ IsGram (gramOn b e) v ∧ latOf v ⊤ = L := by
  refine ⟨fun {r e} hb he => ?_, fun {E} _ _ _ L hL hq => ?_⟩
  · have realized : IsGram (gramOn b e) (vecsOf (gramOn b e)) := isGram_vecsOf (hb.posDef he.indep)
    exact ⟨_, realized, realized.isLat _⟩
  · let c := Module.finBasis ℤ L
    choose S hS using fun i j => hq _ (c i).2 _ (c j).2
    have hg : IsGram (of S) fun i => (c i : E) := ⟨Matrix.ext hS, (hL.isBasis c).indep⟩
    obtain ⟨b, Λ, e, hb, he, h⟩ := exists_gram_eq hg.posDef
    exact ⟨_, _, b, Λ, e, hb, he, h ▸ hg, latOf_top.trans (isBasis_of_basis c).spannedLattice_eq⟩

/-! ### The dictionary for integral lattices
The notions of Definition 1.2 for `Λ`, read in the basis `e`, are those of `QL/P01/Pair/Integral` for `G`. -/

section

variable {G : Matrix ι ι ℤ} {Q L : Submodule ℤ (ι → ℤ)} (h : IsBasis e Λ ℚ) (hG : gramOn b e = ratM G)
include hG

theorem form_ratV (u v : ι → ℤ) : b (vec e (ratV u)) (vec e (ratV v)) = (G.bilin u v : ℤ) := by
  rw [form_vec, hG]
  exact bilin_map ..

private theorem orth_iff (u v : ι → ℤ) :
    b (Fintype.linearCombination ℤ e u) (Fintype.linearCombination ℤ e v) = 0 ↔ G.bilin u v = 0 := by
  rw [← vec_ratV, ← vec_ratV, form_ratV hG, Int.cast_eq_zero, bilin_apply]

include h

omit h hG in
/-- PAPER. Definition 1.2: the Gram matrix of an integral form is symmetric and positive definite. -/
theorem IsBasis.isForm (h : IsBasis e Λ ℚ) (hG : gramOn b e = ratM G) (hb : IsInner b) : Matrix.PosDef G :=
  .of_map (f := Int.castRingHom ℚ) Int.cast_strictMono (hG ▸ hb.posDef h.indep :)

theorem _root_.QL.IsBasis.isEmb_vec : IsFormEmbedding (ratM G).bilin b (vec e) :=
  ⟨h.vec_injective, fun x y => hG ▸ form_vec x y⟩

/-- Definition 1.2 in coordinates: orthogonal summands. -/
theorem _root_.QL.IsBasis.summand_iff : b.IsSummand (sub e Q) (sub e L) ↔ G.bilin.IsSummand Q L :=
  isSummand_map_iff (orth_iff hG) h.latticePoint_injective

/-- Definition 1.2 in coordinates: indecomposable lattices. -/
theorem _root_.QL.IsBasis.indecomposable_iff : b.IsIndecomposable (sub e Q) ↔ G.bilin.IsIndecomposable Q :=
  isIndecomposable_map_iff (orth_iff hG) h.latticePoint_injective

/-- Definition 1.2 in coordinates: unimodular summands. -/
theorem _root_.QL.IsBasis.unitSummand_iff : UnitSummand b (sub e Q) Λ ↔ IntLat.IsUnimodularSummand G Q := by
  rw [UnitSummand, ← h.sub_top, h.summand_iff hG, sub_eq_img, (h.isEmb_vec hG).isUnimodular_iff]
  rfl

/-- Definition 1.2 in coordinates: the dual. -/
theorem _root_.QL.IsBasis.vec_mem_dual_top {y : ι → ℚ} : vec e y ∈ b.dualLattice Λ ↔ y ∈ Pair.dualLat G := by
  rw [← h.sub_top, sub_eq_img, (h.isEmb_vec hG).mem_dualLattice, Pair.ratL_top, dualLattice_eq]
  rfl

variable [DecidableEq ι]

private theorem _root_.QL.IsBasis.linearIndependent_dual_iff (hb : IsInner b) (W : Matrix ι ι ℤ) :
    LinearIndependent ℚ (fun i => vec e ((ratM G)⁻¹ *ᵥ ratV (W i))) ↔ W.det ≠ 0 :=
  (LinearMap.linearIndependent_iff (vec e) (LinearMap.ker_eq_bot.2 h.vec_injective)).trans
    (IsBasis.isForm h hG hb).linearIndependent_ofDual

omit h hG in
/-- PAPER. Definition 1.2 in coordinates: full-rank sets in the dual and their norm. -/
theorem IsBasis.fullRank_iff (h : IsBasis e Λ ℚ) (hG : gramOn b e = ratM G) (hb : IsInner b) {χ : ι → V} {R : ℚ}
    (hR : 0 ≤ R) : FullRank (b.dualLattice Λ) χ ∧ setNorm b χ ≤ √R ↔
    ∃ W, IsShortDual G W R ∧ ∀ i, χ i = vec e ((ratM G)⁻¹ *ᵥ ratV (W i)) := by
  have norm_le : setNorm b χ ≤ √R ↔ ∀ i, b (χ i) (χ i) ≤ R := by
    have member (i) : norm b (χ i) ≤ √R ↔ b (χ i) (χ i) ≤ R := by simp [norm, Real.sqrt_le_sqrt_iff, hR]
    exact ⟨fun le i => (member i).1 ((le_ciSup (Set.finite_range _).bddAbove i).trans le),
      fun le => Real.iSup_le (fun i => (member i).2 (le i)) (Real.sqrt_nonneg _)⟩
  have form : Matrix.PosDef G := IsBasis.isForm h hG hb
  have mem_iff (y) : vec e y ∈ b.dualLattice Λ ↔ ∃ n, y = (ratM G)⁻¹ *ᵥ ratV n :=
    (h.vec_mem_dual_top hG).trans (Pair.mem_dualLat form)
  have norm_sq (n) : b (vec e ((ratM G)⁻¹ *ᵥ ratV n)) (vec e ((ratM G)⁻¹ *ᵥ ratV n)) = dualSq G n := by
    rw [form_vec, hG]
    exact form.bilin_ofDual ..
  rw [norm_le]
  constructor
  · rintro ⟨⟨-, indep, mem⟩, short⟩
    choose y hy using fun i => h.mem_space.1 (mem i).1
    choose W hW using fun i => (mem_iff (y i)).1 (hy i ▸ mem i)
    obtain rfl : χ = fun i => vec e ((ratM G)⁻¹ *ᵥ ratV (W i)) := funext fun i => by rw [← hy, hW]
    exact ⟨of W, ⟨(h.linearIndependent_dual_iff hG hb (of W)).1 indep, fun i => norm_sq _ ▸ short i⟩, fun _ => rfl⟩
  · rintro ⟨W, hW, same⟩
    obtain rfl := funext same
    refine ⟨⟨?_, (h.linearIndependent_dual_iff hG hb W).2 hW.det_ne, fun i => (mem_iff _).2 ⟨_, rfl⟩⟩, fun i => ?_⟩
    · rw [rank_dual h.fg, h.card_eq_rank]
    · exact (norm_sq _).trans_le (hW.short i)

end

/-- PAPER. Definition 1.2 in the coordinates of the statements on algorithms: the dual, orthogonal summands, unimodular
summands and indecomposable lattices. -/
theorem IsBasis.dictionary {m : ℕ} {e : Fin m → V} {G : Matrix (Fin m) (Fin m) ℤ} (h : IsBasis e Λ ℚ)
    (hG : gramOn b e = ratM G) : (∀ y, vec e y ∈ b.dualLattice Λ ↔ y ∈ Pair.dualLat G) ∧
      (∀ Q L, b.IsSummand (sub e Q) (sub e L) ↔ G.bilin.IsSummand Q L) ∧
      (∀ Q, UnitSummand b (sub e Q) Λ ↔ IntLat.IsUnimodularSummand G Q) ∧
      ∀ Q, b.IsIndecomposable (sub e Q) ↔ G.bilin.IsIndecomposable Q :=
  ⟨fun _ => h.vec_mem_dual_top hG, fun _ _ => h.summand_iff hG, fun _ => h.unitSummand_iff hG,
    fun _ => h.indecomposable_iff hG⟩

end

/-! ## Integral lattices: vectors of norm one, sublattices of `ℤ^κ` (Remark 1.6 (c)) -/

variable {V : Type} [AddCommGroup V] [Module ℚ V] {b : RatForm V} {Λ P J : Submodule ℤ V} {u y : V}

/-! ### Unimodular sublattices, vectors of norm one -/

/-- PAPER. Remark 1.6 (c): a unimodular lattice `P` that is contained in an integral lattice `J` is an orthogonal
summand of it, because the orthogonal projection onto `P_ℚ` maps `J` into `P♯ = P`. -/
theorem Unimodular.summand (hb : IsInner b) (hP : b.IsUnimodular P) (fg : P.FG) (hJ : b.IsIntegralOn J)
    (le : P ≤ J) : b.IsSummand P J := by
  refine isSummand_iff_exists.2 ⟨le, fun y hy => ?_⟩
  obtain ⟨z, mem, projection⟩ : ∃ z ∈ linearSpan P ℚ, ∀ u ∈ P, b u z = b u y := by
    obtain ⟨e, he⟩ := exists_isBasis fg
    refine ⟨_, he.mem_space.2 ⟨(gramOn b e)⁻¹ *ᵥ fun i => b (e i) y, rfl⟩, fun u hu => ?_⟩
    obtain ⟨u, rfl⟩ := he.mem_iff_vec.1 hu
    rw [form_vec, bilin_apply, mulVec_inv_cancel _ (hb.posDef he.indep).isUnit_det]
    simp [Fintype.linearCombination_apply, dotProduct]
  have dual : z ∈ b.dualLattice P :=
    mem_dualLattice.2 ⟨mem, fun u hu => by rw [hb.symm, projection u hu]; exact hJ u (le hu) y hy⟩
  exact ⟨z, hP.ge dual, fun u hu => (map_sub (b u) y z).trans (sub_eq_zero.2 (projection u hu).symm)⟩

/-- PAPER. Before Corollary 1.5: a vector of norm one generates an indecomposable unimodular summand, by part (d) of
Proposition 2.3. -/
theorem span_unit (hb : IsInner b) (fg : Λ.FG) (h : b.IsIntegralOn Λ) (hu : u ∈ Λ) (h1 : norm b u = 1) :
    UnitSummand b (span ℤ {u}) Λ ∧ b.IsIndecomposable (span ℤ {u}) := by
  obtain ⟨e, he⟩ := exists_isBasis fg
  obtain ⟨G, hG⟩ := (IsBasis.integral_iff he).1 h
  obtain ⟨v, rfl⟩ := he.mem_iff_vec.1 hu
  rw [norm_eq_one_iff, form_ratV hG, bilin_self, Int.cast_eq_one] at h1
  rw [vec_ratV, ← Set.image_singleton, ← map_span, ← sub, he.unitSummand_iff hG, he.indecomposable_iff hG]
  exact Sieve.span_unit (IsBasis.isForm he hG hb) h1

/-! ### Sublattices of `ℤ^κ` (Remark 1.6 (c)) -/

variable {κ : Type}

theorem dot_apply [Fintype κ] (x y : κ → ℚ) : dot κ x y = x ⬝ᵥ y := rfl

theorem isInner_dot [Fintype κ] : IsInner (dot κ) :=
  ⟨dotProduct_comm, fun y hy => (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)).lt_of_ne'
    (mt dotProduct_self_eq_zero.1 hy)⟩

variable [Fintype κ]

theorem integral_std : (dot κ).IsIntegralOn (integerVectors κ) := fun x hx y hy => by
  obtain ⟨u, rfl⟩ := mem_integerVectors_iff_ratV.1 hx
  obtain ⟨v, rfl⟩ := mem_integerVectors_iff_ratV.1 hy
  exact ⟨u ⬝ᵥ v, by simp [dot_apply, dotProduct]⟩

variable [DecidableEq κ]

private theorem norm_single (j : κ) : norm (dot κ) (Pi.single j 1) = 1 := by simp [norm, dot_apply]

private theorem fg_of_le {Λ : Submodule ℤ (κ → ℚ)} (h : Λ ≤ integerVectors κ) : Λ.FG :=
  isBasis_integerVectors.fg.of_le h

variable {Λ P : Submodule ℤ (κ → ℚ)}

private theorem gram_std : gramOn (dot κ) (fun j => Pi.single j 1) = ratM 1 := by
  ext i j
  simp [dot_apply, one_apply, Pi.single_apply, eq_comm]

private theorem isForm_one : Matrix.PosDef (1 : Matrix κ κ ℤ) :=
  IsBasis.isForm isBasis_integerVectors gram_std isInner_dot

/-- PAPER. Remark 1.6 (c): every orthogonal summand of `ℤ^κ` is generated by standard basis vectors. -/
theorem eq_span_of_isSummand (hP : (dot κ).IsSummand P (integerVectors κ)) :
    P = span ℤ ((fun j => Pi.single j 1) '' {j | Pi.single j 1 ∈ P}) := by
  have le_span_of_isSummand {Q : Submodule ℤ (κ → ℤ)} (h : (1 : Matrix κ κ ℤ).bilin.IsSummand Q ⊤) :
      Q ≤ span ℤ ((fun j => Pi.single j 1) '' {j | Pi.single j 1 ∈ Q}) := by
    have one : 1 ∈ Sieve.BB (1 : Matrix κ κ ℤ) := ⟨by simp, by simp, (Sieve.mem_nn isForm_one).2 ⟨1, by simp⟩⟩
    obtain ⟨p, hp, -, rfl⟩ := (Sieve.isSummand_image_iff isForm_one one).1 (by simpa [Sieve.image] using h)
    have idems : Pair.Idems (Sieve.BB (1 : Matrix κ κ ℤ)) := (Sieve.signs_boolean isForm_one).toIdems
    rintro _ ⟨y, rfl⟩
    rw [idems.eq_sum_atoms hp, finsum_mem_eq_finite_toFinset_sum _ (idems.finite_atoms.sep _), mulVecLin_apply,
      sum_mulVec, ← finsum_mem_eq_finite_toFinset_sum, ← idems.eq_sum_atoms hp]
    refine sum_mem fun a ha => ?_
    obtain ⟨atom, below⟩ := (Set.Finite.mem_toFinset _).1 ha
    have image_le : Sieve.image a ≤ Sieve.image p := (Sieve.image_le_image isForm_one hp atom.1).2 below
    obtain ⟨⟨summand, -⟩, indecomposable⟩ := (Sieve.image_atoms isForm_one).le ⟨a, atom, rfl⟩
    obtain ⟨j, line⟩ :=
      (Sieve.isSummand_and_isIndecomposable_iff isForm_one (U := 1) (by simp)).1 ⟨summand, indecomposable⟩
    rw [← mulVec_single_one, one_mulVec] at line
    refine (span_singleton_le_iff_mem ..).2 (subset_span ?_) (line.ge ⟨y, rfl⟩)
    exact ⟨j, image_le (line.le (mem_span_singleton_self _)), rfl⟩
  refine le_antisymm ?_ (span_le.2 (Set.image_subset_iff.2 fun _ h => h))
  obtain ⟨Q, -, rfl⟩ := isBasis_integerVectors.bijOn_sub.surjOn hP.le
  rw [← isBasis_integerVectors.sub_top, isBasis_integerVectors.summand_iff gram_std] at hP
  refine (map_mono (le_span_of_isSummand hP)).trans (map_le_iff_le_comap.2 (span_le.2 ?_))
  rintro _ ⟨j, hj, rfl⟩
  have single : Fintype.linearCombination ℤ (fun j : κ => (Pi.single j 1 : κ → ℚ)) (Pi.single j 1) = Pi.single j 1 := by
    simp
  exact subset_span ⟨j, ⟨_, hj, single⟩, single.symm⟩

/-- PAPER. Remark 1.6 (c): the indecomposable unimodular summands of `Λ` are the lattices `ℤ e` for the standard basis
vectors `e` that lie in `Λ`. -/
theorem unitSummand_iff (h : Λ ≤ integerVectors κ) : UnitSummand (dot κ) P Λ ∧ (dot κ).IsIndecomposable P ↔
    ∃ j, Pi.single j 1 ∈ Λ ∧ P = span ℤ {Pi.single j 1} := by
  constructor
  · rintro ⟨⟨summand, unimodular⟩, ne, indecomposable⟩
    have le : P ≤ integerVectors κ := summand.le.trans h
    have summand_std : (dot κ).IsSummand P (integerVectors κ) :=
      Unimodular.summand isInner_dot unimodular (fg_of_le le) integral_std le
    obtain ⟨j, hj⟩ : ∃ j, Pi.single j 1 ∈ P := by
      by_contra! none
      exact ne (by simpa [none] using eq_span_of_isSummand summand_std)
    obtain ⟨⟨line_summand, -⟩, line_ne, -⟩ :=
      span_unit isInner_dot (fg_of_le le) unimodular.isIntegralOn hj (norm_single j)
    exact ⟨j, summand.le hj, ((indecomposable _ line_summand).resolve_left line_ne).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact span_unit isInner_dot (fg_of_le h) (integral_std.mono h) hj (norm_single j)

/-! ### Rotations of `ℤ^κ` (Section 1.1) -/

/-- PAPER. A lattice is isometric to `ℤ^κ` if and only if the Gram matrix of a basis is `Bᵀ B` with `B ∈ GL(ℤ)`: the
hypothesis of Theorem 1.1. -/
theorem rotation_iff {L : Submodule ℤ V} {e : κ → V} (h : IsBasis e L ℚ) :
    (∃ f : L ≃+ integerVectors κ, Isometry b (dot κ) f) ↔ ∃ B : Matrix κ κ ℤ, IsUnit B ∧ gramOn b e = ratM (Bᵀ * B) :=
    by
  simp only [IsBasis.exists_isometry_iff isBasis_integerVectors h, gram_std,
    Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.mul_one, isUnit_iff_isUnit_det,
    Matrix.map_mul,
    eq_comm]
  rfl

/-- PAPER. Section 1.1: the orthogonal sum of `g ℤ^n` and `(g + 1) ℤ^n` is not a rotation of `ℤ^(2n)`. -/
theorem not_rotation [Nonempty κ] {g : ℤ} (hg : 0 < g) : ¬ ∃ B : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ, IsUnit B ∧
    fromBlocks (g ^ 2 • 1) 0 0 ((g + 1) ^ 2 • 1) = Bᵀ * B := by
  rintro ⟨B, hB, gram_eq⟩
  have det_eq : (Bᵀ * B).det = g ^ (2 * Fintype.card κ) * (g + 1) ^ (2 * Fintype.card κ) := by
    rw [← gram_eq, det_fromBlocks_zero₂₁, det_smul, det_smul, det_one, mul_one, mul_one, pow_mul, pow_mul]
  have unit : IsUnit (Bᵀ * B).det := (isUnit_iff_isUnit_det _).1 (((isUnit_transpose B).2 hB).mul hB)
  rw [det_eq, IsUnit.mul_iff, isUnit_pow_iff (by simp), isUnit_pow_iff (by simp), Int.isUnit_iff,
    Int.isUnit_iff] at unit
  omega

end QL.RatLat
