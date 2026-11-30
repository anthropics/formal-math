/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Pair.Height
import QL.Poly.Tactic.Reuse.Keep
public import QL.Data.ZModule.Subgroup
public import QL.Data.Matrix.Definite
public import QL.Data.Matrix.Format
import QL.Algo.Lattice.Rat.Reduce
public import QL.P01.Pair.Idem
public import QL.P01.Pair.Basic

/-! # Operations on lattices in `ι → ℚ` in polynomial time

Each notion is first rewritten as a finite formula, and the formula is then computed. At the end: the splitting of
projections in Step 2 of the proof of Theorem 5.2. -/

public section

namespace QL.Pair

open Matrix
open scoped Pointwise

/-! ## Finite formulas -/

section Formulas

variable {ι : Type} [Fintype ι] {S : Matrix ι ι ℚ} {L N : Submodule ℤ (ι → ℚ)}

/-- The HNF basis of `ℤ^ν` consists of the unit vectors. -/
private theorem hnfBasis_top (ν : ℕ) : hnfBasis ν ⊤ = (1 : Matrix (Fin ν) (Fin ν) ℤ) := by
  have whole : rowSpan (1 : Matrix (Fin ν) (Fin ν) ℤ) = ⊤ := eq_top_iff.2 fun z _ =>
    (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨z, funext fun j => by simp [one_apply]⟩
  rw [← whole, isHNF_one.hnfBasis_rowSpan]

/-- So does the canonical basis of `ℤ^ι`. -/
private theorem ofFn_zgen_std [DecidableEq ι] [Enumeration ι] :
    List.ofFn (zgen (integerVectors ι)) = Enumeration.list.map fun i : ι => (Pi.single i 1 : ι → ℚ) := by
  have coord (x : ι → ℚ) (p) : qcoord x p = x (Enumeration.equiv ι p.divNat) := rfl
  have den : zDen (integerVectors ι) = 1 := Nat.eq_one_of_dvd_one (zDen_dvd Submodule.IsLattice.fg fun x hx j => by
    simpa [coord] using hx _)
  have whole : zInt 1 (integerVectors ι) = ⊤ := eq_top_iff.2 fun z _ i => ⟨z _, (inv_mul_eq_div ..).trans (div_one _)⟩
  have rank : Module.finrank ℤ (integerVectors ι) = QCoord.dim (ι → ℚ) :=
    (Submodule.IsLattice.finrank_of_pi ℚ _).trans ((Enumeration.card_eq ι).symm.trans (mul_one _).symm)
  have units {r} (hr : r = QCoord.dim (ι → ℚ)) : (List.ofFn fun k : Fin r => zDiv (ι → ℚ) 1 (hnfBasis r ⊤ k)) =
      Enumeration.list.map fun i : ι => (Pi.single i 1 : ι → ℚ) := by
    subst hr
    have length : QCoord.dim (ι → ℚ) = (Enumeration.list : List ι).length := mul_one _
    refine List.ext_getElem (by simpa using length) fun k lt lt' => qcoord.injective (funext fun p => ?_)
    have position : k < Enumeration.card ι := lt'.trans_eq (List.length_map _)
    have same : Enumeration.equiv ι p.divNat = Enumeration.list[k] ↔ k = p := ((Enumeration.equiv ι).injective.eq_iff
      (b := ⟨k, position⟩)).trans (Fin.ext_iff.trans ((Nat.div_one p).congr_left.trans eq_comm))
    rw [List.getElem_map, List.getElem_ofFn, zDiv_apply, LinearEquiv.apply_symm_apply, coord, Pi.single_apply,
      Pi.smul_apply, castVec_apply, congrFun₂ (hnfBasis_top _), one_apply]
    exact .trans (by simp [Fin.ext_iff]) (if_congr same.symm rfl rfl)
  rw [← units rank, ← whole, ← den]
  rfl

private theorem perp_eq_ker [Enumeration ι] (h : N.FG) :
    S.bilin.perp N = LinearMap.ker (((of (zgen N)).mulVecLin ∘ₗ S.mulVecLin).restrictScalars ℤ) := by
  ext y
  refine ⟨fun hy => funext fun j => hy _ ((isBasis_zgen h).mem j), fun hy u hu => ?_⟩
  have orth (j) : zgen N j ⬝ᵥ S *ᵥ y = 0 := congrFun hy j
  rw [← (isBasis_zgen h).latticePoint_intSolve hu]
  simp [bilin_apply, latticePoint_apply, orth, -zsmul_eq_mul]

/-- The normal equations for the projection of `v_i` onto the span of the rows `v_j`, `j < i`, of `U`. -/
private theorem gs_eq_solve (hS : S.PosDef) {r : ℕ} (v : Fin r → ι → ℚ) (i : Fin r) {U : Matrix (Fin r) ι ℚ}
    (hU : ∀ j, U j = if j < i then v j else 0) :
    S.bilin.gramSchmidt v i = v i - solve (U * S * Uᵀ) (U *ᵥ S *ᵥ v i) ᵥ* U := by
  obtain ⟨c, hc⟩ : ∃ c, c ᵥ* U = v i - S.bilin.gramSchmidt v i := by
    refine (Submodule.span_le (p := LinearMap.range U.vecMulLinear)).2 ?_ (LinearMap.BilinForm.sub_gramSchmidt_mem v i)
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨Pi.single j 1, by simp [hU, row, show j < i from hj]⟩
  have orth : U *ᵥ S *ᵥ S.bilin.gramSchmidt v i = 0 := by
    ext j
    change S.bilin (U j) _ = 0
    by_cases hj : j < i
    · simpa [hU, hj] using
        (LinearMap.BilinForm.isGramSchmidt_gramSchmidt hS.isInner.isAnisotropic v).apply_of_lt hj
    · simp [hU, hj]
  have gram_mulVec (x) : (U * S * Uᵀ) *ᵥ x = U *ᵥ S *ᵥ (x ᵥ* U) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose]
  have c_solves : (U * S * Uᵀ) *ᵥ c = U *ᵥ S *ᵥ v i := by rw [gram_mulVec, hc, mulVec_sub, mulVec_sub, orth, sub_zero]
  set d := solve (U * S * Uᵀ) (U *ᵥ S *ᵥ v i)
  have d_solves : (U * S * Uᵀ) *ᵥ d = U *ᵥ S *ᵥ v i := mulVec_solve ⟨c, c_solves⟩
  have isotropic : quad S ((d - c) ᵥ* U) = 0 := by
    rw [quad_apply, ← dotProduct_mulVec, ← gram_mulVec, mulVec_sub, d_solves, c_solves, sub_self, dotProduct_zero]
  have diff_zero : (d - c) ᵥ* U = 0 := hS.eq_zero_of_quad_eq_zero isotropic
  rw [sub_vecMul, sub_eq_zero] at diff_zero
  rw [diff_zero, hc, sub_sub_cancel]

/-- The only member of `l`, or zero. -/
private def only (l : List (Matrix ι ι ℚ)) : Matrix ι ι ℚ := if ∀ a ∈ l, a = l.headD 0 then l.headD 0 else 0

private theorem only_eq_zero_or (l : List (Matrix ι ι ℚ)) : only l = 0 ∨ l.toFinset = {only l} := by
  unfold only
  split_ifs with constant
  · cases l with
    | nil => exact .inl rfl
    | cons a l =>
      exact .inr (Finset.eq_singleton_iff_unique_mem.2 ⟨by simp, fun b hb => constant b (List.mem_toFinset.1 hb)⟩)
  · exact .inl rfl

private theorem only_eq {l : List (Matrix ι ι ℚ)} {ω : Matrix ι ι ℚ} (h : l.toFinset = {ω}) : only l = ω := by
  have mem_iff (a) : a ∈ l ↔ a = ω := by rw [← List.mem_toFinset, h, Finset.mem_singleton]
  have head : l.headD 0 = ω := by
    cases l with
    | nil => exact nomatch (mem_iff ω).2 rfl
    | cons a l => exact (mem_iff a).1 List.mem_cons_self
  rw [only, head, ite_eq_left fun a => (mem_iff a).1]

@[poly_side] theorem fg_act {ι' : Type} {g : Matrix ι' ι ℚ} (h : L.FG) : (act g L).FG := h.map _

@[poly_side] theorem fg_zsmul {M : Type} [AddCommGroup M] {A : Submodule ℤ M} {c : ℤ} (h : A.FG) : (c • A).FG :=
  h.map _

@[poly_side] theorem fg_of_isLattice {M : Type} [AddCommGroup M] [Module ℚ M] {A : Submodule ℤ M}
    (h : A.IsLattice ℚ) : A.FG := h.fg

variable [DecidableEq ι]

private theorem nn_eq_span [Enumeration ι] [L.IsLattice ℚ] (h : N.FG) : nn L N = .span ℤ {X | X ∈
    ((List.ofFn (zgen N)).product (List.ofFn (zgen (sharp 1 L)))).map fun p => vecMulVec p.1 p.2} := by
  conv_lhs => rw [nn_eq_map₂, ← span_ofFn_zgen h, ← span_ofFn_zgen (isLattice_sharp (L := L) .one).fg,
    Submodule.map₂_span_span]
  exact congrArg _ (Set.ext fun _ => by simp [-List.mem_ofFn, and_assoc])

private theorem fg_nn [L.IsLattice ℚ] (h : N.FG) : (nn L N).FG :=
  nn_eq_map₂ (L := L) ▸ h.map₂ _ (isLattice_sharp .one).fg

private theorem forall_isOp {Ω : List (List (Matrix ι ι ℚ))} {X : Matrix ι ι ℚ} :
    (∀ ω, (endStr Ω).IsOp ω → X * ω = ω * X) ↔ ∀ k, X * only (Ω.get k) = only (Ω.get k) * X := by
  simp only [EndStr.IsOp, endStr, List.mem_map]
  refine ⟨fun h k => ?_, fun h ω ⟨l, hl, single⟩ => ?_⟩
  · rcases only_eq_zero_or (Ω.get k) with zero | single
    · rw [zero, mul_zero, zero_mul]
    · exact h _ ⟨_, Ω.get_mem k, single⟩
  · obtain ⟨k, rfl⟩ := List.get_of_mem hl
    exact only_eq single ▸ h k

/-- `X ↦ (X ω - ω X)_ω`, for the operators `ω` of `Ω`. -/
private def commutators (Ω : List (List (Matrix ι ι ℚ))) : Matrix ι ι ℚ →ₗ[ℤ] Fin Ω.length → Matrix ι ι ℚ :=
  .pi fun k => .mulRight ℤ (only (Ω.get k)) - .mulLeft ℤ (only (Ω.get k))

private theorem rr_eq_inf_ker (Ω : List (List (Matrix ι ι ℚ))) :
    rr L N (endStr Ω) = nn L N ⊓ LinearMap.ker (commutators Ω) := by
  refine Submodule.ext fun X => and_congr_right' (forall_isOp.trans ?_)
  simp [commutators, funext_iff, sub_eq_zero]

private theorem coordHt_commutators [Enumeration ι] [Enc ι] {a n : ℕ} {u : Fin n → Matrix ι ι ℚ}
    (h : CoordHt a (Set.range u)) (Ω : List (List (Matrix ι ι ℚ))) :
    CoordHt (2 * (a + leafCount Ω + Fintype.card ι) + 1) (Set.range fun j => commutators Ω (u j)) := by
  have card := (Fintype.card ι).lt_two_pow_self.le
  have entries := coordHt_matrix.1 h
  have operators : HtOn (leafCount Ω) fun x => ∃ k s t, x = only (Ω.get k) s t := by
    obtain ⟨d, pos, le, tame⟩ := htOn_isOp Ω
    refine ⟨d, pos, le, fun _ ⟨k, s, t, e⟩ =>
      e ▸ (only_eq_zero_or (Ω.get k)).elim (fun zero => zero ▸ .zero) fun op => ?_⟩
    exact tame _ ⟨_, List.mem_map.2 ⟨_, Ω.get_mem k, op⟩, s, t, rfl⟩
  refine coordHt_pi.2 (coordHt_matrix.2 ((((entries.dot operators card).sub (operators.dot entries card)).mono ?_).of_le
    (by omega)))
  rintro _ ⟨_, ⟨_, ⟨j, rfl⟩, k, rfl⟩, s, t, rfl⟩
  exact ⟨_, _, ⟨u j s, (only (Ω.get k) · t), fun _ => ⟨_, ⟨j, rfl⟩, _, _, rfl⟩, fun _ => ⟨k, _, _, rfl⟩, rfl⟩,
    ⟨only (Ω.get k) s, (u j · t), fun _ => ⟨k, _, _, rfl⟩, fun _ => ⟨_, ⟨j, rfl⟩, _, _, rfl⟩, rfl⟩, rfl⟩

omit [DecidableEq ι] in
private theorem gsNormSq_eq {r : ℕ} (S : Matrix ι ι ℚ) (v : Fin r → ι → ℚ) :
    gsNormSq S v = 0 ∨ ∃ k, gsNormSq S v = quad S (S.bilin.gramSchmidt v k) := by
  obtain zero | ⟨_, hx, le⟩ := (Finset.le_fold_max (gsNormSq S v)).1 (le_refl (gsNormSq S v))
  · exact .inl (zero.antisymm gsNormSq_nonneg)
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    exact .inr ⟨k, le.antisymm (le_gsNormSq k)⟩

attribute [poly_side] isLattice_integerVectors

omit [DecidableEq ι] in
@[poly_side] theorem isLattice_sharp_of (hS : S.PosDef) (h : L.IsLattice ℚ) : (sharp S L).IsLattice ℚ :=
  isLattice_sharp hS

end Formulas

/-! ## The rules -/

open Poly

variable {Γ : Ctx} {ι ι' : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)]
  {S : ∀ i, Matrix (ι i) (ι i) ℚ} {r : Γ.ι → ℕ} {v : ∀ i, Fin (r i) → ι i → ℚ}

omit [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] in
theorem low_gram (hι : PBd Γ fun i => Fintype.card (ι i)) (hS : Low Γ S) (hv : Low Γ fun i => of (v i)) :
    Low Γ fun i => gramOn (S i).bilin (v i) :=
  funext (fun i => gramQ_eq (S i) (of (v i))) ▸ (hv.mul hS hι).mul hv.transpose hι

@[poly] theorem gram.poly [∀ i, Enc.Injective (ι i)] (hS : Poly Γ S) (hv : Poly Γ v)
    (hr : Known hv.enum_of_fun := by poly) : Poly Γ fun i => gramOn (S i).bilin (v i) := by
  replace hr : PolyEnum Γ fun i => Fin (r i) := hr
  obtain ⟨_, hm, height⟩ := low_gram hS.enum_of_matrix.card_bd (.of_poly hS) (.of_poly hv.matrix_of)
  exact resize_ht (const 1) hr hr hm height (.congr (by poly) fun i => (gramQ_eq (S i) (of (v i))).symm)

variable [∀ i, Enumeration (ι' i)] [∀ i, Enc (ι' i)] [∀ i, Enc.Injective (ι' i)]
  {S' : ∀ i, Matrix (ι' i) (ι' i) ℚ} {L N : ∀ i, Submodule ℤ (ι i → ℚ)} {L' : ∀ i, Submodule ℤ (ι' i → ℚ)}
  {g : ∀ i, Matrix (ι' i) (ι i) ℚ}

@[poly] theorem poly_act [∀ i, Enc.Injective (ι i)] (hg : Poly Γ g) (hL : Poly Γ L) (h : ∀ i, (L i).FG) :
    Poly Γ fun i => act (g i) (L i) :=
  zmap (by poly) hL (mulVec (const 1) hg.weaken var) h

omit [∀ i, Fintype (ι i)] in
/-- The zero matrix of the shape of a given matrix. -/
theorem poly_zero_like (hS : Poly Γ S) : Poly Γ fun i => (0 : Matrix (ι i) (ι i) ℚ) :=
  hS.matrix_map (φ := fun _ _ => 0) (const 0)

variable [∀ i, Enc.Injective (ι i)]

/-- The lattices near a given one are small. -/
theorem small_near [∀ i, DecidableEq (ι i)] {k : Γ.ι → ℕ} (hι : PolyEnum Γ ι) (hL : Poly Γ L)
    (h : ∀ i, (L i).IsLattice ℚ) (hk : PBd Γ k) :
    Small Γ (fun i => Submodule ℤ (ι i → ℚ)) fun i X => ZNear (k i) X (L i) :=
  (small_near_std (.matrix_zero hι hι (.const (0 : ℚ))) (by poly)).mono fun i _ hX => hX.trans (near_std (L i))

@[poly] theorem poly_isIsometry [∀ i, Fintype (ι' i)] (hS : Poly Γ S) (hL : Poly Γ L) (hS' : Poly Γ S')
    (hL' : Poly Γ L') (hg : Poly Γ g) (h : ∀ i, (L i).FG) (h' : ∀ i, (L' i).FG) :
    Poly Γ fun i => IsIsometry (S i) (L i) (S' i) (L' i) (g i) := by
  have form : Poly Γ fun i => (g i)ᵀ * S' i * g i = S i := by poly
  have onto : Poly Γ fun i => act (g i) (L i) = L' i := by poly
  exact (form.and' onto).congr_iff fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.form, h.onto⟩⟩

@[poly] theorem poly_inf_perp (hS : Poly Γ S) (hL : Poly Γ L) (hN : Poly Γ N) (h : ∀ i, (L i).FG) (h' : ∀ i, (N i).FG) :
    Poly Γ fun i => L i ⊓ (S i).bilin.perp (N i) := by
  have zero : Poly Γ fun i => (0 : ι i → ℚ) := by poly
  have generators : Poly Γ fun i => of (zgen (N i)) := (Poly.zgen hN).matrix_of
  have products : Poly (Γ.all fun i => ι i → ℚ) fun p => of (zgen (N p.1)) *ᵥ S p.1 *ᵥ p.2.1 := by poly
  simp only [perp_eq_ker (h' _)]
  exact zinf_ker (by poly) hL products h

/-- The Gram-Schmidt vectors, by the normal equations. -/
@[poly] theorem poly_gs (hS : Poly Γ S) (hv : Poly Γ v) (h : ∀ i, (S i).PosDef)
    (wide : Known hv.matrix_of.format := by poly) (low : Known (Low.of_poly hv.matrix_of) := by poly) :
    Poly Γ fun i => (S i).bilin.gramSchmidt (v i) := by
  have hr := Format.places wide hv.matrix_of
  have hι := hS.enum_of_matrix
  obtain ⟨_, hb, ht⟩ := low
  have height i := Ht.gs (h i) (.of_leafCount (S i)) (ht i)
  refine resize_small ?_ (Format.small wide (.rat (by poly) (by poly)))
    fun i j k => ⟨(height i j).den_le () k, (height i j).abs_le () k⟩
  let U (p : (Γ.all fun i => Fin (r i)).ι) := of fun j => if j < p.2.1 then v p.1 j else 0
  have hU : Poly _ U := by poly [U]
  exact lam hr (.congr (by poly) fun p => (gs_eq_solve (h _) _ _ (U := U p) fun _ => rfl).symm)

@[poly] theorem poly_gsNormSq (hS : Poly Γ S) (hv : Poly Γ v) (h : ∀ i, (S i).PosDef) :
    Poly Γ fun i => gsNormSq (S i) (v i) := by
  have hr := hv.enum_of_fun
  have hι := hS.enum_of_matrix
  obtain ⟨m, hm, height⟩ :
      Γ.Bdd fun i m => ∀ k, Ht m (gramOn (S i).bilin fun _ : Unit => (S i).bilin.gramSchmidt (v i) k) :=
    ⟨_, by poly, fun i k =>
      (Ht.of_leafCount (S i)).gram (Ht.gs (h i) (.of_leafCount (S i)) (.of_leafCount (of (v i))) k)⟩
  have vectors := poly_gs hS hv h
  refine resize_small (by poly [gsNormSq]) (.rat hm hm) fun i => ?_
  obtain e | ⟨k, e⟩ := gsNormSq_eq (S i) (v i) <;> rw [e]
  exacts [⟨Nat.one_le_two_pow, by simp⟩, ⟨(height i k).den_le () (), (height i k).abs_le () ()⟩]

variable [∀ i, DecidableEq (ι i)]

@[poly] theorem poly_std (hι : PolyEnum Γ ι) : Poly Γ fun i => integerVectors (ι i) := by
  have units : Poly Γ fun i => Enumeration.list.map fun j : ι i => (Pi.single j 1 : ι i → ℚ) := by poly
  exact ((pi_zero hι (const (0 : ℚ))).mk units).of_enc fun _ => by rw [← ofFn_zgen_std]; rfl

/-- The standard lattice, from a form on it. -/
theorem poly_std_like (hS : Poly Γ S) : Poly Γ fun i => integerVectors (ι i) := poly_std hS.enum_of_matrix

omit [∀ i, DecidableEq (ι i)] in
@[poly] theorem poly_sharp (hS : Poly Γ S) (hL : Poly Γ L) (h : ∀ i, (S i).PosDef) (h' : ∀ i, (L i).IsLattice ℚ) :
    Poly Γ fun i => sharp (S i) (L i) := by
  classical
  have hι := hS.enum_of_matrix
  have he := hL.zBasis
  have rank := hL.enum_zrank (pi_zero hι (const 0))
  have family : Poly Γ fun i => (gramOn (S i).bilin (zBasis (L i)))⁻¹ * of (zBasis (L i)) := by poly
  have low : Low Γ fun i => of (zBasis (L i)) := ⟨_, by poly, fun i => (near_std (L i)).ht_zBasis⟩
  obtain ⟨_, hm, ht⟩ := ((low_gram hι.card_bd (.of_poly hS) low).inv rank.card_bd).mul low rank.card_bd
  have zero := pi_zero hι (const (0 : ℚ))
  refine resize_small ((zspan_range_of_ht zero (.qdim zero) family.rows rank.un.bd hm fun i => coordHt_vec.2
    (HtOn.mono (ht i) (by rintro _ ⟨_, ⟨j, e⟩, k, e'⟩; exact ⟨j, k, e' ▸ e ▸ rfl⟩))).congr fun i => ?_)
    (small_near_std hS (a := fun i => 5 * leafCount (L i) + (4 * leafCount (S i) + leafCount (S i))) (by poly)) fun i =>
      (near_std (L i)).sharp.trans (near_sharp_std (h i) (.inv_of_leafCount _) (.of_leafCount _))
  rw [← (isBasis_sharp_dualFam (h i) (isBasis_zBasis (h' i).fg)).spannedLattice_eq,
    LinearMap.BilinForm.dualFamily_eq_comb, ← comb_row]
  rfl

section
variable (h0 : Poly Γ fun i => (0 : Matrix (ι i) (ι i) ℚ)) (hL : Poly Γ L) (hN : Poly Γ N)
include h0 hL hN

@[poly] theorem poly_nn (h : ∀ i, (L i).IsLattice ℚ) (h' : ∀ i, (N i).IsLattice ℚ) :
    Poly Γ fun i => nn (L i) (N i) := by
  have hι := h0.enum_of_matrix
  have dual : Poly Γ fun i => sharp 1 (L i) := poly_sharp ((const 1).matrix_one h0.enum_of_matrix) hL (fun _ => .one) h
  refine resize_small ?_ (small_near_nn h0 (by poly)) fun i => (near_std (L i)).nn (near_std (N i))
  simp only [nn_eq_span (h' _).fg]
  have near i := (near_std (L i)).sharp.trans (near_sharp_std (S := 1) (a := 0) .one (by simpa using .one) .one)
  have rank i (X : Submodule ℤ (ι i → ℚ)) [X.IsLattice ℚ] : Module.finrank ℤ X = Enumeration.card (ι i) :=
    (Submodule.IsLattice.finrank_of_pi ℚ X).trans (Enumeration.card_eq _).symm
  refine zspan_list_of_ht h0 (.qdim h0)
    ((hN.zgen_list.list_product dual.zgen_list).list_map (vecMulVec (const 1) var.fst var.snd))
    ((PBd.cells h0).of_le fun i => le_of_eq ?_) (by poly) fun i =>
      coordHt_matrix.2 ((HtOn.mul (near_std (N i)).ht_zBasis (near i).ht_zBasis).mono ?_)
  · have := isLattice_sharp (L := L i) .one
    exact (List.length_map _).trans ((List.length_product ..).trans
      (by rw [List.length_ofFn, List.length_ofFn, rank, rank]))
  · rintro _ ⟨_, hA, j, k, rfl⟩
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := List.mem_map.1 hA
    obtain ⟨⟨s, rfl⟩, t, rfl⟩ := (List.pair_mem_product.1 hp).imp (List.mem_ofFn' ..).1 (List.mem_ofFn' ..).1
    exact ⟨_, _, ⟨s, j, rfl⟩, ⟨t, k, rfl⟩, rfl⟩

variable {Ω : ∀ i, List (List (Matrix (ι i) (ι i) ℚ))} (hΩ : Poly Γ Ω) (h : ∀ i, (L i).IsLattice ℚ)
  (h' : ∀ i, (N i).IsLattice ℚ)
include hΩ h h'

theorem small_near_ring {k : Γ.ι → ℕ} (hk : PBd Γ k) : Small Γ (fun i => Submodule ℤ (Matrix (ι i) (ι i) ℚ))
    fun i X => ZNear (k i) X (rr (L i) (N i) (endStr (Ω i))) :=
  (small_near_rr h0 (by poly) hΩ.leafCount fun i => htOn_isOp (Ω i)).mono fun i _ hX =>
    hX.trans ((near_std (L i)).rr (near_std (N i)) _)

/-- The groups between `2𝔯` and `𝔯` are small. -/
theorem small_between_rr : Small Γ (fun i => Submodule ℤ (Matrix (ι i) (ι i) ℚ)) fun i X =>
    (2 : ℤ) • rr (L i) (N i) (endStr (Ω i)) ≤ X ∧ X ≤ rr (L i) (N i) (endStr (Ω i)) :=
  (small_near_ring h0 hL hN hΩ h h' (.const 1)).mono fun _ _ hX => .of_two_le hX.1 hX.2

@[poly] theorem poly_rr : Poly Γ fun i => rr (L i) (N i) (endStr (Ω i)) := by
  have hι := h0.enum_of_matrix
  have hω : Poly Γ fun i k => only ((Ω i).get k) := hΩ.list_get.fun_map (φ := fun _ => only) (by poly [only])
  have hX := poly_nn h0 hL hN h h'
  have image : Poly (Γ.all fun i => Matrix (ι i) (ι i) ℚ) fun p => commutators (Ω p.1) p.2.1 := hω.weaken.fun_map
    (φ := fun (p : (Γ.all fun i => Matrix (ι i) (ι i) ℚ).ι) ω => p.2.1 * ω - ω * p.2.1) (by poly)
  have h0' := pi_zero (.fin hΩ.un_length) h0
  have height i := coordHt_of_near_nn ((near_std (L i)).nn (near_std (N i)))
  have card := hι.card_bd
  exact ((zinf_ker_of_ht h0 (.qdim h0) h0' (.qdim h0') hX (fun i => fg_nn (h' i).fg) (hX.zBasis.fun_map image)
    (by poly) (by poly) height fun i => coordHt_commutators (height i) (Ω i)).congr
    fun _ => (rr_eq_inf_ker ..).symm).resize_small (small_between_rr h0 hL hN hΩ h h')
    fun _ => ⟨Submodule.smul_le_self_of_tower .., le_rfl⟩

end

/-! ## Step 2 of the proof of Theorem 5.2 -/

variable {R : Γ.ι → Type} [∀ i, CommRing (R i)] [∀ i, Enc (R i)] [PRing R] [∀ i, DecidableEq (R i)]
  {l : ∀ i, List (Matrix (ι i) (ι i) (R i))} (h1 : Poly Γ fun i => (1 : R i)) (hι : PolyEnum Γ ι) (hl : Poly Γ l)
include h1 hι hl

variable {B : ∀ i, Set (Matrix (ι i) (ι i) (R i))} (hB : ∀ i, Idems (B i)) (mem : ∀ i, ∀ q ∈ l i, q ∈ B i)
  (small : Small Γ _ fun i p => p ∈ B i) (hn : PBd Γ fun i => (l i).length)
include hB mem small hn

/-- The factors `1 - p` are multiplied into `q` one after the other, so that all matrices lie in `B`. -/
theorem poly_splitBy {q : ∀ i, Matrix (ι i) (ι i) (R i)} (hq : Poly Γ q) (memq : ∀ i, q i ∈ B i) :
    Poly Γ fun i => splitBy (l i) (q i) := by
  have := PRing.inj (R := R)
  have fold i (u : List (Matrix (ι i) (ι i) (R i))) a :
      u.foldl (fun a p => a - a * p) a = a * (u.map (1 - ·)).prod := by
    induction u generalizing a <;> simp [← mul_assoc, mul_sub, *]
  have states i u v (e : l i = u ++ v) : u.foldl (fun a p => a - a * p) (q i) ∈ B i :=
    List.foldlRecOn u _ (memq i) fun a ha p hp => (hB i).sub ha (mem i p (e ▸ List.mem_append_left v hp))
  have rest : Poly Γ fun i => (l i).foldl (fun a p => a - a * p) (q i) := by
    refine foldl_of_length hl hn hq (var.fst.matrix_sub (h1.weaken.matrix_mul hι.weaken var.fst var.snd))
      (small.mono ?_)
    rintro i _ ⟨u, v, e, rfl⟩
    exact states i u v e
  have parts : Poly Γ fun i => (l i).map fun p => [p * q i, p - p * q i] :=
    have product := h1.weaken.matrix_mul hι.weaken var hq.weaken
    hl.list_map (product.cons ((var.matrix_sub product).cons nil))
  have zero := matrix_zero hι hι h1.ring_zero
  exact ((parts.list_flatten.list_append (rest.cons nil)).list_filter (var.ne zero.weaken).decide).congr fun i => by
    rw [splitBy, fold, List.flatMap_def]

omit hl hn in
/-- The lists that occur consist of at most as many members of `B` as there are atoms. -/
theorem splitBy_rounds {m : Γ.ι → ℕ} (hm : PBd Γ m) (few : ∀ i, (atoms (B i)).ncard ≤ m i) :
    (Poly (Γ.ext (fun i => List (Matrix (ι i) (ι i) (R i)) × Matrix (ι i) (ι i) (R i))
      fun i p => ∃ u v, l i = u ++ p.2 :: v ∧ p.1 = u.foldl splitBy []) fun p => splitBy p.2.1.1 p.2.1.2) ∧
    Small Γ (fun i => List (Matrix (ι i) (ι i) (R i))) fun i x => ∃ u v, l i = u ++ v ∧ x = u.foldl splitBy [] := by
  have lists : Small Γ _ fun i (u : List _) => u.length ≤ m i ∧ ∀ p ∈ u, p ∈ B i := small.list hm
  have prefixes i u v (e : l i = u ++ v) : (u.foldl splitBy []).length ≤ m i ∧ ∀ p ∈ u.foldl splitBy [], p ∈ B i := by
    obtain ⟨nonzero, orth⟩ := (hB i).foldl_splitBy (l := u) fun q hq => mem i q (e ▸ List.mem_append_left v hq)
    exact ⟨((hB i).length_le_ncard_atoms nonzero orth).1.trans (few i), fun p hp => (nonzero p hp).1⟩
  have round {i q} {x : List _} (h : ∃ u v : List _, l i = u ++ q :: v ∧ x = u.foldl splitBy []) :
      (x.length ≤ m i ∧ ∀ p ∈ x, p ∈ B i) ∧ q ∈ B i := by
    obtain ⟨u, _, e, rfl⟩ := h
    exact ⟨prefixes i u _ e, mem i _ (by simp [e])⟩
  refine ⟨poly_splitBy h1.weaken hι.weaken
    (Poly.var.fst.resize_small lists.weaken fun p => (round p.2.2).1) (fun _ => hB _) (fun p => (round p.2.2).1.2)
    small.weaken (by poly)
    (Poly.var.snd.resize_small small.weaken fun p => (round p.2.2).2) fun p => (round p.2.2).2, lists.mono ?_⟩
  rintro i _ ⟨u, v, e, rfl⟩
  exact prefixes i u v e

theorem poly_scanl_splitBy_of {m : Γ.ι → ℕ} (hm : PBd Γ m) (few : ∀ i, (atoms (B i)).ncard ≤ m i) :
    Poly Γ fun i => (l i).scanl splitBy [] := by
  obtain ⟨round, states⟩ := splitBy_rounds h1 hι hB mem small hm few
  exact .scanl hl hn .nil round states

end QL.Pair
