/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Five.Pairs
import QL.LinAlg.Positive.Factor
import QL.Algo.Lattice.Rat.Frame
public import QLStatement.P01.Data.Groups
public import QL.Algo.Lattice.Rat.Basic
import QL.Lattice.Euclid.Flag.Basic
public import QL.LinAlg.Form.Lattice

/-! # Pairs of lattices, endomorphism structures, the groups `O(L; 𝔮)` (Section 31.1)

The quadratic space is `ι → ℚ` with the Gram matrix `S`, so `b = S.bilin`; lattices are subgroups of it, and linear
maps are matrices that act by `*ᵥ`. A lattice that is given by the Gram matrix of a basis is `integerVectors ι`. -/

public section

namespace QL.Pair

open LinearMap.BilinForm
open Matrix
open scoped Pointwise

/-! ## Minkowski's lemma -/

/-- PAPER. Proposition 2.1, for a lattice `L` in any positive definite quadratic space `V` over `ℚ`. That `h` maps `L`
onto `L` is not needed. -/
theorem eq_id_of_four {V : Type} [AddCommGroup V] [Module ℚ V] {b : LinearMap.BilinForm ℚ V} (symm : b.IsSymm)
    (pos : ∀ y ≠ 0, 0 < b y y) {L : Submodule ℤ V} [L.IsLattice ℚ] {h : V →ₗ[ℚ] V}
    (iso : ∀ x y, b (h x) (h y) = b x y) (h4 : ∀ y ∈ L, h y - y ∈ (4 : ℤ) • L) : h = .id := by
  obtain ⟨_, φ, inner, finite⟩ := IsInner.exists_emb ⟨symm.eq, pos⟩ L
  have norm_sq (y) : ‖φ y‖ ^ 2 = b y y := by rw [← inner, real_inner_self_eq_norm_sq]
  have same_norm (y) : ‖φ (h y)‖ = ‖φ y‖ := by rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq, norm_sq, iso]
  refine LinearMap.ext_on (Submodule.IsLattice.span_eq_top (M := L)) fun y₀ hy₀ => by_contra fun moved₀ => ?_
  obtain ⟨y, ⟨⟨hy, short⟩, moved⟩, least⟩ := Set.exists_min_image {y ∈ {y ∈ L | ‖φ y‖ ≤ ‖φ y₀‖} | h y ≠ y} (‖φ ·‖)
    ((finite _).sep _) ⟨y₀, ⟨hy₀, le_rfl⟩, moved₀⟩
  obtain ⟨v, hv, four_smul⟩ : ∃ v ∈ L, 4 • v = h y - y := by
    simpa only [Submodule.mem_smul_pointwise_iff_exists, ofNat_zsmul] using h4 y hy
  have v_pos : 0 < b v v := pos v fun zero => moved (sub_eq_zero.1 (by rw [← four_smul, zero, smul_zero]))
  have triangle : 4 * ‖φ v‖ ≤ 2 * ‖φ y‖ :=
    calc 4 * ‖φ v‖ = ‖φ (h y) - φ y‖ := by rw [← map_sub, ← four_smul, map_nsmul, RCLike.norm_nsmul ℝ]; simp
      _ ≤ ‖φ (h y)‖ + ‖φ y‖ := norm_sub_le ..
      _ = 2 * ‖φ y‖ := by rw [same_norm, two_mul]
  have shorter : ‖φ v‖ < ‖φ y‖ := by
    have norm_pos : 0 < ‖φ v‖ := (sq_pos_iff.1 (norm_sq v ▸ mod_cast v_pos)).symm.lt_of_le (norm_nonneg _)
    linarith
  have fixed : h v = v := by_contra fun ne => shorter.not_ge (least v ⟨⟨hv, shorter.le.trans short⟩, ne⟩)
  have absurd : b y v = b y v + 4 * b v v :=
    calc b y v = b (h y) (h v) := (iso y v).symm
      _ = b (y + 4 • v) v := by rw [fixed, four_smul, add_sub_cancel]
      _ = b y v + 4 * b v v := by simp
  linarith

variable {ι ι' ι'' κ : Type} {S : Matrix ι ι ℚ} {S' : Matrix ι' ι' ℚ} {S'' : Matrix ι'' ι'' ℚ}
  {L N M P : Submodule ℤ (ι → ℚ)} {L' : Submodule ℤ (ι' → ℚ)} {L'' : Submodule ℤ (ι'' → ℚ)} {g : Matrix ι' ι ℚ}
  {g' : Matrix ι'' ι' ℚ} {g₁ : Matrix ι ι' ℚ} {X Y : Matrix ι ι ℚ}

/-! ## Lattices, their bases and their images -/

theorem isLattice_zsmul {c : ℤ} (hc : c ≠ 0) [L.IsLattice ℚ] : (c • L).IsLattice ℚ :=
  isLattice_linearImage (f := c • .id) (fun y => ⟨(c : ℚ)⁻¹ • y, by simp [← Int.cast_smul_eq_zsmul ℚ, hc]⟩) L

variable [Fintype ι]

theorem mem_act {y : ι' → ℚ} : y ∈ act g L ↔ ∃ x ∈ L, g *ᵥ x = y := Iff.rfl

theorem mulVec_mem_act {x : ι → ℚ} (hx : x ∈ L) : g *ᵥ x ∈ act g L := ⟨x, hx, rfl⟩

theorem act_le_iff : act g L ≤ L' ↔ ∀ x ∈ L, g *ᵥ x ∈ L' := Submodule.map_le_iff_le_comap

theorem act_mul [Fintype ι'] (g' : Matrix ι'' ι' ℚ) (g : Matrix ι' ι ℚ) (L) : act (g' * g) L = act g' (act g L) := by
  rw [act, act, act, ← Submodule.map_comp, mulVecLin_mul]; rfl

@[simp] theorem act_one [DecidableEq ι] (L : Submodule ℤ (ι → ℚ)) : act (1 : Matrix ι ι ℚ) L = L := by
  ext; simp [mem_act]

theorem map_mulVec_mem_std (Z : Matrix ι' ι ℤ) {y : ι → ℚ} (hy : y ∈ integerVectors ι) :
    ratM Z *ᵥ y ∈ integerVectors ι' := by
  obtain ⟨n, rfl⟩ := mem_integerVectors_iff_ratV.1 hy
  exact mem_integerVectors_iff_ratV.2 ⟨_, castVec_mulVec _ Z n⟩

theorem act_std_iff [DecidableEq ι] {g : Matrix ι ι ℤ} :
    act (ratM g) (integerVectors ι) = integerVectors ι ↔ IsUnit g := by
  rw [← mulVec_surjective_iff_isUnit]
  refine ⟨fun h u => ?_, fun h => le_antisymm (act_le_iff.2 fun _ => map_mulVec_mem_std g) fun y hy => ?_⟩
  · obtain ⟨y, hy, e⟩ := mem_act.1 (h.ge (mem_integerVectors_iff_ratV.2 ⟨u, rfl⟩))
    obtain ⟨x, rfl⟩ := mem_integerVectors_iff_ratV.1 hy
    exact ⟨x, ratV_injective ((castVec_mulVec ..).trans e)⟩
  · obtain ⟨u, rfl⟩ := mem_integerVectors_iff_ratV.1 hy
    obtain ⟨x, rfl⟩ := h u
    exact ⟨_, mem_integerVectors_iff_ratV.2 ⟨x, rfl⟩, (castVec_mulVec _ g x).symm⟩

/-- A linear map is determined by its values on a lattice. -/
theorem ext_of_lattice [L.IsLattice ℚ] {g₁ g₂ : Matrix ι' ι ℚ} (h : ∀ y ∈ L, g₁ *ᵥ y = g₂ *ᵥ y) : g₁ = g₂ := by
  classical
  exact toLin'.injective (LinearMap.ext_on (Submodule.IsLattice.span_eq_top (M := L)) h)

theorem isLattice_act [Fintype ι'] [DecidableEq ι'] [L.IsLattice ℚ] {g₁ : Matrix ι ι' ℚ} (e : g * g₁ = 1) :
    (act g L).IsLattice ℚ :=
  isLattice_linearImage (fun y => ⟨g₁ *ᵥ y, by rw [mulVecLin_apply, mulVec_mulVec, e, one_mulVec]⟩) L

private theorem exists_basis [L.IsLattice ℚ] [Fintype κ] (card : Fintype.card ι = Fintype.card κ) :
    ∃ b : Module.Basis κ ℚ (ι → ℚ), Submodule.span ℤ (Set.range b) = L := by
  have rank : Module.finrank ℤ L = Fintype.card κ := (Submodule.IsLattice.finrank_of_pi ℚ L).trans card
  let b := (Module.finBasisOfFinrankEq ℤ L rank).reindex (Fintype.equivFin κ).symm
  refine ⟨b.extendOfIsLattice ℚ, ?_⟩
  conv_rhs => rw [← L.map_subtype_top, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
  exact congrArg (Submodule.span ℤ <| Set.range ·) (funext (b.extendOfIsLattice_apply ℚ))

/-- A lattice has a basis with `r` members. -/
theorem exists_isBasis [L.IsLattice ℚ] {r : ℕ} (hr : Fintype.card ι = r) : ∃ e : Fin r → ι → ℚ, IsBasis e L ℚ := by
  obtain ⟨b, hb⟩ := exists_basis (L := L) (hr.trans (Fintype.card_fin r).symm)
  exact ⟨b, b.linearIndependent, hb⟩

section
variable [DecidableEq ι]

theorem isBasis_one : IsBasis (1 : Matrix ι ι ℚ).row (integerVectors ι) ℚ := by
  have rows : (1 : Matrix ι ι ℚ).row = fun i => Pi.single i 1 := by ext i j; simp [one_apply, Pi.single_apply, eq_comm]
  exact rows ▸ isBasis_integerVectors

/-- A map of `ℤ^ι` into `ℤ^ι'` has an integer matrix. -/
theorem exists_int_of_mulVec_mem_std {X : Matrix ι' ι ℚ} (h : ∀ y ∈ integerVectors ι, X *ᵥ y ∈ integerVectors ι') :
    ∃ Z : Matrix ι' ι ℤ, ratM Z = X := by
  choose z hz using fun j => h _ (single_mem_integerVectors j)
  exact ⟨of fun i j => z j i, Matrix.ext fun i j => by simpa using (hz j i).symm⟩

theorem ratM_num {X : Matrix ι' ι ℚ} (h : ∀ y ∈ integerVectors ι, X *ᵥ y ∈ integerVectors ι') :
    ratM (X.map Rat.num) = X := by
  obtain ⟨Z, rfl⟩ := exists_int_of_mulVec_mem_std h
  rw [Matrix.map_num_intCast]

/-- The matrix whose columns are a basis of `L'` maps `ℤ^ι` onto `L'`, … -/
theorem _root_.QL.IsBasis.act_std {e : ι → ι' → ℚ} (h : IsBasis e L' ℚ) :
    act (of e)ᵀ (integerVectors ι) = L' := by
  rw [← isBasis_integerVectors.spannedLattice_eq, act, Submodule.map_span, ← Set.range_comp, ← h.spannedLattice_eq]
  congr 2
  ext j i
  simp

variable [Fintype ι'] [DecidableEq ι']

/-- … and is invertible. -/
theorem _root_.QL.IsBasis.exists_inv [L.IsLattice ℚ] {e : ι' → ι → ℚ} (h : IsBasis e L ℚ) :
    ∃ E₁ : Matrix ι' ι ℚ, E₁ * (of e)ᵀ = 1 ∧ (of e)ᵀ * E₁ = 1 := by
  let b := Module.Basis.mk h.indep h.span_eq_top.ge
  have columns : (of e)ᵀ = (Pi.basisFun ℚ ι).toMatrix b := by ext i j; simp [b, Module.Basis.toMatrix_apply]
  exact ⟨b.toMatrix (Pi.basisFun ℚ ι), by rw [columns, Module.Basis.toMatrix_mul_toMatrix_flip],
    by rw [columns, Module.Basis.toMatrix_mul_toMatrix_flip]⟩

/-- Every lattice is `E ℤ^ι'` for an invertible matrix `E`. -/
theorem exists_act_std (L : Submodule ℤ (ι → ℚ)) [L.IsLattice ℚ] (h : Fintype.card ι = Fintype.card ι') :
    ∃ (E : Matrix ι ι' ℚ) (E₁ : Matrix ι' ι ℚ), E₁ * E = 1 ∧ E * E₁ = 1 ∧ act E (integerVectors ι') = L := by
  obtain ⟨b, span⟩ := exists_basis (L := L) h
  have basis : IsBasis b L ℚ := ⟨b.linearIndependent, span⟩
  obtain ⟨E₁, left_inv, right_inv⟩ := basis.exists_inv
  exact ⟨_, E₁, left_inv, right_inv, basis.act_std⟩

end

/-! ## Gram matrices -/

theorem posDef_conj [Fintype ι'] [DecidableEq ι'] (hS : S.PosDef) {E : Matrix ι ι' ℚ} {E₁ : Matrix ι' ι ℚ}
    (e : E₁ * E = 1) : (Eᵀ * S * E).PosDef :=
  hS.conjTranspose_mul_mul_same (B := E) fun x y h => by simpa [mulVec_mulVec, e] using congrArg (E₁ *ᵥ ·) h

theorem isFormMap_mulVecLin [Fintype ι'] (form : gᵀ * S' * g = S) : IsFormMap S.bilin S'.bilin g.mulVecLin :=
  fun x y => form ▸ sesq_mulVec (.id ℚ) S' g x y

/-- A lattice has finitely many vectors of bounded norm. -/
theorem finite_short (hS : S.PosDef) (L : Submodule ℤ (ι → ℚ)) [L.IsLattice ℚ] (c : ℝ) :
    {y | y ∈ L ∧ (quad S y : ℚ) ≤ c}.Finite := by
  classical
  obtain ⟨_, φ, inner, finite⟩ := (hS.isInner).exists_emb L
  refine (finite √c).subset fun y hy => ⟨hy.1, Real.le_sqrt_of_sq_le ?_⟩
  simpa only [← real_inner_self_eq_norm_sq, inner, bilin_self] using hy.2

/-! ## Gram-Schmidt vectors and full-rank sets -/

section
variable {r : ℕ} {v : Fin r → ι → ℚ} {y : ι → ℚ}

/-- An isometry maps Gram-Schmidt vectors to Gram-Schmidt vectors. -/
theorem gs_mulVec [Fintype ι'] (hg : gᵀ * S' * g = S) (v : Fin r → ι → ℚ) (i : Fin r) :
    S'.bilin.gramSchmidt (fun j => g *ᵥ v j) i = g *ᵥ S.bilin.gramSchmidt v i :=
  ((isFormMap_mulVecLin hg).map_gramSchmidt v i).symm

/-- PAPER. Section 31.1: the Gram-Schmidt norm of a family is at most its norm. -/
theorem quad_gs_le (hS : S.PosDef) (v : Fin r → ι → ℚ) (i : Fin r) : quad S (S.bilin.gramSchmidt v i) ≤ quad S (v i) :=
  apply_gramSchmidt_le hS.isInner v i

/-- `‖ṽ_i‖²` from the Gram matrix. -/
theorem quad_gs_eq (hS : S.IsSymm) (v : Fin r → ι → ℚ) (i : Fin r) :
    quad S (S.bilin.gramSchmidt v i) = gsSq (gramOn S.bilin v) i :=
  apply_gramSchmidt_self hS.bilin_comm v i

theorem gsNormSq_le_iff {x : ℚ} : gsNormSq S v ≤ x ↔ 0 ≤ x ∧ ∀ i, quad S (S.bilin.gramSchmidt v i) ≤ x := by
  simp [gsNormSq, Finset.fold_max_le]

theorem gsNormSq_nonneg : 0 ≤ gsNormSq S v := (gsNormSq_le_iff.1 le_rfl).1

theorem le_gsNormSq (i : Fin r) : quad S (S.bilin.gramSchmidt v i) ≤ gsNormSq S v := (gsNormSq_le_iff.1 le_rfl).2 i

theorem IsFrame.least {RSq : ℝ} (hv : IsFrame S L v RSq) : IsFrame S L v (gsNormSq S v) :=
  { hv with short := fun i => Rat.cast_le.2 (le_gsNormSq i) }

theorem IsFrame.gsNormSq_le (hS : S.PosDef) {RSq : ℚ} (hv : IsFrame S L v RSq) (hr : 1 ≤ r) : gsNormSq S v ≤ RSq :=
  have short i := Rat.cast_le.1 (hv.short i)
  gsNormSq_le_iff.2 ⟨(Matrix.PosSemidef.quad_nonneg hS.posSemidef _).trans (short ⟨0, hr⟩), short⟩

theorem IsFrame.gsSq_le (hS : S.PosDef) {RSq : ℚ} (hv : IsFrame S L v RSq) (i : Fin r) :
    gsSq (gramOn S.bilin v) i ≤ RSq :=
  quad_gs_eq hS.isSymm v i ▸ Rat.cast_le.1 (hv.short i)

end

/-! ## Pairs and endomorphism structures -/

/-- What Section 33.1 uses of a pair: a subgroup `N` of a lattice `L`. -/
structure Nested (S : Matrix κ κ ℚ) (N L : Submodule ℤ (κ → ℚ)) : Prop where
  posDef : S.PosDef
  latL : L.IsLattice ℚ
  le : N ≤ L

theorem IsPair.nested {S : Matrix κ κ ℚ} {N L} (h : IsPair S N L) : Nested S N L := ⟨h.posDef, h.latL, h.le⟩

variable {Ω : EndStr ι} {Ω' : EndStr ι'} {Ω'' : EndStr ι''}

theorem mem_nn : X ∈ nn L N ↔ ∀ y ∈ L, X *ᵥ y ∈ N := Iff.rfl

theorem mem_nn_iff_act : X ∈ nn L N ↔ act X L ≤ N := act_le_iff.symm

theorem mem_rr : X ∈ rr L N Ω ↔ X ∈ nn L N ∧ ∀ ω, Ω.IsOp ω → X * ω = ω * X := Iff.rfl

theorem rr_le_nn : rr L N Ω ≤ nn L N := fun _ h => h.1

@[simp] theorem rr_nil : rr L N [] = nn L N := le_antisymm rr_le_nn fun _ h => ⟨h, fun _ h => nomatch h⟩

theorem mul_mem_nn (hX : X ∈ nn N M) (hY : Y ∈ nn L N) : X * Y ∈ nn L M :=
  fun y hy => mulVec_mulVec y X Y ▸ hX _ (hY y hy)

theorem nn_mono {L₁ N₁ : Submodule ℤ (ι → ℚ)} (hL : L₁ ≤ L) (hN : N ≤ N₁) : nn L N ≤ nn L₁ N₁ :=
  fun _ h y hy => hN (h y (hL hy))

/-- `c Hom(L, N) = Hom(L, c N)` -/
theorem smul_nn {c : ℤ} (hc : c ≠ 0) : c • nn L N = nn L (c • N) := by
  have cast_ne : (c : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc
  ext X
  simp only [mem_nn, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨X, hX, rfl⟩ y hy
    exact ⟨X *ᵥ y, hX y hy, (smul_mulVec c X y).symm⟩
  · refine fun hX => ⟨(c : ℚ)⁻¹ • X, fun y hy => ?_, ?_⟩
    · obtain ⟨n, hn, image⟩ := hX y hy
      rwa [smul_mulVec, ← image, ← Int.cast_smul_eq_zsmul ℚ, inv_smul_smul₀ cast_ne]
    · rw [← Int.cast_smul_eq_zsmul ℚ, smul_inv_smul₀ cast_ne]

/-- PAPER. Definition 31.3, last item: `𝔯` is a ring under composition. -/
theorem rr_mul_rr [DecidableEq ι] (h : N ≤ L) : rr L N Ω * rr L N Ω ≤ rr L N Ω := by
  refine Submodule.mul_le.2 fun X ⟨X_mem, X_comm⟩ Y ⟨Y_mem, Y_comm⟩ => ⟨mul_mem_nn (nn_mono h le_rfl X_mem) Y_mem, ?_⟩
  intro ω hω
  rw [Matrix.mul_assoc, Y_comm ω hω, ← Matrix.mul_assoc, X_comm ω hω, Matrix.mul_assoc]

/-- PAPER. Definition 31.3, first item: `𝔫` is a ring under composition. -/
theorem nn_mul_nn [DecidableEq ι] (h : N ≤ L) : nn L N * nn L N ≤ nn L N := by simpa using rr_mul_rr (Ω := []) h

/-! ## Isometries -/

section
variable [Fintype ι']

theorem IsIsometry.pair_eq (h : IsIsometry S L S' L' g) (x y : ι → ℚ) :
    S'.bilin (g *ᵥ x) (g *ᵥ y) = S.bilin x y :=
  isFormMap_mulVecLin h.form x y

theorem IsIsometry.quad_eq (h : IsIsometry S L S' L' g) (x : ι → ℚ) : quad S' (g *ᵥ x) = quad S x := h.pair_eq x x

theorem IsIsometry.mulVec_mem (h : IsIsometry S L S' L' g) {x : ι → ℚ} (hx : x ∈ L) : g *ᵥ x ∈ L' :=
  h.onto.le (mulVec_mem_act hx)

theorem IsIsometry.exists_mulVec_eq (h : IsIsometry S L S' L' g) {y : ι' → ℚ} (hy : y ∈ L') : ∃ x ∈ L, g *ᵥ x = y :=
  mem_act.1 (h.onto.ge hy)

theorem IsIsometry.mul [Fintype ι''] (h' : IsIsometry S' L' S'' L'' g') (h : IsIsometry S L S' L' g) :
    IsIsometry S L S'' L'' (g' * g) where
  form := by
    rw [transpose_mul, ← h.form, ← h'.form]
    simp only [Matrix.mul_assoc]
  onto := by rw [act_mul, h.onto, h'.onto]

theorem Respects.mul [Fintype ι''] (h' : Respects g' Ω' Ω'') (h : Respects g Ω Ω') : Respects (g' * g) Ω Ω'' := by
  induction h generalizing Ω'' with
  | nil => cases h'; exact .nil
  | @cons A A' _ _ first _ ih =>
    cases h' with | @cons _ A'' _ _ second h' => ?_
    refine .cons ?_ (ih h')
    calc (g' * g * ·) '' A = (g' * ·) '' ((g * ·) '' A) := by simp only [Set.image_image, Matrix.mul_assoc]
      _ = (· * g) '' ((g' * ·) '' A') := by simp only [first, Set.image_image, Matrix.mul_assoc]
      _ = (· * (g' * g)) '' A'' := by simp only [second, Set.image_image, Matrix.mul_assoc]

variable [DecidableEq ι]

theorem IsIsometry.one : IsIsometry S L S L 1 := ⟨by simp, act_one L⟩

theorem Respects.one : Respects 1 Ω Ω := List.forall₂_same.2 fun _ _ => by simp

variable [DecidableEq ι']

theorem IsIsometry.inv (h : IsIsometry S L S' L' g) {g₁ : Matrix ι ι' ℚ} (e : g₁ * g = 1) (e' : g * g₁ = 1) :
    IsIsometry S' L' S L g₁ where
  form :=
    calc g₁ᵀ * S * g₁ = (g * g₁)ᵀ * S' * (g * g₁) := by simp only [← h.form, transpose_mul, Matrix.mul_assoc]
      _ = S' := by simp [e']
  onto := by rw [← h.onto, ← act_mul, e, act_one]

theorem Respects.inv (h : Respects g Ω Ω') {g₁ : Matrix ι ι' ℚ} (e : g₁ * g = 1) (e' : g * g₁ = 1) :
    Respects g₁ Ω' Ω := by
  induction h with
  | nil => exact .nil
  | @cons A A' _ _ same _ ih =>
    refine .cons ?_ ih
    calc (g₁ * ·) '' A' = (g₁ * · * g₁) '' ((· * g) '' A') := by simp [Set.image_image, Matrix.mul_assoc, e']
      _ = (g₁ * · * g₁) '' ((g * ·) '' A) := by rw [same]
      _ = (· * g₁) '' A := by simp [Set.image_image, ← Matrix.mul_assoc, e]

/-- The inverse of an isometry `g` is `S⁻¹ gᵀ S'`. -/
theorem IsIsometry.adjoint_inv (hS : S.PosDef) [L'.IsLattice ℚ] (h : IsIsometry S L S' L' g) :
    S⁻¹ * gᵀ * S' * g = 1 ∧ g * (S⁻¹ * gᵀ * S') = 1 := by
  have left_inv : S⁻¹ * gᵀ * S' * g = 1 := by
    rw [Matrix.mul_assoc S⁻¹, Matrix.mul_assoc S⁻¹, h.form, nonsing_inv_mul _ hS.isUnit_det]
  refine ⟨left_inv, ext_of_lattice (L := L') fun y hy => ?_⟩
  obtain ⟨x, -, rfl⟩ := h.exists_mulVec_eq hy
  rw [mulVec_mulVec, Matrix.mul_assoc, left_inv, Matrix.mul_one, one_mulVec]

theorem IsIsometry.exists_inv (hS : S.PosDef) [L'.IsLattice ℚ] (h : IsIsometry S L S' L' g) :
    ∃ g₁ : Matrix ι ι' ℚ, g₁ * g = 1 ∧ g * g₁ = 1 := ⟨_, h.adjoint_inv hS⟩

end

/-! ## Orthogonal summands -/

private theorem orth_iff [Fintype ι'] (form : gᵀ * S' * g = S) (x y : ι → ℚ) :
    S'.bilin (g *ᵥ x) (g *ᵥ y) = 0 ↔ S.bilin x y = 0 :=
  (isFormMap_mulVecLin form x y).congr_left

theorem IsIsometry.isSummand [Fintype ι'] (h : IsIsometry S L S' L' g) (hP : S.bilin.IsSummand P L) :
    S'.bilin.IsSummand (act g P) L' :=
  h.onto ▸ hP.map (orth_iff h.form)

theorem IsIsometry.isIndecomposable [DecidableEq ι] [Fintype ι'] (h : IsIsometry S L S' L' g) (e : g₁ * g = 1)
    (hP : S.bilin.IsIndecomposable P) : S'.bilin.IsIndecomposable (act g P) :=
  have back : Function.LeftInverse (g₁ *ᵥ ·) (g *ᵥ ·) := fun x => by simp [e]
  (isIndecomposable_map_iff (orth_iff h.form) back.injective).2 hP

/-! ## Dual lattices -/

theorem mem_sharp {X : Submodule ℤ (ι → ℚ)} {y : ι → ℚ} :
    y ∈ sharp S X ↔ ∀ x ∈ X, ∃ n : ℤ, S.bilin y x = n :=
  LinearMap.BilinForm.mem_dualSubmodule_int

theorem sharp_std [DecidableEq ι] (hS : S.PosDef) : sharp S (integerVectors ι) = act S⁻¹ (integerVectors ι) := by
  have unit := hS.isUnit_det
  have value (y x : ι → ℚ) : S.bilin y x = x ⬝ᵥ S *ᵥ y := hS.isSymm.bilin_comm y x
  refine le_antisymm (fun y hy => ?_) (act_le_iff.2 fun y hy => mem_sharp.2 fun x hx => ?_)
  · exact ⟨S *ᵥ y, fun j => by simpa [value] using mem_sharp.1 hy _ (single_mem_integerVectors j),
      by simp [nonsing_inv_mul S unit]⟩
  · obtain ⟨n, rfl⟩ := mem_integerVectors_iff_ratV.1 hy
    obtain ⟨n', rfl⟩ := mem_integerVectors_iff_ratV.1 hx
    exact ⟨n' ⬝ᵥ n, by simp [value, mul_nonsing_inv S unit, dotProduct]⟩

/-- PAPER. After Definition 34.1: the family `S.bilin.dualFamily e` is dual to `e`. -/
theorem pair_dualFam {r : ℕ} {e : Fin r → ι → ℚ} (hS : S.PosDef) (ind : LinearIndependent ℚ e) (l i : Fin r) :
    S.bilin (S.bilin.dualFamily e l) (e i) = if l = i then 1 else 0 :=
  apply_dualFamily (hS.isInner.posDef ind).isUnit_det l i

/-- The family dual to a basis of `L` is a basis of `L^♯`. -/
theorem isBasis_sharp_dualFam {r : ℕ} {e : Fin r → ι → ℚ} (hS : S.PosDef) [L.IsLattice ℚ] (he : IsBasis e L ℚ) :
    IsBasis (S.bilin.dualFamily e) (sharp S L) ℚ := by
  rw [sharp, ← dualLattice_eq]
  exact isBasis_dualFamily (hS.isInner.posDef he.indep).isUnit_det he

theorem isLattice_sharp (hS : S.PosDef) [L.IsLattice ℚ] : (sharp S L).IsLattice ℚ :=
  have ⟨_, he⟩ := exists_isBasis (L := L) rfl
  (isBasis_sharp_dualFam hS he).isLattice (by simp)

theorem sharp_sharp (hS : S.PosDef) [L.IsLattice ℚ] : sharp S (sharp S L) = L := by
  obtain ⟨b, rfl⟩ := exists_basis (L := L) rfl
  exact LinearMap.BilinForm.dualSubmodule_dualSubmodule_of_basis _ hS.isInner.isAnisotropic.nondegenerate
    ⟨(hS.isInner).symm⟩ b

variable [DecidableEq ι]

/-- `Hom(L, N) = N ⊗ L^∨` -/
theorem nn_eq_map₂ [L.IsLattice ℚ] : nn L N = .map₂ (vecMulVecBilin ℤ ℤ) N (sharp 1 L) := by
  refine le_antisymm (fun X hX => ?_) (Submodule.map₂_le.2 fun n hn y hy x hx => ?_)
  · obtain ⟨E, E₁, left_inv, right_inv, rfl⟩ := exists_act_std (ι' := ι) L rfl
    have expand : X = ∑ j, vecMulVec ((X * E) *ᵥ Pi.single j 1) (E₁ j) := by
      conv_lhs => rw [← X.mul_one, ← right_inv, ← Matrix.mul_assoc]
      ext a b
      simp [Matrix.sum_apply, mul_apply (M := X * E), vecMulVec_apply]
    have column_mem (j) : (X * E) *ᵥ Pi.single j 1 ∈ N :=
      mulVec_mulVec _ X E ▸ hX _ (mulVec_mem_act (single_mem_integerVectors j))
    have coordinate (j) (x : ι → ℚ) : (1 : Matrix ι ι ℚ).bilin (E₁ j) (E *ᵥ x) = x j := by
      rw [bilin_apply, one_mulVec]
      exact congrFun ((mulVec_mulVec x E₁ E).trans (by rw [left_inv, one_mulVec])) j
    have row_mem (j) : E₁ j ∈ sharp 1 (act E (integerVectors ι)) := by
      refine mem_sharp.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (hx j).imp fun n => (coordinate j x).trans
    rw [expand]
    exact sum_mem fun j _ => Submodule.apply_mem_map₂ _ (column_mem j) (row_mem j)
  · obtain ⟨c, hc⟩ := mem_sharp.1 hy x hx
    rw [bilin_apply, one_mulVec] at hc
    simpa [vecMulVec_mulVec, hc, Int.cast_smul_eq_zsmul, -zsmul_eq_mul] using N.smul_mem c hn

/-- `𝔫` is a lattice in the space of matrices. -/
instance isLattice_nn [L.IsLattice ℚ] [N.IsLattice ℚ] : (nn L N).IsLattice ℚ := by
  have dual := isLattice_sharp (L := L) .one
  rw [nn_eq_map₂]
  refine ⟨Submodule.IsLattice.fg.map₂ _ dual.fg, top_unique fun X _ => ?_⟩
  have products : Submodule.map₂ (vecMulVecBilin ℚ ℚ) (.span ℚ N) (.span ℚ (sharp 1 L)) ≤
      .span ℚ (Submodule.map₂ (vecMulVecBilin ℤ ℤ) N (sharp 1 L) : Set (Matrix ι ι ℚ)) := by
    rw [Submodule.map₂_span_span]
    exact Submodule.span_mono (Set.image2_subset_iff.2 fun _ hn _ hy => Submodule.apply_mem_map₂ _ hn hy)
  rw [Submodule.IsLattice.span_eq_top, dual.span_eq_top] at products
  rw [matrix_eq_sum_single X]
  refine products (sum_mem fun i _ => sum_mem fun j _ => ?_)
  rw [← mul_one (X i j), ← smul_eq_mul, ← smul_single, single_eq_single_vecMulVec_single]
  exact Submodule.smul_mem _ _ (Submodule.apply_mem_map₂ (vecMulVecBilin ℚ ℚ) trivial trivial)

theorem finrank_nn [L.IsLattice ℚ] [N.IsLattice ℚ] : Module.finrank ℤ (nn L N) = Fintype.card ι ^ 2 := by
  rw [Module.finrank, Submodule.IsLattice.rank' ℚ, ← Module.finrank, Module.finrank_matrix, Module.finrank_self,
    mul_one, sq]

/-- PAPER. Definition 31.3, first item: the additive group of `𝔫` is free abelian of rank `r²`. -/
theorem free_nn [L.IsLattice ℚ] [N.IsLattice ℚ] :
    Module.Free ℤ (nn L N) ∧ Module.finrank ℤ (nn L N) = Fintype.card ι ^ 2 := ⟨inferInstance, finrank_nn⟩

/-- Isometries `L → L'` map `L^♯` onto `L'^♯`. -/
theorem IsIsometry.sharp [Fintype ι'] [DecidableEq ι'] (hS : S.PosDef) [L'.IsLattice ℚ] (h : IsIsometry S L S' L' g) :
    IsIsometry S (sharp S L) S' (sharp S' L') g := by
  obtain ⟨g₁, -, right_inv⟩ := h.exists_inv hS
  refine ⟨h.form, le_antisymm (act_le_iff.2 fun y hy => mem_sharp.2 fun x hx => ?_) fun y hy => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := h.exists_mulVec_eq hx
    rw [h.pair_eq]
    exact mem_sharp.1 hy z hz
  · have image : g *ᵥ g₁ *ᵥ y = y := by rw [mulVec_mulVec, right_inv, one_mulVec]
    refine ⟨g₁ *ᵥ y, mem_sharp.2 fun x hx => ?_, image⟩
    rw [← h.pair_eq, image]
    exact mem_sharp.1 hy _ (h.mulVec_mem hx)

/-- Head of Section 2: `O(L) = O(L^♯)`. -/
theorem isIsometry_sharp_iff (hS : S.PosDef) [L.IsLattice ℚ] {h : Matrix ι ι ℚ} :
    IsIsometry S (sharp S L) S (sharp S L) h ↔ IsIsometry S L S L h :=
  have := isLattice_sharp (L := L) hS
  ⟨fun H => sharp_sharp (L := L) hS ▸ H.sharp hS, .sharp hS⟩

/-! ## The groups `O(L)`, `O(L, Ω)` and `O(L; 𝔮)` -/

/-- `O(L)` -/
@[expose] def Orth (S : Matrix ι ι ℚ) (L : Submodule ℤ (ι → ℚ)) : Subgroup (GL ι ℚ) where
  carrier := {h | IsIsometry S L S L h}
  one_mem' := .one
  mul_mem' ha hb := ha.mul hb
  inv_mem' {h} hh := hh.inv h.inv_mul h.mul_inv

/-- `O(L, Ω)` -/
@[expose] def OrthE (S : Matrix ι ι ℚ) (L : Submodule ℤ (ι → ℚ)) (Ω : EndStr ι) : Subgroup (GL ι ℚ) where
  carrier := {h | h ∈ Orth S L ∧ Respects (h : Matrix ι ι ℚ) Ω Ω}
  one_mem' := ⟨one_mem _, .one⟩
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, ha.2.mul hb.2⟩
  inv_mem' {h} hh := ⟨inv_mem hh.1, hh.2.inv h.inv_mul h.mul_inv⟩

theorem mem_Orth {h : GL ι ℚ} : h ∈ Orth S L ↔ IsIsometry S L S L h := Iff.rfl

theorem mem_nn_of_mem_Orth {h : GL ι ℚ} (hh : h ∈ Orth S L) : h.1 ∈ nn L L := fun _ => hh.mulVec_mem

theorem mem_OrthQ {q} {h : GL ι ℚ} : h ∈ OrthQ S L Ω q ↔ h ∈ OrthE S L Ω ∧ (h : Matrix ι ι ℚ) - 1 ∈ q := Iff.rfl

@[simp] theorem OrthE_nil : OrthE S L [] = Orth S L := Subgroup.ext fun _ => and_iff_left .nil

/-- PAPER. Definition 33.1: `O(L; 2𝔫) = {h ∈ O(L) : (h - 1) L ⊆ 2 N}`. -/
theorem mem_OrthQ_two {h : GL ι ℚ} : h ∈ OrthQ S L [] ((2 : ℤ) • nn L N) ↔
    IsIsometry S L S L h ∧ ∀ y ∈ L, ((h : Matrix ι ι ℚ) - 1) *ᵥ y ∈ (2 : ℤ) • N := by
  rw [mem_OrthQ, OrthE_nil, smul_nn two_ne_zero, mem_nn, mem_Orth]

/-- PAPER. Proposition 2.1, Minkowski's lemma, in coordinates; of `h ∈ O(L)` only `hᵀ S h = S` is used. -/
theorem minkowski (hS : S.PosDef) [L.IsLattice ℚ] {h : Matrix ι ι ℚ} (hh : hᵀ * S * h = S)
    (h4 : ∀ y ∈ L, (h - 1) *ᵥ y ∈ (4 : ℤ) • L) : h = 1 := by
  have inner := hS.isInner
  have four (y) (hy : y ∈ L) : toLin' h y - y ∈ (4 : ℤ) • L := by simpa [sub_mulVec] using h4 y hy
  exact toLin'.injective ((eq_id_of_four ⟨inner.symm⟩ inner.pos (isFormMap_mulVecLin hh) four).trans toLin'_one.symm)

/-- Head of Section 2: `O(L)` is finite, for every lattice `L`. -/
theorem finite_Orth (hS : S.PosDef) [L.IsLattice ℚ] : Finite (Orth S L) := by
  obtain ⟨e, he⟩ := exists_isBasis (L := L) rfl
  let images (h : Orth S L) (j) : {y | y ∈ L ∧ (quad S y : ℚ) ≤ ((quad S (e j) : ℚ) : ℝ)} :=
    ⟨h.1.1 *ᵥ e j, h.2.mulVec_mem (he.mem j), by rw [h.2.quad_eq]⟩
  have short (j) : Finite {y | y ∈ L ∧ (quad S y : ℚ) ≤ ((quad S (e j) : ℚ) : ℝ)} := finite_short hS L _
  refine .of_injective images fun h h' same => Subtype.ext (Units.ext (toLin'.injective ?_))
  exact LinearMap.ext_on_range he.span_eq_top fun j => congrArg Subtype.val (congrFun same j)

end QL.Pair
