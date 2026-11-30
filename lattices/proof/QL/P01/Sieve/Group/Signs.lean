/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Pair.Integral
public import QL.P01.Pair.Idem
import QL.P01.Pair.Signs
public import QLStatement.P01.Text.Five.Integers
public import QLStatement.P01.Data.Integral
public import QL.LinAlg.Form.Lattice
import QL.LinAlg.Form.Integer
import QL.LinAlg.Matrix.Inverse
public import QL.LinAlg.Integer.Vectors

/-! # Isometries that act trivially on `J^♯/2J` (Section 2.1), and Lemma 2.5 (a)

The proofs are those of `QL.P01.Pair.Signs`, for the subgroup `J` of `J^♯`. Every map of `J_ℚ` that occurs maps `J` into
`J`, so it is an integer matrix in the basis `(e_i)` (`isometries_std`, `nn_sharp_std`, `BB_sharp_std`). -/

public section

namespace QL.Sieve

open F2 Matrix Pair
open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ)

/-- `O(J)`, the isometries of `J`. (Their determinant is `±1`, so they map `J` onto `J`.) -/
@[expose] def Orth : Submonoid (Matrix ι ι ℤ) where
  carrier := {h | hᵀ * G * h = G}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, transpose_mul, show bᵀ * aᵀ * G * (a * b) = bᵀ * (aᵀ * G * a) * b by
      simp only [Matrix.mul_assoc], ha, hb]

/-- Definition 2.2: the atoms of `𝔅(J)`, for the order `p' ≤ p ↔ p p' = p'`. -/
abbrev atoms : Set (Matrix ι ι ℤ) := Pair.atoms (BB G)

/-- `h` acts trivially on `J^♯ / 2J`, that is, `(h - 1) J^♯ ⊆ 2J`. -/
@[expose] def FixesModTwo (h : Matrix ι ι ℤ) : Prop := ∀ y ∈ dualLat G, (ratM h - 1) *ᵥ y ∈ (2 : ℤ) • integerVectors ι

variable {G} (hG : Matrix.PosDef G) {h p p' X : Matrix ι ι ℤ}

theorem mem_Orth : h ∈ Orth G ↔ hᵀ * G * h = G := Iff.rfl

/-! ## Integer matrices as maps of `J_ℚ` -/

/-- `ratM` as a homomorphism of rings. -/
private abbrev ratHom : Matrix ι ι ℤ →+* Matrix ι ι ℚ := (Int.castRingHom ℚ).mapMatrix

private theorem ratM_eq (X : Matrix ι ι ℤ) : ratM X = ratHom X := rfl

private theorem ratHom_injective : Function.Injective (ratHom (ι := ι)) := ratM_injective

private theorem ratM_form : (ratM h)ᵀ * ratM G * ratM h = ratM G ↔ h ∈ Orth G := by
  rw [← transpose_map]
  simp only [ratM_eq, ← map_mul, ratHom_injective.eq_iff, mem_Orth]

omit [DecidableEq ι] in
theorem ratM_mem_nn : ratM X ∈ Pair.nn (dualLat G) (integerVectors ι) ↔ X ∈ nn G := Iff.rfl

theorem ratM_mem_BB : ratM p ∈ Pair.BB (ratM G) (dualLat G) (integerVectors ι) ↔ p ∈ BB G := by
  rw [Pair.BB, Set.mem_ofPred_eq, ← transpose_map]
  refine and_congr ?_ (and_congr ?_ ratM_mem_nn) <;> simp only [ratM_eq, ← map_mul, ratHom_injective.eq_iff]

/-- `𝔫 = {X ∈ End J_ℚ : X J^♯ ⊆ J}` -/
theorem nn_sharp_std : (Pair.nn (dualLat G) (integerVectors ι) : Set (Matrix ι ι ℚ)) = ratM '' nn G := by
  refine Set.Subset.antisymm (fun X hX => ?_) (by rintro _ ⟨X, hX, rfl⟩; exact hX)
  obtain ⟨Z, rfl⟩ := exists_int_of_mulVec_mem_std fun y hy => hX y (std_le_sharp hy)
  exact ⟨Z, hX, rfl⟩

/-- PAPER. Section 33, first paragraph: `𝔅(J^♯, J)` is the set `𝔅(J)` of Definition 2.2, … -/
theorem BB_sharp_std : Pair.BB (ratM G) (dualLat G) (integerVectors ι) = ratM '' BB G := by
  refine Set.Subset.antisymm (fun p hp => ?_) (by rintro _ ⟨p, hp, rfl⟩; exact ratM_mem_BB.2 hp)
  obtain ⟨q, -, rfl⟩ := nn_sharp_std.le hp.2.2
  exact ⟨q, ratM_mem_BB.1 hp, rfl⟩

theorem ratM_mem_atoms : ratM p ∈ Pair.atoms (Pair.BB (ratM G) (dualLat G) (integerVectors ι)) ↔ p ∈ atoms G := by
  have zero {q : Matrix ι ι ℤ} : ratM q = 0 ↔ q = 0 := map_eq_zero_iff ratHom ratHom_injective
  refine and_congr ratM_mem_BB (and_congr zero.not ?_)
  rw [BB_sharp_std, Set.forall_mem_image]
  simp only [zero]
  simp only [ratM_eq, ← map_mul, ratHom_injective.eq_iff]

/-- … with the same atoms, … -/
theorem atoms_sharp_std : Pair.atoms (Pair.BB (ratM G) (dualLat G) (integerVectors ι)) = ratM '' atoms G := by
  refine Set.Subset.antisymm (fun p hp => ?_) (by rintro _ ⟨p, hp, rfl⟩; exact ratM_mem_atoms.2 hp)
  obtain ⟨q, -, rfl⟩ := BB_sharp_std.le hp.1
  exact ⟨q, ratM_mem_atoms.1 hp, rfl⟩

/-- … and the same lattices `p J^♯`. -/
theorem act_ratM_sharp (hp : p ∈ BB G) : act (ratM p) (dualLat G) = ratL (image p) := by
  refine le_antisymm (act_le_iff.2 fun y hy => ?_) ?_
  · obtain ⟨u, e⟩ := mem_integerVectors_iff_ratV.1 (hp.2.2 y hy)
    have fix : p *ᵥ u = u := ratV_injective <| by
      rw [castVec_mulVec, ← show ratM p *ᵥ y = ratV u from e.symm, mulVec_mulVec, ← Matrix.map_mul, hp.1]
    exact ⟨u, ⟨u, fix⟩, e⟩
  · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨ratV n, std_le_sharp (ratV_mem_std n), (castVec_mulVec _ p n).symm⟩

omit [DecidableEq ι] in
theorem mul_mem_nn_of_right (a : Matrix ι ι ℤ) (hX : X ∈ nn G) : a * X ∈ nn G := fun y hy => by
  change ratM (a * X) *ᵥ y ∈ _
  simp only [Matrix.map_mul, ← mulVec_mulVec]
  exact map_mulVec_mem_std a (hX y hy)

/-- `h` acts trivially on `J^♯ / 2J` if and only if `h - 1 ∈ 2𝔫`. -/
theorem fixesModTwo_iff : FixesModTwo G h ↔ ∃ X ∈ nn G, h - 1 = 2 • X := by
  have cast (X : Matrix ι ι ℤ) : (2 : ℤ) • ratM X = ratM h - 1 ↔ h - 1 = 2 • X := by
    rw [← ratHom_injective.eq_iff, eq_comm]
    simp only [ratM_eq, map_sub, map_one, map_nsmul, ofNat_zsmul]
  rw [FixesModTwo, ← Pair.mem_nn, ← smul_nn two_ne_zero, Submodule.mem_smul_pointwise_iff_exists]
  simp only [← SetLike.mem_coe, nn_sharp_std, Set.exists_mem_image, cast]

/-- Minkowski's lemma for the lattice `ι → ℤ` with the Gram matrix `S`. -/
theorem minkowski {S : Matrix ι ι ℚ} (hS : S.PosDef) (hh : (ratM h)ᵀ * S * ratM h = S)
    (h4 : ∀ y : ι → ℤ, ∃ v : ι → ℤ, (h - 1) *ᵥ y = 4 • v) : h = 1 := by
  refine (map_eq_one_iff ratHom ratHom_injective).1
    (Pair.minkowski (L := integerVectors ι) hS hh fun y hy => ?_)
  obtain ⟨y, rfl⟩ := mem_integerVectors_iff_ratV.1 hy
  obtain ⟨v, hv⟩ := h4 y
  refine (Submodule.mem_smul_pointwise_iff_exists ..).2 ⟨ratV v, ratV_mem_std v, ?_⟩
  rw [← map_one ratHom, ← map_sub, ← ratM_eq, ← castVec_mulVec, hv]
  ext; simp [ratV]

include hG

theorem isUnit_det_of_mem_Orth (hh : h ∈ Orth G) : IsUnit h.det := by
  have e := congrArg det (mem_Orth.1 hh)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_left_eq_self₀] at e
  exact .of_mul_eq_one _ (e.resolve_right hG.det_pos.ne')

theorem isRegular : IsRegular G :=
  isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero hG.det_pos.ne').left

theorem one_add_injective : Function.Injective fun x : Matrix ι ι ℤ => 1 + 2 • (x * G) := fun _ _ e =>
  (isRegular hG).right (smul_right_injective _ (two_ne_zero' ℤ) (by simpa [-zsmul_eq_mul, two_smul] using e))

theorem isIsometry_ratM : IsIsometry (ratM G) (integerVectors ι) (ratM G) (integerVectors ι) (ratM h) ↔ h ∈ Orth G :=
  ⟨fun H => ratM_form.1 H.form,
    fun hh => ⟨ratM_form.2 hh, act_std_iff.2 ((isUnit_iff_isUnit_det h).2 (isUnit_det_of_mem_Orth hG hh))⟩⟩

/-- `Orth G` is `O(J)`. -/
theorem isometries_std : {h | IsIsometry (ratM G) (integerVectors ι) (ratM G) (integerVectors ι) h} = ratM '' Orth G :=
    by
  refine Set.Subset.antisymm (fun h hh => ?_) (by rintro _ ⟨h, hh, rfl⟩; exact (isIsometry_ratM hG).2 hh)
  obtain ⟨Z, rfl⟩ := exists_int_of_mulVec_mem_std fun _ => IsIsometry.mulVec_mem hh
  exact ⟨Z, (isIsometry_ratM hG).1 hh, rfl⟩

/-! ## The dual basis, and the matrix of a map `J^♯ → J` -/

theorem range_ofDual : Set.range (ofDual G) = dualLat G :=
  Set.ext fun _ => by simp [mem_dualLat hG, ofDual, eq_comm]

theorem gram_mulVec_ofDual (n : ι → ℤ) : ratM G *ᵥ ofDual G n = ratV n := by
  rw [ofDual, mulVec_inv_cancel _ hG.map_intCast.isUnit_det]

theorem ofDual_injective : Function.Injective (ofDual G) := fun n n' e =>
  ratV_injective (by rw [← gram_mulVec_ofDual hG, e, gram_mulVec_ofDual hG])

/-- Section 2: `b(e_i, e_j^*) = δ_ij`. -/
theorem pair_single_ofDual (i j : ι) :
    (ratM G).bilin (Pi.single i 1) (ofDual G (Pi.single j 1)) = if i = j then 1 else 0 := by
  rw [bilin_apply, gram_mulVec_ofDual hG, castVec_single]
  simp [Pi.single_apply, eq_comm]

/-- An element `u` of `J` has the coordinates `G u` in the dual basis. -/
theorem ofDual_mulVec (u : ι → ℤ) : ofDual G (G *ᵥ u) = ratV u := by
  rw [ofDual, castVec_mulVec, inv_mulVec_cancel _ hG.map_intCast.isUnit_det]

/-- Section 2: `e_k = ∑ l, G_lk e_l^*`. -/
theorem single_eq_sum_ofDual (k : ι) :
    (Pi.single k 1 : ι → ℚ) = ∑ l, (G l k : ℚ) • ofDual G (Pi.single l 1) := by
  rw [← map_one (Int.castRingHom ℚ), ← castVec_single, ← ofDual_mulVec hG]
  simp only [ofDual, ← mulVec_smul, ← mulVec_sum]
  congr 1
  ext l
  simp [ratV, Pi.single_apply]

/-- `(e_j^*)` is a basis. -/
private theorem ext_ofDual {A A' : Matrix ι ι ℚ}
    (h : ∀ j, A *ᵥ ofDual G (Pi.single j 1) = A' *ᵥ ofDual G (Pi.single j 1)) : A = A' := by
  have unit : IsUnit (ratM G).det := hG.map_intCast.isUnit_det
  rw [← nonsing_inv_mul_cancel_right _ A unit, ← nonsing_inv_mul_cancel_right _ A' unit]
  exact congrArg (· * _) (ext_of_mulVec_single fun j => by
    simpa only [ofDual, castVec_single, map_one, mulVec_mulVec] using h j)

/-- The map with the matrix `x` is `x * G` in the basis `(e_i)`. -/
theorem mul_mulVec_ofDual (x : Matrix ι ι ℤ) (n : ι → ℤ) : ratM (x * G) *ᵥ ofDual G n = ratV (x *ᵥ n) := by
  simp only [Matrix.map_mul, ← mulVec_mulVec, gram_mulVec_ofDual hG, castVec_mulVec]

theorem mem_nn : X ∈ nn G ↔ ∃ x, X = x * G := by
  constructor
  · intro hX
    choose u hu using fun j => mem_integerVectors_iff_ratV.1 (hX _ ((range_ofDual hG).le ⟨Pi.single j 1, rfl⟩))
    refine ⟨(of u)ᵀ, ratHom_injective (ext_ofDual hG fun j => ?_)⟩
    rw [← ratM_eq ((of u)ᵀ * G), mul_mulVec_ofDual hG, mulVec_single_one]
    exact (hu j).symm
  · rintro ⟨x, rfl⟩ y hy
    obtain ⟨n, rfl⟩ := (range_ofDual hG).ge hy
    exact mem_integerVectors_iff_ratV.2 ⟨_, (mul_mulVec_ofDual hG x n).symm⟩

/-- The map `x ↦ X` of (a). -/
@[expose] noncomputable def toMap : Matrix ι ι ℤ ≃ₗ[ℤ] nn G :=
  .ofBijective ((LinearMap.mulRight ℤ G).codRestrict _ fun x => (mem_nn hG).2 ⟨x, rfl⟩)
    ⟨fun _ _ e => (isRegular hG).right (congrArg Subtype.val e),
      fun X => ((mem_nn hG).1 X.2).imp fun _ e => Subtype.ext e.symm⟩

theorem coe_toMap (x : Matrix ι ι ℤ) : (toMap hG x : Matrix ι ι ℤ) = x * G := rfl

/-- Section 2: `𝔫` is closed under composition, and free abelian of rank `r²`. -/
theorem nn_closed_free : (∀ X ∈ nn G, ∀ Y ∈ nn G, X * Y ∈ nn G) ∧ Module.Free ℤ (nn G) ∧
    Module.finrank ℤ (nn G) = Fintype.card ι ^ 2 :=
  ⟨fun X _ _ hY => mul_mem_nn_of_right X hY, .of_equiv (toMap hG), by
    rw [← (toMap hG).finrank_eq, Module.finrank_matrix, Module.finrank_self, mul_one, sq]⟩

/-- Lemma 2.5 (a), first assertion: the isomorphism `toMap hG` maps `x` to the `X` with `X e_j^* = ∑ x_ij e_i`. -/
theorem toMap_mulVec (x : Matrix ι ι ℤ) (j : ι) :
    ratM (toMap hG x).1 *ᵥ ofDual G (Pi.single j 1) = ∑ i, (x i j : ℚ) • Pi.single i 1 := by
  rw [coe_toMap, mul_mulVec_ofDual hG, mulVec_single_one]
  exact pi_eq_sum_univ' _

omit hG [DecidableEq ι] in
/-- Lemma 2.5 (a), second assertion, in the coordinates of `(e_j^*)` and `(e_i)`: `X` is `x *ᵥ ·`, the inclusion
`J ⊆ J^♯` is `G *ᵥ ·` (`ofDual_mulVec`), and `x G y` is the matrix of `X Y`. -/
theorem matrix_comp (x y : Matrix ι ι ℤ) (n : ι → ℤ) : (x * G * y) *ᵥ n = x *ᵥ G *ᵥ y *ᵥ n := by
  rw [mulVec_mulVec, mulVec_mulVec]

/-- Lemma 2.5 (a), second assertion, for maps of `J_ℚ`: `X Y e_j^* = ∑ y_kj X e_k = ∑ y_kj G_lk X e_l^* = ∑ (x G y)_ij
e_i`. -/
theorem toMap_mul (x y : Matrix ι ι ℤ) : (toMap hG (x * G * y)).1 = (toMap hG x).1 * (toMap hG y).1 := by
  refine ratHom_injective (ext_ofDual hG fun j => Eq.symm ?_)
  have image (z : Matrix ι ι ℤ) (j) : ratM (z * G) *ᵥ ofDual G (Pi.single j 1) = _ := toMap_mulVec hG z j
  calc ratM (x * G * (y * G)) *ᵥ ofDual G (Pi.single j 1)
      = ∑ k, (y k j : ℚ) • ratM (x * G) *ᵥ Pi.single k 1 := by
        simp only [Matrix.map_mul (L := x * G), ← mulVec_mulVec, image y, mulVec_sum, mulVec_smul]
    _ = ∑ k, (y k j : ℚ) • ∑ l, (G l k : ℚ) • ratM (x * G) *ᵥ ofDual G (Pi.single l 1) := by
        simp only [single_eq_sum_ofDual hG, mulVec_sum, mulVec_smul]
    _ = ∑ i, ((x * G * y) i j : ℚ) • Pi.single i 1 := by
        ext i
        simp only [image x]
        simp [mul_apply, Pi.single_apply, Finset.mul_sum, mul_comm]
    _ = ratM (x * G * y * G) *ᵥ ofDual G (Pi.single j 1) := (image ..).symm

/-- By 2.5 (a), the product (2.1) of the matrices of `-p` and `-q` is the matrix of `-(p + q - 2 p q)`. -/
theorem neg_star_mul (x y : Matrix ι ι ℤ) :
    -((x + y + 2 • (x * G * y)) * G) = -(x * G) + -(y * G) - 2 • (-(x * G) * -(y * G)) := by
  have product : x * G * y * G = x * G * (y * G) := toMap_mul hG x y
  rw [add_mul, add_mul, smul_mul_assoc, product, neg_mul_neg]
  abel

/-- Proof of 2.5 (a): `b(e_j^*, u) u = u_j u`. -/
private theorem pair_ofDual_smul (u : ι → ℤ) (j : ι) :
    (ratM G).bilin (ofDual G (Pi.single j 1)) (ratV u) • ratV u = (u j : ℚ) • ratV u := by
  rw [hG.map_intCast.isSymm.bilin_comm, bilin_apply, gram_mulVec_ofDual hG, castVec_single, map_one,
    dotProduct_single_one]
  rfl

/-- Lemma 2.5 (a), third assertion: `b(·, u) u` has the matrix `(u_i u_j)`, whatever the norm of `u`. -/
theorem toMap_vecMulVec (u : ι → ℤ) (y : ι → ℚ) :
    ratM (toMap hG (vecMulVec u u)).1 *ᵥ y = (ratM G).bilin y (ratV u) • ratV u := by
  have proj (y) : vecMulVec (ratV u) (ratM G *ᵥ ratV u) *ᵥ y = (ratM G).bilin y (ratV u) • ratV u := by
    rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_comm, bilin_apply]
  rw [← proj]
  refine congrArg (· *ᵥ y) (ext_ofDual hG fun j => ?_)
  rw [proj, pair_ofDual_smul hG, toMap_mulVec, ← pi_eq_sum_univ']
  ext i
  simp [vecMulVec_apply, mul_comm]

/-! ## Proposition 2.3 (a) to (c) -/

/-- Proposition 2.3 (a). -/
theorem eq_one_of_four (hh : h ∈ Orth G) (h4 : ∃ X ∈ nn G, h - 1 = 4 • X) : h = 1 := by
  obtain ⟨X, hX, e⟩ := h4
  refine (map_eq_one_iff ratHom ratHom_injective).1
    ((nested_dualLat hG).eq_one_of_four (ratM_form.2 hh) (ratM_mem_nn.2 hX) ?_)
  simpa only [ratM_eq, map_sub, map_one, map_nsmul, ofNat_zsmul] using congrArg ratHom e

/-- Proposition 2.3 (b), on integer matrices. -/
theorem bijOn_one_sub : Set.BijOn (fun p => 1 - 2 • p) (BB G) {h | h ∈ Orth G ∧ ∃ X ∈ nn G, h - 1 = 2 • X} := by
  have target : Units.val '' OrthQ (ratM G) (dualLat G) [] ((2 : ℤ) • Pair.nn (dualLat G) (integerVectors ι)) =
      ratM '' {h | h ∈ Orth G ∧ ∃ X ∈ nn G, h - 1 = 2 • X} := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨h, hh, rfl⟩
      obtain ⟨isometry, fixes⟩ := mem_OrthQ_two.1 hh
      obtain ⟨h', hh', e⟩ := (isometries_std hG).le ((isIsometry_sharp_iff hG.map_intCast).1 isometry)
      exact ⟨h', ⟨hh', fixesModTwo_iff.1 (e ▸ fixes :)⟩, e⟩
    · rintro _ ⟨h, ⟨hh, fixes⟩, rfl⟩
      have lattice := isLattice_sharp (L := integerVectors ι) (S := ratM G) hG.map_intCast
      have isometry := ((isIsometry_ratM hG).2 hh).sharp hG.map_intCast
      obtain ⟨inverse, left, right⟩ := isometry.exists_inv hG.map_intCast
      exact ⟨⟨_, inverse, right, left⟩, mem_OrthQ_two.2 ⟨isometry, fixesModTwo_iff.2 fixes⟩, rfl⟩
  have rational := Pair.bijOn_one_sub (nested_dualLat hG)
  rw [target, BB_sharp_std] at rational
  replace rational := rational.comp ratHom_injective.injOn.bijOn_image
  have cast (p : Matrix ι ι ℤ) : 1 - 2 • ratHom p = ratHom (1 - 2 • p) := by
    simp only [map_sub, map_one, map_nsmul]
  simp only [Function.comp_def, cast] at rational
  refine ⟨fun p hp => ratHom_injective.mem_set_image.1 (rational.mapsTo hp),
    fun p hp q hq e => rational.injOn hp hq (congrArg ratM e), fun h hh => ?_⟩
  exact (rational.surjOn ⟨h, hh, rfl⟩).imp fun _ => And.imp_right (ratHom_injective ·)

variable (G) in
/-- The assertions of 2.3 (c). Commutation, closure and finiteness are the fields of `Idems`. -/
structure SignsBoolean : Prop extends Idems (BB G) where
  boolean : ∃ _ : BooleanAlgebra (BB G), (∀ p p' : BB G, p' ≤ p ↔ p.1 * p'.1 = p'.1) ∧ (⊥ : BB G).1 = 0 ∧
    ∀ p p' : BB G, (symmDiff p p').1 = p.1 + p'.1 - 2 • (p.1 * p'.1)
  one_sub_mul : ∀ {p p'}, p ∈ BB G → p' ∈ BB G → (1 - 2 • p) * (1 - 2 • p') = 1 - 2 • (p + p' - 2 • (p * p'))
  ncard_atoms_le : (atoms G).ncard ≤ Fintype.card ι
  eq_sum_atoms : ∀ {p}, p ∈ BB G → p = ∑ᶠ p' ∈ {p' ∈ atoms G | p * p' = p'}, p'

/-- Proposition 2.3 (c). -/
theorem signs_boolean : SignsBoolean G := by
  have idems : Idems (BB G) := by
    convert (nested_dualLat hG).idems.preimage (f := ratHom) ratHom_injective using 1
    exact Set.ext fun _ => ratM_mem_BB.symm
  refine ⟨idems, idems.exists_booleanAlgebra, fun _ _ => one_sub_mul_one_sub .., ?_, idems.eq_sum_atoms⟩
  rw [← Set.ncard_image_of_injective (f := ratM) _ ratHom_injective, ← atoms_sharp_std]
  exact Pair.ncard_atoms_le (nested_dualLat hG) (nested_dualLat hG).idems le_rfl

theorem length_le_card {l : List (Matrix ι ι ℤ)} (mem : ∀ p ∈ l, p ∈ BB G ∧ p ≠ 0)
    (orth : l.Pairwise fun p p' => p * p' = 0) : l.length ≤ Fintype.card ι :=
  ((signs_boolean hG).length_le_ncard_atoms mem orth).1.trans (signs_boolean hG).ncard_atoms_le

/-- The group in the proof of 2.3 (c), on integer matrices. -/
private theorem exists_fixing : ∃ H : Subgroup (Matrix ι ι ℤ)ˣ, ∀ h, h ∈ H ↔ h.1 ∈ Orth G ∧ FixesModTwo G h.1 := by
  obtain ⟨H, carrier⟩ := exists_levelTwo_group (nested_dualLat hG)
  refine ⟨H.comap (Units.map ratHom.toMonoidHom), fun h => ?_⟩
  rw [Subgroup.mem_comap, ← SetLike.mem_coe, carrier, mem_OrthQ_two, isIsometry_sharp_iff hG.map_intCast,
    ← isIsometry_ratM hG]
  rfl

/-- The group of the isometries of `J` that act trivially on `J^♯ / 2J`. -/
@[expose] def fixing : Subgroup (Matrix ι ι ℤ)ˣ where
  carrier := {h | h.1 ∈ Orth G ∧ FixesModTwo G h.1}
  one_mem' := by
    obtain ⟨H, mem⟩ := exists_fixing hG
    exact (mem _).1 H.one_mem
  mul_mem' ha hb := by
    obtain ⟨H, mem⟩ := exists_fixing hG
    exact (mem _).1 (H.mul_mem ((mem _).2 ha) ((mem _).2 hb))
  inv_mem' ha := by
    obtain ⟨H, mem⟩ := exists_fixing hG
    exact (mem _).1 (H.inv_mem ((mem _).2 ha))

/-! ## Proposition 2.3 (d) -/

theorem image_le_image (hp : p ∈ BB G) (hp' : p' ∈ BB G) : image p' ≤ image p ↔ p * p' = p' := by
  rw [← ratL_le_ratL, ← act_ratM_sharp hp, ← act_ratM_sharp hp',
    act_le_act (nested_dualLat hG) (ratM_mem_BB.2 hp) (ratM_mem_BB.2 hp')]
  simp only [ratM_eq, ← map_mul, ratHom_injective.eq_iff]

theorem image_le_perp (hp : p ∈ BB G) (hp' : p' ∈ BB G) : image p' ≤ G.bilin.perp (image p) ↔ p * p' = 0 := by
  rw [← ratL_le_perp, ← act_ratM_sharp hp, ← act_ratM_sharp hp',
    act_le_perp (nested_dualLat hG) (ratM_mem_BB.2 hp), ← Matrix.map_mul]
  exact map_eq_zero_iff ratHom ratHom_injective

/-- Proposition 2.3 (d): `p ↦ p J^♯` (`act_ratM_sharp`) is a bijection onto the unimodular summands. -/
theorem bijOn_image : Set.BijOn image (BB G) {P | IntLat.IsUnimodularSummand G P} := by
  have b := bijOn_act (nested_dualLat hG)
  refine ⟨fun p hp => (isSummand_sharp_iff hG).1 (act_ratM_sharp hp ▸ (b.mapsTo (ratM_mem_BB.2 hp)).1),
    fun p hp p' hp' e => ratHom_injective (b.injOn (ratM_mem_BB.2 hp) (ratM_mem_BB.2 hp') ?_),
      fun P hP => ?_⟩
  · simp only [← ratM_eq, act_ratM_sharp hp, act_ratM_sharp hp', e]
  · obtain ⟨_, hp, e⟩ := b.surjOn ⟨(isSummand_sharp_iff hG).2 hP, ratL_le_std⟩
    obtain ⟨q, hq, rfl⟩ := BB_sharp_std.le hp
    exact ⟨q, hq, ratL_injective ((act_ratM_sharp hq).symm.trans e)⟩

/-- The summands of `p J^♯` are the lattices `p' J^♯` with `p' ≤ p`. -/
theorem isSummand_image_iff (hp : p ∈ BB G) {Q : Submodule ℤ (ι → ℤ)} :
    G.bilin.IsSummand Q (image p) ↔ ∃ p' ∈ BB G, p * p' = p' ∧ image p' = Q := by
  rw [← isSummand_ratL, ← act_ratM_sharp hp, isSummand_act_iff (nested_dualLat hG) (ratM_mem_BB.2 hp), BB_sharp_std,
    Set.exists_mem_image]
  refine exists_congr fun q => and_congr_right fun hq => ?_
  rw [act_ratM_sharp hq, ratL_injective.eq_iff]
  simp only [ratM_eq, ← map_mul, ratHom_injective.eq_iff]

/-- Proof of Proposition 2.3 (d): the summands of the unimodular lattice `p J^♯` are the unimodular summands of `J` that
lie in it. -/
theorem isSummand_image_iff_le (hp : p ∈ BB G) {Q : Submodule ℤ (ι → ℤ)} :
    G.bilin.IsSummand Q (image p) ↔ IntLat.IsUnimodularSummand G Q ∧ Q ≤ image p := by
  rw [isSummand_image_iff hG hp, ← Set.mem_ofPred_eq (p := IntLat.IsUnimodularSummand G), ← (bijOn_image hG).image_eq]
  refine ⟨?_, fun ⟨⟨q, hq, e⟩, le⟩ => ⟨q, hq, (image_le_image hG hp hq).1 (e ▸ le), e⟩⟩
  rintro ⟨q, hq, le, rfl⟩
  exact ⟨⟨q, hq, rfl⟩, (image_le_image hG hp hq).2 le⟩

/-- Proposition 2.3 (d): the atoms correspond to the indecomposable summands. -/
theorem mem_atoms_iff (hp : p ∈ BB G) : p ∈ atoms G ↔ G.bilin.IsIndecomposable (image p) := by
  have zero := (signs_boolean hG).zero
  have image_eq {q q'} (hq : q ∈ BB G) (hq' : q' ∈ BB G) : image q = image q' ↔ q = q' :=
    (bijOn_image hG).injOn.eq_iff hq hq'
  have image_zero : image (0 : Matrix ι ι ℤ) = ⊥ := by simp [image]
  have summands : (∀ Q, G.bilin.IsSummand Q (image p) → Q = ⊥ ∨ Q = image p) ↔
      ∀ q ∈ BB G, image q ≤ image p → image q = ⊥ ∨ image q = image p := by
    simp only [isSummand_image_iff_le hG hp, and_imp]
    exact (bijOn_image hG).forall (p := fun Q => Q ≤ image p → Q = ⊥ ∨ Q = image p)
  rw [LinearMap.BilinForm.IsIndecomposable, summands, ← image_zero, Ne, image_eq hp zero]
  refine and_iff_right hp |>.trans (and_congr_right' (forall₂_congr fun q hq => ?_))
  rw [image_le_image hG hp hq, image_eq hq zero, image_eq hq hp]

theorem image_atoms : image '' atoms G = {P | IntLat.IsUnimodularSummand G P ∧ G.bilin.IsIndecomposable P} := by
  refine Set.Subset.antisymm ?_ fun P ⟨summand, indec⟩ => ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(bijOn_image hG).mapsTo hp.1, (mem_atoms_iff hG hp.1).1 hp⟩
  · obtain ⟨p, hp, rfl⟩ := (bijOn_image hG).surjOn summand
    exact ⟨p, (mem_atoms_iff hG hp).2 indec, rfl⟩

section
variable {u : ι → ℤ} (hu : quad G u = 1)

omit [DecidableEq ι] in
theorem vecMulVec_mul_mulVec (y : ι → ℤ) : (vecMulVec u u * G) *ᵥ y = G.bilin y u • u := by
  classical
  refine ratV_injective ((castVec_mulVec ..).trans ((toMap_vecMulVec hG u _).trans ?_))
  ext
  simp [(Matrix.bilin_map _), ratV]

include hu

omit [DecidableEq ι] in
/-- Proposition 2.3 (d): `p = b(·, u) u`, with the matrix `(u_i u_j)` by 2.5 (a), has rank one: it maps `J^♯` onto
`ℤ u`, … -/
theorem image_vecMulVec_mul : image (vecMulVec u u * G) = Submodule.span ℤ {u} := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem ..).2 ⟨u, ?_⟩)
  · rintro _ ⟨y, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨_, (vecMulVec_mul_mulVec hG y).symm⟩
  · rw [mulVecLin_apply, vecMulVec_mul_mulVec hG, bilin_self, hu, one_smul]

/-- … it is an orthogonal projection, … -/
private theorem vecMulVec_mul_mem_BB : vecMulVec u u * G ∈ BB G := by
  refine ⟨ext_of_mulVec_single fun i => ?_, ?_, (mem_nn hG).2 ⟨_, rfl⟩⟩
  · rw [← mulVec_mulVec, vecMulVec_mul_mulVec hG (Pi.single i 1), mulVec_smul, vecMulVec_mul_mulVec hG, bilin_self, hu,
      one_smul]
  · rw [transpose_mul, transpose_vecMulVec, hG.isSymm.eq, Matrix.mul_assoc]

/-- Proposition 2.3 (d): … and an atom: a nonzero unimodular sublattice of `ℤ u` contains `u`. -/
theorem vecMulVec_mul_mem_atoms : vecMulVec u u * G ∈ atoms G := by
  have hp := vecMulVec_mul_mem_BB hG hu
  have line := image_vecMulVec_mul hG hu
  have ne : u ≠ 0 := by rintro rfl; simp [quad_apply] at hu
  rw [mem_atoms_iff hG hp]
  refine ⟨line ▸ mt Submodule.span_singleton_eq_bot.1 ne, fun Q summand => or_iff_not_imp_left.2 fun nonzero => ?_⟩
  obtain ⟨⟨-, unimodular⟩, le⟩ := (isSummand_image_iff_le hG hp).1 summand
  rw [line] at le ⊢
  obtain ⟨_, mem, ne'⟩ := Q.exists_mem_ne_zero_of_ne_bot nonzero
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (le mem)
  have c_ne : (c : ℚ) ≠ 0 := mod_cast left_ne_zero_of_smul ne'
  have in_span : ratV u ∈ Submodule.span ℚ (ratV '' (Q : Set (ι → ℤ))) := by
    have multiple : ratV u = (c : ℚ)⁻¹ • ratV (c • u) := by ext; simp [ratV, c_ne]
    exact multiple ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, mem, rfl⟩)
  obtain ⟨v, hv, same⟩ := isUnimodular_ratL.1 unimodular _ in_span fun v _ => ⟨_, G.bilin_map (Int.castRingHom ℚ) u v⟩
  exact le.antisymm ((Submodule.span_singleton_le_iff_mem ..).2 (ratV_injective same ▸ hv))

/-- A vector of norm one generates an indecomposable unimodular summand. -/
theorem span_unit : IntLat.IsUnimodularSummand G (.span ℤ {u}) ∧ G.bilin.IsIndecomposable (.span ℤ {u}) :=
  have h := vecMulVec_mul_mem_atoms hG hu
  image_vecMulVec_mul hG hu ▸ ⟨(bijOn_image hG).mapsTo h.1, (mem_atoms_iff hG h.1).1 h⟩

end

theorem one_mem_BB_iff : 1 ∈ BB G ↔ IntLat.IsSelfDual G ⊤ := by
  have image_one : image (1 : Matrix ι ι ℤ) = ⊤ := by simp [image]
  refine ⟨fun h => image_one ▸ ((bijOn_image hG).mapsTo h).2, fun h => ?_⟩
  obtain ⟨p, hp, e⟩ := (bijOn_image hG).surjOn (show IntLat.IsUnimodularSummand G ⊤ from ⟨top_sup_eq _, h⟩)
  obtain rfl : p = 1 := ext_of_mulVec_single fun i => by
    obtain ⟨n, hn⟩ : Pi.single i 1 ∈ image p := e ▸ trivial
    rw [one_mulVec, ← hn, mulVecLin_apply, mulVec_mulVec, hp.1]
  exact hp

/-- After Proposition 2.3: the greatest element of `𝔅(J)` is the sum of the atoms; it is `1` if and only if `J` is
unimodular. -/
theorem top_BB : letI := (signs_boolean hG).booleanAlgebra
    (⊤ : BB G).1 = ∑ᶠ a ∈ atoms G, a ∧ ((⊤ : BB G).1 = 1 ↔ IntLat.IsSelfDual G ⊤) := by
  let := (signs_boolean hG).booleanAlgebra
  have top (a) (ha : a ∈ BB G) : (⊤ : BB G).1 * a = a := le_top (a := (⟨a, ha⟩ : BB G))
  refine ⟨((signs_boolean hG).eq_sum_atoms (⊤ : BB G).2).trans ?_, .trans ⟨fun h => h ▸ (⊤ : BB G).2, fun h => ?_⟩
    (one_mem_BB_iff hG)⟩
  · exact finsum_mem_congr (Set.ext fun a => and_iff_left_of_imp fun ha => top a ha.1) fun _ _ => rfl
  · exact (Matrix.mul_one _).symm.trans (top 1 h)

/-- For unimodular `J` the members of a decomposition into indecomposable lattices are the `p J^♯` for atoms `p`. -/
private theorem eq_image_atoms (one : 1 ∈ BB G) {D : Set (Submodule ℤ (ι → ℤ))}
    (indec : ∀ P ∈ D, G.bilin.IsIndecomposable P) (orth : D.Pairwise fun P Q => P ≤ G.bilin.perp Q) (sum : sSup D = ⊤) :
    D = image '' atoms G := by
  have image_one : image (1 : Matrix ι ι ℤ) = ⊤ := by simp [image]
  have subset : D ⊆ image '' atoms G := fun P mem => by
    have summand : G.bilin.IsSummand P ⊤ := top_unique (sum.ge.trans (sSup_le fun Q hQ => by
      obtain rfl | ne := eq_or_ne Q P
      exacts [le_sup_left, le_sup_of_le_right (le_inf le_top (orth hQ mem ne))]))
    obtain ⟨p, hp, -, rfl⟩ := (isSummand_image_iff hG one).1 (image_one ▸ summand)
    exact ⟨p, (mem_atoms_iff hG hp).2 (indec _ mem), rfl⟩
  refine subset.antisymm ?_
  rintro _ ⟨a, atom, rfl⟩
  by_contra missing
  have le_perp : image 1 ≤ G.bilin.perp (image a) := image_one.le.trans (sum.ge.trans (sSup_le fun P mem => by
    obtain ⟨p, hp, rfl⟩ := subset mem
    exact (image_le_perp hG atom.1 hp.1).2
      ((signs_boolean hG).mul_eq_zero_of_atoms atom hp fun e => missing (e ▸ mem))))
  exact atom.2.1 (by simpa using (image_le_perp hG atom.1 one).1 le_perp)

/-- After Proposition 2.3: for unimodular `J`, parts (c) and (d) contain the uniqueness of the decomposition into
indecomposable orthogonal summands. -/
theorem existsUnique_decomposition (unimodular : IntLat.IsSelfDual G ⊤) : ∃! D : Set
    (Submodule ℤ (ι → ℤ)),
    (∀ P ∈ D, G.bilin.IsIndecomposable P) ∧ (D.Pairwise fun P Q => P ≤ G.bilin.perp Q) ∧ sSup D = ⊤ := by
  have one := (one_mem_BB_iff hG).2 unimodular
  refine ⟨image '' atoms G, ⟨?_, ?_, top_unique fun y _ => ?_⟩,
    fun D ⟨indec, orth, sum⟩ => eq_image_atoms hG one indec orth sum⟩
  · rintro _ ⟨a, atom, rfl⟩
    exact (mem_atoms_iff hG atom.1).1 atom
  · rintro _ ⟨a, atom, rfl⟩ _ ⟨b, atom', rfl⟩ ne
    exact (image_le_perp hG atom'.1 atom.1).2
      ((signs_boolean hG).mul_eq_zero_of_atoms atom' atom fun e => ne (e ▸ rfl))
  · obtain ⟨s, hs, sum_eq_one⟩ := (signs_boolean hG).exists_sum_atoms one
    rw [← one_mulVec y, ← sum_eq_one, sum_mulVec]
    exact sum_mem fun a ha => le_sSup (α := Submodule ℤ _) (Set.mem_image_of_mem image (hs ha)) ⟨y, rfl⟩

end QL.Sieve
