/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Pair.Basic
import QL.P01.Twostep.Pauli
import Mathlib.Algebra.QuadraticAlgebra.Basic
public import QLStatement.P01.PartFive
import QL.LinAlg.Tensor.Two
import QL.LinAlg.Tensor.Family

/-! # Barnes-Wall lattices (Definition 41.4, Lemma 41.5 (a) to (c))

The balanced lattice `M` over `𝖱 = ℤ[√2]` and its two rational parts `L_l`, `L'_l`: bases and index (a), the action
of the group `E` and of `𝖩` (b), the dual lattice (c). An element of `𝖱` is `re + im √2`. -/

public section

namespace QL.BW

open Matrix Pair
open scoped Pointwise QuadraticAlgebra

/-- The element `√2` of `𝖱`. -/
local notation "√₂" => (Zsqrtd.sqrtd : ℤ√2)

variable {l : ℕ} {R : Type} [CommRing R]

variable (l)

/-- The matrix with the columns `u_S`; the set `S` is given as `s` with `s i = 1` for `i ∈ S`. -/
@[expose] def uMat (R : Type) [CommRing R] : Matrix (Idx l) (Idx l) R := tensorMatrixOfFamily fun _ => !![1, 1; 1, 0]

/-- The inverse of `uMat`, which gives the coordinates for the basis `(u_S)`. -/
@[expose] def uInv (R : Type) [CommRing R] : Matrix (Idx l) (Idx l) R := tensorMatrixOfFamily fun _ => !![0, 1; 1, -1]

variable {l}

/-- The number `|S|` of elements of the set `S` given by `s`. -/
@[expose] def wt (s : Idx l) : ℕ := ∑ i, (s i : ℕ)

theorem uMat_mul_uInv : uMat l R * uInv l R = 1 := by
  rw [uMat, uInv, tensorMatrixOfFamily_mul, ← tensorMatrixOfFamily_one]
  congr 1
  ext i a b
  fin_cases a <;> fin_cases b <;> simp

theorem uInv_mul_uMat : uInv l R * uMat l R = 1 := mul_eq_one_comm.1 uMat_mul_uInv

private theorem uMat_mulVec_uInv_mulVec (x : Idx l → R) : uMat l R *ᵥ uInv l R *ᵥ x = x := by
  rw [mulVec_mulVec, uMat_mul_uInv, one_mulVec]

private theorem uInv_mulVec_uMat_mulVec (x : Idx l → R) : uInv l R *ᵥ uMat l R *ᵥ x = x := by
  rw [mulVec_mulVec, uInv_mul_uMat, one_mulVec]

/-! ## The field `ℚ(√2)`, where the rational matrices act -/

/-- The field `ℚ(√2)`; the element `ω` is `√2`. -/
private abbrev 𝕂 : Type := QuadraticAlgebra ℚ 2 0

/-- The inclusion `𝖱 ⊆ ℚ(√2)`. -/
private def toField : ℤ√2 →+* 𝕂 := Zsqrtd.lift ⟨ω, by ext <;> simp⟩

private local instance : Algebra (ℤ√2) 𝕂 := toField.toAlgebra

private theorem toField_apply (z : ℤ√2) : toField z = ⟨z.re, z.im⟩ := by ext <;> simp [toField]

private theorem smul_def (c : ℤ√2) (z : 𝕂) : c • z = toField c * z := rfl

private theorem isUnit_ω : IsUnit (ω : 𝕂) := .of_mul_eq_one ⟨0, 1 / 2⟩ (by ext <;> simp)

/-- The component `y₀` of `y = y₀ + √2 y₁ ∈ ℚ(√2)^n`. -/
private abbrev rePart (y : Idx l → 𝕂) : Idx l → ℚ := fun u => (y u).re

/-- The component `y₁` of `y = y₀ + √2 y₁ ∈ ℚ(√2)^n`. -/
private abbrev imPart (y : Idx l → 𝕂) : Idx l → ℚ := fun u => (y u).im

/-- The vector `y₀ + √2 y₁`. -/
private abbrev ofParts (y₀ y₁ : Idx l → ℚ) : Idx l → 𝕂 := fun u => ⟨y₀ u, y₁ u⟩

private theorem re_sum (z : Idx l → 𝕂) : (∑ u, z u).re = ∑ u, (z u).re := map_sum (QuadraticAlgebra.reₗ 2 0) z _

private theorem im_sum (z : Idx l → 𝕂) : (∑ u, z u).im = ∑ u, (z u).im := map_sum (QuadraticAlgebra.imₗ 2 0) z _

private theorem parts_mulVec (A : Matrix (Idx l) (Idx l) ℚ) (y : Idx l → 𝕂) :
    A.map (algebraMap ℚ 𝕂) *ᵥ y = ofParts (A *ᵥ rePart y) (A *ᵥ imPart y) := by
  ext u <;> simp [mulVec, dotProduct, re_sum, im_sum]

private theorem comp_mulVec {ι : Type} [Fintype ι] (A : Matrix ι ι (ℤ√2)) (c : ι → ℤ√2) :
    toField ∘ (A *ᵥ c) = A.map toField *ᵥ (toField ∘ c) := funext (toField.map_mulVec A c)

/-- The `𝖱`-module that the columns of `B` span. -/
private abbrev spanOf {ι : Type} (B : Matrix ι ι 𝕂) : Submodule (ℤ√2) (ι → 𝕂) := .span _ (Set.range B.col)

private theorem mem_spanOf {ι : Type} [Fintype ι] {B : Matrix ι ι 𝕂} {y} :
    y ∈ spanOf B ↔ ∃ c, B *ᵥ (toField ∘ c) = y :=
  (Submodule.mem_span_range_iff_exists_fun _).trans <| exists_congr fun c => Eq.congr_left <| by
    ext1
    simp [mulVec, dotProduct, smul_def, mul_comm]

/-! ## Part (a): bases of `M`, `L_l` and `L'_l` -/

/-- The matrix with the columns `v₂, v₁`. -/
private def basisOne : Matrix (Fin 2) (Fin 2) 𝕂 := !![1, ω; 1, 0]

/-- The lattices `M₁` and `M` in `ℚ(√2)^n`. -/
local notation "𝖬₁" => spanOf basisOne
local notation "𝖬" => tensorPowerSpan 𝖬₁ _

private theorem mem_iff_exists {y : Idx l → 𝕂} : y ∈ 𝖬 ↔ ∃ x ∈ balanced l, toField ∘ x = y := by
  have gens : Set.range basisOne.col = (toField ∘ ·) '' {![√₂, 0], ![1, 1]} := by
    rw [Set.image_pair, Set.pair_comm, ← range_cons_cons_empty (u := ![])]
    refine congrArg _ (funext fun j => ?_)
    ext i <;> fin_cases i <;> fin_cases j <;> simp [basisOne, toField_apply]
  change _ ↔ y ∈ (balanced l).map ((Algebra.linearMap _ 𝕂).compLeft _)
  rw [balanced, balancedOne, tensorPowerSpan, tensorPowerSpan, tensorSpanOfFamily_span, tensorSpanOfFamily_span,
    multiSpan, multiSpan, Submodule.map_span, gens]
  congr! 2
  refine Set.ext fun _ => ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨_, ⟨x, hx, rfl⟩, e⟩ =>
    ⟨_, fun j => ⟨_, hx j, rfl⟩, e.symm.trans (comp_tensorOfFamily toField x)⟩⟩
  choose z hz same using hx
  exact ⟨_, ⟨z, hz, rfl⟩, (comp_tensorOfFamily toField z).trans ((congrArg tensorOfFamily (funext same)).trans e.symm)⟩

private theorem eq_spanOf : 𝖬 = spanOf (tensorMatrixOfFamily fun _ : Fin l => basisOne) := by
  rw [tensorPowerSpan, tensorSpanOfFamily_span, multiSpan]
  refine congrArg _ (Set.ext fun _ => ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨s, e⟩ => ⟨_, fun j => ⟨s j, rfl⟩, e.symm⟩⟩)
  choose s same using hx
  exact ⟨s, (congrArg tensorOfFamily (funext same)).trans e.symm⟩

/-- The columns of the tensor power of `basisOne` are the `2^(|S|/2) u_S`. -/
private theorem tensorMatrixOfFamily_basisOne : tensorMatrixOfFamily (fun _ => basisOne) = uMat l _ * diagonal fun s =>
    ω ^ wt s := by
  ext1 u s
  simp only [mul_diagonal, uMat, tensorMatrixOfFamily, of_apply, wt, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  generalize u i = a, s i = b
  fin_cases a <;> fin_cases b <;> simp [basisOne]

/-- The `2^(|S|/2) u_S` form a basis of `M`. -/
private theorem mem_iff_dvd {y : Idx l → 𝕂} : y ∈ 𝖬 ↔ ∀ s, ∃ c, (uInv l _ *ᵥ y) s = ω ^ wt s * toField c := by
  rw [eq_spanOf, mem_spanOf, tensorMatrixOfFamily_basisOne, Classical.skolem]
  refine exists_congr fun c => ⟨?_, fun hc => ?_⟩
  · rintro rfl s
    rw [← mulVec_mulVec, uInv_mulVec_uMat_mulVec, mulVec_diagonal, Function.comp]
  · rw [← mulVec_mulVec, ← uMat_mulVec_uInv_mulVec y, funext hc]
    exact congrArg _ (funext (mulVec_diagonal _ _))

private theorem mem_range_toField {z : 𝕂} : z ∈ toField.range ↔ (∃ n : ℤ, z.re = n) ∧ ∃ n : ℤ, z.im = n := by
  constructor
  · rintro ⟨r, rfl⟩
    simp [toField_apply]
  · rintro ⟨⟨a, re_eq⟩, b, im_eq⟩
    exact ⟨⟨a, b⟩, by ext <;> simp [toField_apply, re_eq, im_eq]⟩

/-- `𝖱 2^(j/2) = ℤ 2^⌈j/2⌉ ⊕ √2 ℤ 2^⌊j/2⌋`. -/
private theorem exists_eq_pow_mul (j : ℕ) (z : 𝕂) : (∃ c, z = ω ^ j * toField c) ↔
    (∃ n : ℤ, z.re = 2 ^ ((j + 1) / 2) * n) ∧ ∃ n : ℤ, z.im = 2 ^ (j / 2) * n := by
  induction j generalizing z with
  | zero => simpa [eq_comm (a := z)] using mem_range_toField
  | succ j ih =>
    obtain ⟨w, rfl⟩ : ∃ w, z = ω * w := ⟨⟨z.im, z.re / 2⟩, by ext <;> simp [mul_div_cancel₀]⟩
    simp only [pow_succ', mul_assoc, isUnit_ω.mul_right_inj, ih, show (j + 1 + 1) / 2 = j / 2 + 1 by omega]
    simp [and_comm]

/-- The coordinates of `x` for the basis `(u_S)` are integer multiples of `2^(f |S|)`. -/
private def CoordDvd (f : ℕ → ℕ) (x : Idx l → ℚ) : Prop := ∀ s, ∃ n : ℤ, (uInv l ℚ *ᵥ x) s = 2 ^ f (wt s) * n

private theorem mem_iff_coordDvd {y : Idx l → 𝕂} :
    y ∈ 𝖬 ↔ CoordDvd (fun j => (j + 1) / 2) (rePart y) ∧ CoordDvd (· / 2) (imPart y) := by
  have rational : uInv l 𝕂 = (uInv l ℚ).map (algebraMap ℚ 𝕂) := by
    refine .trans (congrArg tensorMatrixOfFamily ?_) (tensorMatrixOfFamily_map ..).symm
    ext1 i
    ext1 a b
    fin_cases a <;> fin_cases b <;> simp
  simp only [mem_iff_dvd, exists_eq_pow_mul, CoordDvd, forall_and, rational, parts_mulVec]

private theorem coordDvd_zero {f} : CoordDvd (l := l) f 0 := fun s => ⟨0, by simp⟩

theorem mem_lat {x : Idx l → ℚ} : x ∈ lat l ↔ ∀ s, ∃ n : ℤ, (uInv l ℚ *ᵥ x) s = 2 ^ ((wt s + 1) / 2) * n := by
  refine .trans ?_ ((mem_iff_coordDvd (y := ofParts x 0)).trans (and_iff_left coordDvd_zero))
  simp [mem_iff_exists, funext_iff, toField_apply, lat, and_comm, eq_comm]

theorem mem_lat' {x : Idx l → ℚ} : x ∈ lat' l ↔ ∀ s, ∃ n : ℤ, (uInv l ℚ *ᵥ x) s = 2 ^ (wt s / 2) * n := by
  refine .trans ?_ ((mem_iff_coordDvd (y := ofParts 0 x)).trans (and_iff_right coordDvd_zero))
  simp [mem_iff_exists, funext_iff, toField_apply, lat', eq_comm]

private theorem isBasis_of_coordDvd {f} {L : Submodule ℤ (Idx l → ℚ)} (h : ∀ x, x ∈ L ↔ CoordDvd f x) :
    IsBasis (fun s => (2 ^ f (wt s) : ℚ) • (uMat l ℚ).col s) L ℚ := by
  have indep : LinearIndependent ℚ (uMat l ℚ).col :=
    linearIndependent_cols_iff_isUnit.2 (.of_mul_eq_one _ uMat_mul_uInv)
  refine ⟨indep.units_smul fun s => Units.mk0 (2 ^ f (wt s)) (by positivity), le_antisymm ?_ fun x hx => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    refine (h _).2 fun t => ⟨if t = s then 1 else 0, ?_⟩
    rw [mulVec_smul, ← mulVec_single_one, uInv_mulVec_uMat_mulVec]
    split_ifs with e <;> simp [e]
  · choose n hn using (h x).1 hx
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨n, ?_⟩
    rw [← uMat_mulVec_uInv_mulVec x, funext hn]
    ext u
    simp [mulVec, dotProduct, mul_comm, mul_left_comm, mul_assoc]

/-- The `2^⌈|S|/2⌉ u_S` form a basis of `L_l`. -/
theorem isBasis_lat : IsBasis (fun s => (2 ^ ((wt s + 1) / 2) : ℚ) • (uMat l ℚ).col s) (lat l) ℚ :=
  isBasis_of_coordDvd (f := fun j => (j + 1) / 2) fun _ => mem_lat

/-- The `2^⌊|S|/2⌋ u_S` form a basis of `L'_l`. -/
theorem isBasis_lat' : IsBasis (fun s => (2 ^ (wt s / 2) : ℚ) • (uMat l ℚ).col s) (lat' l) ℚ :=
  isBasis_of_coordDvd (f := (· / 2)) fun _ => mem_lat'

theorem posDef_form : (form l).PosDef := PosDef.one.smul (by positivity)

instance : (lat l).IsLattice ℚ := isBasis_lat.isLattice (by simp)

instance : (lat' l).IsLattice ℚ := isBasis_lat'.isLattice (by simp)

private theorem mem_balanced {y : Idx l → ℤ√2} :
    y ∈ balanced l ↔ (fun u => ((y u).re : ℚ)) ∈ lat l ∧ (fun u => ((y u).im : ℚ)) ∈ lat' l := by
  rw [mem_lat, mem_lat']
  refine .trans ?_ (mem_iff_coordDvd (y := fun u => ⟨(y u).re, (y u).im⟩))
  simp only [mem_iff_exists, funext_iff, Function.comp, toField_apply, QuadraticAlgebra.mk.injEq, Int.cast_inj,
    ← Zsqrtd.ext_iff]
  simp [← funext_iff]

private theorem two_smul_lat'_le : (2 : ℤ) • lat' l ≤ lat l := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_lat.2 fun s => ?_
  obtain ⟨n, hn⟩ := mem_lat'.1 hx s
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show (wt s + 1) / 2 ≤ wt s / 2 + 1 by omega)
  refine ⟨2 ^ k * n, ?_⟩
  calc (uInv l ℚ *ᵥ ((2 : ℤ) • x)) s = 2 * (uInv l ℚ *ᵥ x) s := by simp [two_smul, mulVec_add, two_mul]
    _ = 2 ^ (wt s / 2 + 1) * n := by rw [hn, pow_succ', mul_assoc]
    _ = 2 ^ ((wt s + 1) / 2) * (2 ^ k * n : ℤ) := by simp [hk, pow_add, mul_assoc]

private theorem lat_le_lat' : lat l ≤ lat' l := by
  refine fun x hx => mem_lat'.2 fun s => ?_
  obtain ⟨n, hn⟩ := mem_lat.1 hx s
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show wt s / 2 ≤ (wt s + 1) / 2 by omega)
  exact ⟨2 ^ k * n, by simp [hn, hk, pow_add, mul_assoc]⟩

/-- Half of the sets `S` have an odd number of elements. -/
private theorem sum_wt_mod_two (hl : 1 ≤ l) : ∑ s : Idx l, wt s % 2 = 2 ^ l / 2 := by
  have sum_sign : ∑ s : Idx l, (-1 : ℤ) ^ wt s = 0 := by
    simp only [wt, ← Finset.prod_pow_eq_pow_sum]
    rw [← Fintype.piFinset_univ,
      ← Finset.prod_univ_sum (fun _ => Finset.univ) fun (_ : Fin l) (a : Fin 2) => (-1 : ℤ) ^ (a : ℕ)]
    simp
    omega
  have sign_eq (j : ℕ) : (-1 : ℤ) ^ j = 1 - 2 * (j % 2 : ℕ) := by
    rcases Nat.even_or_odd j with e | e
    · simp [e.neg_one_pow, Nat.even_iff.1 e]
    · simp [e.neg_one_pow, Nat.odd_iff.1 e]
  simp only [sign_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum] at sum_sign
  have count : ((2 ^ l : ℕ) : ℤ) - 2 * (∑ s : Idx l, wt s % 2 : ℕ) = 0 := by simpa using sum_sign
  omega

/-- `[L'_l : L_l] = 2^(n/2)`: in the basis of `L'_l`, the lattice `L_l` doubles the vectors with odd `|S|`. -/
private theorem relIndex_lat (hl : 1 ≤ l) :
    (lat l).toAddSubgroup.relIndex (lat' l).toAddSubgroup = 2 ^ (2 ^ l / 2) := by
  let φ := (Fintype.linearCombination ℤ fun s => (2 ^ (wt s / 2) : ℚ) • (uMat l ℚ).col s).toAddMonoidHom
  have φ_eq (c : Idx l → ℤ) : φ c = uMat l ℚ *ᵥ fun s => 2 ^ (wt s / 2) * c s := by
    ext u
    simp [φ, Fintype.linearCombination_apply, mulVec, dotProduct, mul_comm, mul_left_comm, mul_assoc]
  have lat'_eq : (lat' l).toAddSubgroup = φ.range := by
    ext x
    rw [← isBasis_lat'.range_latticePoint]
    rfl
  have mem_comap (c : Idx l → ℤ) : φ c ∈ lat l ↔ ∀ s, 2 ^ (wt s % 2) ∣ c s := by
    have ceil_eq (j : ℕ) : (j + 1) / 2 = j / 2 + j % 2 := by omega
    simp only [mem_lat, φ_eq, uInv_mulVec_uMat_mulVec, ceil_eq, pow_add, mul_assoc]
    simp only [mul_right_inj' (pow_ne_zero _ (two_ne_zero' ℚ))]
    norm_cast
  have comap_eq : (lat l).toAddSubgroup.comap φ = .pi Set.univ fun s => .zmultiples (2 ^ (wt s % 2)) := by
    ext c
    simpa [AddSubgroup.mem_pi, Int.mem_zmultiples_iff] using mem_comap c
  rw [lat'_eq, ← AddSubgroup.index_comap, comap_eq, AddSubgroup.index_pi, ← sum_wt_mod_two hl,
    ← Finset.prod_pow_eq_pow_sum]
  simp

/-- PAPER. Lemma 41.5 (a). -/
theorem bw_parts : Parts l := ⟨mem_balanced, two_smul_lat'_le, lat_le_lat', relIndex_lat⟩

/-- Part (a) in `ℚ(√2)^n`. -/
private theorem mem_iff_parts {y : Idx l → 𝕂} : y ∈ 𝖬 ↔ rePart y ∈ lat l ∧ imPart y ∈ lat' l := by
  rw [mem_iff_exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    convert bw_parts.mem.1 hx <;> simp [rePart, imPart, toField_apply]
  · rintro ⟨⟨a, ha, re_eq⟩, b, hb, im_eq⟩
    refine ⟨fun u => ⟨(a u).re, (b u).im⟩, bw_parts.mem.2 ⟨⟨a, ha, by simp [re_eq]⟩, b, hb, by simp [im_eq]⟩, ?_⟩
    ext u <;> simp [toField_apply, ← (re_eq u).2, ← (im_eq u).2]

/-! ## Part (b): the action of `E` and `𝖩` -/

/-- The image under a matrix. -/
private abbrev image {ι : Type} [Fintype ι] (A : Matrix ι ι 𝕂) (N : Submodule (ℤ√2) (ι → 𝕂)) :
    Submodule (ℤ√2) (ι → 𝕂) := N.map (A.mulVecLin.restrictScalars _)

/-- The image under a rational matrix. -/
private abbrev ratImage {ι : Type} [Fintype ι] (A : Matrix ι ι ℚ) := image (A.map (algebraMap ℚ 𝕂))

/-- Proof of 41.5 (b): `M₁ = {(a, a') | a ≡ a' mod √2}`. -/
private theorem mem_one_iff {x : Fin 2 → 𝕂} : x ∈ 𝖬₁ ↔ ∃ a' c, x 1 = toField a' ∧ x 0 - x 1 = ω * toField c := by
  rw [mem_spanOf]
  refine ⟨?_, fun ⟨a', c, second, diff⟩ => ⟨![a', c], funext fun i => ?_⟩⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c 0, c 1, by simp [basisOne, mulVec, dotProduct]⟩
  · fin_cases i <;> simp [basisOne, mulVec, dotProduct, ← second, ← diff]

/-- Proof of 41.5 (b): `(σ_x - 1) (a, a') = (a' - a) (1, -1)` lies in `√2 M₁`. -/
private theorem ratImage_σx : ratImage (σx - 1) 𝖬₁ ≤ (ω : 𝕂) • 𝖬₁ := by
  rintro _ ⟨x, hx, rfl⟩
  have image_eq : (σx - 1).map (algebraMap ℚ 𝕂) *ᵥ x = (x 1 - x 0) • ![1, -1] := by
    ext1 i
    fin_cases i <;> simp [σx, mulVec, dotProduct] <;> ring
  have diag_mem : ![1, -1] ∈ 𝖬₁ := mem_one_iff.2 ⟨-1, √₂, by simp, by ext <;> norm_num [toField_apply]⟩
  obtain ⟨-, c, -, hc⟩ := mem_one_iff.1 hx
  refine ⟨_, Submodule.smul_mem _ (-c) diag_mem, .trans ?_ image_eq.symm⟩
  rw [← neg_sub, hc, ← mul_neg, mul_smul, ← map_neg]
  rfl

/-- Proof of 41.5 (b): `(σ_z - 1) (a, a') = (0, -2a')` lies in `√2 M₁`. -/
private theorem ratImage_σz : ratImage (σz - 1) 𝖬₁ ≤ (ω : 𝕂) • 𝖬₁ := by
  rintro _ ⟨x, hx, rfl⟩
  have image_eq : (σz - 1).map (algebraMap ℚ 𝕂) *ᵥ x = ![0, -2 * x 1] := by
    ext i <;> fin_cases i <;> simp [σz, mulVec, dotProduct] <;> ring
  obtain ⟨a', -, second, -⟩ := mem_one_iff.1 hx
  refine ⟨![0, -ω * x 1], mem_one_iff.2 ⟨-√₂ * a', a', ?_, by simp [second]⟩, .trans ?_ image_eq.symm⟩
  · ext <;> simp [second, toField_apply]
  · ext i <;> fin_cases i <;> simp

/-- Proof of 41.5 (b): `(1 + σ_x σ_z)/√2` maps `v₁ ↦ v₂ ↦ √2 v₂ - v₁`; so it maps `M₁` onto itself. -/
private theorem ratImage_one_add : ratImage (1 + σx * σz) 𝖬₁ = (ω : 𝕂) • 𝖬₁ := by
  let T : Matrix (Fin 2) (Fin 2) (ℤ√2) := !![√₂, 1; -1, 0]
  have onto : T.mulVec.Surjective := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (by simp [T]))
  have images : (1 + σx * σz).map (algebraMap ℚ 𝕂) * basisOne = (ω : 𝕂) • (basisOne * T.map toField) := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [σx, σz, basisOne, T, mul_apply, vecMul, dotProduct, toField_apply]
  ext y
  simp only [Submodule.mem_map, Submodule.mem_smul_pointwise_iff_exists, mem_spanOf, exists_exists_eq_and]
  refine .trans (exists_congr fun c => Eq.congr_left ?_)
    (onto.exists (p := fun c => (ω : 𝕂) • basisOne *ᵥ (toField ∘ c) = y)).symm
  rw [comp_mulVec, mulVec_mulVec, ← smul_mulVec, ← images, ← mulVec_mulVec]
  rfl

/-- From `M₁` to `M`: if `X M₁ ⊆ Y M₁`, then `(1 ⊗ ⋯ ⊗ X ⊗ ⋯ ⊗ 1) M ⊆ (1 ⊗ ⋯ ⊗ Y ⊗ ⋯ ⊗ 1) M`. -/
private theorem image_slot_le (i : Fin l) {X Y : Matrix (Fin 2) (Fin 2) 𝕂} (h : image X 𝖬₁ ≤ image Y 𝖬₁) :
    image (slot i X) 𝖬 ≤ image (slot i Y) 𝖬 := by
  refine Submodule.map_le_iff_le_comap.2 (multiSpan_le.2 fun x hx => ?_)
  obtain ⟨z, hz, same_image⟩ := h ⟨_, hx i, rfl⟩
  refine ⟨tensorOfFamily (Function.update x i z), mem_multiSpan fun j => ?_, ?_⟩
  · rw [Function.update_apply]
    split_ifs
    exacts [hz, hx j]
  · refine (tensorMatrixOfFamily_mulVec_tensorOfFamily ..).trans
      (.trans (congrArg _ (funext fun j => ?_)) (tensorMatrixOfFamily_mulVec_tensorOfFamily ..).symm)
    obtain rfl | hj := eq_or_ne j i
    · simpa using same_image
    · simp [hj]

private theorem image_smul_one {ι : Type} [Fintype ι] [DecidableEq ι] (N : Submodule (ℤ√2) (ι → 𝕂)) :
    (ω : 𝕂) • N = image ((ω : 𝕂) • 1) N := congrArg N.map (LinearMap.ext fun x => by simp)

/-- The same for a rational `X` and `Y = √2`. -/
private theorem ratImage_slot (i : Fin l) (X : Matrix (Fin 2) (Fin 2) ℚ) :
    (ratImage X 𝖬₁ ≤ (ω : 𝕂) • 𝖬₁ → ratImage (slot i X) 𝖬 ≤ (ω : 𝕂) • 𝖬) ∧
      ((ω : 𝕂) • 𝖬₁ ≤ ratImage X 𝖬₁ → (ω : 𝕂) • 𝖬 ≤ ratImage (slot i X) 𝖬) := by
  have slot_eq : (slot i X).map (algebraMap ℚ 𝕂) = slot i (X.map (algebraMap ℚ 𝕂)) := by
    refine (tensorMatrixOfFamily_map ..).trans (congrArg tensorMatrixOfFamily (funext fun j => ?_))
    obtain rfl | hj := eq_or_ne j i
    · simp
    · simp [hj]
  rw [ratImage, ratImage, slot_eq, image_smul_one, image_smul_one, ← map_one (slot i), ← map_smul]
  exact ⟨image_slot_le i, image_slot_le i⟩

/-- Proof of 41.5 (b): `√2 M = 2 L'_l ⊕ √2 L_l`. -/
private theorem mem_smul_balanced {y : Idx l → 𝕂} :
    y ∈ (ω : 𝕂) • 𝖬 ↔ rePart y ∈ (2 : ℤ) • lat' l ∧ imPart y ∈ lat l := by
  simp only [Submodule.mem_smul_pointwise_iff_exists, mem_iff_parts]
  constructor
  · rintro ⟨z, ⟨re_mem, im_mem⟩, rfl⟩
    have im_eq : imPart ((ω : 𝕂) • z) = rePart z := by ext; simp [imPart]
    exact ⟨⟨_, im_mem, by ext; simp [rePart, imPart]⟩, im_eq ▸ re_mem⟩
  · rintro ⟨⟨b, hb, two_smul_eq⟩, im_mem⟩
    exact ⟨ofParts (imPart y) b, ⟨im_mem, hb⟩, by ext u <;> simp [← congrFun two_smul_eq u]⟩

/-- Proof of 41.5 (b): `(e - 1) M ⊆ √2 M` passes to products, as `e e' - 1 = (e - 1) e' + (e' - 1)`. -/
private theorem ratImage_mul_sub_one_le {a b : Matrix (Idx l) (Idx l) ℚ} (ha : ratImage (a - 1) 𝖬 ≤ (ω : 𝕂) • 𝖬)
    (hb : ratImage (b - 1) 𝖬 ≤ (ω : 𝕂) • 𝖬) : ratImage (a * b - 1) 𝖬 ≤ (ω : 𝕂) • 𝖬 := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, diff⟩ := hb ⟨y, hy, rfl⟩
  have image_mem : b.map (algebraMap ℚ 𝕂) *ᵥ y ∈ 𝖬 := by
    convert add_mem (Submodule.smul_mem _ √₂ hz) hy using 1
    simpa [Matrix.map_sub, sub_mulVec, sub_eq_iff_eq_add, funext_iff, smul_def, toField] using diff.symm
  have expand : a * b - 1 = (a - 1) * b + (b - 1) := by noncomm_ring
  convert add_mem (ha ⟨_, image_mem, rfl⟩) (hb ⟨y, hy, rfl⟩) using 1
  simp [expand, Matrix.map_add]

/-- Proof of 41.5 (b): `(e - 1) M ⊆ √2 M` for the generators, as `(σ - 1) M₁ ⊆ √2 M₁`, and so for all `e ∈ E`. -/
private theorem ratImage_sub_one_le {e : GL (Idx l) ℚ} (he : e ∈ pauli l) : ratImage (e.val - 1) 𝖬 ≤ (ω : 𝕂) • 𝖬 := by
  let P : Submonoid (Matrix (Idx l) (Idx l) ℚ) :=
    { carrier := {e | ratImage (e - 1) 𝖬 ≤ (ω : 𝕂) • 𝖬}
      mul_mem' := ratImage_mul_sub_one_le
      one_mem' := Submodule.map_le_iff_le_comap.2 fun y _ => by simp }
  refine pauli_induction (P := P) (fun i σ hσ => ?_) he
  change ratImage (slot i σ - 1) _ ≤ _
  rw [← map_one (slot i), ← map_sub]
  exact (ratImage_slot i _).1 (hσ.elim (· ▸ ratImage_σx) (· ▸ ratImage_σz))

/-- Proof of 41.5 (b): `(1 + 𝖩) M = √2 M`. -/
private theorem ratImage_one_add_J (hl : 1 ≤ l) : ratImage (1 + J l) 𝖬 = (ω : 𝕂) • 𝖬 := by
  rw [J_eq hl, ← map_one (slot _), ← map_add]
  exact ((ratImage_slot _ _).1 ratImage_one_add.le).antisymm ((ratImage_slot _ _).2 ratImage_one_add.ge)

/-- Proof of 41.5 (b), last sentence: a rational matrix that maps `M` into `√2 M`. -/
private theorem act_le_of_ratImage_le {A : Matrix (Idx l) (Idx l) ℚ} (h : ratImage A 𝖬 ≤ (ω : 𝕂) • 𝖬) :
    act A (lat' l) ≤ lat l ∧ act A (lat l) ≤ (2 : ℤ) • lat' l := by
  have parts_mem {y₀ y₁} (h₀ : y₀ ∈ lat l) (h₁ : y₁ ∈ lat' l) : A *ᵥ y₀ ∈ (2 : ℤ) • lat' l ∧ A *ᵥ y₁ ∈ lat l := by
    exact mem_smul_balanced.1 (h ⟨ofParts y₀ y₁, mem_iff_parts.2 ⟨h₀, h₁⟩, parts_mulVec ..⟩)
  exact ⟨act_le_iff.2 fun x hx => (parts_mem (zero_mem _) hx).2, act_le_iff.2 fun x hx => (parts_mem hx (zero_mem _)).1⟩

/-- PAPER. Part (b) of Lemma 41.5. -/
theorem bw_group : Acts l where
  sub_one he := act_le_of_ratImage_le (ratImage_sub_one_le he)
  one_add hl := by
    refine (act_le_of_ratImage_le (ratImage_one_add_J hl).le).2.antisymm fun x hx => ?_
    have mem_smul : ofParts x 0 ∈ (ω : 𝕂) • 𝖬 := mem_smul_balanced.2 ⟨hx, zero_mem _⟩
    obtain ⟨y, hy, image_eq⟩ := (ratImage_one_add_J hl).ge mem_smul
    exact ⟨rePart y, (mem_iff_parts.1 hy).1, congrArg rePart ((parts_mulVec _ y).symm.trans image_eq)⟩

/-! ## Part (c): the dual lattice -/

/-- `N^* = {y ∈ ℚ(√2)^n | ⟨y, N⟩ ⊆ 𝖱}`. -/
private def dual {ι : Type} [Fintype ι] (N : Submodule (ℤ√2) (ι → 𝕂)) : Set (ι → 𝕂) :=
  {y | ∀ x ∈ N, y ⬝ᵥ x ∈ toField.range}

/-- A vector lies in `N^*` if and only if its products with the vectors of a basis of `N` lie in `𝖱`. -/
private theorem mem_dual_iff_basis {ι : Type} [Fintype ι] {B : Matrix ι ι 𝕂} {y : ι → 𝕂} :
    y ∈ dual (spanOf B) ↔ ∃ r, toField ∘ r = Bᵀ *ᵥ y := by
  constructor
  · intro hy
    choose r hr using fun i => hy _ (Submodule.subset_span ⟨i, rfl⟩)
    exact ⟨r, funext fun i => (hr i).trans (dotProduct_comm ..)⟩
  · rintro ⟨r, hr⟩ x hx
    obtain ⟨c, rfl⟩ := mem_spanOf.1 hx
    exact ⟨r ⬝ᵥ c, (toField.map_dotProduct r c).trans (by rw [hr, mulVec_transpose, ← dotProduct_mulVec])⟩

/-- If the Gram matrix of a basis of `N` is `√2^k` times a unit over `𝖱`, then `N^* = 2^(-k/2) N`. -/
private theorem mem_dual_iff_of_gram {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι 𝕂} {G : Matrix ι ι (ℤ√2)}
    {k : ℕ} (gram : Bᵀ * B = (ω : 𝕂) ^ k • G.map toField) (hG : IsUnit G) {y : ι → 𝕂} :
    y ∈ dual (spanOf B) ↔ (ω : 𝕂) ^ k • y ∈ spanOf B := by
  have unit_ω := isUnit_ω.pow k
  have products (c) : Bᵀ *ᵥ B *ᵥ (toField ∘ c) = (ω : 𝕂) ^ k • toField ∘ (G *ᵥ c) := by
    rw [mulVec_mulVec, gram, smul_mulVec, comp_mulVec]
  have unit_gram : IsUnit (Bᵀ * B) := by
    rw [gram, smul_eq_diagonal_mul]
    exact (isUnit_diagonal.2 (unit_ω.map (Pi.constRingHom ι 𝕂))).mul (hG.map toField.mapMatrix)
  rw [mem_dual_iff_basis, mem_spanOf]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨c, rfl⟩ := mulVec_surjective_iff_isUnit.2 hG r
    exact ⟨c, mulVec_injective_of_isUnit (isUnit_of_mul_isUnit_left unit_gram) (by rw [products, hr, mulVec_smul])⟩
  · rintro ⟨c, smul_eq⟩
    exact ⟨G *ᵥ c, unit_ω.smul_left_cancel.1 (by rw [← products, smul_eq, mulVec_smul])⟩

/-- The Gram matrix of the basis of `M₁`, divided by `√2`. -/
private def gramOne : Matrix (Fin 2) (Fin 2) (ℤ√2) := !![√₂, 1; 1, √₂]

/-- Proof of 41.5 (c): the Gram matrix of the basis of `M₁` is `√2` times `gramOne`. -/
private theorem gram_basisOne : basisOneᵀ * basisOne = (ω : 𝕂) • gramOne.map toField := by
  ext a b <;> fin_cases a <;> fin_cases b <;> norm_num [basisOne, gramOne, mul_apply, toField_apply]

/-- Proof of 41.5 (c): `gramOne` has determinant `1`. -/
private theorem det_gramOne : gramOne.det = 1 := by ext <;> simp [gramOne]

private theorem isUnit_gramOne : IsUnit gramOne := (isUnit_iff_isUnit_det _).2 (det_gramOne ▸ isUnit_one)

/-- Proof of 41.5 (c): `M₁^* = 2^(-1/2) M₁` and `M^* = 2^(-l/2) M`, both by the Gram matrix of `(v₁, v₂)`. -/
private theorem mem_dual_balanced : (∀ y, y ∈ dual 𝖬₁ ↔ (ω : 𝕂) • y ∈ 𝖬₁) ∧
    ∀ y : Idx l → 𝕂, y ∈ dual 𝖬 ↔ (ω : 𝕂) ^ l • y ∈ 𝖬 := by
  refine ⟨fun y => ?_, fun y => ?_⟩
  · rw [← pow_one (ω : 𝕂)]
    exact mem_dual_iff_of_gram (by rw [pow_one, gram_basisOne]) isUnit_gramOne
  · rw [eq_spanOf]
    refine mem_dual_iff_of_gram (G := tensorMatrixOfFamily fun _ => gramOne) ?_
      ((Pi.isUnit_iff.2 fun _ => isUnit_gramOne).map (tensorMatrixHom _ fun _ => Fin 2))
    rw [tensorMatrixOfFamily_transpose, tensorMatrixOfFamily_mul]
    ext1 u v
    simp [tensorMatrixOfFamily, gram_basisOne, Finset.prod_mul_distrib]

/-- Proof of 41.5 (c): `y₀ + √2 y₁ ∈ M^*` means `y₀ ∈ L_l^* ∩ (L'_l)^*` and `y₁ ∈ L_l^* ∩ ½ (L'_l)^*`. -/
private theorem mem_dual_iff_inf {y : Idx l → 𝕂} :
    y ∈ dual 𝖬 ↔ (rePart y ∈ sharp 1 (lat l) ∧ rePart y ∈ sharp 1 (lat' l)) ∧
      imPart y ∈ sharp 1 (lat l) ∧ (2 : ℤ) • imPart y ∈ sharp 1 (lat' l) := by
  have with_rational (a : Idx l → ℚ) : y ⬝ᵥ ofParts a 0 ∈ toField.range ↔
      (∃ n : ℤ, rePart y ⬝ᵥ a = n) ∧ ∃ n : ℤ, imPart y ⬝ᵥ a = n := by
    rw [mem_range_toField]
    simp [dotProduct, re_sum, im_sum]
  have with_sqrt (b : Idx l → ℚ) : y ⬝ᵥ ofParts 0 b ∈ toField.range ↔
      (∃ n : ℤ, ((2 : ℤ) • imPart y) ⬝ᵥ b = n) ∧ ∃ n : ℤ, rePart y ⬝ᵥ b = n := by
    rw [mem_range_toField]
    simp [dotProduct, re_sum, im_sum, mul_assoc]
  simp only [mem_sharp, bilin_one, dotProductBilin_apply_apply]
  constructor
  · intro hy
    have on_lat a (ha : a ∈ lat l) := (with_rational a).1 (hy _ (mem_iff_parts.2 ⟨ha, zero_mem _⟩))
    have on_lat' b (hb : b ∈ lat' l) := (with_sqrt b).1 (hy _ (mem_iff_parts.2 ⟨zero_mem _, hb⟩))
    exact ⟨⟨fun a ha => (on_lat a ha).1, fun b hb => (on_lat' b hb).2⟩,
      fun a ha => (on_lat a ha).2, fun b hb => (on_lat' b hb).1⟩
  · rintro ⟨⟨re_lat, re_lat'⟩, im_lat, im_lat'⟩ x hx
    obtain ⟨ha, hb⟩ := mem_iff_parts.1 hx
    have split : x = ofParts (rePart x) 0 + ofParts 0 (imPart x) := by ext <;> simp
    rw [split, dotProduct_add]
    exact add_mem ((with_rational _).2 ⟨re_lat _ ha, im_lat _ ha⟩) ((with_sqrt _).2 ⟨im_lat' _ hb, re_lat' _ hb⟩)

/-- Proof of 41.5 (c): the same, with `L_l^* ∩ (L'_l)^* = (L'_l)^*` and `L_l^* ∩ ½ (L'_l)^* = L_l^*`. -/
private theorem mem_dual_iff_parts {y : Idx l → 𝕂} :
    y ∈ dual 𝖬 ↔ rePart y ∈ sharp 1 (lat' l) ∧ imPart y ∈ sharp 1 (lat l) := by
  have sharp_le {a} (ha : a ∈ sharp 1 (lat' l)) : a ∈ sharp 1 (lat l) :=
    mem_sharp.2 fun x hx => mem_sharp.1 ha x (bw_parts.le hx)
  have two_smul_mem {b} (hb : b ∈ sharp 1 (lat l)) : (2 : ℤ) • b ∈ sharp 1 (lat' l) := by
    refine mem_sharp.2 fun x hx => ?_
    have two_x_mem : (2 : ℤ) • x ∈ lat l := bw_parts.two_smul_le (Submodule.smul_mem_pointwise_smul x 2 _ hx)
    simpa only [bilin_apply, one_mulVec, dotProduct_smul, smul_dotProduct] using mem_sharp.1 hb _ two_x_mem
  rw [mem_dual_iff_inf, and_iff_right_of_imp sharp_le, and_iff_left_of_imp two_smul_mem]

/-- Proof of 41.5 (c): `L_l^*` is `2^(-l/2) L'_l` for even `l`, and `2^(-(l+1)/2) L_l` for odd `l`. -/
private theorem mem_sharp_one {y : Idx l → ℚ} :
    y ∈ sharp 1 (lat l) ↔ (2 ^ ((l + 1) / 2) : ℚ) • y ∈ if Even l then lat' l else lat l := by
  have even_pow (k : ℕ) : (ω : 𝕂) ^ (2 * k) = ⟨2 ^ k, 0⟩ := by
    rw [pow_mul, show (ω : 𝕂) ^ 2 = algebraMap ℚ 𝕂 2 by ext <;> simp [sq], ← map_pow]
    rfl
  have components : y ∈ sharp 1 (lat l) ↔
      rePart ((ω : 𝕂) ^ l • ofParts 0 y) ∈ lat l ∧ imPart ((ω : 𝕂) ^ l • ofParts 0 y) ∈ lat' l := by
    rw [← mem_iff_parts, ← mem_dual_balanced.2, mem_dual_iff_parts]
    exact (and_iff_right (zero_mem _)).symm
  rw [components]
  obtain ⟨k, rfl | rfl⟩ := l.even_or_odd'
  · have re_eq : rePart ((ω : 𝕂) ^ (2 * k) • ofParts 0 y) = 0 := by ext; simp [even_pow, rePart]
    have im_eq : imPart ((ω : 𝕂) ^ (2 * k) • ofParts 0 y) = (2 ^ k : ℚ) • y := by ext; simp [even_pow, imPart]
    rw [re_eq, im_eq, ite_eq_left (even_two_mul k), show (2 * k + 1) / 2 = k by omega, and_iff_right (zero_mem _)]
  · have re_eq : rePart ((ω : 𝕂) ^ (2 * k + 1) • ofParts 0 y) = (2 ^ (k + 1) : ℚ) • y := by
      ext
      simp [pow_succ, even_pow, mul_assoc, rePart]
    have im_eq : imPart ((ω : 𝕂) ^ (2 * k + 1) • ofParts 0 y) = 0 := by ext; simp [pow_succ, even_pow, imPart]
    rw [re_eq, im_eq, ite_eq_right (by simp), show (2 * k + 1 + 1) / 2 = k + 1 by omega, and_iff_left (zero_mem _)]

/-- PAPER. Part (c) of Lemma 41.5. -/
theorem sharp_lat : lat l ≤ sharp (form l) (lat l) ∧ sharp (form l) (lat l) = if Even l then lat' l else lat l := by
  have sharp_eq : sharp (form l) (lat l) = if Even l then lat' l else lat l := by
    ext y
    have scale_back : (2 ^ ((l + 1) / 2) : ℚ) • (1 / 2 ^ ((l + 1) / 2) : ℚ) • y = y := by
      rw [smul_smul, mul_one_div_cancel (by positivity), one_smul]
    rw [← scale_back, ← mem_sharp_one, scale_back]
    simp [mem_sharp, form]
  refine ⟨?_, sharp_eq⟩
  rw [sharp_eq]
  split_ifs
  exacts [bw_parts.le, le_rfl]

end QL.BW
