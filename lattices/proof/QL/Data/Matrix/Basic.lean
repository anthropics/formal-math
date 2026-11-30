/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Ring.Sum
public import QL.Data.Matrix.Entries
public import QL.Data.Matrix.Low
import QL.LinAlg.Form.Gram

/-! # Polynomial time: the arithmetic of matrices -/

public section

namespace QL

open Matrix

variable {Γ : Ctx} {J K L : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enumeration (K i)]
  [∀ i, Enc (K i)] [∀ i, Enumeration (L i)] [∀ i, Enc (L i)] {n : Γ.ι → ℕ}

/-! ## Sizes through heights -/

section
variable {r c m : Γ.ι → ℕ}

/-- Rational matrices of polynomial height and polynomial dimensions are small. -/
theorem Small.ratHt (hr : PBd Γ r) (hc : PBd Γ c) (hm : PBd Γ m) :
    Small Γ (fun i => Matrix (Fin (r i)) (Fin (c i)) ℚ) fun i A => Ht (m i) A :=
  (Small.finPi hr (.finPi hc (.rat hm hm))).mono fun _ _ h j k => ⟨h.den_le j k, h.abs_le j k⟩

theorem Poly.resize_ratHt {A : ∀ i, Matrix (Fin (r i)) (Fin (c i)) ℚ} (h : Poly Γ A) (hr : PBd Γ r) (hc : PBd Γ c)
    (hm : PBd Γ m) (e : ∀ i, Ht (m i) (A i)) : Poly Γ A := h.resize_small (.ratHt hr hc hm) e

variable {R : Γ.ι → Type} [∀ i, CommRing (R i)] [∀ i, Enc (R i)] [∀ i, Height (R i)] (h1 : Poly Γ fun i => (1 : R i))
include h1

/-- Matrices of polynomial height on given index sets are small. -/
theorem Small.ht (hJ : PolyEnum Γ J) (hK : PolyEnum Γ K) (hm : PBd Γ m) :
    Small Γ (fun i => Matrix (J i) (K i) (R i)) fun i A => Ht (m i) A :=
  (Small.matrix hJ hK (.elt h1 hm)).mono fun _ _ h j k => HtOn.mono h fun _ e => ⟨j, k, e⟩

/-- The size of a matrix is also bounded through its index sets and its height. -/
@[extract_inline]
theorem Poly.resize_ht {A : ∀ i, Matrix (J i) (K i) (R i)} (hJ : PolyEnum Γ J) (hK : PolyEnum Γ K) (hm : PBd Γ m)
    (e : ∀ i, Ht (m i) (A i)) (hA : Poly Γ A) (cells : Known (hJ.enumCard.bd.mul hK.enumCard.bd) := by poly)
    (rows : Known hJ.enumCard.bd := by poly) : Poly Γ A :=
  resize_min (.matrix hJ hK (.htOn h1 hm e) cells rows) (fun _ j k => ⟨j, k, rfl⟩) hA

omit h1 in
/-- The height of a matrix bounds its size. -/
@[extract_inline] theorem Low.resize {A : ∀ i, Matrix (J i) (K i) (R i)} (h : Low Γ A) (h1 : Poly Γ fun i => (1 : R i))
    (hJ : PolyEnum Γ J) (hK : PolyEnum Γ K) (hA : Poly Γ A)
    (cells : Known (hJ.enumCard.bd.mul hK.enumCard.bd) := by poly) (rows : Known hJ.enumCard.bd := by poly) :
    Poly Γ A :=
  have ⟨_, hm, height⟩ := h
  .resize_ht h1 hJ hK hm height hA cells rows

omit h1 in
/-- The same for a matrix of the shape of `A`. -/
@[extract_inline] theorem Low.resize_like {β : Γ.ι → Type} [∀ i, Enc (β i)] {A : ∀ i, Matrix (J i) (K i) (β i)}
    {B : ∀ i, Matrix (J i) (K i) (R i)} (h : Low Γ B) (h1 : Poly Γ fun i => (1 : R i)) (hA : Poly Γ A) (hB : Poly Γ B)
    (cells : Known (PBd.cells hA) := by poly) : Poly Γ B :=
  have ⟨_, hm, height⟩ := h
  .resize_min (.like hA (.htOn h1 hm height) cells) (fun _ j k => ⟨j, k, rfl⟩) hB

/-- The size of a vector is also bounded through its index set and its height. -/
@[extract_inline]
theorem Poly.resize_htVec {u : ∀ i, J i → R i} (hJ : PolyEnum Γ J) (hm : PBd Γ m)
    (e : ∀ i, HtOn (m i) fun x => ∃ j, x = u i j) (hu : Poly Γ u) (count : Known hJ.enumCard.bd := by poly) :
    Poly Γ u := resize_min (.pi hJ (.htOn h1 hm e) count) (fun _ j => ⟨j, rfl⟩) hu

omit h1 in
/-- The height of a vector bounds its size. -/
@[extract_inline] theorem LowVec.resize {u : ∀ i, J i → R i} (h : LowVec Γ u) (h1 : Poly Γ fun i => (1 : R i))
    (hJ : PolyEnum Γ J) (hu : Poly Γ u) (count : Known hJ.enumCard.bd := by poly) : Poly Γ u :=
  have ⟨_, hm, height⟩ := h
  .resize_htVec h1 hJ hm height hu count

omit h1 in
/-- The height of an element bounds its size. -/
@[extract_inline] theorem LowElt.resize {x : ∀ i, R i} (h : LowElt Γ x) (h1 : Poly Γ fun i => (1 : R i))
    (hx : Poly Γ x) : Poly Γ x :=
  have ⟨_, hm, height⟩ := h
  .resize_htOn h1 hm height hx

end

namespace Poly

/-! ## Arithmetic -/

open scoped PRing

variable {R : Γ.ι → Type} [∀ i, CommRing (R i)] [∀ i, Enc (R i)] [PRing R]
  {A B : ∀ i, Matrix (J i) (K i) (R i)} {u v : ∀ i, J i → R i} {w : ∀ i, K i → R i}

@[poly] theorem matrix_add (hA : Poly Γ A) (hB : Poly Γ B)
    (h1 : Known (var₁ (Γ := Γ) (α := R) (β := R)).ring_one_of := by poly) : Poly Γ fun i => A i + B i :=
  pi_add (f := A) (g := B) hA hB
    (pi_add (Γ := Γ.all _) var.fst var.snd ((var₁.ring_add var₂ h1).le Ctx.Le.refl.ext.all))

@[poly] theorem matrix_sub (hA : Poly Γ A) (hB : Poly Γ B)
    (h1 : Known (var₁ (Γ := Γ) (α := R) (β := R)).ring_one_of := by poly) : Poly Γ fun i => A i - B i :=
  pi_sub (f := A) (g := B) hA hB
    (pi_sub (Γ := Γ.all _) var.fst var.snd ((var₁.ring_sub var₂ h1).le Ctx.Le.refl.ext.all))

@[poly] theorem matrix_neg (hA : Poly Γ A) (h1 : Known (var (Γ := Γ) (α := R) (P := ⊤)).ring_one_of := by poly) :
    Poly Γ fun i => -A i := matrix_map (φ := fun _ => (-·)) hA (var.ring_neg h1)

@[poly high] theorem smul_vec [∀ i, Height (R i)] {x : ∀ i, R i} (hx : Poly Γ x) (hu : Poly Γ u)
    (h1 : Known hx.ring_one_of := by poly) (hJ : Known hu.enum_of_fun := by poly)
    (count : Known (PolyEnum.enumCard hJ).bd := by poly)
    (low : Known ((LowElt.of_poly hx |> LowVec.smul) (.of_poly hu)) := by poly) : Poly Γ fun i => x i • u i :=
  LowVec.resize low h1 hJ (hu.pi_smul (hx.weaken.ring_mul var)) count

@[poly high] theorem smul_matrix [∀ i, Height (R i)] {x : ∀ i, R i} (hx : Poly Γ x) (hA : Poly Γ A)
    (h1 : Known hx.ring_one_of := by poly) (cells : Known (PBd.cells hA) := by poly)
    (low : Known ((Low.of_poly hA).smul hx) := by poly) :
    Poly Γ fun i => x i • A i := Low.resize_like low h1 hA (hA.matrix_smul (hx.weaken.ring_mul var)) cells

section
variable (h1 : Poly Γ fun i => (1 : R i))
include h1

@[poly] theorem vecMulVec [∀ i, Height (R i)] (hu : Poly Γ u) (hw : Poly Γ w)
    (hJ : Known hu.enum_of_fun := by poly) (hK : Known hw.enum_of_fun := by poly)
    (low : Known (Low.vecMulVec (.of_poly hu) (.of_poly hw)) := by poly) : Poly Γ fun i => vecMulVec (u i) (w i) :=
  Low.resize low h1 hJ hK (fun_map (φ := fun i x => x • w i) hu (smul_vec (Γ := Γ.all R) var hw.weaken h1.weaken))

@[poly] theorem dotProduct [∀ i, Height (R i)] [∀ i, Fintype (J i)] (hu : Poly Γ u) (hv : Poly Γ v)
    (low : Known (LowElt.dotProduct (.of_poly hu) (.of_poly hv) hu.enum_of_fun.card_bd) := by poly) :
    Poly Γ fun i => u i ⬝ᵥ v i := LowElt.resize low h1 <|
  (h1.list_sum (pi_mul hu hv (ring_mul var.fst var.snd)).values).congr fun _ => Enumeration.sum_map_list _

/-- The product of two vectors that are given by their entries, of heights `l` and `m`. -/
theorem dotProduct_of_htOn [∀ i, Height (R i)] [∀ i, Fintype (J i)] {l m : Γ.ι → ℕ} (hJ : PolyEnum Γ J)
    (hu : Poly (Γ.all J) fun p => u p.1 p.2.1) (hv : Poly (Γ.all J) fun p => v p.1 p.2.1) (hl : PBd Γ l) (hm : PBd Γ m)
    (left : ∀ i, HtOn (l i) fun x => ∃ j, x = u i j) (right : ∀ i, HtOn (m i) fun x => ∃ j, x = v i j) :
    Poly Γ fun i => u i ⬝ᵥ v i :=
  have products := (hu.resize_small (Small.htOn h1 hl left).weaken fun _ => ⟨_, rfl⟩).ring_mul
    (hv.resize_small (Small.htOn h1 hm right).weaken fun _ => ⟨_, rfl⟩) h1.weaken
  finset_sum_of_htOn h1 (finset_univ hJ) (products.extMono fun _ _ _ => trivial) (fun i => (left i).mul (right i))
    (hl.add hm) (fun _ j _ => ⟨_, _, ⟨j, rfl⟩, ⟨j, rfl⟩, rfl⟩) hJ.card_bd

@[poly] theorem mulVec [∀ i, Height (R i)] [∀ i, Fintype (K i)] (hA : Poly Γ A) (hw : Poly Γ w)
    (hJ : Known hA.enum_of_matrix := by poly) (count : Known (PolyEnum.enumCard hJ).bd := by poly)
    (low : Known (LowVec.mulVec (.of_poly hA) (.of_poly hw) hw.enum_of_fun.card_bd) := by poly) :
    Poly Γ fun i => A i *ᵥ w i :=
  LowVec.resize low h1 hJ
    (fun_map (f := A) (φ := fun i r => r ⬝ᵥ w i) hA (dotProduct (Γ := Γ.all _) h1.weaken var hw.weaken)) count

@[poly] theorem matrix_one [∀ i, Enc.Injective (J i)] [∀ i, DecidableEq (J i)] (hJ : PolyEnum Γ J) :
    Poly Γ fun i => (1 : Matrix (J i) (J i) (R i)) :=
  matrix_ext hJ hJ (ite' (var.fst.eq var.snd) h1.weaken h1.ring_zero.weaken)

@[poly] theorem trace [∀ i, Enc.Injective (J i)] [∀ i, Fintype (J i)] {A : ∀ i, Matrix (J i) (J i) (R i)}
    (hA : Poly Γ A) :
    Poly Γ fun i => (A i).trace := (h1.list_sum hA.diag.values).congr fun _ => Enumeration.sum_map_list _

@[poly] theorem vecMul [∀ i, Height (R i)] [∀ i, Enc.Injective (K i)] [∀ i, Fintype (J i)] (hK : PolyEnum Γ K)
    (hu : Poly Γ u) (hA : Poly Γ A) (count : Known hK.enumCard.bd := by poly)
    (low : Known (LowVec.vecMul (.of_poly hu) (.of_poly hA) hu.enum_of_fun.card_bd) := by poly) :
    Poly Γ fun i => u i ᵥ* A i :=
  LowVec.resize low h1 hK
    (lam hK (dotProduct h1.weaken hu.weaken (col hA.weaken var))) count

@[poly] theorem matrix_mul [∀ i, Height (R i)] [∀ i, Enc.Injective (L i)] [∀ i, Fintype (K i)]
    {B : ∀ i, Matrix (K i) (L i) (R i)}
    (hL : PolyEnum Γ L) (hA : Poly Γ A) (hB : Poly Γ B) (hJ : Known hA.enum_of_matrix := by poly)
    (cells : Known ((PolyEnum.enumCard hJ).bd.mul hL.enumCard.bd) := by poly)
    (low : Known ((Low.of_poly hA).mul (.of_poly hB) hB.enum_of_matrix.card_bd) := by poly)
    (rows : Known (PolyEnum.enumCard hJ).bd := by poly) : Poly Γ fun i => A i * B i := by
  refine Low.resize low h1 hJ hL ?_ cells rows
  refine resize ?_ (PBd.of_le (by poly) fun _ => leafCount_mul_le ..)
  exact fun_map (f := A) (φ := fun i r => r ᵥ* B i) hA (vecMul (Γ := Γ.all _) h1.weaken hL.weaken var hB.weaken)

@[poly high] theorem kronecker [∀ i, Height (R i)] [∀ i, Enc.Injective (J i)] [∀ i, Enc.Injective (K i)]
    [∀ i, Enc.Injective (L i)] {M : Γ.ι → Type} [∀ i, Enumeration (M i)] [∀ i, Enc (M i)] [∀ i, Enc.Injective (M i)]
    {B : ∀ i, Matrix (L i) (M i) (R i)} (hK : PolyEnum Γ K) (hM : PolyEnum Γ M) (hA : Poly Γ A) (hB : Poly Γ B)
    (hJ : Known hA.enum_of_matrix := by poly) (hL : Known hB.enum_of_matrix := by poly)
    (low : Known ((Low.of_poly hA).kronecker (.of_poly hB)) := by poly) :
    Poly Γ fun i => Matrix.kroneckerMap (· * ·) (A i) (B i) :=
  Low.resize low h1 (.prod hJ hL) (hK.prod hM)
    (kroneckerMap (φ := fun _ => (· * ·)) hK hM hA hB (var₁.ring_mul var₂ h1.weaken))

/-- The products of the rows; the index set of the columns is not needed. -/
theorem mul_transpose₂ [∀ i, Height (R i)] [∀ i, Enc.Injective (J i)] [∀ i, Enc.Injective (L i)] [∀ i, Fintype (K i)]
    {B : ∀ i, Matrix (L i) (K i) (R i)} (hA : Poly Γ A) (hB : Poly Γ B) (hJ : Known hA.enum_of_matrix := by poly)
    (hL : Known hB.enum_of_matrix := by poly)
    (cells : Known ((PolyEnum.enumCard hJ).bd.mul (PolyEnum.enumCard hL).bd) := by poly)
    (low : Known (Low.mul_transpose_of_poly hA hB) := by poly) (rows : Known (PolyEnum.enumCard hJ).bd := by poly) :
    Poly Γ fun i => A i * (B i)ᵀ :=
  Low.resize low h1 hJ hL
    (matrix_ext hJ hL (dotProduct h1.weaken (hA.weaken.matrix_app var.fst) (hB.weaken.matrix_app var.snd))) cells rows

theorem mul_transpose [∀ i, Height (R i)] [∀ i, Enc.Injective (J i)] [∀ i, Fintype (K i)] (hA : Poly Γ A)
    (hJ : Known hA.enum_of_matrix := by poly)
    (cells : Known ((PolyEnum.enumCard hJ).bd.mul (PolyEnum.enumCard hJ).bd) := by poly)
    (low : Known (Low.mul_transpose_of_poly hA hA) := by poly) (rows : Known (PolyEnum.enumCard hJ).bd := by poly) :
    Poly Γ fun i => A i * (A i)ᵀ := mul_transpose₂ h1 hA hA hJ hJ cells low rows

@[poly] theorem matrix_list_sum [∀ i, Enc.Injective (J i)] [∀ i, Enc.Injective (K i)]
    {l : ∀ i, List (Matrix (J i) (K i) (R i))} (hJ : PolyEnum Γ J) (hK : PolyEnum Γ K) (hl : Poly Γ l) :
    Poly Γ fun i => (l i).sum :=
  list_sum_pi (l := l) hJ hl (list_sum_pi (Γ := Γ.all _) hK.weaken var (h1.weaken.weaken.list_sum var))

@[poly] theorem sum_rows [∀ i, Enc.Injective (J i)] [∀ i, Enc.Injective (K i)] {s : ∀ i, Finset (J i)}
    (hK : PolyEnum Γ K) (hs : Poly Γ s) (hA : Poly Γ A) : Poly Γ fun i => ∑ j ∈ s i, A i j :=
  finset_sum_pi (f := A) hK hs (matrix_app hA.weaken var) (list_sum h1.weaken var)

@[poly] theorem matrix_sum [∀ i, Enc.Injective (J i)] [∀ i, Enc.Injective (K i)] {I : Γ.ι → Type} [∀ i, Enc (I i)]
    {s : ∀ i, Finset (I i)} {f : ∀ i, I i → Matrix (J i) (K i) (R i)} (hJ : PolyEnum Γ J) (hK : PolyEnum Γ K)
    (hs : Poly Γ s) (hf : Poly (Γ.ext I fun i j => j ∈ s i) fun p => f p.1 p.2.1) :
    Poly Γ fun i => ∑ j ∈ s i, f i j := by
  have terms : Poly Γ fun i => (elems (s i)).map (f i) := hs.finset_values hf
  refine resize_ht h1 hJ hK (terms.leafCount.add terms.leafCount) (fun i => ((HtOn.entries _).sum _).ht fun j k => ?_)
    (finset_sum_pi (f := f) hJ hs hf (list_sum_pi (Γ := Γ.all _) hK.weaken var (h1.weaken.weaken.list_sum var)))
  refine ⟨((elems (s i)).map (f i)).map (· j k), ?_, List.forall_mem_map.2 fun A hA => ⟨A, hA, j, k, rfl⟩, ?_⟩
  · rw [List.length_map]
    exact (length_lt_leafCount _).le.trans Nat.lt_two_pow_self.le
  · rw [Matrix.sum_apply, List.map_map, ← sum_elems]
    rfl

variable [∀ i, Enc.Injective (J i)] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

@[poly] theorem matrix_pow [∀ i, Height (R i)] {A : ∀ i, Matrix (J i) (J i) (R i)} (hA : Poly Γ A) (hn : PolyU Γ n)
    (hJ : Known hA.enum_of_matrix := by poly) (low : Known (Low.of_poly hA) := by poly) :
    Poly Γ fun i => A i ^ n i := by
  replace hJ : PolyEnum Γ J := hJ
  obtain ⟨_, hm, height⟩ := low
  have entries := Small.htOn h1 (hn.bd.mul (hm.add hJ.card_bd)) fun i => (height i).powers (n i)
  refine seq (fun i j => A i ^ j) (fun i _ x => x * A i) hn ((h1.matrix_one hJ).congr fun _ => (pow_zero _).symm)
    (fun _ _ _ => pow_succ ..) (h1.weaken.matrix_mul hJ.weaken var.snd hA.weaken) ((Small.matrix hJ hJ entries).mono ?_)
  rintro i _ ⟨t, ht, rfl⟩ j k
  exact ⟨t, ht, j, k, rfl⟩

end

@[poly] theorem rowsGram {r s : Γ.ι → ℕ} {Q : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ}
    {Z : ∀ i, Matrix (Fin (s i)) (Fin (r i)) ℤ} (hQ : Poly Γ Q) (hZ : Poly Γ Z)
    (rows : Known hZ.enum_of_matrix := by poly) (cols : Known hQ.enum_of_matrix := by poly)
    (lowQ : Known (Low.of_poly hQ) := by poly) (lowZ : Known (Low.of_poly hZ) := by poly) :
    Poly Γ fun i => QL.rowsGram (Q i) (Z i) := by
  replace rows : PolyEnum Γ fun i => Fin (s i) := rows
  replace cols : PolyEnum Γ fun i => Fin (r i) := cols
  replace lowQ : Low Γ Q := lowQ
  replace lowZ : Low Γ Z := lowZ
  exact (mul_transpose₂ (.const 1) (matrix_mul (.const 1) cols hZ.matrix_intCast hQ rows (.cells hZ)) hZ.matrix_intCast
    rows rows).congr fun _ => (rowsGram_eq ..).symm

/-! ## Linear maps -/

section Apply
variable {R S : Γ.ι → Type} [∀ i, Semiring (R i)] [∀ i, Semiring (S i)] {A B : Γ.ι → Type} [∀ i, AddCommMonoid (A i)]
  [∀ i, AddCommMonoid (B i)] [∀ i, Module (R i) (A i)] [∀ i, Module (R i) (B i)] {a : ∀ i, A i}

@[poly 1100] theorem linear_restrictScalars [∀ i, Enc (B i)] [∀ i, Module (S i) (A i)] [∀ i, Module (S i) (B i)]
    [∀ i, LinearMap.CompatibleSMul (A i) (B i) (S i) (R i)] {f : ∀ i, A i →ₗ[R i] B i}
    (h : Poly Γ fun i => f i (a i)) : Poly Γ fun i => (f i).restrictScalars (S i) (a i) := h

@[poly 1100] theorem mulVecLin_apply {R K : Γ.ι → Type} [∀ i, CommRing (R i)] [∀ i, Enc (R i)] [∀ i, Fintype (K i)]
    {A : ∀ i, Matrix (J i) (K i) (R i)} {v : ∀ i, K i → R i}
    (h : Poly Γ fun i => A i *ᵥ v i) : Poly Γ fun i => (A i).mulVecLin (v i) := h

@[poly 1100] theorem vecMulLinear_apply {R K : Γ.ι → Type} [∀ i, CommRing (R i)] [∀ i, Enc (R i)] [∀ i, Fintype (K i)]
    {A : ∀ i, Matrix (K i) (J i) (R i)} {v : ∀ i, K i → R i}
    (h : Poly Γ fun i => v i ᵥ* A i) : Poly Γ fun i => (A i).vecMulLinear (v i) := h

end Apply

end Poly

end QL
