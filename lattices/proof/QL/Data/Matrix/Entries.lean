/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Index.Choices
public import QL.Data.Number.Rat
public import QLStatement.Base.Tasks.Gram
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Polynomial time: matrices are read, cut and put together -/

public section

namespace QL.Poly

open Matrix

variable {Γ : Ctx} {J K L M : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enumeration (K i)]
  [∀ i, Enc (K i)] [∀ i, Enumeration (L i)] [∀ i, Enc (L i)] [∀ i, Enumeration (M i)] [∀ i, Enc (M i)]
  {α β γ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)]
  {A B : ∀ i, Matrix (J i) (K i) (α i)} {j : ∀ i, J i} {k : ∀ i, K i}

@[poly] theorem matrix_of {f : ∀ i, J i → K i → α i} (hf : Poly Γ f) : Poly Γ fun i => of (f i) := hf

@[poly] theorem matrix_of_symm (hA : Poly Γ A) : Poly Γ fun i => of.symm (A i) := hA

theorem matrix_ext (hJ : PolyEnum Γ J) (hK : PolyEnum Γ K)
    (h : Poly (Γ.all fun i => J i × K i) fun p => A p.1 p.2.1.1 p.2.1.2) : Poly Γ A := by
  refine lam (f := A) hJ (lam (Γ := Γ.all J) hK.weaken ?_)
  exact feed₂ (f := A) h Ctx.Le.refl.ext.ext var.weaken var fun _ => trivial

@[poly_fwd] theorem enum_of_matrix (hA : Poly Γ A) : PolyEnum Γ J := enum_of_fun (f := A) hA

private theorem leafCount_intCast_le {ι : Type} [Enumeration ι] [Enc ι] (u : ι → ℤ) :
    QL.leafCount (fun j => (u j : ℚ)) ≤ QL.leafCount u * (3 + 1) :=
  leafCount_fun_le_mul fun j => by
    have pos : 0 < QL.leafCount (u j) := BinaryTree.size_pos _
    have one : QL.leafCount (1 : ℕ) ≤ 3 := leafCount_nat_le_of_lt (k := 1) one_lt_two
    change QL.leafCount (u j) + QL.leafCount (1 : ℕ) ≤ _
    omega

@[poly] theorem fun_intCast {u : ∀ i, J i → ℤ} (hu : Poly Γ u) : Poly Γ fun i => ratV (u i) :=
  resize₁ 2 hu (fun i => (leafCount_intCast_le (u i)).trans_lt (by omega))
    (hu.fun_map (φ := fun _ => Int.cast) var.rat_intCast)

@[poly] theorem matrix_map {φ : ∀ i, α i → β i} (hA : Poly Γ A) (hφ : Poly (Γ.all α) fun p => φ p.1 p.2.1) :
    Poly Γ fun i => (A i).map (φ i) :=
  fun_map (f := A) (φ := fun i r => φ i ∘ r)
    hA (fun_map (Γ := Γ.all _) var (hφ.feed Ctx.Le.refl.ext.ext var fun _ => trivial))

@[poly high] theorem matrix_intCast {A : ∀ i, Matrix (J i) (K i) ℤ} (hA : Poly Γ A) : Poly Γ fun i => ratM (A i) :=
  have le i : QL.leafCount (ratM (A i)) ≤ QL.leafCount (A i) * (3 + 1) :=
    leafCount_fun_le_mul (f := (A i).row) fun j => leafCount_intCast_le (A i j)
  resize₁ 2 hA (fun i => (le i).trans_lt (by omega)) (hA.matrix_map var.rat_intCast)

@[poly] theorem matrix_zero [∀ i, Zero (α i)] (hJ : PolyEnum Γ J) (hK : PolyEnum Γ K) (h : Poly Γ fun i => (0 : α i)) :
    Poly Γ fun i => (0 : Matrix (J i) (K i) (α i)) := pi_zero hJ (pi_zero hK h)

@[poly] theorem matrix_smul {S : Γ.ι → Type} [∀ i, SMul (S i) (α i)] {c : ∀ i, S i} (hA : Poly Γ A)
    (h : Poly (Γ.all α) fun p => c p.1 • p.2.1) : Poly Γ fun i => c i • A i := matrix_map (φ := fun i => (c i • ·)) hA h

theorem pi_scale {c : Γ.ι → ℚ} {f : ∀ i, J i → ℚ} (hf : Poly Γ f) (hc : Poly Γ c) : Poly Γ fun i => c i • f i :=
  hf.pi_smul (c := c) (hc.weaken.rat_mul var)

theorem matrix_scale {c : Γ.ι → ℚ} {A : ∀ i, Matrix (J i) (K i) ℚ} (hA : Poly Γ A) (hc : Poly Γ c) :
    Poly Γ fun i => c i • A i := hA.matrix_smul (c := c) (hc.weaken.rat_mul var)

@[poly] theorem fromRows {B : ∀ i, Matrix (L i) (K i) (α i)} (hA : Poly Γ A) (hB : Poly Γ B) :
    Poly Γ fun i => fromRows (A i) (B i) := fun_sum_elim (f := A) (g := B) hA hB

@[poly] theorem replicateRow {v : ∀ i, K i → α i} (hJ : PolyEnum Γ J) (hv : Poly Γ v) :
    Poly Γ fun i => replicateRow (J i) (v i) := fun_const hJ hv

@[poly] theorem replicateCol {v : ∀ i, J i → α i} (hK : PolyEnum Γ K) (hv : Poly Γ v) :
    Poly Γ fun i => replicateCol (K i) (v i) :=
  fun_map (φ := fun i => Function.const (K i)) hv (fun_const (Γ := Γ.all α) hK.weaken var)

@[poly] theorem rows (hA : Poly Γ A) : Poly Γ fun i => (A i).row := hA

@[poly] theorem fromCols {B : ∀ i, Matrix (J i) (L i) (α i)} (hA : Poly Γ A) (hB : Poly Γ B) :
    Poly Γ fun i => fromCols (A i) (B i) :=
  fun_map₂ (f := A) (g := B) (φ := fun _ => Sum.elim) hA hB (fun_sum_elim (Γ := Γ.all _) var.fst var.snd)

@[poly] theorem fromBlocks {B : ∀ i, Matrix (J i) (M i) (α i)} {C : ∀ i, Matrix (L i) (K i) (α i)}
    {D : ∀ i, Matrix (L i) (M i) (α i)} (hA : Poly Γ A) (hB : Poly Γ B) (hC : Poly Γ C) (hD : Poly Γ D) :
    Poly Γ fun i => fromBlocks (A i) (B i) (C i) (D i) :=
  ((fromCols hA hB).fromRows (fromCols hC hD)).congr fun _ => fromRows_fromCols_eq_fromBlocks ..

variable [∀ i, Enc.Injective (J i)]

@[poly_role matrixApp]
theorem matrix_app (hA : Poly Γ A) (hj : Poly Γ j) : Poly Γ fun i => A i (j i) := app (f := A) hA hj

@[poly high] theorem row (hA : Poly Γ A) (hj : Poly Γ j) : Poly Γ fun i => (A i).row (j i) := matrix_app hA hj

@[poly] theorem updateRow [∀ i, DecidableEq (J i)] {v : ∀ i, K i → α i} (hA : Poly Γ A) (hj : Poly Γ j)
    (hv : Poly Γ v) : Poly Γ fun i => (A i).updateRow (j i) (v i) := update (f := A) hA hj hv

@[poly] theorem diagonal [∀ i, DecidableEq (J i)] [∀ i, Zero (α i)] {v : ∀ i, J i → α i} (hv : Poly Γ v)
    (h : Poly Γ fun i => (0 : α i)) : Poly Γ fun i => diagonal (v i) := by
  refine matrix_ext hv.enum_of_fun hv.enum_of_fun ?_
  exact ite' (var.fst.eq var.snd) (hv.weaken.app var.fst) h.weaken

@[poly] theorem diag {A : ∀ i, Matrix (J i) (J i) (α i)} (hA : Poly Γ A) : Poly Γ fun i => (A i).diag := by
  refine resize (lam hA.enum_of_matrix ((matrix_app (Γ := Γ.all J) hA.weaken var).app var)) ?_
  exact hA.leafCount.of_le fun i => leafCount_fun_mono (A i).row fun j => leafCount_apply_le (A i j) j

variable [∀ i, Enc.Injective (K i)]

theorem mapp (hA : Poly Γ A) (hj : Poly Γ j) (hk : Poly Γ k) : Poly Γ fun i => A i (j i) (k i) :=
  (matrix_app hA hj).app hk

/-- The vector is computed once, before the entries of the matrix are read. -/
@[poly] theorem ofPairs [∀ i, Semiring (α i)] {v : ∀ i, J i × K i → α i} (hJ : PolyEnum Γ J) (hK : PolyEnum Γ K)
    (hv : Poly Γ v) : Poly Γ fun i => ofPairs (v i) :=
  hv.share fun hv => matrix_ext hJ.weaken hK.weaken (hv.weaken.app var)

omit [∀ i, Enc.Injective (J i)] in
@[poly high] theorem col (hA : Poly Γ A) (hk : Poly Γ k) : Poly Γ fun i => (A i).col (k i) :=
  resize (fun_map (f := A) (φ := fun i r => r (k i)) hA (var_app hk))
    (hA.leafCount.of_le fun i => leafCount_fun_mono (A i).row fun j => leafCount_apply_le (A i j) (k i))

@[poly] theorem transpose (hK : PolyEnum Γ K) (hA : Poly Γ A) (hJ : Known hA.enum_of_matrix := by poly)
    (count : Known hK.enumCard.bd := by poly) : Poly Γ fun i => (A i)ᵀ :=
  (matrix_ext hK hJ (mapp hA.weaken var₂ var₁ :)).resize
    (((hK.leafCount.add (PBd.mul count (Poly.leafCount hJ))).add hA.leafCount).of_le
      fun _ => leafCount_transpose_le _)

@[poly] theorem cols (hK : PolyEnum Γ K) (hA : Poly Γ A) : Poly Γ fun i => (A i).col := transpose hK hA

@[poly] theorem submatrix {e : ∀ i, L i → J i} {e' : ∀ i, M i → K i} (hL : PolyEnum Γ L) (hM : PolyEnum Γ M)
    (hA : Poly Γ A) (he : Poly (Γ.all L) fun p => e p.1 p.2.1) (he' : Poly (Γ.all M) fun p => e' p.1 p.2.1) :
    Poly Γ fun i => (A i).submatrix (e i) (e' i) :=
  matrix_ext hL hM (mapp hA.weaken (he.atExt var₁ fun _ => trivial) (he'.atExt var₂ fun _ => trivial) :)

theorem submatrix_inj {e : ∀ i, L i → J i} {e' : ∀ i, M i → K i} (hL : PolyEnum Γ L) (hM : PolyEnum Γ M) (hA : Poly Γ A)
    (he : Poly (Γ.all L) fun p => e p.1 p.2.1) (he' : Poly (Γ.all M) fun p => e' p.1 p.2.1)
    (h : ∀ i, (e i).Injective) (h' : ∀ i, (e' i).Injective) : Poly Γ fun i => (A i).submatrix (e i) (e' i) :=
  (submatrix hL hM hA he he').resize (PBd.of_le (by poly) fun i => leafCount_submatrix_le (h i) (h' i) _)

@[poly high] theorem submatrix_equiv {e : ∀ i, L i ≃ J i} {e' : ∀ i, M i ≃ K i} (hL : PolyEnum Γ L) (hM : PolyEnum Γ M)
    (hA : Poly Γ A) (he : Poly (Γ.all L) fun p => e p.1 p.2.1) (he' : Poly (Γ.all M) fun p => e' p.1 p.2.1) :
    Poly Γ fun i => (A i).submatrix (e i) (e' i) :=
  submatrix_inj hL hM hA he he' (fun i => (e i).injective) fun i => (e' i).injective

omit [∀ i, Enc.Injective (K i)] in
@[poly high] theorem submatrix_rows {e : ∀ i, L i → J i} (hL : PolyEnum Γ L) (hA : Poly Γ A)
    (he : Poly (Γ.all L) fun p => e p.1 p.2.1) : Poly Γ fun i => (A i).submatrix (e i) id :=
  lam (f := fun i l => A i (e i l)) hL (hA.weaken.matrix_app he)

omit [∀ i, Enc.Injective (J i)] in
@[poly high] theorem submatrix_cols {e' : ∀ i, M i → K i} (hM : PolyEnum Γ M) (hA : Poly Γ A)
    (he' : Poly (Γ.all M) fun p => e' p.1 p.2.1) : Poly Γ fun i => (A i).submatrix id (e' i) := by
  refine fun_map (f := A) (φ := fun i r m => r (e' i m)) hA (lam (Γ := Γ.all fun i => K i → α i) hM.weaken ?_)
  exact app (f := fun p : ((Γ.all fun i => K i → α i).all fun p => M p.1).ι => p.1.2.1) var.weaken
    (he'.feed Ctx.Le.refl.ext.ext var fun _ => trivial)

omit [∀ i, Enc.Injective (K i)] in
@[poly high] theorem transpose_sq {A : ∀ i, Matrix (J i) (J i) (α i)} (hA : Poly Γ A) : Poly Γ fun i => (A i)ᵀ :=
  (transpose hA.enum_of_matrix hA).resize ((hA.leafCount.add hA.leafCount).of_le fun _ =>
    leafCount_transpose_sq_le _)

@[poly] theorem isSymm [∀ i, Enc.Injective (α i)] {A : ∀ i, Matrix (J i) (J i) (α i)} (hA : Poly Γ A) :
    Poly Γ fun i => (A i).IsSymm := eq hA.transpose_sq hA

omit [∀ i, Enc.Injective (J i)] in
@[poly] theorem updateCol [∀ i, DecidableEq (K i)] {v : ∀ i, J i → α i} (hA : Poly Γ A) (hk : Poly Γ k)
    (hv : Poly Γ v) : Poly Γ fun i => (A i).updateCol (k i) (v i) :=
  fun_map₂ (f := A) (φ := fun i r x => Function.update r (k i) x) hA hv
    (update (Γ := Γ.all _) var.fst hk.weaken var.snd)

@[poly] theorem matrix_single [∀ i, DecidableEq (J i)] [∀ i, DecidableEq (K i)] [∀ i, Zero (α i)] {a : ∀ i, α i}
    (hJ : PolyEnum Γ J) (hK : PolyEnum Γ K) (hj : Poly Γ j) (hk : Poly Γ k) (ha : Poly Γ a)
    (h : Poly Γ fun i => (0 : α i)) : Poly Γ fun i => single (j i) (k i) (a i) := by
  refine matrix_ext hJ hK ?_
  exact ite' ((hj.weaken.eq var.fst).and' (hk.weaken.eq var.snd)) ha.weaken h.weaken

@[poly] theorem kroneckerMap [∀ i, Enc.Injective (L i)] [∀ i, Enc.Injective (M i)] {φ : ∀ i, α i → β i → γ i}
    {B : ∀ i, Matrix (L i) (M i) (β i)} (hK : PolyEnum Γ K) (hM : PolyEnum Γ M) (hA : Poly Γ A) (hB : Poly Γ B)
    (hφ : Poly (Γ.all fun i => α i × β i) fun p => φ p.1 p.2.1.1 p.2.1.2) :
    Poly Γ fun i => kroneckerMap (φ i) (A i) (B i) := by
  have row := var₁ (α := fun i => J i × L i) (β := fun i => K i × M i)
  have col := var₂ (α := fun i => J i × L i) (β := fun i => K i × M i)
  have entry : Poly (Γ.all fun i => (J i × L i) × K i × M i) fun p =>
      Matrix.kroneckerMap (φ p.1) (A p.1) (B p.1) p.2.1.1 p.2.1.2 :=
    atExt (f := fun i (x : α i × β i) => φ i x.1 x.2) hφ
      ((mapp hA.weaken row.fst col.fst).mk (mapp hB.weaken row.snd col.snd)) fun _ => trivial
  have rows : PolyEnum Γ fun i => J i × L i := hA.enum_of_matrix.prod hB.enum_of_matrix
  obtain ⟨m, hm, le⟩ := entry.leafCount.of_ext ((rows.small.prod (hK.prod hM).small).mono (by simp))
  have bound : PBd Γ fun i => QL.leafCount (A i) * QL.leafCount (B i) * (m i + 5) + 1 := by poly
  exact (matrix_ext rows (hK.prod hM) entry).resize (bound.of_le fun i =>
    leafCount_kronecker_le _ _ fun j k => le i (j, k) trivial)

@[poly] theorem toBlocks₁₁ [∀ i, Enc.Injective (L i)] [∀ i, Enc.Injective (M i)]
    {A : ∀ i, Matrix (J i ⊕ L i) (K i ⊕ M i) (α i)} (hJ : PolyEnum Γ J) (hK : PolyEnum Γ K) (hA : Poly Γ A) :
    Poly Γ fun i => (A i).toBlocks₁₁ :=
  (submatrix_inj hJ hK hA var.inl var.inl (fun _ => Sum.inl_injective) fun _ => Sum.inl_injective :)

@[poly] theorem toBlocks₂₁ [∀ i, Enc.Injective (L i)] [∀ i, Enc.Injective (M i)]
    {A : ∀ i, Matrix (J i ⊕ L i) (K i ⊕ M i) (α i)} (hL : PolyEnum Γ L) (hK : PolyEnum Γ K) (hA : Poly Γ A) :
    Poly Γ fun i => (A i).toBlocks₂₁ :=
  (submatrix_inj hL hK hA var.inr var.inl (fun _ => Sum.inr_injective) fun _ => Sum.inl_injective :)

@[poly] theorem toBlocks₂₂ [∀ i, Enc.Injective (L i)] [∀ i, Enc.Injective (M i)]
    {A : ∀ i, Matrix (J i ⊕ L i) (K i ⊕ M i) (α i)} (hL : PolyEnum Γ L) (hM : PolyEnum Γ M) (hA : Poly Γ A) :
    Poly Γ fun i => (A i).toBlocks₂₂ :=
  (submatrix_inj hL hM hA var.inr var.inr (fun _ => Sum.inr_injective) fun _ => Sum.inr_injective :)

end QL.Poly
