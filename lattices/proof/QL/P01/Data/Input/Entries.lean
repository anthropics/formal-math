/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Data.Matrix.Linear
import QL.Data.Sizes.Rules
public import QL.Data.Matrix.Low

/-! # Matrices whose size is bounded through their height

The size of a product, of an inverse or of a projector is bounded by the number of entries times the height; so the
exponents add along a computation. -/

public section

set_option linter.unusedSectionVars false

namespace QL

open Matrix

/-! ## Heights of families -/

section Heights
variable {R μ κ : Type} [CommRing R] [Enc R] [Height R] [DecidableEq μ] [Fintype κ] {m : ℕ}

theorem HtOn.fintype_prod {m : κ → ℕ} {S : κ → R → Prop} (h : ∀ j, HtOn (m j) (S j)) :
    HtOn (∑ j, m j) fun x => ∃ f : κ → R, (∀ j, S j (f j)) ∧ x = ∏ j, f j := by
  choose d pos le tame using h
  refine ⟨∏ j, d j, Finset.prod_pos fun j _ => pos j, ?_, ?_⟩
  · exact (Finset.prod_le_prod fun j _ => le j).trans_eq (Finset.prod_pow_eq_pow_sum ..)
  · rintro _ ⟨f, hf, rfl⟩
    exact Finset.prod_pow_eq_pow_sum Finset.univ m 2 ▸ Tame.prod fun j _ => tame j _ (hf j)

theorem Ht.one_sub {A : Matrix μ μ R} (h : Ht m A) : Ht (m + 1) (1 - A) := by
  simpa [sub_eq_add_neg] using Ht.one.add h.neg

end Heights

variable {Γ : Ctx} {K R : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, Enc (K i)] [PField K] [∀ i, Height (K i)]
  [∀ i, CommRing (R i)] [∀ i, Enc (R i)] [PRing R] [∀ i, Height (R i)] {J J' J'' α : Γ.ι → Type}
  [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enumeration (J' i)] [∀ i, Enc (J' i)] [∀ i, Enumeration (J'' i)]
  [∀ i, Enc (J'' i)] [∀ i, Enc (α i)] {m : Γ.ι → ℕ}

/-! ## Index sets -/

/-- An index set with bounds of their own for the number of its elements, the square of this number and the size of an
element. -/
structure Idx (Γ : Ctx) (J : Γ.ι → Type) [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] : Prop where
  enum : PolyEnum Γ J
  card : PBd Γ fun i => Enumeration.card (J i)
  sq : PBd Γ fun i => Enumeration.card (J i) * Enumeration.card (J i)
  label : Small Γ J fun _ _ => True

namespace Idx

/-- The list of few small elements is small. -/
theorem of_small (h : PolyEnum Γ J) (hc : PBd Γ fun i => Enumeration.card (J i))
    (hq : PBd Γ fun i => Enumeration.card (J i) * Enumeration.card (J i)) (hs : Small Γ J fun _ _ => True) : Idx Γ J :=
  have ⟨_, hm, le⟩ := hs
  ⟨h.resize (((hc.mul hm).add (.const 1)).of_le fun i => leafCount_le_mul fun j _ => le i j trivial), hc, hq, hs⟩

/-- The number of pairs: a product is at most the larger square. -/
theorem cells (h : Idx Γ J) (h' : Idx Γ J') : PBd Γ fun i => Enumeration.card (J i) * Enumeration.card (J' i) :=
  ((h.card.mul h'.card).min (h.sq.max h'.sq)).of_le fun i => le_min le_rfl <|
    (le_total (Enumeration.card (J i)) (Enumeration.card (J' i))).elim
      (fun e => le_max_of_le_right (Nat.mul_le_mul_right _ e))
      fun e => le_max_of_le_left (Nat.mul_le_mul_left _ e)

theorem prod (h : Idx Γ J) (h' : Idx Γ J') : Idx Γ fun i => J i × J' i :=
  have card i : Enumeration.card (J i × J' i) = Enumeration.card (J i) * Enumeration.card (J' i) :=
    List.length_product ..
  of_small (h.enum.prod h'.enum) ((h.cells h').of_le fun i => (card i).le)
    ((h.sq.mul h'.sq).of_le fun i => by rw [card, mul_mul_mul_comm]) ((h.label.prod h'.label).mono (by simp))

/-- The numbers below `n`, with a bound for `n²`. -/
theorem fin {n : Γ.ι → ℕ} (h : PolyU Γ n) (hn : PBd Γ n) (hq : PBd Γ fun i => n i * n i) : Idx Γ fun i => Fin (n i) :=
  ⟨(PolyEnum.fin h).resize ((((PBd.const 3).mul hq).add (.const 1)).of_le fun _ => leafCount_finRange_le _),
    hn.of_le (by simp), hq.of_le (by simp), by size⟩

theorem subtype {P : ∀ i, J i → Prop} [∀ i, DecidablePred (P i)] (h : Idx Γ J)
    (hP : Poly (Γ.all J) fun p => P p.1 p.2.1) : Idx Γ fun i => {j // P i j} :=
  have card i : Enumeration.card {j // P i j} ≤ Enumeration.card (J i) := by
    classical
    have := Fintype.ofList (Enumeration.list : List (J i)) Enumeration.complete
    rw [Enumeration.card_eq, Enumeration.card_eq]
    exact Fintype.card_subtype_le _
  of_small (h.enum.subtype hP) (h.card.of_le card) (h.sq.of_le fun i => Nat.mul_le_mul (card i) (card i))
    (h.label.of_leafCount_le fun _ j _ => ⟨j.1, trivial, le_rfl⟩)

theorem sum (h : Idx Γ J) (h' : Idx Γ J') : Idx Γ fun i => J i ⊕ J' i :=
  have card i : Enumeration.card (J i ⊕ J' i) = Enumeration.card (J i) + Enumeration.card (J' i) := by
    simp [Enumeration.card, Enumeration.list]
  of_small (h.enum.sum h'.enum) ((h.card.add h'.card).of_le fun i => (card i).le)
    (((h.sq.add h'.sq).add ((PBd.const 2).mul (h.cells h'))).of_le fun i => by rw [card]; exact le_of_eq (by ring))
    ((h.label.sum h'.label).mono fun _ j _ => by cases j <;> trivial)

theorem unit : Idx Γ fun _ => Unit := ⟨.const, .const _, .const _, by size⟩

local_rules [le, weaken] Idx

/-- A function on the index set: the number of indices times the size of a value. -/
theorem lam {β : ∀ i, J i → Type} [∀ i j, Enc (β i j)] {f : ∀ i j, β i j} (h : Idx Γ J)
    (hf : Poly (Γ.all J) fun p => f p.1 p.2.1) : Poly Γ f :=
  have ⟨_, hm, le⟩ := hf.leafCount.of_ext h.label
  (Poly.lam h.enum hf).resize
    ((h.enum.leafCount.add (h.card.mul hm)).of_le fun i => leafCount_fun_le _ fun j => le i j trivial)

theorem card_bd [∀ i, Fintype (J i)] (h : Idx Γ J) : PBd Γ fun i => Fintype.card (J i) :=
  h.card.of_le fun _ => (Enumeration.card_eq _).ge

theorem small_pi {P : ∀ i, α i → Prop} (hJ : Idx Γ J) (h : Small Γ α P) :
    Small Γ (fun i => J i → α i) fun i f => ∀ j, P i (f j) :=
  have ⟨_, hm, le⟩ := h
  .of_le (hJ.enum.leafCount.add (hJ.card.mul hm)) fun i f hf => leafCount_fun_le f fun j => le i _ (hf j)

/-- The size of a matrix: the number of entries times the size of the labels and of one entry. -/
theorem small_matrix {P : ∀ i, α i → Prop} (hJ : Idx Γ J) (hJ' : Idx Γ J') (h : Small Γ α P) :
    Small Γ (fun i => Matrix (J i) (J' i) (α i)) fun i A => ∀ j k, P i (A j k) := by
  obtain ⟨m, hm, le⟩ := h
  obtain ⟨b, hb, label⟩ := hJ'.label
  refine .of_le (hJ.enum.leafCount.add (hJ.card.add ((hJ.cells hJ').mul (hb.add hm)))) fun i A hA => ?_
  have columns : leafCount (Enumeration.list : List (J' i)) ≤ Enumeration.card (J' i) * b i + 1 :=
    leafCount_le_mul fun k _ => label i k trivial
  refine (leafCount_fun_le (δ := fun _ => J' i → α i) A fun j => leafCount_fun_le _ fun k => le i _ (hA j k)).trans ?_
  grw [columns]
  exact le_of_eq (by ring)

end Idx

/-! ## Matrices -/

/-- The matrix `A` is computed, and its indices and its height have bounds of their own. -/
structure PolyMat (Γ : Ctx) {J J' R : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enumeration (J' i)]
    [∀ i, Enc (J' i)] [∀ i, CommRing (R i)] [∀ i, Enc (R i)] [∀ i, Height (R i)]
    (A : ∀ i, Matrix (J i) (J' i) (R i)) : Prop where
  unit : Poly Γ fun i => (1 : R i)
  rows : Idx Γ J
  cols : Idx Γ J'
  height : Low Γ A
  poly : Poly Γ A

namespace PolyMat

variable {A B : ∀ i, Matrix (J i) (J' i) (R i)}

theorem of (h1 : Poly Γ fun i => (1 : R i)) (hJ : Idx Γ J) (hJ' : Idx Γ J') (low : Low Γ A) (hA : Poly Γ A) :
    PolyMat Γ A :=
  ⟨h1, hJ, hJ', low, hA.resize_min (hJ.small_matrix hJ' (LowOn.small low h1)) fun _ j k => ⟨j, k, rfl⟩⟩

/-- The size bounds the height. -/
theorem self (h1 : Poly Γ fun i => (1 : R i)) (hJ : Idx Γ J) (hJ' : Idx Γ J') (hA : Poly Γ A) : PolyMat Γ A :=
  ⟨h1, hJ, hJ', .of_poly hA, hA⟩

/-- A matrix from its entries. -/
theorem ext (h1 : Poly Γ fun i => (1 : R i)) (hJ : Idx Γ J) (hJ' : Idx Γ J')
    (h : Poly (Γ.all fun i => J i × J' i) fun p => A p.1 p.2.1.1 p.2.1.2) : PolyMat Γ A :=
  have entries := (hJ.prod hJ').label.image (f := fun i p => A i p.1 p.2) h
  self h1 hJ hJ' ((Poly.matrix_ext hJ.enum hJ'.enum h).resize_small (hJ.small_matrix hJ' entries)
    fun _ j k => ⟨(j, k), trivial, rfl⟩)

local_rules [congr, le, weaken] PolyMat

/-- The height of all matrices of a family. -/
theorem lowOn [∀ i, Fintype (J'' i)] {L : ∀ i, J'' i → Type} [∀ i k, Enumeration (L i k)] [∀ i k, Enc (L i k)]
    {A : ∀ i k, Matrix (L i k) (J' i) (R i)} (hκ : Idx Γ J'') (h : PolyMat (Γ.all J'') fun p => A p.1 p.2.1) :
    LowOn Γ fun i x => ∃ k a b, x = A i k a b :=
  (h.height.of_ext hκ.label).map (fun i m ht =>
    (HtOn.iUnion (S := fun k x => ∃ a b, x = A i k a b) fun k => show Ht m (A i k) from ht k trivial).of_le (by simp))
    hκ.card_bd.mul

theorem intCast {A : ∀ i, Matrix (J i) (J' i) ℤ} (h1 : Poly Γ fun i => (1 : R i)) (h : PolyMat Γ A) :
    PolyMat Γ fun i => (A i).map (Int.cast : ℤ → R i) :=
  of h1 h.rows h.cols h.height.intCast (by poly)

/-- A rational matrix as a matrix over the field `K`. -/
theorem ratCast [∀ i, CharZero (K i)] {A : ∀ i, Matrix (J i) (J' i) ℚ} (h1 : Poly Γ fun i => (1 : K i))
    (h : PolyMat Γ A) : PolyMat Γ fun i => (A i).map (Rat.cast : ℚ → K i) := by
  refine of h1 h.rows h.cols (h.height.map (g := fun _ m => m + m) (fun i m ht => ?_) fun hm => hm.add hm) (by poly)
  obtain ⟨d, pos, le, entries⟩ := ht_rat.1 ht
  refine ht_iff.2 ⟨d, pos, le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..)), fun j k => ?_⟩
  obtain ⟨⟨z, hz⟩, abs_le⟩ := entries j k
  refine (Tame.of_mul_eq (z := z) pos (by simpa using congrArg (Rat.cast : ℚ → K i) hz)).mono dvd_rfl ?_
  have : (|z| : ℚ) ≤ 2 ^ m * 2 ^ m := by
    rw [← hz, abs_mul, Nat.abs_cast]
    exact mul_le_mul (mod_cast le) abs_le (abs_nonneg _) (by positivity)
  rw [pow_add]
  zify
  exact_mod_cast this

theorem smul {c : ∀ i, R i} (hc : Poly Γ c) (h : PolyMat Γ A) : PolyMat Γ fun i => c i • A i :=
  of h.unit h.rows h.cols (h.height.smul hc)
    (.share hc fun kept => h.poly.weaken.matrix_smul (kept.weaken.ring_mul .var))

variable [∀ i, Enc.Injective (J i)] [∀ i, Enc.Injective (J' i)] [∀ i, Enc.Injective (J'' i)]

theorem sub (h : PolyMat Γ A) (h' : PolyMat Γ B) : PolyMat Γ fun i => A i - B i :=
  of h.unit h.rows h.cols (h.height.matrix_sub h'.height) (h.poly.matrix_sub h'.poly)

theorem transpose (h : PolyMat Γ A) : PolyMat Γ fun i => (A i)ᵀ :=
  of h.unit h.cols h.rows h.height.transpose (h.poly.share (.transpose h.cols.enum.weaken))

theorem submatrix {L L' : Γ.ι → Type} [∀ i, Enumeration (L i)] [∀ i, Enc (L i)] [∀ i, Enumeration (L' i)]
    [∀ i, Enc (L' i)] {e : ∀ i, L i → J i} {e' : ∀ i, L' i → J' i} (h : PolyMat Γ A) (hL : Idx Γ L) (hL' : Idx Γ L')
    (he : Poly (Γ.all L) fun p => e p.1 p.2.1) (he' : Poly (Γ.all L') fun p => e' p.1 p.2.1) :
    PolyMat Γ fun i => (A i).submatrix (e i) (e' i) :=
  of h.unit hL hL' (h.height.sub fun _ _ _ => ⟨_, _, rfl⟩) (by poly)

theorem fromRows {B : ∀ i, Matrix (J'' i) (J' i) (R i)} (h : PolyMat Γ A) (h' : PolyMat Γ B) :
    PolyMat Γ fun i => (A i).fromRows (B i) :=
  of h.unit (h.rows.sum h'.rows) h.cols (h.height.fromRows h'.height) (h.poly.fromRows h'.poly)

/-- The rows of all matrices of a family. -/
theorem stack [∀ i, Fintype (J'' i)] {A : ∀ i, J'' i → Matrix (J i) (J' i) (R i)} (h1 : Poly Γ fun i => (1 : R i))
    (hκ : Idx Γ J'') (hJ : Idx Γ J) (hJ' : Idx Γ J') (h : PolyMat (Γ.all J'') fun p => A p.1 p.2.1) :
    PolyMat Γ fun i => Matrix.of fun p : J'' i × J i => A i p.1 p.2 :=
  have family : Poly Γ A := hκ.lam h.poly
  of h1 (hκ.prod hJ) hJ' ((lowOn (L := fun i _ => J i) hκ h).mono fun _ _ ⟨p, b, e⟩ => ⟨p.1, p.2, b, e⟩)
    (family.share fun family =>
      .matrix_of (.lam (hκ.prod hJ).enum.weaken ((family.weaken.app .var₁).matrix_app .var₂)))

theorem inv [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] {A : ∀ i, Matrix (J i) (J i) ℚ} (h : PolyMat Γ A) :
    PolyMat Γ fun i => (A i)⁻¹ :=
  of h.unit h.rows h.rows (h.height.inv h.rows.card_bd)
    (h.poly.matrix_inv h.unit.weaken h.rows.enum h.rows.sq h.height)

/-- A power of the determinant. -/
theorem det_pow [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] {A : ∀ i, Matrix (J i) (J i) (R i)} {n : Γ.ι → ℕ}
    (h : PolyMat Γ A) (hn : PolyU Γ n) : Poly Γ fun i => (A i).det ^ n i := by
  obtain ⟨m, hm, ht⟩ := h.height
  have bits := h.rows.card_bd.mul (hm.add h.rows.card_bd)
  have height i : HtOn _ (· = (A i).det) := HtOn.mono (ht i).det fun _ e => ⟨(), (), e⟩
  have det := Poly.resize_htOn h.unit bits height (.det_of_ht h.unit h.rows.enum h.poly hm ht)
  refine .resize_htOn h.unit (hn.bd.mul bits) (fun i => ((height i).prod (n i)).mono ?_) (.ring_pow det hn)
  rintro _ rfl
  exact ⟨.replicate (n i) _, by simp, fun _ => List.eq_of_mem_replicate, by simp⟩

theorem one [∀ i, DecidableEq (J i)] (h1 : Poly Γ fun i => (1 : R i)) (hJ : Idx Γ J) :
    PolyMat Γ fun i => (1 : Matrix (J i) (J i) (R i)) :=
  of h1 hJ hJ .one (.matrix_one h1 hJ.enum)

theorem mul [∀ i, Fintype (J' i)] {B : ∀ i, Matrix (J' i) (J'' i) (R i)} (h : PolyMat Γ A) (h' : PolyMat Γ B) :
    PolyMat Γ fun i => A i * B i :=
  of h.unit h.rows h'.cols (h.height.mul h'.height h.cols.card_bd)
    (h'.poly.share (.matrix_mul h.unit.weaken h'.cols.enum.weaken h.poly.weaken))

theorem kron {L L' : Γ.ι → Type} [∀ i, Enumeration (L i)] [∀ i, Enc (L i)] [∀ i, Enc.Injective (L i)]
    [∀ i, Enumeration (L' i)] [∀ i, Enc (L' i)] [∀ i, Enc.Injective (L' i)] {B : ∀ i, Matrix (L i) (L' i) (R i)}
    (h : PolyMat Γ A) (h' : PolyMat Γ B) :
    PolyMat Γ fun i => kroneckerMap (· * ·) (A i) (B i) :=
  of h.unit (h.rows.prod h'.rows) (h.cols.prod h'.cols) (h.height.kronecker h'.height)
    (.kroneckerMap h.cols.enum h'.cols.enum h.poly h'.poly (Poly.var₁.ring_mul .var₂))

end PolyMat

/-! ## Subspaces -/

variable [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Enc.Injective (J i)] [∀ i, Fintype (J' i)]
  [∀ i, DecidableEq (J' i)] [∀ i, Enc.Injective (J' i)] [∀ i, IsFormallyReal (K i)]

/-- The subspace `W` is computed, with a bound for the height of its projector. -/
abbrev PolySub (Γ : Ctx) {J K : Γ.ι → Type} [∀ i, Fintype (J i)] [∀ i, Enumeration (J i)] [∀ i, Enc (J i)]
    [∀ i, Field (K i)] [∀ i, Enc (K i)] [∀ i, Height (K i)] (W : ∀ i, Submodule (K i) (J i → K i)) : Prop :=
  PolyMat Γ fun i => projOf (W i)

theorem PolySub.sub {W : ∀ i, Submodule (K i) (J i → K i)} (h : PolySub Γ W) : Poly Γ W := h.poly

/-- The kernel of a matrix of height `m`. -/
theorem Idx.ker {A : ∀ i, Matrix (J' i) (J i) ℚ} (hJ : Idx Γ J) (hJ' : PolyEnum Γ J') (low : Low Γ A) (hA : Poly Γ A) :
    PolySub Γ fun i => LinearMap.ker (A i).mulVecLin :=
  .of (.const 1) hJ hJ (low.projOf_ker hJ.card_bd) (Poly.ker_mulVecLin (.const 1) hJ.enum hA hJ' low).projOf

theorem PolyMat.ker {A : ∀ i, Matrix (J' i) (J i) ℚ} (h : PolyMat Γ A) :
    PolySub Γ fun i => LinearMap.ker (A i).mulVecLin := h.cols.ker h.rows.enum h.height h.poly

end QL
