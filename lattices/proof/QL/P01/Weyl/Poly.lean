/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Three.Weyl
import QL.P01.Shape.Poly
import QL.P01.Weyl.Dim
import QL.P01.Weyl.Pieri
import QL.Data.Matrix.Det
import QL.Data.Sizes.Rules
import QL.P01.Weyl.Standard
public import QL.Data.Ring.Basic
import QL.LinAlg.Tensor.Shuffle

/-! # Tableaux and the sets `𝒜(ν,ν')` as data; minors and flag vectors in polynomial time -/

public section

namespace QL

open Shape Finset

section
variable {δ : ℕ} {ν ν' : Shape δ}

/-! The instances for tableaux, by name: the search for them stays short. -/

instance Tab.instInj : Enc.Injective (Tab ν) := inferInstance
instance SST.instInj : Enc.Injective (SST ν) := inferInstance

attribute [fields] instEncPath

instance : Enc.Injective (Path ν ν') := ⟨fun _ _ h => Path.tab_injective (Enc.Injective.inj h)⟩

end

variable {Γ : Ctx} {δ l n : Γ.ι → ℕ} {ν ν' : ∀ i, Shape (δ i)} {c : ∀ i, Fin (l i) → ℕ} {A B : ∀ i, Word (δ i) (c i)}
  {S : ∀ i, Finset (Fin (δ i))}

namespace Poly

/-- The lexicographic order of functions on `Fin n`. -/
theorem lex_lt {β : Γ.ι → Type} [∀ i, Enc (β i)] [∀ i, Enc.Injective (β i)] [∀ i, LT (β i)]
    {f f' : ∀ i, Fin (n i) → β i} (hf : Poly Γ f) (hf' : Poly Γ f')
    (h : Poly (Γ.all fun i => β i × β i) fun p => p.2.1.1 < p.2.1.2) :
    Poly Γ fun i => toLex (f i) < toLex (f' i) := by
  have index := hf.enum_of_fun
  change Poly Γ fun i => ∃ j, (∀ k < j, f i k = f' i k) ∧ f i j < f' i j
  poly

@[poly] theorem lex_lt_nat {f f' : ∀ i, Fin (n i) → ℕ} (hf : Poly Γ f) (hf' : Poly Γ f') :
    Poly Γ fun i => toLex (f i) < toLex (f' i) := by poly [lex_lt]

derive_poly indicatorVector

@[poly] theorem col_emb {S : ∀ i, IndexSubset (δ i) (n i)} (hS : Poly Γ S) :
    Poly Γ fun i => ((S i).increasingList : Fin (n i) → _) := by
  exact lam (f := fun i k => (S i).1.orderEmbOfFin (S i).2 k) (.fin (hS.val.finset_card.congr fun i => by simp))
    (orderEmbOfFin hS.val.weaken var (var₁.fin_le var₂))

@[poly] theorem col_head {h : ∀ i, n i ≤ δ i} (hδ : PolyU Γ δ) (hn : Poly Γ n) : Poly Γ fun i => head (h i) :=
  finset_of_mem (s := fun i => (head (h i)).1) (.fin hδ)
    ((var.fin_val.nat_lt hn.weaken).congr_iff fun _ => mem_head.symm)

@[poly] theorem col_cast {h : ∀ i, n i = l i} {S : ∀ i, IndexSubset (δ i) (n i)} (hS : Poly Γ S) :
    Poly Γ fun i => (S i).cast (h i) := hS

private theorem word_len (hA : Poly Γ A) : PolyU Γ l := hA.enum_of_fun.enumCard.congr fun _ => by simp

private theorem sum_eps_le {δ l : ℕ} (s : Finset (Fin l)) (f : Fin l → Finset (Fin δ)) (a) :
    (∑ j ∈ s, QL.indicatorVector (f j)) a ≤ l := by
  rw [Finset.sum_apply]
  exact (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => by unfold QL.indicatorVector; split <;> simp).trans
    (by simpa using s.card_le_univ)

@[poly] theorem word_wt (hδ : PolyU Γ δ) (hA : Poly Γ A) : Poly Γ fun i => (A i).wt :=
  (finset_sum_pi (.fin hδ) (finset_univ hA.enum_of_fun) (by poly)
    var.nat_list_sum).resize_small (.fin_nat hδ.bd hA.word_len.toPoly) fun _ => sum_eps_le _ _

@[poly] theorem word_pwt (hδ : PolyU Γ δ) (hA : Poly Γ A) (hn : Poly Γ n) : Poly Γ fun i => (A i).pwt (n i) :=
  (finset_sum_pi (.fin hδ) (finset_filter (finset_univ hA.enum_of_fun) (var.fin_val.nat_lt hn.weaken))
    (indicatorVector.poly (app hA.weaken var).val hδ.weaken) var.nat_list_sum).resize_small
      (.fin_nat hδ.bd hA.word_len.toPoly)
    fun _ => sum_eps_le _ _

@[poly] theorem word_key_lt (hδ : PolyU Γ δ) (hA : Poly Γ A) (hB : Poly Γ B) :
    Poly Γ fun i => (A i).key < (B i).key :=
  have key {A : ∀ i, Word (δ i) (c i)} (hA : Poly Γ A) : Poly Γ fun i j => QL.indicatorVector (A i j).1 :=
    lam hA.enum_of_fun (indicatorVector.poly (app hA.weaken var).val hδ.weaken)
  @lex_lt Γ l (fun i => Fin (δ i) → ℕ) _ _ (fun i => inferInstanceAs (LT (Lex (Fin (δ i) → ℕ)))) _ _ (key hA) (key hB)
    (lex_lt_nat var.fst var.snd)

@[poly] theorem word_key_le (hδ : PolyU Γ δ) (hA : Poly Γ A) (hB : Poly Γ B) :
    Poly Γ fun i => (A i).key ≤ (B i).key := (word_key_lt hδ hB hA).not.congr_iff fun _ => not_lt

private theorem rows_le {f : ∀ i, Fin (n i) → Fin (δ i)} {g : ∀ i, Fin (l i) → Fin (δ i)} (hf : Poly Γ f)
    (hg : Poly Γ g) : Poly Γ fun i => ∀ k k', k.1 = k'.1 → g i k' ≤ f i k := by
  have := hf.enum_of_fun
  have := hg.enum_of_fun
  poly

@[poly] theorem word_semistandard (hA : Poly Γ A) : Poly Γ fun i => (A i).Semistandard := by
  have := hA.enum_of_fun
  let Δ := (Γ.all fun i => Fin (l i)).all fun p => Fin (l p.1)
  have right : Poly Δ fun p => ((A p.1.1 p.1.2.1).increasingList : _ → _) :=
    col_emb (hA.weaken.weaken.app Poly.var.weaken)
  have left : Poly Δ fun p => ((A p.1.1 p.2.1).increasingList : _ → _) := col_emb (hA.weaken.weaken.app .var)
  have next : Poly Δ fun p => p.1.2.1.1 + 1 = p.2.1.1 := Poly.var.weaken.fin_val.nat_succ.eq Poly.var.fin_val
  exact forall_enum this (forall_enum this.weaken (next.imp (rows_le right left).weakenSub))

@[poly] theorem word_dominant (hν : Poly Γ ν) (hA : Poly Γ A) : Poly Γ fun i => (A i).Dominant (ν i) := by
  have len := hA.word_len.un_succ
  simp only [Word.Dominant, ← Nat.lt_succ_iff]
  poly

@[poly] theorem shape_len {j : ∀ i, Fin (ν i).cols} (hν : Poly Γ ν) (hj : Poly Γ j) :
    PolyU Γ fun i => (ν i).len (j i) := by
  poly [len]

@[poly] theorem tab_top (hν : Poly Γ ν) (hl : PBd Γ fun i => (ν i).cols) : Poly Γ fun i => top (ν i) := by
  exact lam (.fin (.of_bd hν.shape_cols hl)) (col_head (PolyU.shape_rank hν).weaken (shape_len hν.weaken var).toPoly)

@[poly] theorem ssTop (hν : Poly Γ ν) (hl : PBd Γ fun i => (ν i).cols) : Poly Γ fun i => ssTop (ν i) := tab_top hν hl

derive_poly addVec dd pieriNorm

@[poly] theorem pathNorm (hν : Poly Γ ν) (hA : Poly Γ A) : Poly Γ fun i => (ν i).pathNorm (A i) := by
  have := PolyU.shape_rank hν
  have := hA.enum_of_fun
  poly [Shape.pathNorm]

/-- `dim V_ν`, by (20.2). -/
@[poly] theorem rat_dimV (hν : Poly Γ ν) : Poly Γ fun i => (QL.dimV (ν i) : ℚ) := by
  have index := PolyEnum.fin (.shape_rank hν)
  simp only [dimV_eq_prod]
  poly

section Path
variable {α β : ∀ i, Path (ν i) (ν' i)}

@[poly] theorem path_shape (hν : Poly Γ ν) (hα : Poly Γ α) : Poly Γ fun i => (α i).shape := by poly [Path.shape]

@[poly] theorem path_lt (hν : Poly Γ ν) (hα : Poly Γ α) (hβ : Poly Γ β) : Poly Γ fun i => α i < β i := by
  poly [Path.lt_iff]

@[poly] theorem path_le (hν : Poly Γ ν) (hα : Poly Γ α) (hβ : Poly Γ β) : Poly Γ fun i => α i ≤ β i :=
  (path_lt hν hβ hα).not.congr_iff fun _ => not_lt

end Path

end Poly

/-- The tableaux of a shape with few rows and columns are small. -/
theorem Small.tableau (hδ : PBd Γ fun i => δ i * δ i) (hl : PBd Γ fun i => (ν i).cols) :
    Small Γ (fun i => Tab (ν i)) fun _ _ => True := by
  refine .of_le (m := fun i => 3 * ((ν i).cols * (ν i).cols) + 1 + (ν i).cols * (3 * (δ i * δ i) + 1)) (by poly)
    fun i A _ => (leafCount_fun_le A fun j =>
      (leafCount_finset_le_enum (A j).1).trans (leafCount_finRange_le _)).trans ?_
  exact add_le_add (leafCount_finRange_le _) (by rw [Enumeration.card_fin])

/-! ## Minors -/

/-- The coordinates of flag vectors are products of `l` minors of order at most `δ`. -/
theorem HtOn.wordVal {R : Type} [CommRing R] [Enc R] [Height R] {m δ : ℕ} {S : R → Prop} (h : HtOn m S) (ν : Shape δ) :
    HtOn (ν.cols * (δ * (m + δ))) fun y =>
      ∃ (x : Matrix (Fin δ) (Fin δ) R) (A : Tab ν), (∀ a b, S (x a b)) ∧ y = wordVal ν.len x A := by
  obtain ⟨d, pos, le, tame⟩ := h
  have bits : (d ^ δ) ^ ν.cols ≤ 2 ^ (ν.cols * (δ * (m + δ))) := by
    grw [le, ← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by nlinarith [Nat.zero_le (ν.cols * (δ * δ))])
  refine ⟨_, by positivity, bits, ?_⟩
  rintro _ ⟨x, A, hx, rfl⟩
  have minor (j) : Tame (d ^ δ) (2 ^ (δ * (m + δ))) (wedge (fun r => x.col (Fin.castLE (A j).le r)) (A j)) := by
    have order : Fintype.card (Fin (ν.len j)) ≤ δ := (Fintype.card_fin _).trans_le (A j).le
    exact (Tame.det_two_pow fun _ _ => tame _ (hx ..)).mono (pow_dvd_pow d order)
      (Nat.pow_le_pow_right two_pos (by gcongr))
  simpa [QL.wordVal, pow_mul'] using Tame.prod (s := .univ) fun j _ => minor j

variable {R : Γ.ι → Type} [∀ i, CommRing (R i)] [∀ i, Enc (R i)] [PRing R]

namespace Poly

variable {T W : ∀ i, Finset (Fin (δ i))}

@[poly] theorem shuffle (hS : Poly Γ S) (hT : Poly Γ T) (hW : Poly Γ W) :
    Poly Γ fun i => shuffle (S i) (T i) (W i) := by
  poly [QL.shuffle]

open scoped PRing in
/-- The coordinate of a flag vector is a product of minors; `hc` bounds their number. -/
theorem wordVal_of {A : ∀ i, Tab (ν i)} {γ : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (R i)}
    (h1 : Poly Γ fun i => (1 : R i)) (hγ : Poly Γ γ) (hA : Poly Γ A) (hc : PBd Γ fun i => (ν i).cols) :
    Poly Γ fun i => wordVal (ν i).len (γ i) (A i) := by
  let Δ := Γ.all fun i => Fin (ν i).cols
  have rows : Poly Δ fun p => ((A p.1 p.2.1).increasingList : Fin _ → _) := (app hA.weaken var).col_emb
  have index : PolyEnum Δ fun p => Fin ((ν p.1).len p.2.1) := resize rows.enum_of_fun
    (hγ.enum_of_matrix.leafCount.weaken.of_le fun p => leafCount_finRange_mono (Shape.len_le ..))
  have minor :
      Poly Δ fun p => ((γ p.1).submatrix (A p.1 p.2.1).increasingList (Fin.castLE (Shape.len_le _ p.2.1))).det :=
    det h1.weaken (submatrix index index hγ.weaken (app rows.weaken var) var.fin_castLE)
  have isMinor i j : IsMinor (γ i) ((γ i).submatrix (A i j).increasingList (Fin.castLE (Shape.len_le _ j))).det :=
    ⟨_, _, _, _, _, (A i j).increasingList.injective, fun _ _ => ⟨_, .inl rfl⟩, rfl⟩
  have bits := (PBd.const 2).mul hγ.leafCount
  have short := minor.resize_small (.htOn h1.weaken bits.weaken fun p => .minors (γ p.1)) fun p => isMinor ..
  simp only [wordVal, wedge_col_castLE, Matrix.col_apply, compound_apply, increasingList_head]
  refine resize_htOn h1 (hc.mul bits) (fun i => ((HtOn.minors (γ i)).prod (ν i).cols).mono ?_)
    (finset_prod h1 (finset_univ hA.enum_of_fun) short.ofAll)
  rintro _ rfl
  exact ⟨List.ofFn _, List.length_ofFn.le, List.forall_mem_ofFn_iff.2 (isMinor i), List.prod_ofFn.symm⟩

@[poly high] theorem wordVal_apply {A : ∀ i, Tab (ν i)} {γ : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (R i)}
    (h1 : Poly Γ fun i => (1 : R i)) (hγ : Poly Γ γ) (hA : Poly Γ A) :
    Poly Γ fun i => wordVal (ν i).len (γ i) (A i) :=
  wordVal_of h1 hγ hA (by poly)

end Poly

end QL
