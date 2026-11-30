/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Three.Weyl

/-! TRUSTED. No machine here. The action of matrices in the coordinates `x_Q`, and the shapes `l ω_1` (paper 1,
Definition C.7, text after Definition 15.10). -/

public section

namespace QL

open Matrix Shape

variable {δ l : ℕ} {R K : Type*} [CommRing R] [CommRing K]

/-- The matrix of `γ` on `V_ν`. -/
@[expose] noncomputable def ssMat (ν : Shape δ) (γ : Matrix (Fin δ) (Fin δ) R) : Matrix (SST ν) (SST ν) R :=
  (wordMat ν.len γ * yM ν R).submatrix Subtype.val id

/-- The tensor `x^(⊗ l)` in the coordinates `x_Q`. -/
@[expose] def pw (l : ℕ) (x : Fin δ → K) : SST (l • ω δ 1) → K := fun Q => ∏ a, x a ^ Q.1.wt a

theorem cols_smul_ω_one (hδ : 0 < δ) (l : ℕ) : (l • ω δ 1).cols = l := by simp [cols_ω one_pos hδ]

theorem emb_of_eq {c : ℕ} (S : IndexSubset δ c) {a : Fin δ} (h : S.1 = {a}) (r : Fin c) : S.increasingList r = a :=
  Finset.mem_singleton.1 (h ▸ S.increasingList_mem r)

/-- The basis `e_(f 1) ⊗ ⋯ ⊗ e_(f l)` of `U^(⊗ l)` is the basis `e_A` of `𝒯_(l ω_1)`. -/
@[expose] def letters (hδ : 0 < δ) (l : ℕ) : (Fin l → Fin δ) ≃ Tab (l • ω δ 1) where
  toFun f i := ⟨{f (i.cast (cols_smul_ω_one hδ l))}, (Finset.card_singleton _).trans (len_smul_ω hδ i).symm⟩
  invFun A i := (A (i.cast (cols_smul_ω_one hδ l).symm)).increasingList ⟨0, len_pos _ _⟩
  left_inv _ := funext fun _ => emb_of_eq _ rfl _
  right_inv A := Word.ext fun i =>
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2 ((A i).increasingList_mem _))
    ((A i).card.trans (len_smul_ω hδ i)).le)

/-- A tensor in `U^(⊗ l)` is symmetric if the permutations of the factors fix it. -/
@[expose] def IsSymmTensor (y : (Fin l → Fin δ) → K) : Prop := ∀ (σ : Equiv.Perm (Fin l)) f, y (f ∘ σ) = y f

end QL
