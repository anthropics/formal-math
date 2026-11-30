/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Number.Binary

/-! # Polynomial time: the numbers below `n` -/

public section

namespace QL

variable {Γ : Ctx} {a m n : Γ.ι → ℕ} {j k : ∀ i, Fin (n i)}

@[poly] theorem PBd.fin_val (h : PBd Γ n) : PBd Γ fun i => (j i).1 := h.of_le fun i => (j i).2.le

theorem Small.fin (hn : PBd Γ n) : Small Γ (fun i => Fin (n i)) fun _ _ => True :=
  (nat_le_of_bd hn).of_leafCount_le fun _ j _ => ⟨j.1, j.2.le, le_rfl⟩

namespace Poly

@[poly] theorem fin_val (hj : Poly Γ j) : Poly Γ fun i => (j i).1 := hj

@[poly] theorem fin_mk {h : ∀ i, a i < n i} (ha : Poly Γ a) : Poly Γ fun i => (⟨a i, h i⟩ : Fin (n i)) := ha

@[poly] theorem un_fin_val (hj : Poly Γ j) (hn : PBd Γ n) : PolyU Γ fun i => (j i).1 := .of_bd hj hn.fin_val

@[poly] theorem fin_le (hj : Poly Γ j) (hk : Poly Γ k) : Poly Γ fun i => j i ≤ k i := nat_le hj hk

@[poly] theorem fin_lt (hj : Poly Γ j) (hk : Poly Γ k) : Poly Γ fun i => j i < k i := nat_lt hj hk

@[poly] theorem fin_succ (hj : Poly Γ j) : Poly Γ fun i => (j i).succ := nat_succ hj

@[poly] theorem fin_castSucc (hj : Poly Γ j) : Poly Γ fun i => (j i).castSucc := hj

@[poly] theorem fin_cast {h : ∀ i, n i = m i} (hj : Poly Γ j) : Poly Γ fun i => (j i).cast (h i) := hj

@[poly] theorem fin_castLE {h : ∀ i, n i ≤ m i} (hj : Poly Γ j) : Poly Γ fun i => (j i).castLE (h i) := hj

@[poly] theorem fin_castAdd (hj : Poly Γ j) : Poly Γ fun i => (j i).castAdd (m i) := hj

@[poly] theorem fin_natAdd (hm : Poly Γ m) (hj : Poly Γ j) : Poly Γ fun i => (j i).natAdd (m i) := nat_add hm hj

@[poly] theorem fin_addNat (hj : Poly Γ j) (hm : Poly Γ m) : Poly Γ fun i => (j i).addNat (m i) := nat_add hj hm

@[poly] theorem fin_rev (hn : Poly Γ n) (hj : Poly Γ j) : Poly Γ fun i => (j i).rev := hn.nat_sub (nat_succ hj)

@[poly] theorem fin_last (hn : Poly Γ n) : Poly Γ fun i => Fin.last (n i) := hn

@[poly] theorem fin_zero [∀ i, NeZero (n i)] : Poly Γ fun i => (0 : Fin (n i)) := const (0 : ℕ)

@[poly] theorem fin_ofNat [∀ i, NeZero (n i)] (hn : Poly Γ n) (ha : Poly Γ a) : Poly Γ fun i => Fin.ofNat (n i) (a i) :=
  ha.nat_mod hn

@[poly] theorem fin_sub (hn : Poly Γ n) (hj : Poly Γ j) (hk : Poly Γ k) : Poly Γ fun i => j i - k i :=
  (((hn.nat_sub hk).nat_add hj).nat_mod hn).congr (a' := fun i => (j i - k i).1) fun _ => (Fin.val_sub ..).symm

@[poly] theorem fin_divNat {j : ∀ i, Fin (m i * n i)} (hn : Poly Γ n) (hj : Poly Γ j) : Poly Γ fun i => (j i).divNat :=
  nat_div hj hn

@[poly] theorem fin_modNat {j : ∀ i, Fin (m i * n i)} (hn : Poly Γ n) (hj : Poly Γ j) : Poly Γ fun i => (j i).modNat :=
  nat_mod hj hn

@[poly] theorem fin_prodEquiv {p : ∀ i, Fin (m i) × Fin (n i)} (hn : Poly Γ n) (hp : Poly Γ p) :
    Poly Γ fun i => finProdFinEquiv (p i) := nat_add hp.snd (hn.nat_mul hp.fst)

@[poly] theorem fin_prodEquiv_symm {j : ∀ i, Fin (m i * n i)} (hn : Poly Γ n) (hj : Poly Γ j) :
    Poly Γ fun i => finProdFinEquiv.symm (j i) := (hn.fin_divNat hj).mk (hn.fin_modNat hj)

@[poly] theorem fin_sumEquiv {p : ∀ i, Fin (m i) ⊕ Fin (n i)} (hm : Poly Γ m) (hp : Poly Γ p) :
    Poly Γ fun i => finSumFinEquiv (p i) :=
  sum_elim (f := fun i => Fin.castAdd (n i)) (g := fun i => Fin.natAdd (m i)) hp var.fin_castAdd
    (hm.weaken.fin_natAdd var)

@[poly] theorem fin_sumEquiv_symm {j : ∀ i, Fin (m i + n i)} (hm : Poly Γ m) (hj : Poly Γ j) :
    Poly Γ fun i => finSumFinEquiv.symm (j i) :=
  (ite' (nat_lt hj hm) (inl (β := fun _ => ℕ) hj.fin_val) (inr (nat_sub hj hm))).of_enc fun i => by
    cases j i using Fin.addCases <;> simp <;> rfl

end Poly

end QL
