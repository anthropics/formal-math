/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Sets.Build
public import QL.Data.Ring.Basic

/-! # Polynomial time: sums and products in rings -/

public section

namespace QL

open scoped PRing

variable {Γ : Ctx} {J K R V : Γ.ι → Type} [∀ i, Enc (J i)] [∀ i, Enc (K i)] [∀ i, CommRing (R i)] [∀ i, Enc (R i)]
  [PRing R] [∀ i, Enc (V i)] {n : Γ.ι → ℕ}

namespace Poly

@[poly] theorem ring_smul {a b : ∀ i, R i} (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i • b i := ha.ring_mul hb

@[poly] theorem list_sum {l : ∀ i, List (R i)} (h1 : Poly Γ fun i => (1 : R i)) (hl : Poly Γ l)
    (hn : Known (PBd.length hl) := by poly) : Poly Γ fun i => (l i).sum := by
  refine congr ?_ fun _ => List.sum_eq_foldl.symm
  refine foldl_of_length hl hn h1.ring_zero (ring_add var.fst var.snd)
    (.htOn h1 (hn.add hl.leafCount) fun i => ((HtOn.list (l i)).sum _).mono ?_)
  rintro _ ⟨u, _, e, rfl⟩
  exact ⟨u, le_trans (by simp [e]) Nat.lt_two_pow_self.le, by simp +contextual [e], List.sum_eq_foldl.symm⟩

@[poly] theorem list_prod {l : ∀ i, List (R i)} (h1 : Poly Γ fun i => (1 : R i)) (hl : Poly Γ l)
    (hn : Known (PBd.length hl) := by poly) : Poly Γ fun i => (l i).prod := by
  refine congr ?_ fun _ => List.prod_eq_foldl.symm
  refine foldl_of_length hl hn h1 (ring_mul var.fst var.snd)
    (.htOn h1 hl.leafCount fun i => (HtOn.list_prefix (l i)).mono ?_)
  rintro _ ⟨u, v, e, rfl⟩
  exact .inr ⟨u, ⟨v, e.symm⟩, List.prod_eq_foldl.symm⟩

@[poly] theorem list_sum_pi [∀ i, Enumeration (K i)] [∀ i, Enc.Injective (K i)] [∀ i, AddMonoid (V i)]
    {l : ∀ i, List (K i → V i)} (hK : PolyEnum Γ K) (hl : Poly Γ l)
    (h : Poly (Γ.all fun i => List (V i)) fun p => p.2.1.sum) :
    Poly Γ fun i => (l i).sum := by
  have column : Poly (Γ.all K) fun p => (l p.1).map (· p.2.1) :=
    hl.weaken.list_map (f := fun p g => g p.2.1) (var_app (Γ := Γ.all K) var)
  have sums : Poly Γ fun i k => ((l i).map (· k)).sum :=
    lam hK (atExt (f := fun i (u : List (V i)) => u.sum) h column fun _ => trivial)
  exact sums.congr fun _ => funext fun k => by simpa using (Pi.list_sum_apply k _).symm

variable {s : ∀ i, Finset (J i)}

section
variable {f : ∀ i, J i → R i} (h1 : Poly Γ fun i => (1 : R i)) (hs : Poly Γ s)
  (hf : Poly (Γ.ext J fun i j => j ∈ s i) fun p => f p.1 p.2.1)
include h1 hs hf

@[poly] theorem finset_sum : Poly Γ fun i => ∑ j ∈ s i, f i j :=
  (list_sum h1 (hs.finset_values hf) (hs.finset_card.bd.of_le (by simp))).congr fun _ => sum_elems ..

/-- A sum of at most `n` terms of height `m`: the bounds do not add up the sizes of the terms. -/
theorem finset_sum_of_htOn [∀ i, Height (R i)] {S : ∀ i, R i → Prop} {m : Γ.ι → ℕ} (h : ∀ i, HtOn (m i) (S i))
    (hm : PBd Γ m) (e : ∀ i, ∀ j ∈ s i, S i (f i j)) (hn : PBd Γ fun i => (s i).card) :
    Poly Γ fun i => ∑ j ∈ s i, f i j := by
  refine (list_sum_small (hs.finset_values hf) hn (by simp) h1.ring_zero (var₁.ring_add var₂ h1.weaken) (.htOn h1 hm h)
    (fun i => List.forall_mem_map.2 fun j hj => e i j (mem_elems.1 hj))
    (.htOn h1 (hn.add hm) fun i => ((h i).sum _).mono ?_)).congr fun _ => sum_elems ..
  rintro _ ⟨u, few, terms, rfl⟩
  exact ⟨u, few.trans Nat.lt_two_pow_self.le, terms, rfl⟩

@[poly] theorem finset_prod : Poly Γ fun i => ∏ j ∈ s i, f i j :=
  (list_prod h1 (hs.finset_values hf) (hs.finset_card.bd.of_le (by simp))).congr fun _ => prod_elems ..

end

@[poly] theorem finset_sum_pi [∀ i, Enumeration (K i)] [∀ i, Enc.Injective (K i)] [∀ i, AddCommMonoid (V i)]
    {f : ∀ i, J i → K i → V i}
    (hK : PolyEnum Γ K) (hs : Poly Γ s) (hf : Poly (Γ.ext J fun i j => j ∈ s i) fun p => f p.1 p.2.1)
    (h : Poly (Γ.all fun i => List (V i)) fun p => p.2.1.sum) : Poly Γ fun i => ∑ j ∈ s i, f i j :=
  (list_sum_pi hK (hs.finset_values hf) h).congr fun _ => sum_elems ..

@[poly] theorem sum_antidiagonal {f : ∀ i, ℕ × ℕ → R i} (h1 : Poly Γ fun i => (1 : R i)) (hn : PolyU Γ n)
    (hf : Poly (Γ.ext (fun _ => ℕ × ℕ) fun i j => j.1 + j.2 = n i) fun p => f p.1 p.2.1) :
    Poly Γ fun i => ∑ j ∈ Finset.antidiagonal (n i), f i j := by
  refine congr ?_ fun _ => (Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk ..).symm
  refine finset_sum h1 (finset_range hn.un_succ) (hf.atExt (var.mk (hn.toPoly.weaken.nat_sub var)) fun p => ?_)
  exact Nat.add_sub_cancel' (Finset.mem_range_succ_iff.1 p.2.2)

end Poly

end QL
