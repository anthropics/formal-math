/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Adjoint.Decomposition.PairPolyRing
import QL.P01.Exchange.Flags.Numbers
import QL.P01.Exchange.Flags.Lemma
public import QLStatement.P01.Forms.Exchange
public import QL.P01.Exchange.Flags.Flags
public import QL.Algo.Lattice.Near
import QL.P01.Adjoint.Chains.Chain

/-! # Flags, the filtration and the chain of Section 40 in polynomial time -/

public section

namespace QL.Exchange

open Matrix QL.Pair
open scoped Pointwise

theorem endStr_omegaList {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] (π : Matrix ι ι ℚ)
    (π' : Matrix ι' ι' ℚ) : endStr (omegaList π π') = omega π π' := rfl

section
variable {ι ι' : Type} {A : Submodule ℤ (ι → ℚ)} {A' : Submodule ℤ (ι' → ℚ)}

private theorem osum_eq [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] :
    osum A A' = act (fromRows 1 0) A ⊔ act (fromRows 0 1) A' := by
  refine le_antisymm (fun y hy => Submodule.mem_sup.2 ⟨_, mulVec_mem_act hy.1, _, mulVec_mem_act hy.2, ?_⟩)
    (sup_le (act_le_iff.2 fun x hx => ?_) (act_le_iff.2 fun x hx => ?_))
  · ext (k | k) <;> simp [fromRows_mulVec]
  all_goals simpa [fromRows_mulVec, mem_osum]

@[poly_side] theorem fg_osum [Fintype ι] [Fintype ι'] (h : A.FG) (h' : A'.FG) : (osum A A').FG := by
  classical
  rw [osum_eq]
  exact (fg_act h).sup (fg_act h')

private theorem near_osum {a b : ℕ} (h : ZNear a A (integerVectors ι)) (h' : ZNear b A' (integerVectors ι')) :
    ZNear (a + b) (osum A A') (integerVectors (ι ⊕ ι')) := by
  refine h.combine h' (fun d d' _ hA hA' x hx => ?_) fun d d' _ hA hA' z hz =>
    ⟨hA _ ((integerVectors ι).nsmul_mem (fun k => hz (.inl k)) d'), nsmul_mem (hA' _ fun k => hz (.inr k)) d⟩
  rintro (k | k)
  exacts [hA _ (nsmul_mem hx.1 d') k, nsmul_mem (hA' _ hx.2) d k]

@[poly_side] theorem fg_nth {l : List (Submodule ℤ (ι → ℚ))} (h : ∀ W ∈ l, W.FG) (n : ℕ) : (nth l n).FG :=
  Eight.fg_getD h n

theorem IsFlag.fg [Fintype ι] {π : Matrix ι ι ℚ} {l} (h : IsFlag A π l) (fg : A.FG) : ∀ W ∈ l, W.FG := by
  intro W hW
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hW
  simpa [nth, hk] using fg.of_le (h.seq.le (i := k) (by have := h.length; omega))

end

variable {Γ : Ctx} {ι ι' : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)]
  [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] [∀ i, Fintype (ι' i)] [∀ i, DecidableEq (ι' i)] [∀ i, Enumeration (ι' i)]
  [∀ i, Enc (ι' i)] [∀ i, Enc.Injective (ι' i)] {S π : ∀ i, Matrix (ι i) (ι i) ℚ} {S' π' : ∀ i, Matrix (ι' i) (ι' i) ℚ}
  {Λ A B : ∀ i, Submodule ℤ (ι i → ℚ)} {Λ' A' : ∀ i, Submodule ℤ (ι' i → ℚ)} {l : ∀ i, List (Submodule ℤ (ι i → ℚ))}
  {l' : ∀ i, List (Submodule ℤ (ι' i → ℚ))} {c e n s a : Γ.ι → ℕ}
  {V : ∀ i, ℕ → Submodule ℤ (ι i → ℚ)} {V' : ∀ i, ℕ → Submodule ℤ (ι' i → ℚ)}
  {G : ∀ i, ℕ → Submodule ℤ (ι i ⊕ ι' i → ℚ)}

@[poly] theorem poly_osum (hι : PolyEnum Γ ι) (hι' : PolyEnum Γ ι') (hA : Poly Γ A) (hA' : Poly Γ A')
    (h : ∀ i, (A i).FG) (h' : ∀ i, (A' i).FG) : Poly Γ fun i => osum (A i) (A' i) := by
  simp only [osum_eq]
  exact Poly.zsup (poly_act (by poly) hA h) (poly_act (by poly) hA' h')
    (fun i => fg_act (h i)) fun i => fg_act (h' i)

/-- The sum of two lattices, with its true size. -/
theorem poly_sum (hπ : Poly Γ π) (hπ' : Poly Γ π') (hD : Poly Γ fun i => diag (π i) (π' i)) (hΛ : Poly Γ Λ)
    (hΛ' : Poly Γ Λ') (h : ∀ i, (Λ i).IsLattice ℚ) (h' : ∀ i, (Λ' i).IsLattice ℚ) :
    Poly Γ fun i => osum (Λ i) (Λ' i) :=
  (poly_osum hπ.enum_of_matrix hπ'.enum_of_matrix hΛ hΛ' (h · |>.fg) (h' · |>.fg)).resize_small
    (small_near_std hD (by poly)) fun i => near_osum (near_std (Λ i)) (near_std (Λ' i))

/-- `π Λ` lies between `2 Λ` and `Λ`. -/
theorem poly_act_pi (hΛ : Poly Γ Λ) (hπ : Poly Γ π) (h : ∀ i, IsPi (S i) (Λ i) (π i) (e i)) :
    Poly Γ fun i => act (π i) (Λ i) :=
  (poly_act hπ hΛ (h · |>.lat.fg)).resize_small (small_near hπ.enum_of_matrix hΛ (h · |>.lat) (.const 1)) fun i =>
    .of_two_le (h i).two_le (h i).act_le

/-- `u` from `Λ` and `π Λ`. -/
private theorem un_corank (hι : PolyEnum Γ ι) (hΛ : Poly Γ Λ) (image : Poly Γ fun i => act (π i) (Λ i))
    (h : ∀ i, IsPi (S i) (Λ i) (π i) (e i)) : PolyU Γ fun i => corank (Λ i) (π i) :=
  (un_dimTwo (Poly.pi_zero hι (.const 0)) hΛ image (h · |>.lat.fg) fun i => fg_act (h i).lat.fg).resize_small
    (.un hι.card_bd) fun i => (h i).corank_le

derive_poly flagBound flagCount

omit [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] in
private theorem poly_outside (h0 : Poly Γ fun i => (0 : ι i → ℚ)) (hA : Poly Γ A) (hB : Poly Γ B)
    (h : ∀ i, (B i).FG) : Poly Γ fun i => outside (A i) (B i) := by
  classical
  exact (hA.zgen_list.list_find? (Poly.zmem .var hB.weaken fun _ => h _).not.decide).option_getD h0

omit [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enc.Injective (ι i)] in
@[poly] theorem poly_nth (hι : PolyEnum Γ ι) (hl : Poly Γ l) (hn : Poly Γ n) : Poly Γ fun i => nth (l i) (n i) :=
  hl.list_getD hn (Poly.pi_zero hι (.const 0)).zbot

theorem poly_flagLink (hι : PolyEnum Γ ι) (hι' : PolyEnum Γ ι') (hl : Poly Γ l) (hl' : Poly Γ l') (hn : Poly Γ n)
    (h : ∀ i, IsPi (S i) (Λ i) (π i) (e i)) (h' : ∀ i, IsPi (S' i) (Λ' i) (π' i) (e i))
    (same : ∀ i, corank (Λ i) (π i) = corank (Λ' i) (π' i)) (flag : ∀ i, IsFlag (Λ i) (π i) (l i))
    (flag' : ∀ i, IsFlag (Λ' i) (π' i) (l' i)) (lt : ∀ i, n i < corank (Λ i) (π i)) :
    Poly Γ fun i => flagLink (l i) (l' i) (n i) := by
  have fg i := (flag i).fg (h i).lat.fg
  have fg' i := (flag' i).fg (h' i).lat.fg
  refine Poly.congr ?_ fun i => (flagLink_eq (h i) (h' i) (same i) (flag i) (flag' i) (lt i)).symm
  have zero := Poly.pi_zero (hι.sum hι') (.const (0 : ℚ))
  have next := poly_nth hι hl (hn.nat_add (.const 1))
  have next' := poly_nth hι' hl' (hn.nat_add (.const 1))
  have x := poly_outside (.pi_zero hι (.const 0)) (poly_nth hι hl hn) next fun i => fg_nth (fg i) _
  have x' := poly_outside (.pi_zero hι' (.const 0)) (poly_nth hι' hl' hn) next' fun i => fg_nth (fg' i) _
  exact Poly.zsup (poly_osum hι hι' next next' (fun i => fg_nth (fg i) _) fun i => fg_nth (fg' i) _)
    ((zero.zspan_list ((x.fun_sum_elim x').cons .nil)).congr fun _ => by simp)
    (fun i => fg_osum (fg_nth (fg i) _) (fg_nth (fg' i) _)) fun _ => Submodule.fg_span_singleton _

omit [∀ i, DecidableEq (ι i)] in
theorem poly_residueLink {T : ∀ i, Matrix (ι' i) (ι i) ℚ} (hι : PolyEnum Γ ι) (hL : Poly Γ fun i => osum (Λ i) (Λ' i))
    (hΛ' : Poly Γ Λ') (hπ' : Poly Γ π') (hT : Poly Γ T) (h : ∀ i, (Λ i).FG)
    (h' : ∀ i, IsPi (S' i) (Λ' i) (π' i) (e i)) : Poly Γ fun i => residueLink (Λ i) (Λ' i) (π' i) (T i) := by
  have image := poly_act_pi hΛ' hπ' h'
  refine image.share ?_
  keep image
  have hι' := hπ'.enum_of_matrix
  exact Poly.zinf_comap hL image
    (.mulVec (.const 1) (hT.fromCols (B := fun _ => -1) (by poly)).weaken .var)
    (fun i => fg_osum (h i) (h' i).lat.fg) fun i => fg_act (h' i).lat.fg

omit [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enc.Injective (ι i)] in
@[poly 1100] theorem poly_diag {X X' : ∀ i, Matrix (ι i) (ι i) ℚ} (hX : Poly Γ X) (hX' : Poly Γ X') :
    Poly Γ fun i => diag (X i) (X' i) := hX.fromBlocks (poly_zero_like hX) (poly_zero_like hX) hX'

section
variable (hΛ : Poly Γ Λ) (hπ : Poly Γ π) (hΛ' : Poly Γ Λ') (hπ' : Poly Γ π')
  (hD : Poly Γ fun i => diag (π i) (π' i))
include hπ hπ' hD

omit [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] in
theorem poly_omegaList : Poly Γ fun i => omegaList (π i) (π' i) := by
  have bits : Small Γ (fun _ => ℚ) fun _ x => x = 0 ∨ x = 1 := .of_le (.const 8) (by rintro _ _ (rfl | rfl) <;> decide)
  have left : Poly Γ fun i => diag (1 : Matrix (ι i) (ι i) ℚ) (0 : Matrix (ι' i) (ι' i) ℚ) :=
    .resize_shape (by poly) hD bits (by rintro i (j | j) (k | k) <;> simp [one_apply, em']) (.cells hD)
  have right : Poly Γ fun i => diag (0 : Matrix (ι i) (ι i) ℚ) (1 : Matrix (ι' i) (ι' i) ℚ) :=
    .resize_shape (by poly) hD bits (by rintro i (j | j) (k | k) <;> simp [one_apply, em']) (.cells hD)
  exact (hD.cons .nil).cons ((left.cons (right.cons .nil)).cons .nil)

variable (h : ∀ i, (Λ i).IsLattice ℚ) (h' : ∀ i, (Λ' i).IsLattice ℚ)
include hΛ hΛ' h h'

private theorem small_near_ring (hn : PBd Γ n) :
    Small Γ (fun i => Submodule ℤ (Matrix (ι i ⊕ ι' i) (ι i ⊕ ι' i) ℚ)) fun i X =>
      ZNear (n i) X (ring (Λ i) (π i) (Λ' i) (π' i)) := by
  have hL := poly_sum hπ hπ' hD hΛ hΛ' h h'
  have l (i) : (osum (Λ i) (Λ' i)).IsLattice ℚ := have := h i; have := h' i; isLattice_osum
  simp only [ring, ← endStr_omegaList]
  exact Pair.small_near_ring (poly_zero_like hD) hL hL (poly_omegaList hπ hπ' hD) l l hn

/-- The ring, from `L`, with its true size. -/
theorem poly_ring_of (hL : Poly Γ fun i => osum (Λ i) (Λ' i)) (hΩ : Poly Γ fun i => omegaList (π i) (π' i)) :
    Poly Γ fun i => ring (Λ i) (π i) (Λ' i) (π' i) := by
  have l (i) : (osum (Λ i) (Λ' i)).IsLattice ℚ := have := h i; have := h' i; isLattice_osum
  refine .resize_small (hL.share ?_) (small_near_ring hΛ hπ hΛ' hπ' hD h h' (.const 0)) fun _ => .refl
  keep hL
  simp only [ring, ← endStr_omegaList]
  exact poly_rr (poly_zero_like hD) hL hL hΩ l l

end

/-- The output of Step 1 consists of blocks of elements of the group. -/
theorem ht_components {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {Λ}
    {H : Subgroup (GL (ι ⊕ ι') ℚ)} {b : ℕ} (ht : ∀ u ∈ H, Ht b u.1) {g o} (hg : AllIn g (H : Set (GL (ι ⊕ ι') ℚ)))
    (ho : ∀ x ∈ o, x ∈ g) : (∀ φ ∈ (components Λ g o).1, Ht b φ) ∧ (components Λ g o).2.length ≤ 2 * g.length ∧
      ∀ α ∈ (components Λ g o).2, Ht b α := by
  have block {u} (hu : u ∈ H) : Ht b u.1.toBlocks₁₁ := (ht u hu).sub fun _ _ => ⟨_, _, rfl⟩
  obtain _ | g₁ := o <;> rw [components]
  · exact ⟨nofun, by simp; omega, List.forall_mem_map.2 fun x hx => have ⟨_, hu, e⟩ := hg x hx; e ▸ block hu⟩
  obtain ⟨u₁, h₁, rfl⟩ := hg g₁ (ho _ rfl)
  refine ⟨by rintro _ ⟨⟩; exact (ht u₁ h₁).sub fun _ _ => ⟨_, _, rfl⟩, ?_,
    List.forall_mem_map.2 (List.forall_mem_flatMap.2 fun x hx => ?_)⟩
  · simp [List.length_flatMap, apply_ite List.length, mul_comm]
  · obtain ⟨u, hu, rfl⟩ := hg x hx
    rw [← Matrix.coe_units_inv]
    split <;> simp only [List.forall_mem_cons]
    exacts [⟨block hu, block (mul_mem (mul_mem h₁ hu) (inv_mem h₁)), nofun⟩,
      ⟨block (mul_mem hu (inv_mem h₁)), block (mul_mem h₁ hu), nofun⟩]

section
variable {g : ∀ i, List (Matrix (ι i ⊕ ι' i) (ι i ⊕ ι' i) ℚ)} (hι : PolyEnum Γ ι) (hι' : PolyEnum Γ ι') (hg : Poly Γ g)
include hι hg

omit [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (ι' i)] in
open Classical in
theorem poly_swap (block : ∀ i, ∀ x ∈ g i, Swaps (Λ i) (Λ' i) x ↔ x.toBlocks₁₁ = 0) :
    Poly Γ fun i => (g i).find? (Swaps (Λ i) (Λ' i) ·) :=
  have found : Poly Γ fun i => (g i).find? (·.toBlocks₁₁ = 0) := by poly
  found.congr fun i => List.find?_congr fun x hx => decide_eq_decide.2 (block i x hx).symm

variable (block : ∀ i, ∀ x ∈ g i, Keeps (Λ i) x ↔ x.toBlocks₁₁ ≠ 0)
include hι' block

/-- The inverse of `g₁` is formed once for all members of the list. -/
private theorem poly_products {g₁ : ∀ i, Matrix (ι i ⊕ ι' i) (ι i ⊕ ι' i) ℚ} (hg₁ : Poly Γ g₁) :
    Poly Γ fun i => components (Λ i) (g i) (some (g₁ i)) := by
  have inverse : Poly Γ fun i => (g₁ i)⁻¹ := by poly
  have output : Poly Γ fun i => (some (g₁ i).toBlocks₂₁, ((g i).flatMap fun x =>
      if x.toBlocks₁₁ = 0 then [x * (g₁ i)⁻¹, g₁ i * x] else [x, g₁ i * x * (g₁ i)⁻¹]).map toBlocks₁₁) := by poly
  exact output.congr fun i =>
    Prod.ext rfl (congrArg (List.map _) (List.flatMap_congr fun x hx => by simp [block i x hx]))

theorem poly_components {o : ∀ i, Option (Matrix (ι i ⊕ ι' i) (ι i ⊕ ι' i) ℚ)} (ho : Poly Γ o) :
    Poly Γ fun i => components (Λ i) (g i) (o i) :=
  ho.optionSplit (F := fun i => components (Λ i) (g i)) (by poly [components])
    (poly_products hι.weaken hι'.weaken hg.weaken (fun _ => block _) .var)

end

/-! ## Flags -/

private derive_poly pick given fixed b

section
omit [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]

private theorem poly_layerBasis (h0 : Poly Γ fun i => (0 : ι i → ℚ)) (hA : Poly Γ A) (hB : Poly Γ B)
    (h : ∀ i, (B i).FG) : Poly Γ fun i => layerBasis (A i) (B i) := by
  classical
  have hl : Poly Γ fun i => List.ofFn (zBasis (A i)) := hA.zgen_list
  unfold layerBasis
  refine hl.foldr .nil (.ite' (Poly.zmem Poly.var.fst (Poly.zsup hB.weaken (by poly)
    (fun _ => h _) fun _ => Submodule.fg_span (List.finite_toSet _))
    fun _ => (h _).sup (Submodule.fg_span (List.finite_toSet _))) Poly.var.snd (by poly))
    ((Small.sublist hl).mono ?_)
  rintro i _ ⟨u, v, e, rfl⟩
  exact (greedy_sublist _ v).trans (e ▸ List.sublist_append_right u v)

private theorem poly_hyper (h0 : Poly Γ fun i => (0 : ι i → ℚ)) (basis : Poly Γ fun i => layerBasis (A i) (B i))
    (hB : Poly Γ B) (hc : Poly Γ c) (h : ∀ i, (B i).FG) : Poly Γ fun i => hyper (A i) (B i) (c i) :=
  Poly.zsup hB (h0.zspan_list (by poly [pick.poly])) h fun _ => Submodule.fg_span (List.finite_toSet _)

private theorem poly_flagStep {x : ∀ i, Submodule ℤ (ι i → ℚ) × ℕ} (h0 : Poly Γ fun i => (0 : ι i → ℚ))
    (hB : Poly Γ B) (hx : Poly Γ x) (h : ∀ i, (B i).FG) : Poly Γ fun i => flagStep (B i) (x i) := by
  have basis := poly_layerBasis h0 hx.fst hB h
  refine basis.share ?_
  keep basis
  have radix : Poly Γ fun i => 2 ^ (layerBasis (x i).1 (B i)).length - 1 := by poly
  exact (poly_hyper h0 basis hB (by poly) h).mk (hx.snd.nat_div radix)

end

/-- The flag with the number `c`, from `π Λ` and `u`. -/
theorem poly_flagOf_of (hι : PolyEnum Γ ι) (hΛ : Poly Γ Λ)
    (hB : Poly Γ fun i => act (π i) (Λ i)) (hu : PolyU Γ fun i => corank (Λ i) (π i)) (hc : Poly Γ c)
    (h : ∀ i, IsPi (S i) (Λ i) (π i) (e i))
    (small : Small Γ (fun i => Submodule ℤ (ι i → ℚ)) fun i X => ZNear 1 X (Λ i)) :
    Poly Γ fun i => flagOf (Λ i) (π i) (c i) := by
  have fg i := (h i).lat.fg
  have fB i : (act (π i) (Λ i)).FG := (fg i).map _
  have h0 := Poly.pi_zero hι (.const (0 : ℚ))
  have inv (i k) : (act (π i) (Λ i) ≤ ((flagStep (act (π i) (Λ i)))^[k] (Λ i, c i)).1 ∧
      ((flagStep (act (π i) (Λ i)))^[k] (Λ i, c i)).1 ≤ Λ i) ∧ ((flagStep (act (π i) (Λ i)))^[k] (Λ i, c i)).2 ≤
        c i := by
    induction k with
    | zero => exact ⟨⟨(h i).act_le, le_rfl⟩, le_rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨⟨le_sup_left, (hyper_le ((fg i).of_le ih.1.2) ih.1.1).trans ih.1.2⟩, (Nat.div_le_self ..).trans ih.2⟩
  refine (Poly.list_iterate (f := fun i => flagStep (act (π i) (Λ i))) hu.un_succ (hΛ.mk hc)
    (poly_flagStep h0.weaken hB.weaken .var fun _ => fB _) ?_).list_map Poly.var.fst
  exact (small.prod (.nat_le hc)).mono fun i _ ⟨k, _, e⟩ =>
    e ▸ ⟨.of_two_le ((h i).two_le.trans (inv i k).1.1) (inv i k).1.2, (inv i k).2⟩

theorem poly_flagOf (hΛ : Poly Γ Λ) (hπ : Poly Γ π) (hc : Poly Γ c) (h : ∀ i, IsPi (S i) (Λ i) (π i) (e i))
    (small : Small Γ (fun i => Submodule ℤ (ι i → ℚ)) fun i X => ZNear 1 X (Λ i)) :
    Poly Γ fun i => flagOf (Λ i) (π i) (c i) := by
  have image := poly_act_pi hΛ hπ h
  exact poly_flagOf_of hπ.enum_of_matrix hΛ image (un_corank hπ.enum_of_matrix hΛ image h) hc h small

/-! ## The filtration and the chain -/

private theorem poly_inf_iInf {M M' J : Γ.ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, ZGen (M i)]
    [∀ i, LawfulZGen (M i)] [∀ i, Enc (M i)] [PZ M]
    [∀ i, AddCommGroup (M' i)] [∀ i, Module ℚ (M' i)] [∀ i, QCoord (M' i)] [∀ i, Enc (M' i)] [PCoord M']
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enc.Injective (J i)]
    {r : ∀ i, Submodule ℤ (M i)} {Z : ∀ i, J i → Submodule ℤ (M' i)} {f : ∀ i, J i → M i →ₗ[ℤ] M' i}
    (zero : Poly Γ fun i => (0 : M i)) (h0 : Poly Γ fun i => (0 : M' i)) (hJ : PolyEnum Γ J) (hr : Poly Γ r)
    (hZ : Poly Γ Z) (hf : Poly (Γ.all M) fun p k => f p.1 k p.2.1)
    (h : ∀ i, (r i).FG) (h' : ∀ i k, (Z i k).FG) : Poly Γ fun i => r i ⊓ ⨅ k, (Z i k).comap (f i k) := by
  have zeros : Poly Γ fun i => (0 : J i → M' i) := .pi_zero hJ h0
  have := PCoord.comap (V := M') fun p : (Γ.all J).ι => p.1
  refine (Poly.zinf_comap (f := fun i => .pi (f i)) hr (.ziSup
    (Z := fun i k => (Z i k).map (.single ℤ (fun _ => M' i) k)) zeros (hZ.share fun table => .lam hJ.weaken
      (.zmap zeros.weaken⁺ (table.weaken.app .var) (.pi_single hJ.weaken⁺ (.weaken .var) .var h0.weaken⁺)
        fun _ => h' _ _)) fun _ _ => (h' _ _).map _) hf h
    fun i => Submodule.fg_iSup _ fun _ => (h' _ _).map _).congr fun i => ?_
  rw [Submodule.iSup_map_single]
  exact congrArg _ (Submodule.ext fun _ => by simp [Submodule.mem_pi])

omit [∀ i, DecidableEq (ι i)] in
private theorem poly_inf_nn {r : ∀ i, Submodule ℤ (Matrix (ι i) (ι i) ℚ)}
    (zero : Poly Γ fun i => (0 : Matrix (ι i) (ι i) ℚ)) (hr : Poly Γ r) (hA : Poly Γ A)
    (hB : Poly Γ B) (h : ∀ i, (r i).FG) (hA' : ∀ i, (A i).FG) (hB' : ∀ i, (B i).FG) :
    Poly Γ fun i => r i ⊓ nn (A i) (B i) := by
  have hι := zero.enum_of_matrix
  have h0 := Poly.pi_zero hι (.const (0 : ℚ))
  have hn := Poly.enum_zrank hA
  refine (poly_inf_iInf (Z := fun i => Function.const _ (B i))
    (f := fun i k => ((mulVecBilin ℚ ℚ).flip (zgen (A i) k)).restrictScalars ℤ) zero h0 hn hr (.fun_const hn hB)
      ((Poly.zgen hA).weaken.fun_map (φ := fun p : (Γ.all fun i => Matrix (ι i) (ι i) ℚ).ι => (p.2.1 *ᵥ ·))
      (.mulVec (.const 1) (.weaken .var) .var)) h fun i _ => hB' i).congr fun i =>
        congrArg _ (Submodule.ext fun X => ?_)
  rw [mem_nn_iff_act, act, map_eq_span_zgen (hA' i), Submodule.span_le, Set.range_subset_iff, Submodule.mem_iInf]
  rfl

private theorem Setting.fg {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] {S Λ π S' Λ' π' e s}
    {V : ℕ → Submodule ℤ (ι → ℚ)} {V' : ℕ → Submodule ℤ (ι' → ℚ)} (h : Setting S Λ π S' Λ' π' e s V V') {G}
    (eG : ∀ k < s, ∃ θ : Layer (V k) (V (k + 1)) ≃+ Layer (V' k) (V' (k + 1)), G k = link θ) :
    (∀ k < s, (V k).FG ∧ (V' k).FG ∧ (G k).FG) ∧ ∀ n, (filt π π' s V V' G n).FG := by
  choose θ eG using eG
  have := h.left.lat
  have := h.right.lat
  have fg (n) : (filt π π' s V V' G n).FG := (isLattice_osum (A := Λ) (A' := Λ')).fg.of_le (h.filt_le θ eG n)
  exact ⟨fun k hk => ⟨h.left.lat.fg.of_le (h.seq.le hk.le), h.right.lat.fg.of_le (h.seq'.le hk.le),
    filt_odd (G := G) hk ▸ fg _⟩, fg⟩

/-- `F_(i+2s) = π_L F_i` -/
theorem filt_eq_act {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] {π : Matrix ι ι ℚ}
    {π' : Matrix ι' ι' ℚ} {s V V' G} (hs : 1 ≤ s) (n : ℕ) : filt π π' s V V' G n =
      act (diag π π' ^ (n / (2 * s))) (nth ((List.range (2 * s)).map (filt π π' s V V' G)) (n % (2 * s))) := by
  have lt : n % (2 * s) < 2 * s := Nat.mod_lt _ (by omega)
  rw [nth, List.getD_map_range _ lt]
  simp [filt, Nat.div_eq_of_lt lt]

/-- The powers `D^t` and `D^(t+1)`, `t = ⌊2^j / 2s⌋`, of `D = π_L` that the term `𝔮_j` of the chain reads. -/
@[expose] def turns {κ : Type} [Fintype κ] [DecidableEq κ] (D : Matrix κ κ ℚ) (s e : ℕ) :
    List (Matrix κ κ ℚ × Matrix κ κ ℚ) :=
  (List.range (Nat.clog 2 (2 * s * e) + 1)).map fun j => (D ^ (2 ^ j / (2 * s)), D ^ (2 ^ j / (2 * s)) * D)

private theorem two_pow_le {s e j : ℕ} (hs : 1 ≤ s) (he : 1 ≤ e) (hj : j ∈ List.range (Nat.clog 2 (2 * s * e) + 1)) :
    2 ^ j ≤ 4 * s * e :=
  (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 (List.mem_range.1 hj))).trans (two_pow_clog_lt hs he).le

private theorem un_depth (hs : PolyU Γ s) (he : PolyU Γ e) : PolyU Γ fun i => Nat.clog 2 (2 * s i * e i) :=
  .resize_small (by poly) (.un (((PBd.const 2).mul hs.bd).mul he.bd).lg) fun _ =>
    Nat.clog_le_of_le_pow (Nat.lt_size_self _).le

theorem poly_turns {D : ∀ i, Matrix (ι i) (ι i) ℚ} (hD : Poly Γ D) (hs : PolyU Γ s) (he : PolyU Γ e)
    (pos : ∀ i, 1 ≤ s i ∧ 1 ≤ e i) : Poly Γ fun i => turns (D i) (s i) (e i) := by
  let Δ := Γ.ext (fun _ => ℕ) fun i j => j ∈ List.range (Nat.clog 2 (2 * s i * e i) + 1)
  have le (p : Δ.ι) : 2 ^ p.2.1 ≤ 4 * s p.1 * e p.1 := two_pow_le (pos _).1 (pos _).2 p.2.2
  have pow : PolyU Δ fun p => 2 ^ p.2.1 := .of_le (by poly) (by poly) le
  have exponent : PolyU Δ fun p => 2 ^ p.2.1 / (2 * s p.1) :=
    (Poly.un_div pow (by poly)).resize_small (.un ((PBd.const 2).mul he.bd).weaken) fun p =>
      Nat.div_le_of_le_mul ((le p).trans_eq (by ring))
  exact (un_depth hs he).un_succ.list_range.list_map ((Poly.matrix_pow (.const 1) hD.weaken exponent).share fun low =>
    low.mk ((Poly.const 1).matrix_mul hD.enum_of_matrix.weaken⁺ low hD.weaken⁺))

variable (hΛ : Poly Γ Λ) (hπ : Poly Γ π) (hΛ' : Poly Γ Λ') (hπ' : Poly Γ π')
  (hD : Poly Γ fun i => diag (π i) (π' i)) (hs : PolyU Γ s)
  (h : ∀ i, Setting (S i) (Λ i) (π i) (S' i) (Λ' i) (π' i) (e i) (s i) (V i) (V' i))
  (eG : ∀ i, ∀ k < s i, ∃ θ : Layer (V i k) (V i (k + 1)) ≃+ Layer (V' i k) (V' i (k + 1)), G i k = link θ)
include hΛ hπ hΛ' hπ' hD h

private theorem small_near_sum {k : Γ.ι → ℕ} (hk : PBd Γ k) :
    Small Γ (fun i => Submodule ℤ (ι i ⊕ ι' i → ℚ)) fun i X => ZNear (k i) X (osum (Λ i) (Λ' i)) :=
  small_near hD.enum_of_matrix (poly_sum hπ hπ' hD hΛ hΛ' (h · |>.left.lat) (h · |>.right.lat))
    (fun i => have := (h i).left.lat; have := (h i).right.lat; isLattice_osum) hk

include hs eG

/-- `F_0, …, F_(2s-1)` lie between `2 L` and `L`. -/
theorem resize_period (list : Poly Γ fun i => (List.range (2 * s i)).map (filt (π i) (π' i) (s i) (V i) (V' i) (G i))) :
    Poly Γ fun i => (List.range (2 * s i)).map (filt (π i) (π' i) (s i) (V i) (V' i) (G i)) := by
  choose θ eθ using id eG
  refine list.resize_small ((small_near_sum hΛ hπ hΛ' hπ' hD h (.const 1)).list ((PBd.const 2).mul hs.bd))
    fun i => ⟨by simp, List.forall_mem_map.2 fun n hn => (h i).near_filt (θ i) (eθ i) ?_⟩
  simpa using (List.mem_range.1 hn).le

/-- `F_0, …, F_(2s-1)` from the `V_i`, `V'_i` and `G_i`. -/
theorem poly_period (hV : Poly (Γ.ext (fun _ => ℕ) fun i k => k < s i) fun p => V p.1 p.2.1)
    (hV' : Poly (Γ.ext (fun _ => ℕ) fun i k => k < s i) fun p => V' p.1 p.2.1)
    (hG : Poly (Γ.ext (fun _ => ℕ) fun i k => k < s i) fun p => G p.1 p.2.1) :
    Poly Γ fun i => (List.range (2 * s i)).map (filt (π i) (π' i) (s i) (V i) (V' i) (G i)) := by
  have twice : PolyU Γ fun i => 2 * s i := by poly
  let Δ := Γ.ext (fun _ => ℕ) fun i n => n ∈ List.range (2 * s i)
  have lt (p : Δ.ι) : p.2.1 / 2 < s p.1 := Nat.div_lt_of_lt_mul (List.mem_range.1 p.2.2)
  have fg (p : Δ.ι) := ((h p.1).fg (eG p.1)).1 _ (lt p)
  have index : Poly Δ fun p => p.2.1 := .var
  have half := index.nat_div (.const 2)
  have below : Δ.Le Γ (·.1) := Ctx.Le.refl.ext
  have left := hV.feed (f := V) below half lt
  have right := hV'.feed (f := V') below half lt
  have even := poly_osum hπ.enum_of_matrix.weaken hπ'.enum_of_matrix.weaken left right (fg · |>.1) (fg · |>.2.1)
  have term : Poly Δ fun p => filt (π p.1) (π' p.1) (s p.1) (V p.1) (V' p.1) (G p.1) p.2.1 :=
    (Poly.ite' ((index.nat_mod (.const 2)).eq (.const 0)) even (hG.feed (f := G) below half lt)).congr fun p => by
      have := List.mem_range.1 p.2.2
      simp [filt, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]
  exact resize_period hΛ hπ hΛ' hπ' hD hs h eG (twice.list_range.list_map term)

variable (hF : Poly Γ fun i => (List.range (2 * s i)).map (filt (π i) (π' i) (s i) (V i) (V' i) (G i)))
include hF

/-- `F_n` from the power of `π_L`; for `n ≤ 2 s k` it lies between `2^k L` and `L`. -/
private theorem poly_filt {k : Γ.ι → ℕ} (hn : PolyU Γ n) (power : Poly Γ fun i => diag (π i) (π' i) ^ (n i / (2 * s i)))
    (hk : PBd Γ k) (le : ∀ i, n i ≤ 2 * s i * k i) :
    Poly Γ fun i => filt (π i) (π' i) (s i) (V i) (V' i) (G i) (n i) := by
  choose θ eθ using id eG
  have first := poly_nth hD.enum_of_matrix hF (by poly : Poly Γ fun i => n i % (2 * s i))
  have turned := poly_act power first fun i =>
    fg_nth (List.forall_mem_map.2 fun j _ => ((h i).fg (eG i)).2 j) _
  exact (turned.congr fun i => (filt_eq_act (h i).one_le _).symm).resize_small
    (small_near_sum hΛ hπ hΛ' hπ' hD h hk) fun i => (h i).near_filt (θ i) (eθ i) (le i)

/-- `F_0, …, F_(4s-1)`, which several terms of the chain read. -/
private theorem poly_twoPeriods :
    Poly Γ fun i => (List.range (4 * s i)).map (filt (π i) (π' i) (s i) (V i) (V' i) (G i)) := by
  let Δ := Γ.ext (fun _ => ℕ) fun i n => n ∈ List.range (2 * s i)
  have lt (p : Δ.ι) : p.2.1 < 2 * s p.1 := List.mem_range.1 p.2.2
  have le (p : Δ.ι) : 2 * s p.1 + p.2.1 ≤ 2 * s p.1 * 2 :=
    (Nat.add_le_add_left (lt p).le _).trans_eq (mul_two _).symm
  have twice : PolyU Γ fun i => 2 * s i := by poly
  have index : PolyU Δ fun p => 2 * s p.1 + p.2.1 :=
    .of_le (twice.toPoly.weaken.nat_add .var) (twice.un_mul (.un_const 2)).weaken le
  have turn (p : Δ.ι) : (2 * s p.1 + p.2.1) / (2 * s p.1) = 1 := by
    rw [Nat.add_div_left _ (Nat.zero_lt_of_lt (lt p)), Nat.div_eq_of_lt (lt p)]
  have next := poly_filt (Γ := Δ) (V := fun p => V p.1) (V' := fun p => V' p.1) (G := fun p => G p.1) hΛ.weaken
    hπ.weaken hΛ'.weaken hπ'.weaken hD.weaken hs.weaken (fun p => h p.1) (fun p => eG p.1) hF.weaken index
    (hD.weaken.congr fun p => by rw [turn, pow_one]) (.const 2) le
  have second : Poly Γ fun i => (List.range (2 * s i)).map
      fun n => filt (π i) (π' i) (s i) (V i) (V' i) (G i) (2 * s i + n) := twice.list_range.list_map next
  refine (hF.list_append second).congr fun i => ?_
  rw [show 4 * s i = 2 * s i + 2 * s i by ring, List.range_add, List.map_append, List.map_map]
  rfl

variable (hr : Poly Γ fun i => ring (Λ i) (π i) (Λ' i) (π' i))
include hr

/-- `𝔭_a` for `a ≤ 2 s k` lies between `2^(k+1) 𝔯` and `𝔯`. -/
private theorem poly_shift
    (table : Poly Γ fun i => (List.range (4 * s i)).map (filt (π i) (π' i) (s i) (V i) (V' i) (G i)))
    {k : Γ.ι → ℕ} (ha : PolyU Γ a) (hk : PBd Γ k) (le : ∀ i, a i ≤ 2 * s i * k i)
    (low : Poly Γ fun i => diag (π i) (π' i) ^ (a i / (2 * s i)))
    (high : Poly Γ fun i => diag (π i) (π' i) ^ (a i / (2 * s i)) * diag (π i) (π' i)) :
    Poly Γ fun i => shift (ring (Λ i) (π i) (Λ' i) (π' i)) (filt (π i) (π' i) (s i) (V i) (V' i) (G i)) (a i) := by
  choose θ eθ using id eG
  have twice : PolyU Γ fun i => 2 * s i := by poly
  have h0 := poly_zero_like hD
  have small := small_near_ring hΛ hπ hΛ' hπ' hD (h · |>.left.lat) (h · |>.right.lat) (hk.add (.const 1))
  have fr (i) : (ring (Λ i) (π i) (Λ' i) (π' i)).FG :=
    have := (h i).nonempty; ((h i).left.isPair (h i).right).1.fg_rr
  have within (i) (j : Fin (2 * s i)) : j + a i ≤ 2 * s i * (k i + 1) :=
    (add_le_add j.2.le (le i)).trans_eq (by ring)
  let Δ := Γ.all fun i => Fin (2 * s i)
  have hj : PolyU Δ fun p => p.2.1.1 := .un_fin_val .var twice.bd.weaken
  have power : Poly Δ fun p => diag (π p.1) (π' p.1) ^ ((p.2.1 + a p.1) / (2 * s p.1)) := by
    have length : Poly Δ fun p => 2 * s p.1 := twice.toPoly.weaken
    have carry := length.nat_le ((hj.toPoly.nat_mod length).nat_add (ha.toPoly.weaken.nat_mod length))
    refine (Poly.ite' carry high.weaken low.weaken).congr fun p => ?_
    rw [Nat.add_div p.2.1.pos, Nat.div_eq_of_lt p.2.1.2, zero_add]
    split_ifs
    exacts [(pow_succ ..).symm, rfl]
  have listed : Poly Δ fun p => filt (π p.1) (π' p.1) (s p.1) (V p.1) (V' p.1) (G p.1) p.2.1 :=
    (poly_nth hD.enum_of_matrix.weaken hF.weaken hj.toPoly).congr fun p => List.getD_map_range _ p.2.1.2 _
  have turned := poly_filt (Γ := Δ) (V := fun p => V p.1) (V' := fun p => V' p.1) (G := fun p => G p.1) hΛ.weaken
    hπ.weaken hΛ'.weaken hπ'.weaken hD.weaken hs.weaken (fun p => h p.1) (fun p => eG p.1) hF.weaken
    (hj.un_add ha.weaken) power (hk.add (.const 1)).weaken fun p => within _ p.2.1
  have index := (hj.un_add ha.weaken).toPoly
  have shifted : Poly Δ fun p => filt (π p.1) (π' p.1) (s p.1) (V p.1) (V' p.1) (G p.1) (p.2.1 + a p.1) :=
    (Poly.ite' (index.nat_lt (by poly : Poly Δ fun p => 4 * s p.1))
      (poly_nth hD.enum_of_matrix.weaken table.weaken index) turned).congr fun p => by
        split_ifs with lt
        exacts [List.getD_map_range _ lt _, rfl]
  have fg (p : Δ.ι) := ((h p.1).fg (eG p.1)).2
  have lowers := (poly_inf_nn h0.weaken hr.weaken listed shifted (fun _ => fr _) (fg · _) (fg · _)).resize_small
    small.weaken fun p => .of_two_pow_le ((h _).two_pow_le_inf_nn (θ _) (eθ _) (within _ p.2.1)) inf_le_left
  have family : Poly Γ fun i (k : Fin (2 * s i)) => ring (Λ i) (π i) (Λ' i) (π' i) ⊓
      nn (filt (π i) (π' i) (s i) (V i) (V' i) (G i) k) (filt (π i) (π' i) (s i) (V i) (V' i) (G i) (k + a i)) :=
    .lam (.fin twice) lowers
  refine ((poly_inf_iInf (f := fun _ _ => .id) h0 h0 (.fin twice) hr family (by poly) fr
    fun i _ => (fr i).of_le inf_le_left).resize_small small fun i =>
      .of_two_pow_le (le_inf (Submodule.smul_le_self_of_tower ..)
      (le_iInf fun j => (h i).two_pow_le_inf_nn (θ i) (eθ i) (within i j))) inf_le_left).congr fun i => ?_
  rw [(h i).shift_eq]
  exact Submodule.ext fun _ => by simp +contextual [forall_and]

/-- The chain `𝔮_0, …, 𝔮_(j₀)`. -/
theorem poly_chain (he : PolyU Γ e) (powers : Poly Γ fun i => turns (diag (π i) (π' i)) (s i) (e i)) :
    Poly Γ fun i => (List.range (Nat.clog 2 (2 * s i * e i) + 1)).map
    (chain (ring (Λ i) (π i) (Λ' i) (π' i)) (filt (π i) (π' i) (s i) (V i) (V' i) (G i))) := by
  have fg (i) : (ring (Λ i) (π i) (Λ' i) (π' i)).FG :=
    have := (h i).nonempty; ((h i).left.isPair (h i).right).1.fg_rr
  have h0 := poly_zero_like hD
  have small := small_near_ring hΛ hπ hΛ' hπ' hD (h · |>.left.lat) (h · |>.right.lat) (.const 1)
  have two := (Poly.zsmul hr ((Poly.const (2 : ℤ)).z_smul .var) fg).resize_small small
    fun _ => .of_two_le le_rfl (Submodule.smul_le_self_of_tower ..)
  have table := poly_twoPeriods hΛ hπ hΛ' hπ' hD hs h eG hF
  let Δ := Γ.ext (fun _ => ℕ) fun i j => j ∈ List.range (Nat.clog 2 (2 * s i * e i) + 1)
  have pow_le (p : Δ.ι) : 2 ^ p.2.1 ≤ 4 * s p.1 * e p.1 := two_pow_le (h _).one_le (h _).left.one_le p.2.2
  have pair := (powers.weaken.list_getD (Γ := Δ) .var (hD.mk hD).weaken).congr
    fun p => List.getD_map_range _ (List.mem_range.1 p.2.2) _
  have pow : PolyU Δ fun p => 2 ^ p.2.1 := .of_le (by poly) (by poly) pow_le
  have shift := poly_shift (Γ := Δ) (V := fun p => V p.1) (V' := fun p => V' p.1) (G := fun p => G p.1) hΛ.weaken
    hπ.weaken hΛ'.weaken hπ'.weaken hD.weaken hs.weaken (fun p => h p.1) (fun p => eG p.1) hF.weaken hr.weaken
    table.weaken pow (k := fun p => 2 * e p.1) (by poly) (fun p => (pow_le p).trans_eq (by ring)) pair.fst pair.snd
  have depth := un_depth hs he
  have near i j : ZNear 1 (chain _ (filt (π i) (π' i) (s i) (V i) (V' i) (G i)) j) (ring (Λ i) (π i) (Λ' i) (π' i)) :=
    .of_two_le le_sup_right (sup_le inf_le_left (Submodule.smul_le_self_of_tower ..))
  exact .resize_small (.list_map depth.un_succ.list_range (Poly.zsup shift two.weaken
    (fun p => (fg _).of_le inf_le_left) fun p => fg_zsmul (fg _))) (small.list depth.un_succ.bd) fun i =>
      ⟨by simp, List.forall_mem_map.2 fun j _ => near i j⟩

end QL.Exchange
