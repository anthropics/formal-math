/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Heap.Collect
public import QL.Data.Index.List
import QL.Data.Basic.Prefix
import QL.Poly.Tactic.Enc.Derive
public import QL.Tree.Heap.Spell

/-! # Heaps as data: the operations take polynomial time -/

public section

namespace QL

open QL.BinaryTree Heap

derive_enc Heap.Op

theorem Poly.ops_quote {Γ : Ctx} {a : Γ.ι → BinaryTree} (ha : Poly Γ a) : Poly Γ fun i => (TreeEx.quote (a i)).ops := by
  simp only [TreeEx.ops_quote]
  poly

namespace Packed

variable {Γ : Ctx} {N D n : Γ.ι → ℕ} {z : Γ.ι → Packed} {l : Γ.ι → List Op}

section
variable (hN : PBd Γ N) (hD : PBd Γ D) (digits : ∀ i, (N i).size ≤ D i)
include hD digits

theorem small_nat : Small Γ (fun _ => ℕ) fun i p => p ≤ N i :=
  (Small.nat_size hD).mono fun i _ le => (Nat.size_le_size le).trans (digits i)

include hN

theorem small_cells : Small Γ (fun _ => Heap) fun i h => Ordered h ∧ h.length ≤ N i :=
  (((small_nat hD digits).prod (small_nat hD digits)).list hN).mono fun _ _ h =>
    ⟨h.2, fun x hx => (h.1.le x hx).imp (·.trans h.2) (·.trans h.2)⟩

/-- The addresses have at most `D` digits. -/
theorem small_fits_of_digits : Small Γ (fun _ => Packed) fun i => Fits (N i) :=
  ((small_cells hN hD digits).prod (small_nat hD digits)).mono fun _ _ h => ⟨⟨h.1, h.2.2⟩, h.2.1.trans h.2.2⟩

end

theorem small_fits (hN : PBd Γ N) : Small Γ (fun _ => Packed) fun i => Fits (N i) :=
  small_fits_of_digits hN hN.lg fun _ => le_rfl

derive_poly cell act spellBit moved

section
variable (hD : PBd Γ D) (hz : Poly Γ z) (fits : ∀ i, (z i).Fits (N i)) (digits : ∀ i, (N i).size ≤ D i)
include hD fits digits

private theorem small_spelling (hn : PBd Γ n) :
    Small Γ (fun _ => List ℕ × List Bool) fun i w => ∃ j ≤ n i, w = (spellBit (z i).1)^[j] ([(z i).2], []) :=
  (((small_nat hD digits).list (hn.add (.const 1))).prod (Small.all_bool.list hn)).mono fun i _ ⟨j, hj, e⟩ =>
    have ⟨⟨height, valid⟩, written⟩ := (fits i).spelling j e
    ⟨⟨height.trans (by omega), fun p hp => (valid p hp).trans (fits i).2.2⟩, written.trans hj, fun _ _ => trivial⟩

include hz

theorem poly_unpack (hn : PolyU Γ n) : Poly Γ fun i => unpack (n i) (z i) :=
  (Poly.iterate hn ((hz.snd.cons .nil).mk .nil) (by poly) (small_spelling hD fits digits hn.bd)).snd.val_parse

/-- A short tree is written out. -/
theorem poly_val (short : PBd Γ fun i => (z i).val.size) : Poly Γ fun i => (z i).val := by
  have steps : PBd Γ fun i => (z i).val.prefixCode.length :=
    ((PBd.const 2).mul short).of_le fun i => (Nat.le_succ _).trans (length_prefixCode _).le
  have code : Poly Γ fun i => (([] : List ℕ), (z i).val.prefixCode) :=
    .iterate_rest (f := fun i => spellBit (z i).1) (fun _ w => w.1 = []) steps ((hz.snd.cons .nil).mk .nil)
      (fun i => (fits i).spelt le_rfl) (fun _ => rfl) (fun _ _ h => ite_eq_left h) (by poly) (by poly)
      (small_spelling hD fits digits steps)
  exact code.snd.val_parse.congr fun _ => parse_prefixCode _

end

section
variable (hN : PBd Γ N)
include hN

theorem poly_run (hD : PBd Γ D) (hl : Poly Γ l) (hz : Poly Γ z) (fits : ∀ i, (z i).Fits (N i))
    (digits : ∀ i, (N i + (l i).length).size ≤ D i) : Poly Γ fun i => run (l i) (z i) := by
  have room : PBd Γ fun i => N i + (l i).length := hN.add (.length hl)
  have after : Poly Γ fun i => (l i).foldl (act (z i).2) ((z i).1, []) := by
    refine .foldl_inv (fun i u => Reached (z i).2 (N i) u.length) hl (hz.fst.mk .nil)
      (fun i => (fits i).reached) (fun i u c _ w _ h => by simpa using h.act c)
      (((small_cells room hD digits).prod ((small_nat hD digits).list (.length hl))).mono fun i w ⟨u, hu, h⟩ => ?_)
      (by poly)
    have cells : w.1.length ≤ N i + (l i).length := h.cells.trans (Nat.add_le_add_left hu.length_le _)
    exact ⟨⟨h.ordered, cells⟩, h.height.trans hu.length_le, fun p hp => (h.stack p hp).trans cells⟩
  exact after.fst.mk (after.snd.list_getD (.const 0) (.const 0))

theorem poly_collect (hD : PBd Γ D) (hz : Poly Γ z) (fits : ∀ i, (z i).Fits (N i)) (digits : ∀ i, (N i).size ≤ D i) :
    Poly Γ fun i => (z i).collect := by
  have name := small_nat hD digits
  have marks : Poly Γ fun i => (z i).marks :=
    (Poly.foldl hz.fst (by poly) (by poly [mark]) ((name.prod (name.list ((hN.mul (.const 2)).add (.const 1)))).mono
      fun i _ ⟨u, v, split, e⟩ => have ⟨at_, few, low⟩ := (fits i).marking ⟨v, split.symm⟩ e.symm
        ⟨at_, by have := (fits i).2.2; simp [split] at this; omega, low⟩)).snd
  have copied : Poly Γ fun i => (z i).1.foldr (copy (z i).marks) ([], []) :=
    .foldr hz.fst (by poly) (by poly [copy]) ((((name.prod name).list hN).prod (name.list hN)).mono
      fun i _ ⟨u, v, split, e⟩ => have ⟨few, cells, places, low⟩ := copying _ v e.symm
        have le : v.length ≤ N i := le_trans (by simp [split]) (fits i).2.2
        ⟨⟨few.trans le, fun x hx => (cells x hx).imp (·.trans le) (·.trans le)⟩, places.trans_le le,
          fun p hp => (low p hp).trans le⟩)
  exact copied.fst.mk (moved.poly copied.snd hz.snd)

end

theorem poly_step (hD : PBd Γ D) (hl : Poly Γ l) (hz : Poly Γ z) (fits : ∀ i, (z i).Fits (N i))
    (room : ∀ i, (z i).1.length + (l i).length ≤ N i) (digits : ∀ i, (N i).size ≤ D i) :
    Poly Γ fun i => (z i).step (l i) :=
  have short i := (Nat.size_le_size (room i)).trans (digits i)
  poly_collect ((PBd.length hz.fst).add (.length hl)) hD
    (poly_run (.length hz.fst) hD hl hz (fun i => (fits i).tight) short) (fun i => (fits i).tight.run _) short

end Packed

end QL
