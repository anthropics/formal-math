/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Data.ZModule.Subgroup
import QL.Algo.Lattice.Rat.Reduce
public import QL.Algo.Lattice.Rat.Sizes
import QL.Poly.Tactic.Reuse.Keep
public import QL.Data.ZModule.Span
public import QL.Data.ZModule.Smith

/-! # The operations on rational lattices take polynomial time -/

public section

namespace QL.RatLat

open Matrix Module

variable {Γ : Ctx} {ι κ M : Γ.ι → Type} {k : Γ.ι → ℕ}
  [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)]
  [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)]
  {G : ∀ i, Matrix (ι i) (ι i) ℚ} {V : ∀ i, Matrix (κ i) (ι i) ℚ}

@[poly] theorem poly_toQ_int {z : ∀ i, Fin (k i) → ℤ} (hz : Poly Γ z) : Poly Γ fun i => toQ (z i) := hz.ratV

section
variable {h n : Γ.ι → ℕ} {C : ∀ i, Matrix (Fin (h i)) (Fin (n i)) ℚ}

private theorem ht_kerFirst {h n x : ℕ} {C : Matrix (Fin h) (Fin n) ℚ} (le : Smith.gramDet C.num ≤ 2 ^ x) :
    Ht (2 * (n * (15 * Smith.bits n x + n))) (kerFirst C) := by
  have right := Smith.ht_right le
  have product := ht_int.1 (right.det.kronecker right.adjugate_le)
  rw [Fintype.card_fin, ← two_mul] at product
  exact ht_int.2 fun j k => product ((), j) ((), Fin.revPerm k)

@[poly] theorem low_kerFirst (hh : PBd Γ h) (hn : PBd Γ n) (low : Low Γ C) : Low Γ fun i => kerFirst (C i) :=
  (low.num.gramDet hh hn).map (fun _ _ => ht_kerFirst) fun _ => by poly [Smith.bits]

@[poly] theorem poly_kerFirst (hn : PolyEnum Γ fun i => Fin (n i)) (hC : Poly Γ C)
    (hh : Known hC.enum_of_matrix := by poly) (low : Known (Low.of_poly hC) := by poly) :
    Poly Γ fun i => kerFirst (C i) := by
  have rows := (PolyEnum.un hh).bd
  have cleared := Low.num low
  have right : Poly Γ fun i => ((smithTask _ _).run (C i).num).2.2 :=
    (Poly.smith hn (cleared.resize (.const 1) hh hn hC.matrix_num) hh (cleared.gramDet rows hn.un.bd)).snd.snd
  refine (low_kerFirst rows hn.un.bd low).resize (.const 1) hn hn ?_
  poly [kerFirst]

end

section Heights
omit [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)]
  [∀ i, Enc.Injective (κ i)] [∀ i, DecidableEq (ι i)]
variable (hG : Low Γ G) (hV : Low Γ V) (hι : PBd Γ fun i => Fintype.card (ι i))
include hG hV hι

variable (hκ : PBd Γ fun i => Fintype.card (κ i))
include hκ

@[poly] theorem low_dualRows : Low Γ fun i => dualRows (G i) (V i) := ((hG.gramQ hV hι).inv hκ).mul hV hκ

end Heights

variable (hG : Poly Γ G)
include hG

omit [∀ i, DecidableEq (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
@[poly] theorem poly_gramQ (hV : Poly Γ V) (hκ : Known hV.enum_of_matrix := by poly)
    (lowG : Known (Low.of_poly hG) := by poly) (lowV : Known (Low.of_poly hV) := by poly)
    (hι : Known hG.enum_of_matrix := by poly) : Poly Γ fun i => gramQ (G i) (V i) := by
  poly [gramQ_eq]

omit [∀ i, DecidableEq (ι i)] in
@[poly] theorem poly_dualRows (hV : Poly Γ V) (hκ : Known hV.enum_of_matrix := by poly)
    (lowG : Known (Low.of_poly hG) := by poly) (lowV : Known (Low.of_poly hV) := by poly)
    (hι : Known hG.enum_of_matrix := by poly) : Poly Γ fun i => dualRows (G i) (V i) := by
  poly [dualRows]

/-- The projection along the span of the rows of `V`. -/
theorem poly_away (hV : Poly Γ V) (hκ : Known hV.enum_of_matrix := by poly)
    (lowG : Known (Low.of_poly hG) := by poly) (lowV : Known (Low.of_poly hV) := by poly)
    (hι : Known hG.enum_of_matrix := by poly) (cells : Known (PBd.cells hG) := by poly) :
    Poly Γ fun i => 1 - onto (G i) (V i) := by
  poly [onto]

variable [∀ i, AddCommGroup (M i)] [∀ i, QVecs (M i) (ι i)] [∀ i, ZGen (M i)] [∀ i, LawfulZGen (M i)]
  [∀ i, Enc (M i)] [PZ M] {W N : ∀ i, Submodule ℤ (M i)} (hq : Poly (Γ.all M) fun p => toQ p.2.1)
include hq

omit hG [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enc.Injective (ι i)] in
theorem poly_rows (hN : Poly Γ N) : Poly Γ fun i => rows (N i) :=
  .matrix_of (.fun_map (φ := fun _ => toQ) hN.zgen hq)

theorem poly_projMat (hW : Poly Γ W) (rank : Known (poly_rows hq hW).enum_of_matrix := by poly) :
    Poly Γ fun i => projMat (G i) (W i) := poly_away hG (poly_rows hq hW) rank

end QL.RatLat
