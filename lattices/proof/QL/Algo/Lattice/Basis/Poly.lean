/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Algo.Lattice.Rat.Frame
public import QL.Algo.Lattice.Basis.Proj
import QL.Algo.Lattice.Data.Size
public import QL.Data.Real.Radical
public import QL.Algo.Lattice.Data.Basis
import QL.Algo.Lattice.Rat.Sizes
public import QL.Algo.Lattice.Routines
public import QL.Data.Read.Decode
import QL.Algo.Lattice.Rat.Reduce
import QLStatement.Base.Number.Places
import QL.Data.ZModule.Subgroup
import QL.Lattice.Euclid.Flag.Basic

/-! # Polynomial-time rules for rational vectors and bases

The rank `n` of `B : RatMatrix d n` cannot be read off `B` when `d = 0`; so it is a hypothesis `hn`
(`hB.enum_of_matrix` for a square matrix, `PolyEnum.of_isBasis` for a basis, or `PolyU Γ n`). Norms, covolumes and
normalized determinants are `PolyRad`, so that `poly` decides inequalities between their products, powers and roots. -/

public section

namespace QL.Common

open Matrix Module Submodule
open scoped ENNReal

variable {Γ : Ctx} {d n k : Γ.ι → ℕ} {B : ∀ i, RatMatrix (d i) (n i)} {C : ∀ i, RatMatrix (d i) (k i)}
  {v t : ∀ i, RatVector (d i)} {W : ∀ i, Submodule ℚ (RatVector (d i))} {X : ∀ i, Submodule ℤ (RatVector (d i))}
  {l : ∀ i, List (RatVector (d i))}

/-- The indices `0, …, n - 1` are listed. -/
abbrev PolyFin (Γ : Ctx) (n : Γ.ι → ℕ) : Prop := PolyEnum Γ fun i => Fin (n i)

/-! ## Reading answers -/

/-- The number `n` is read off the second part. -/
@[expose, instance_reducible] def decRanked {γ : ℕ → Type} [∀ n, Enc (γ n)] [∀ n, Dec (γ n)] (rank : BinaryTree → ℕ)
    (reads : ∀ n (x : γ n), rank (enc x) = n) : Dec (Σ n, γ n) :=
  ⟨fun v => ⟨rank v.tl, dec v.tl⟩, fun ⟨n, x⟩ =>
    have key (m) (e : m = n) : (⟨m, dec (enc x)⟩ : Σ n, γ n) = ⟨n, x⟩ := by subst e; rw [dec_enc]
    key _ (reads n x)⟩

theorem polyDec_vec (hd : PolyFin Γ d) : PolyDec Γ fun i => RatVector (d i) := .pi hd .rat
theorem polyDec_vecs (hn : PolyFin Γ n) (hd : PolyFin Γ d) : PolyDec Γ fun i => Fin (n i) → RatVector (d i) :=
  .pi hn (polyDec_vec hd)
theorem polyDec_ints (hd : PolyFin Γ d) : PolyDec Γ fun i => Fin (d i) → ℤ := .pi hd .int

/-! ## Norms -/

@[poly] theorem rad_norm_two (hv : Poly Γ v) : PolyRad Γ fun i => ‖toSpace (v i)‖ :=
  have square : Poly Γ fun i => v i ⬝ᵥ v i := hv.share fun hv => .dotProduct (.const 1) hv hv
  .of_sq square (fun _ => norm_nonneg _) fun _ => norm_pt_two_sq _

@[poly high] theorem poly_vec_eq_zero (hv : Poly Γ v) : Poly Γ fun i => v i = 0 :=
  hv.eq (.pi_zero hv.enum_of_fun (.const 0))
@[poly high] theorem poly_vec_ne_zero (hv : Poly Γ v) : Poly Γ fun i => v i ≠ 0 := by poly

derive_poly closest
@[poly] theorem poly_shortest (hl : Poly Γ l) : Poly Γ fun i => shortest (l i) := by poly [shortest]

/-! ## Bases and membership -/

private theorem covol_nonneg {d : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) : 0 ≤ Euclid.covolume L := by
  unfold Euclid.covolume; split <;> positivity

/-- The rank of a basis is read off the basis. -/
theorem _root_.QL.PolyEnum.of_isBasis (hB : Poly Γ B) (h : ∀ i, HasIndependentColumns (B i)) : PolyFin Γ n :=
  .resize (PolyEnum.fin ((Poly.un_rank (.const 1) hB).congr fun i => congrArg _ (isBasis_iff_rank.1 (h i))))
    (hB.leafCount.of_le fun i => (leafCount_finRange_mono (h i).le).trans (leafCount_enum_le (B i).row))

@[poly] theorem poly_projAlong (hW : Poly Γ W) : Poly Γ fun i => projAlong (W i) :=
  (Poly.matrix_one (.const 1) hW.projOf.enum_of_matrix).matrix_sub hW.projOf
@[poly] theorem poly_basisMat (hk : PolyFin Γ k) (hX : Poly Γ X) : Poly Γ fun i => basisMat (k i) (X i) := by
  have := hX.zsub_zero.enum_of_fun
  poly [basisMat]

/-- A matrix whose columns are vectors of the lattice of `B` of norm at most `2^g`. -/
theorem resize_cols (hd : PolyFin Γ d) (hk : PolyFin Γ k) (hB : PBd Γ fun i => leafCount (B i)) (hC : Poly Γ C)
    {g : Γ.ι → ℕ} (hg : PBd Γ g)
    (short : ∀ i j, toSpace ((C i).col j) ∈ latticeOf (B i) ∧ ‖toSpace ((C i).col j)‖ ≤ 2 ^ g i) :
    Poly Γ C :=
  have rows i := (Ht.of_leafCount (B i)).transpose.of_mem_span (C := (C i)ᵀ) (fun j =>
    mem_latP_iff_qlat.1 (short i j).1)
    fun j a => mod_cast (abs_le_norm_pt _ a).trans (short i j).2
  .resize_ht (.const 1) hd hk (hB.add hg) (fun i => (rows i).transpose) hC

theorem coords_eq_dualOf {d n : ℕ} (B : RatMatrix d n) (v : RatVector d) : coords B v = (dualOf B)ᵀ *ᵥ v := by
  simp [coords, dualOf, colGram, transpose_nonsing_inv]

/-- The coordinates are the inner products with the dual basis. -/
theorem poly_coords_of_dual (rank : PBd Γ n) (hD : Poly Γ fun i => (dualOf (B i))ᵀ) (ht : Poly Γ t) :
    Poly Γ fun i => coords (B i) (t i) := by
  have height := (hD.leafCount.add ht.leafCount).add ht.leafCount
  refine ((Poly.mulVec (.const 1) hD ht).resize_small
    (.finPi rank (.htOn (.const 1) height fun _ => .mulVec ..)) fun _ j => ⟨j, rfl⟩).congr fun _ => ?_
  rw [coords_eq_dualOf]

section Heights
variable (hB : Low Γ B) (hd : PBd Γ fun i => Fintype.card (Fin (d i))) (hn : PBd Γ fun i => Fintype.card (Fin (n i)))
include hB hd

@[poly] theorem low_colGram : Low Γ fun i => colGram (B i) := hB.transpose.mul hB hd

include hn

/-- The inverse of the Gram matrix is also bounded through the size of the columns. -/
@[poly high + 1] theorem low_colGram_inv (size : Poly Γ B) : Low Γ fun i => (colGram (B i))⁻¹ :=
  ((low_colGram hB hd).inv hn).better (.colGram_inv size)

omit hd in
@[poly] theorem low_dualOf (inverse : Low Γ fun i => (colGram (B i))⁻¹) : Low Γ fun i => dualOf (B i) :=
  hB.mul inverse hn

@[poly] theorem low_lllOf (h : ∀ i, HasIndependentColumns (B i)) : Low Γ fun i => lllOf (B i) := by
  simpa [RatLat.lllRows, lllOf, colGram, transpose_map] using! (Low.inv_one.lllRows (fun _ => .one) .one
    hB.transpose hd (hn.of_le fun _ => (Fintype.card_fin _).ge) h).transpose

end Heights

variable (hn : PolyFin Γ n) (hB : Poly Γ B)
include hn hB

@[poly] theorem poly_colGram (low : Known (Low.of_poly hB) := by poly) (count : Known hn.enumCard.bd := by poly) :
    Poly Γ fun i => colGram (B i) := by
  poly [colGram]
@[poly] theorem coords.poly (ht : Poly Γ t) (low : Known (Low.of_poly hB) := by poly)
    (count : Known hn.enumCard.bd := by poly) : Poly Γ fun i => coords (B i) (t i) := by
  poly [coords]
@[poly] theorem dualOf.poly (low : Known (Low.of_poly hB) := by poly) (count : Known hn.enumCard.bd := by poly) :
    Poly Γ fun i => dualOf (B i) := by
  poly [dualOf]
@[poly] theorem icoords.poly (hv : Poly Γ v) : Poly Γ fun i => icoords (B i) (v i) :=
  (coords.poly hn hB hv).fun_map (φ := fun _ => Rat.num) Poly.var.rat_num
@[poly] theorem poly_qlat : Poly Γ fun i => qlat (B i) := by
  exact .zspan_range (.pi_zero hB.enum_of_matrix (.const 0)) (.cols hn hB)
@[poly] theorem poly_qsub : Poly Γ fun i => qsub (B i) := by
  exact .span_range (.const 1) hB.enum_of_matrix (.cols hn hB)
omit hn in
/-- `v ∈ L` if and only if `ℤv + L = L`; the sum is formed in the dimension of `B`, which `Poly.zmem` does not know. -/
theorem poly_mem_qlat_of (lattice : Poly Γ fun i => qlat (B i)) (hv : Poly Γ v) :
    Poly Γ fun i => v i ∈ qlat (B i) := by
  have sum := Poly.zsup hv.zspan_singleton lattice
    (fun _ => fg_span_singleton _) (fun _ => fg_qlat _) (Poly.pi_zero hB.enum_of_matrix (.const 0))
  have same := sum.zeq lattice (fun _ => (fg_span_singleton _).sup (fg_qlat _)) fun _ => fg_qlat _
  exact same.congr_iff fun _ => sup_eq_right.trans (span_singleton_le_iff_mem ..)

section
variable (lattice : Poly Γ fun i => qlat (B i))
omit hn
include lattice

/-! The tests read the lattice; a caller that tests several vectors forms it once, before the tests. -/

@[poly] theorem poly_mem_qlat (hv : Poly Γ v) : Poly Γ fun i => v i ∈ qlat (B i) :=
  lattice.share fun lattice => poly_mem_qlat_of hB.weaken lattice hv.weaken
@[poly] theorem poly_mem_latP (hv : Poly Γ v) :
    Poly Γ fun i => toSpace (v i) ∈ latticeOf (B i) :=
  (poly_mem_qlat hB lattice hv).congr_iff fun _ => mem_latP_iff_qlat.symm
@[poly] theorem AreIndependentLatticeVectors.poly {u : ∀ i, Fin (n i) → RatVector (d i)} (hu : Poly Γ u) :
    Poly Γ fun i => AreIndependentLatticeVectors (B i) (u i) := by
  poly [AreIndependentLatticeVectors]

end

@[poly] theorem poly_headOf {h : ∀ i, k i ≤ n i} (hk : Poly Γ k) : Poly Γ fun i => headOf (B i) (k i) (h i) := by
  poly [headOf]

variable (h : ∀ i, HasIndependentColumns (B i))
include h

/-- Babai's algorithm on the columns of `B`; the Gram matrix is formed once. -/
theorem feas_planeText_cols {pace : Pace} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} (ht : Poly Γ t) :
    Feas Γ ans fun i => planeText (colGram (B i)) (coords (B i) (t i)) :=
  feas_planeText (poly_colGram hn hB) (fun i => gsSq_ne_zero (h i).posDef) (coords.poly hn hB ht)

@[poly] theorem poly_lllOf (low : Known (Low.of_poly hB) := by poly) : Poly Γ fun i => lllOf (B i) := by
  have := (poly_colGram hn hB).lllRat fun i => (h i).posDef
  exact (low_lllOf low hB.enum_of_matrix.card_bd hn.card_bd h).resize_like (.const 1) hB (by poly [lllOf])

omit hn in
theorem small_babai (ht : Poly Γ t) (low : Low Γ B := .of_poly hB) :
    Small Γ (fun i => RatVector (d i)) fun i v => v = babai (B i) (t i) := by
  simpa [babai, RatLat.planeRows, RatLat.coordsQ, RatLat.dualRows, coords, colGram, vecMul_transpose] using
    Small.planeRows ht.enum_of_fun.un.bd .inv_one (fun _ => .one) .one low.transpose
      (hB.leafCount.of_le fun i => (h i).rank_le_leafCount) h ht.leafCount

@[poly] theorem poly_babai (ht : Poly Γ t) (low : Known (Low.of_poly hB) := by poly) :
    Poly Γ fun i => babai (B i) (t i) := by
  have := (poly_colGram hn hB).nearestPlane (fun i => gsSq_ne_zero (h i).posDef) (coords.poly hn hB ht)
  exact .resize_small (by poly [babai]) (small_babai hB h ht low) fun _ => rfl

@[poly] theorem rad_covol : PolyRad Γ fun i => Euclid.covolume (latticeOf (B i)) :=
  .of_sq (Poly.det (.const 1) (poly_colGram hn hB)) (fun _ => covol_nonneg _) fun i => (h i).covol_sq
@[poly] theorem rad_nd : PolyRad Γ fun i => Euclid.normalizedDet (latticeOf (B i)) :=
  ((rad_covol hn hB h).rpow_inv hn.un fun _ => covol_nonneg _).congr fun i => by
    rw [Euclid.normalizedDet, (h i).rk_latP]

end QL.Common
