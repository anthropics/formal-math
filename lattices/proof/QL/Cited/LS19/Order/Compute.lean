/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.LS19.Order.Trace
public import QL.Algo.Field.Order.TablePoly
public import QL.Data.Algebra.Described

/-! # Computing in the algebra of a CM-order that is given by its tables (LS19, Section 3)

The algebra is `Described`. The hypothesis `h1 : Poly Γ fun i => (1 : K i)` says that the order
is known. -/

public section

namespace QL.LS

open Matrix TableAlg Described
open scoped ComplexOrder

section One

variable {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K]

theorem table_eq : table K = tab (basisZ K) := by
  ext k l j
  rw [table, of_apply, basisQ_apply, basisQ_apply, ← Subring.coe_mul, repr_coe, Rat.num_intCast, tab,
    Algebra.leftMulMatrix_eq_repr_mul]

theorem starMat_eq : starMat K = conjM (bar K) (basisZ K) := by
  ext l k
  rw [starMat, of_apply, basisQ_apply, ← coe_star, repr_coe, Rat.num_intCast, conjM, of_apply, bar_apply]

theorem coordQ_coe (a : order K) : coordQ (a : K) = ratV ((basisZ K).repr a) := funext (repr_coe a)

theorem coordQ_el (v : Vec (rank K)) : coordQ (el (basisZ K) v : K) = ratV v :=
  (coordQ_coe _).trans (congrArg ratV repr_el)

theorem leftMulMatrix_basisQ (i) : Algebra.leftMulMatrix (basisQ K) (basisQ K i) = ratM (table K i) := by
  rw [basisQ_apply, leftMulMatrix_coe, table_eq]
  rfl

theorem traceMatrix_eq : Algebra.traceMatrix ℚ (basisQ K) = ratM (traceMat (table K)) := by
  ext i j
  rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.trace_eq_matrix_trace (basisQ K), map_mul,
    leftMulMatrix_basisQ, leftMulMatrix_basisQ]
  simp [traceMat, ratM, Matrix.trace, mul_apply]

theorem coordQ_star (x : K) : coordQ (star x) = ratM (starMat K) *ᵥ coordQ x := by
  have star_smul (q : ℚ) (y : K) : star (q • y) = q • star y := map_rat_smul (starAddEquiv (R := K)) q y
  have on_basis (j) : coordQ (star (basisQ K j)) = fun l => (starMat K l j : ℚ) := by
    rw [basisQ_apply, ← coe_star, coordQ_coe, starMat_eq]
    rfl
  conv_lhs => rw [← (basisQ K).sum_equivFun x]
  ext l
  simp only [star_sum, star_smul, coordQ, map_sum, map_smul, on_basis]
  simp [mulVec, dotProduct, ratM, mul_comm]

theorem coordQ_basis_mul (k j l) : coordQ (basisQ K k * basisQ K j) l = table K k l j :=
  (Algebra.leftMulMatrix_eq_repr_mul ..).symm.trans (congrFun₂ (leftMulMatrix_basisQ k) l j)

/-! ## Heights -/

noncomputable scoped instance : Described K (basisQ K) where
  data := enc (table K, starMat K)
  enc_eq _ := rfl
  reduced := inferInstance
  order := order K
  mem_order _ := mem_order_iff
  abs_table_le i j l := private by
    rw [← coordQ, coordQ_basis_mul]
    exact_mod_cast abs_le_of_leafCount
      (((leafCount_entry_le ..).trans (leafCount_apply_le _ i)).trans (Nat.le_add_right ..))
  cube_le := private (by ring : rank K ^ 3 = _).trans_le ((mul_mul_le_leafCount (table K)).trans (Nat.le_add_right ..))

scoped instance : Enc.Injective (order K) := ⟨fun _ _ h => Subtype.ext (Enc.Injective.inj (α := K) h)⟩

/-- The height of `K` on `A`. -/
noncomputable scoped instance : Height (order K) := .comap (order K).subtype (fun _ => rfl) fun a => a.2

theorem leafCount_table_le (x : K) : leafCount (table K) ≤ leafCount x :=
  (Nat.le_add_right ..).trans (leafCount_data_le x)

end One

/-! ## Rules -/

variable {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
  [∀ i, CMOrder (K i)] {x : ∀ i, K i}

private theorem poly_tables (hx : Poly Γ x) : Poly Γ fun i => (table (K i), starMat (K i)) := poly_data hx

theorem poly_one_of_data (ht : Poly Γ fun i => table (K i)) (hc : Poly Γ fun i => starMat (K i)) :
    Poly Γ fun i => (1 : K i) :=
  poly_one_of_table (ht.mk hc) (ht.fun_map (φ := fun _ A => ratM Aᵀ) Poly.var.transpose_sq.matrix_intCast)
    fun _ _ _ => funext (coordQ_basis_mul _ _)

section Family

variable {ι : Type} {K : ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
  [∀ i, CMOrder (K i)]

scoped instance : PTableAlg K fun i => basisQ (K i) := pTableAlg <| by
  have := (poly_tables (Poly.famVar (β := K))).fst
  simp only [coordQ_basis_mul]
  poly

scoped instance : PRing K := pRing

scoped instance : PRing fun i => order (K i) := .of_written (fun i => (order (K i)).subtype) fun _ _ => rfl

scoped instance : PCoord K := pCoord

end Family

@[poly_fwd] theorem enum_rank (hx : Poly Γ x) : PolyEnum Γ fun i => Fin (rank (K i)) := enum_dim hx

@[poly] theorem poly_star (hx : Poly Γ x) : Poly Γ fun i => star (x i) := by
  have h1 := poly_one hx
  refine poly_of_coord h1 ?_
  simp only [coordQ_star]
  exact .mulVec (.const 1) (poly_tables h1).snd.matrix_intCast (poly_coord hx)

variable {a : ∀ i, order (K i)}

@[poly] theorem poly_mem_order (hx : Poly Γ x) : Poly Γ fun i => x i ∈ order (K i) := by
  simp only [mem_order_iff]
  exact .forall_enum (enum_rank hx) ((poly_coord hx).weaken.app .var).rat_isInt

@[poly] theorem poly_coe (ha : Poly Γ a) : Poly Γ fun i => (a i : K i) := ha

theorem poly_of_coe (ha : Poly Γ fun i => (a i : K i)) : Poly Γ a := ha

/-- Any element shows the description of the order. -/
theorem poly_el_of {v : ∀ i, Vec (rank (K i))} (hx : Poly Γ x) (hv : Poly Γ v) :
    Poly Γ fun i => el (basisZ (K i)) (v i) := by
  refine poly_of_coe (poly_of_coord hx ?_)
  simp only [coordQ_el]
  exact hv.fun_intCast

variable (h1 : Poly Γ fun i => (1 : K i))
include h1

@[poly] theorem poly_table : Poly Γ fun i => table (K i) := (poly_tables h1).fst

@[poly] theorem poly_starMat : Poly Γ fun i => starMat (K i) := (poly_tables h1).snd

@[poly] theorem poly_tab : Poly Γ fun i => tab (basisZ (K i)) := (poly_table h1).congr fun _ => table_eq

@[poly] theorem poly_one_order : Poly Γ fun i => (1 : order (K i)) := h1

@[poly] theorem poly_el {v : ∀ i, Vec (rank (K i))} (hv : Poly Γ v) : Poly Γ fun i => el (basisZ (K i)) (v i) :=
  poly_el_of h1 hv

end QL.LS
