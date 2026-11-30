/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Algebra.Table
public import QL.Algo.Field.Order.Products
import QL.Data.ZModule.Size

/-! # Subgroups of an algebra that is given by its multiplication table

Fractional ideals are written by their additive groups. Their sizes are read off generators or off the distance from
the order, and their spans and products are spans of products of two families. -/

public section

namespace QL.TableAlg

open Module Submodule

/-- The coordinates in the basis of the order. -/
@[expose, reducible] noncomputable def toQCoord (K : Type) [CommRing K] [Algebra ℚ K] [Module.Finite ℚ K] [Enc K]
    {n : ℕ} {b : Basis (Fin n) ℚ K} [TableAlg K b] : QCoord K := ⟨n, b.equivFun⟩

attribute [local instance] toQCoord

section One

variable {K : Type} [CommRing K] [Algebra ℚ K] [Module.Finite ℚ K] [Enc K] {n : ℕ} {b : Basis (Fin n) ℚ K}
  [TableAlg K b] {X : Submodule ℤ K} {m c : ℕ}

variable (K) in
/-- The additive group of the order. -/
abbrev orderGrp : Submodule ℤ K := (order K).toAddSubgroup.toIntSubmodule

theorem span_basis : span ℤ (Set.range b) = orderGrp K := Submodule.ext fun x =>
  (b.mem_span_iff_repr_mem ℤ x).trans <| .symm <| (mem_order x).trans <|
    forall_congr' fun _ => exists_congr fun _ => eq_comm

theorem _root_.QL.ZNear.fg_of_order (h : ZNear m X (orderGrp K)) : X.FG :=
  h.fg (span_basis (K := K) ▸ fg_span (Set.finite_range b))

theorem _root_.QL.ZNear.coordHt_of_order (h : ZNear m X (orderGrp K)) : CoordHt m (Set.range (zBasis X)) :=
  h.coordHt (span_basis (K := K) ▸ fg_span (Set.finite_range b)) (fun x => (mem_order x).1) fun z =>
    (mem_order _).2 fun j => ⟨z j, (congrFun (b.equivFun.apply_symm_apply _) j).trans (by simp)⟩

theorem htOn_zBasis (X : Submodule ℤ K) : HtOn (leafCount X) (· ∈ Set.range (zBasis X)) :=
  ((HtOn.list (List.ofFn (zBasis X))).mono fun _ h => (List.mem_ofFn' ..).2 h).of_le (Nat.le_add_left ..)

theorem _root_.QL.HtOn.coordHt_one {S : Set K} (h : HtOn m (· ∈ S)) : CoordHt (leafCount (1 : K) + m) S :=
  (h.coord 1).mono fun _ ⟨x, hx, j, e⟩ => ⟨x, j, hx, e⟩

/-- A family of at most `n` elements has at most `n²` coordinates. -/
theorem leafCount_list_le {l : List K} (few : l.length ≤ n) (h : ∀ x ∈ l, ∀ j, leafCount (b.equivFun x j) ≤ c) :
    leafCount l ≤ n * leafCount (1 : K) + n ^ 2 * c + 1 := by
  grw [leafCount_le_mul fun x hx => leafCount_le_of_coord (h x hx) 1, few]
  exact le_of_eq (by ring)

private theorem leafCount_le_of_basis (fg : X.FG) (den : zDen X ≤ 2 ^ m)
    (abs : ∀ j l, |qcoord (zBasis X j) l| ≤ 2 ^ c) :
    leafCount X ≤ 18 * (leafCount (1 : K) * (n + 1)) + 4 * (n ^ 2 * (m + c + 2)) := by
  have rows := leafCount_list_le (l := List.ofFn (zBasis X)) (List.length_ofFn.trans_le (finrank_le_qdim X))
    (List.forall_mem_ofFn_iff.2 fun j l =>
      leafCount_rat_le_of_le ((den_qcoord_le fg ((isBasis_zBasis fg).mem j) l).trans den) (abs j l))
  have zero := leafCount_le_of_coord (x := (0 : K)) (c := 8)
    (fun l => by rw [map_zero]; exact (by decide : leafCount (0 : ℚ) ≤ 8)) (1 : K)
  have := dim_le_leafCount (1 : K)
  have : 1 ≤ leafCount (1 : K) := BinaryTree.size_pos _
  change leafCount (0 : K) + leafCount (List.ofFn (zBasis X)) ≤ _
  grw [rows, zero]
  ring_nf
  omega

end One

variable {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, Algebra ℚ (K i)] [∀ i, Module.Finite ℚ (K i)]
  [∀ i, Enc (K i)] {n : Γ.ι → ℕ} {b : ∀ i, Basis (Fin (n i)) ℚ (K i)} [∀ i, TableAlg (K i) (b i)] [PTableAlg K b]
  {m c : Γ.ι → ℕ} (h1 : Poly Γ fun i => (1 : K i))
include h1

attribute [local instance] pCoord pRing

section
variable (dim : PBd Γ n)
include dim
omit [PTableAlg K b]

/-- The HNF basis has at most `n²` coordinates. -/
theorem small_basis (cells : PBd Γ fun i => n i ^ 2 * (m i + c i + 2)) : Small Γ (fun i => Submodule ℤ (K i)) fun i X =>
    X.FG ∧ zDen X ≤ 2 ^ m i ∧ ∀ j l, |qcoord (zBasis X j) l| ≤ 2 ^ c i :=
  .of_le (by poly) fun i X ⟨fg, den, abs⟩ => leafCount_le_of_basis fg den abs

theorem small_coordHt (cells : PBd Γ fun i => n i ^ 2 * (m i + 1)) :
    Small Γ (fun i => Submodule ℤ (K i)) fun i X => X.FG ∧ CoordHt (m i) (Set.range (zBasis X)) :=
  (small_basis h1 dim (m := m) (c := m) ((cells.add cells).of_le fun _ => le_of_eq (by ring))).mono
    fun _ _ ⟨fg, height⟩ => ⟨fg, (congrArg zDen (isBasis_zBasis fg).spannedLattice_eq).ge.trans
      (height.zDen_le (fg_span (Set.finite_range _))), fun j => height.abs_le _ ⟨j, rfl⟩⟩

/-- A group is small if it is near the order. -/
theorem small_near (cells : PBd Γ fun i => n i ^ 2 * (m i + 1)) :
    Small Γ (fun i => Submodule ℤ (K i)) fun i X => ZNear (m i) X (orderGrp (K i)) :=
  (small_coordHt h1 dim cells).mono fun _ _ h => ⟨h.fg_of_order, h.coordHt_of_order⟩

end

section
include b
omit [∀ i, Module.Finite ℚ (K i)] [∀ i, TableAlg (K i) (b i)]

theorem bd_dim : PBd Γ n := (enum_dim h1).un.bd

/-- The bits of `n²` numbers of `m` bits. -/
theorem bd_cells (hm : PBd Γ m) : PBd Γ fun i => n i ^ 2 * (m i + 1) :=
  (bd_dim_pow h1 (by decide)).mul (hm.add (.const 1))

end

variable (hm : PBd Γ m)
include hm

/-- A group is small if elements with small coordinates generate it. -/
theorem small_generated : Small Γ (fun i => Submodule ℤ (K i)) fun i X =>
    X.FG ∧ ∃ S : Set (K i), CoordHt (m i) S ∧ X = span ℤ S := by
  have entries : PBd Γ fun i => n i ^ 2 * (m i + (n i + m i * (2 * n i) + n i * (n i + 2 * m i)) + 2) :=
    ((bd_dim_pow h1 le_rfl).mul ((((PBd.const 5).mul hm).add h1.leafCount).add (.const 3))).of_le fun i => by
      have square : n i ^ 2 ≤ n i ^ 3 := (n i).eq_zero_or_pos.elim (by simp [·]) (Nat.pow_le_pow_right · (by decide))
      have := Nat.mul_le_mul_right (m i) square
      have := Nat.mul_le_mul_left (n i ^ 3) (dim_le_leafCount (1 : K i))
      ring_nf at *
      omega
  refine (small_basis h1 (bd_dim h1) entries).mono fun i X ⟨fg, S, coords, span⟩ => ?_
  have den : zDen X ≤ 2 ^ m i := span ▸ coords.zDen_le (span ▸ fg)
  exact ⟨fg, den, abs_zBasis_le_of_span fg den (span ▸ subset_span) (span ▸ span_le_restrictScalars ℤ ℚ S)
    coords.abs_le⟩

/-- The same for elements of small height. -/
theorem small_span : Small Γ (fun i => Submodule ℤ (K i)) fun i X =>
    X.FG ∧ ∃ S : Set (K i), HtOn (m i) (· ∈ S) ∧ X = span ℤ S :=
  (small_generated h1 (h1.leafCount.add hm)).mono fun _ _ ⟨fg, S, ht, span⟩ => ⟨fg, S, ht.coordHt_one, span⟩

omit hm

/-- The group that the products of the members of two families of the heights `m` and `c` span. -/
theorem poly_span_mul {ι κ : Γ.ι → Type} [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)]
    [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)] {u : ∀ i, ι i → K i} {v : ∀ i, κ i → K i}
    (hu : Poly Γ u) (hv : Poly Γ v) (hm : PBd Γ m) (hc : PBd Γ c) (ht : ∀ i, HtOn (m i) fun x => ∃ j, x = u i j)
    (ht' : ∀ i, HtOn (c i) fun x => ∃ j, x = v i j) :
    Poly Γ fun i => span ℤ (Set.range fun p : ι i × κ i => u i p.1 * v i p.2) := by
  refine (h1.ring_zero.zspan_range ((PolySMul.self h1.weaken).products hu hv)).resize_small (small_span h1 (hm.add hc))
    fun i => ⟨fg_span (have := Finite.of_equiv _ (Enumeration.equiv (ι i × κ i)); Set.finite_range _), _, ?_, rfl⟩
  exact ((ht i).mul (ht' i)).mono fun _ ⟨p, e⟩ => ⟨_, _, ⟨p.1, rfl⟩, ⟨p.2, rfl⟩, e.symm⟩

variable {O : Γ.ι → Type} [∀ i, CommRing (O i)] [∀ i, Algebra (O i) (K i)] {I J : ∀ i, Submodule (O i) (K i)}

/-- The group of a product of modules. -/
theorem poly_grp_mul (hI : Poly Γ fun i => (I i).restrictScalars ℤ) (hJ : Poly Γ fun i => (J i).restrictScalars ℤ)
    (fgI : ∀ i, ((I i).restrictScalars ℤ).FG) (fgJ : ∀ i, ((J i).restrictScalars ℤ).FG) :
    Poly Γ fun i => (I i * J i).restrictScalars ℤ :=
  have height {i} (X : Submodule ℤ (K i)) : HtOn (leafCount X) fun x => ∃ j, x = zBasis X j :=
    (htOn_zBasis X).mono fun _ ⟨j, e⟩ => ⟨j, e.symm⟩
  (poly_span_mul h1 hI.zBasis hJ.zBasis hI.leafCount hJ.leafCount (fun _ => height _) fun _ => height _).congr fun i =>
    span_mul_eq (isBasis_zBasis (fgI i)).spannedLattice_eq (isBasis_zBasis (fgJ i)).spannedLattice_eq

/-- The group of the module over the order that a family spans. -/
theorem poly_grp_span {κ : Γ.ι → Type} [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)]
    {v : ∀ i, κ i → K i} (hv : Poly Γ v) (unit : ∀ i, orderGrp (K i) = (1 : Submodule (O i) (K i)).restrictScalars ℤ) :
    Poly Γ fun i => (span (O i) (Set.range (v i))).restrictScalars ℤ :=
  (poly_span_mul h1 (poly_basis h1) hv h1.leafCount hv.leafCount (fun _ => htOn_basis 1) fun _ => .values _).congr
    fun i => (span_smul_eq_of_one (A := K i) (V := K i) (v := v i) (span_basis.trans (unit i)) rfl :)

end QL.TableAlg
