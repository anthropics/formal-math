/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.LS19.Main.Component
public import QL.Cited.LS19.Main.PowerPoly

/-! # The orders `e A` and the primitive idempotents are computed in polynomial time -/

public section

namespace QL.LS

open Matrix

section One

variable {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] {e : Idem K}

/-- The basis of `e A`, as columns. -/
private noncomputable def partMat (e : Idem K) : Matrix (Fin (rank K)) (Fin (rank (Corner e))) ℚ :=
  of fun l j => coordQ (zgen (Corner.lattice e) j) l

private theorem coordQ_incl (y : Corner e) : coordQ (Corner.incl e y) = partMat e *ᵥ coordQ y := by
  conv_lhs => rw [← (basisQ (Corner e)).sum_equivFun y]
  simp only [map_sum, map_smul, Corner.incl_basisQ]
  ext l
  simp [partMat, mulVec, dotProduct, mul_comm]

private theorem incl_star (y : Corner e) : Corner.incl e (star y) = star (Corner.incl e y) := by
  obtain ⟨x, rfl⟩ := Corner.proj_surjective y
  simp [star_eq_of_idem e.2, mul_comm]

private theorem partMat_injective : (partMat e).mulVec.Injective := by
  intro u v same
  obtain ⟨y, rfl⟩ := (basisQ (Corner e)).equivFun.surjective u
  obtain ⟨z, rfl⟩ := (basisQ (Corner e)).equivFun.surjective v
  rw [← coordQ_incl, ← coordQ_incl] at same
  rw [Corner.incl_injective ((basisQ K).equivFun.injective same)]

private theorem coordQ_proj (x : K) : coordQ (Corner.proj e x) = solve (partMat e) (coordQ (e * x)) := by
  rw [← Corner.incl_proj, coordQ_incl, solve_mulVec partMat_injective]

/-- `x` has the discriminant of `A` as a denominator and is not longer than `1`. -/
structure Moderate (x : K) : Prop where
  mem : disc (tab (basisZ K)) * x ∈ order K
  le : Algebra.trace ℚ K (x * star x) ≤ rank K

theorem Moderate.of_idem {x : K} (idem : IsIdempotentElem x) : Moderate x := by
  have rest := trace_mul_star_nonneg (1 - x)
  rw [star_eq_of_idem idem.one_sub, idem.one_sub.eq, map_sub, trace_one_eq_rank] at rest
  exact ⟨disc_mul_mem_of_idem idem, by rw [star_eq_of_idem idem, idem.eq]; exact sub_nonneg.1 rest⟩

theorem Moderate.of_isOfFinOrder {x : K} (mem : disc (tab (basisZ K)) * x ∈ order K) (fin : IsOfFinOrder x) :
    Moderate x := by
  have norm : x * star x = 1 := ext_hom fun ψ => by
    have modulus : ‖ψ x‖ = 1 := (ψ.toMonoidHom.isOfFinOrder fin).norm_eq_one
    simp [map_mul_star, modulus, -map_mul]
  exact ⟨mem, by rw [norm, trace_one_eq_rank]⟩

theorem Moderate.toOrder {x : K} (h : Moderate x) : Moderate (toOrder x : K) := by
  unfold LS.toOrder
  split_ifs
  exacts [h, ⟨by simp, by simp⟩]

private theorem Moderate.tight {x : K} (h : Moderate x) : Tight (rank K * (10 * leafCount (1 : K))) x := by
  have rank_le := TableAlg.dim_le_leafCount (1 : K)
  have table_le := leafCount_table_le (1 : K)
  have pos : 1 ≤ leafCount (1 : K) := BinaryTree.size_pos _
  obtain ⟨_, -, -, tame⟩ := htOn_disc (table K)
  refine ⟨⟨(disc (tab (basisZ K))).natAbs, Int.natAbs_pos.2 disc_ne_zero, ?_, ?_⟩, h.le.trans ?_⟩
  · have le : |disc (table K)| ≤ 2 ^ (rank K * (10 * leafCount (1 : K))) :=
      (tame_int.1 (tame _ rfl)).trans (mod_cast Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by omega)))
    rw [table_eq, ← Int.natCast_natAbs] at le
    exact_mod_cast le
  · rw [← Int.cast_natCast, Int.natCast_natAbs]
    obtain e | e := abs_choice (disc (tab (basisZ K))) <;> simpa [e] using h.mem
  · exact_mod_cast Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ (by omega)))

variable (K) in
/-- The height of the coordinates of the idempotents. -/
private noncomputable abbrev idemHt : ℕ := 39 * gauge K + rank K * (10 * leafCount (1 : K))

/-- The height of the Hermite basis of `e A`. -/
private noncomputable abbrev basisHt (K : Type) [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] : ℕ :=
  rank K + idemHt K * (2 * rank K) + rank K * (rank K + 2 * (idemHt K + leafCount (table K) + rank K)) + idemHt K

private theorem coHt_idem : CoHt (idemHt K) e.1 := (Moderate.of_idem e.2).tight.coHt

private theorem ht_partMat : Ht (basisHt K) (partMat e) := by
  have fg := Corner.fg_lattice e
  obtain ⟨d, pos, le, mem⟩ := (Moderate.of_idem e.2).tight.den
  replace le : d ≤ 2 ^ idemHt K := le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..))
  have int x (hx : x ∈ Corner.lattice e) l : ∃ z : ℤ, d * coordQ x l = z := by
    obtain ⟨a, ha, rfl⟩ := Corner.mem_lattice.1 hx
    exact TableAlg.natCast_mul_mem_order.1 (mul_assoc (d : K) e a ▸ mul_mem mem ha) l
  have short := abs_zBasis_le_of_span fg ((Nat.le_of_dvd pos (zDen_dvd fg int)).trans le) Submodule.subset_span
    (Submodule.span_le_restrictScalars ℤ ℚ _) (c := idemHt K + leafCount (table K) + rank K) (by
      rintro _ ⟨k, rfl⟩ l
      refine (congrArg _ ?_).trans_le ((coHt_idem (e := e)).leftMulMatrix.abs_le l k)
      exact (Algebra.leftMulMatrix_eq_repr_mul ..).symm)
  refine ht_rat.2 ⟨d, pos, le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..)), fun l j =>
    ⟨int _ ((isBasis_zgen fg).mem j) l, (short j l).trans (pow_le_pow_right₀ one_le_two (Nat.le_add_right ..))⟩⟩

private theorem coHt_basis (j) : CoHt (basisHt K) (zgen (Corner.lattice e) j) :=
  HtOn.mono ht_partMat fun _ ⟨l, same⟩ => ⟨l, j, same⟩

private theorem coHt_incl {y : Corner e} {a : ℕ} (h : CoHt a y) : CoHt (basisHt K + a + rank K) (Corner.incl e y) := by
  rw [CoHt, coordQ_incl]
  exact ht_partMat.mulVec h ((Fintype.card_fin _).trans_le (Corner.rank_le.trans Nat.lt_two_pow_self.le))

variable (K) in
/-- The height of the left inverse of `partMat e`. -/
private noncomputable abbrev backHt : ℕ := rank K * (2 * (basisHt K + basisHt K + rank K) + rank K) + basisHt K + rank K

private theorem coHt_of_incl {y : Corner e} {a : ℕ} (h : CoHt a (Corner.incl e y)) :
    CoHt (backHt K + a + rank K) y := by
  have unit : IsUnit ((partMat e)ᵀ * partMat e) := (PosDef.conjTranspose_mul_self _ partMat_injective).isUnit
  have back : coordQ y = (((partMat e)ᵀ * partMat e)⁻¹ * (partMat e)ᵀ) *ᵥ coordQ (Corner.incl e y) := by
    rw [coordQ_incl, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 unit), one_mulVec]
  have left : Ht (backHt K) (((partMat e)ᵀ * partMat e)⁻¹ * (partMat e)ᵀ) := by
    refine ((ht_partMat.transpose.mul' ht_partMat).inv.mul' ht_partMat.transpose).mono ?_
    grw [Fintype.card_fin, Corner.rank_le]
  rw [CoHt, back]
  exact left.mulVec h ((Fintype.card_fin _).trans_le Nat.lt_two_pow_self.le)

private theorem succ_rank_pow_le {k : ℕ} (hk : k ≤ 3) : (rank K + 1) ^ k ≤ 8 * leafCount (1 : K) := by
  have power (j) (hj : j ≤ 3) := TableAlg.dim_pow_le (1 : K) hj
  refine (Nat.pow_le_pow_right (Nat.succ_pos _) hk).trans ?_
  linarith [power 0 (by decide), power 1 (by decide), power 2 (by decide), power 3 le_rfl]

private theorem basisHt_le : basisHt K ≤ 200 * ((rank K + 1) ^ 2 * leafCount (1 : K)) := by
  have := Nat.mul_le_mul_left (rank K) (TableAlg.dim_le_leafCount (1 : K))
  have := Nat.mul_le_mul_left (rank K) (leafCount_table_le (1 : K))
  have := TableAlg.dim_le_leafCount (1 : K)
  simp only [basisHt, idemHt, gauge]
  nlinarith [Nat.zero_le (rank K * rank K * leafCount (1 : K))]

private theorem backHt_le : backHt K ≤ 1000 * ((rank K + 1) ^ 3 * leafCount (1 : K)) := by
  have := Nat.mul_le_mul_left (rank K) (TableAlg.dim_le_leafCount (1 : K))
  have := TableAlg.dim_le_leafCount (1 : K)
  grw [backHt, basisHt_le]
  nlinarith [Nat.zero_le (rank K * rank K * rank K * leafCount (1 : K)),
    Nat.zero_le (rank K * rank K * leafCount (1 : K))]

/-- The order `e A` with its projection and inclusion. -/
@[expose] noncomputable def partFactor (e : order K) : Factor K where
  carrier := Corner (Idem.of (e : K))
  proj := Corner.proj (Idem.of (e : K))
  incl := Corner.incl (Idem.of (e : K))

theorem partFactor_is {e : order K} (idem : e * e = e) : (partFactor e).Is e where
  proj_incl := Corner.proj_incl
  incl_proj x := (Corner.incl_proj x).trans (by rw [Idem.coe_of (congrArg Subtype.val idem)])
  proj_star x := (Corner.star_proj x).symm
  mem _ := Corner.mem_order_part

end One

variable {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
  [∀ i, CMOrder (K i)] {e : ∀ i, Idem (K i)} {x : ∀ i, K i} {y : ∀ i, Corner (e i)}

theorem small_moderate (h1 : Poly Γ fun i => (1 : K i)) : Small Γ K fun _ => Moderate := by
  refine (small_tight h1 ((h1.leafCount.mul ((PBd.const 10).mul h1.leafCount)).of_le fun i => ?_)).mono fun _ _ =>
    Moderate.tight
  grw [← mul_assoc, ← sq, TableAlg.dim_pow_le (1 : K i) (by decide)]

theorem small_moderate_order (h1 : Poly Γ fun i => (1 : K i)) :
    Small Γ (fun i => order (K i)) fun i a => Moderate (a : K i) :=
  (small_moderate h1).of_leafCount_le fun _ a ha => ⟨a, ha, le_rfl⟩

@[poly] theorem poly_idem_of (hx : Poly Γ x) : Poly Γ fun i => (Idem.of (x i)).1 := by
  classical
  have zero := poly_zero_like hx
  refine Poly.congr (a := fun i => if x i * x i = x i then x i else 0) (by poly) fun i => ?_
  unfold Idem.of
  split_ifs <;> first | rfl | contradiction

section
variable (h1 : Poly Γ fun i => (1 : K i)) (he : Poly Γ fun i => (e i).1)
include h1

/-- The cube of the rank is not longer than the description of the order. -/
private theorem bd_of_le {m : Γ.ι → ℕ} {k : ℕ} (hk : k ≤ 3)
    (le : ∀ i, m i ≤ 1000 * ((rank (K i) + 1) ^ k * leafCount (1 : K i))) : PBd Γ m :=
  PBd.of_le (n := fun i => 1000 * (8 * leafCount (1 : K i) * leafCount (1 : K i))) (by poly) fun i => by
    grw [le, succ_rank_pow_le hk]

private theorem bd_basisHt : PBd Γ fun i => basisHt (K i) :=
  bd_of_le h1 (by decide) fun _ => basisHt_le.trans (Nat.mul_le_mul_right _ (by decide))

private theorem bd_backHt : PBd Γ fun i => backHt (K i) := bd_of_le h1 le_rfl fun _ => backHt_le

private theorem bd_rank_mul_basisHt : PBd Γ fun i => rank (K i) * basisHt (K i) :=
  bd_of_le h1 le_rfl fun i => by grw [basisHt_le]; nlinarith [Nat.zero_le ((rank (K i) + 1) ^ 2 * leafCount (1 : K i))]

private theorem bd_one_part : PBd Γ fun i => leafCount (1 : Corner (e i)) := by
  have basis := bd_basisHt h1
  have back := bd_backHt h1
  refine bd_one_of_coHt (poly_table h1).leafCount (fun i => ?_) (a := fun i => backHt (K i) + (basisHt (K i) +
    leafCount (1 : K i) + LS.rank (K i) + basisHt (K i) + LS.rank (K i)) + LS.rank (K i)) (by poly) (fun i k j => ?_)
    (fun i k => ?_) ((bd_rank h1).of_le fun _ => Corner.rank_le)
  · grw [Corner.rank_le, mul_mul_le_leafCount (table (K i))]
  · refine coHt_of_incl ?_
    rw [Corner.incl_mul, Corner.incl_basisQ, Corner.incl_basisQ]
    exact ((coHt_basis k).mul (coHt_basis j)).mono (by grw [leafCount_table_le 1])
  · refine coHt_of_incl ?_
    rw [incl_star, Corner.incl_basisQ]
    exact (coHt_basis k).star.mono (by grw [leafCount_starMat_le 1]; omega)

include he in
theorem poly_partBasis : Poly Γ fun i => zgen (Corner.lattice (e i)) := by
  have lattice : Poly Γ fun i => Corner.lattice (e i) := .zspan_range h1.ring_zero (by poly)
  exact (Poly.zgen lattice).resize_small
    (.pi (lattice.enum_zrank h1.ring_zero) (TableAlg.small_coord h1 (bd_rank_mul_basisHt h1))) fun _ => coHt_basis

omit h1 in
include he in
private theorem poly_coordQ_proj (back : Poly Γ fun i => pinv (partMat (e i))) (hx : Poly Γ x) :
    Poly Γ fun i => coordQ (Corner.proj (e i) (x i)) := by
  simp only [coordQ_proj, solve]
  poly

variable (basis : Poly Γ fun i => zgen (Corner.lattice (e i)))
include basis

private theorem poly_partMat : Poly Γ fun i => partMat (e i) :=
  have rows := enum_rank h1
  have cols := basis.enum_of_fun
  .resize_ht (.const 1) rows cols (bd_basisHt h1) (fun _ => ht_partMat) (by poly [partMat])

private theorem poly_pinv_partMat : Poly Γ fun i => pinv (partMat (e i)) := by
  have mat := poly_partMat h1 basis
  poly

theorem poly_incl (hy : Poly Γ y) : Poly Γ fun i => Corner.incl (e i) (y i) := by
  have mat := poly_partMat h1 basis
  have dim := (enum_rank h1).un.bd
  refine .resize_small (TableAlg.poly_of_coord h1 ?_) (TableAlg.small_coord h1 (((bd_rank_mul_basisHt h1).add
    (dim.mul (hy.leafCount.add dim))).of_le fun i => by rw [← mul_add, add_assoc]))
        fun i => coHt_incl (coHt_leafCount (y i))
  simp only [coordQ_incl]
  poly

include he

private theorem poly_one_of_pinv (back : Poly Γ fun i => pinv (partMat (e i))) :
    Poly Γ fun i => (1 : Corner (e i)) := by
  have dim := basis.enum_of_fun
  have product : Poly (Γ.all fun i => Fin (rank (Corner (e i))) × Fin (rank (Corner (e i)))) fun p =>
      coordQ (Corner.proj (e p.1) (zgen (Corner.lattice (e p.1)) p.2.1.1 * zgen (Corner.lattice (e p.1)) p.2.1.2)) :=
    poly_coordQ_proj he.weaken back.weaken (by poly)
  have conjugate : Poly (Γ.all fun i => Fin (rank (Corner (e i)))) fun p =>
      coordQ (Corner.proj (e p.1) (star (zgen (Corner.lattice (e p.1)) p.2.1))) :=
    poly_coordQ_proj he.weaken back.weaken (by poly)
  have table_part (i) : table (Corner (e i)) = fun k => of fun l j =>
      (coordQ (Corner.proj (e i) (zgen (Corner.lattice (e i)) k * zgen (Corner.lattice (e i)) j)) l).num := by
    simp only [map_mul, ← Corner.basisQ_eq]
    rfl
  have starMat_part (i) : starMat (Corner (e i)) = of fun l k =>
      (coordQ (Corner.proj (e i) (star (zgen (Corner.lattice (e i)) k))) l).num := by
    simp only [← Corner.star_proj, ← Corner.basisQ_eq]
    rfl
  have small := bd_one_part (e := e) h1
  refine .resize (poly_one_of_data (.resize ?_ (small.of_le fun _ => leafCount_table_le 1))
    (.resize ?_ (small.of_le fun _ => leafCount_starMat_le 1))) small
  · simp only [table_part]
    poly
  · simp only [starMat_part]
    poly

/-- The order `e A` is known. -/
theorem poly_one_part : Poly Γ fun i => (1 : Corner (e i)) := by
  have back := poly_pinv_partMat h1 basis
  exact poly_one_of_pinv h1 he basis back

omit basis in
private theorem poly_proj (back : Poly Γ fun i => pinv (partMat (e i))) (one : Poly Γ fun i => (1 : Corner (e i)))
    (hx : Poly Γ x) : Poly Γ fun i => Corner.proj (e i) (x i) := by
  have dim := (enum_rank h1).un.bd
  have idem : PBd Γ fun i => idemHt (K i) := (bd_basisHt h1).of_le fun _ => Nat.le_add_left ..
  have product := (((idem.add (poly_table h1).leafCount).add dim).add hx.leafCount).add dim
  refine (TableAlg.poly_of_coord one (poly_coordQ_proj he back hx)).resize_small
    (TableAlg.small_coord one (((dim.mul (bd_backHt h1)).add (dim.mul (product.add dim))).of_le fun i => ?_))
    fun i => coHt_of_incl (Corner.incl_proj (e := e i) (x i) ▸ coHt_idem.mul (coHt_leafCount _))
  grw [Corner.rank_le, ← mul_add, add_assoc (backHt _)]

theorem poly_extend (hy : Poly Γ y) : Poly Γ fun i => Corner.extend (e i) (y i) := by
  have image := poly_incl h1 basis hy
  change Poly Γ fun i => Corner.incl (e i) (y i) + (1 - e i)
  poly

end

section
variable {e : ∀ i, order (K i)} (h1 : Poly Γ fun i => (1 : K i)) (he : Poly Γ e)
include h1 he

/-- The order `e A` and the maps between `A` and `e A` on the bases. -/
theorem poly_partFactor_maps : Poly Γ fun i => ((1 : (partFactor (e i)).carrier),
    (fun k => (partFactor (e i)).proj (basisQ (K i) k)),
      fun j => (partFactor (e i)).incl (basisQ (partFactor (e i)).carrier j)) := by
  have idem := poly_idem_of (poly_coe he)
  have basis := poly_partBasis h1 idem
  have back := poly_pinv_partMat h1 basis
  have one := poly_one_of_pinv h1 idem basis back
  have given := TableAlg.poly_basis h1
  refine one.mk (.mk (.lam (enum_rank h1) ?_) (basis.congr fun _ => funext fun _ => (Corner.incl_basisQ _).symm))
  exact poly_proj h1.weaken idem.weaken back.weaken one.weaken (given.weaken.app .var)

theorem bd_partFactor_proj (hx : Poly Γ x) : PBd Γ fun i => leafCount ((partFactor (e i)).proj (x i)) :=
  have idem := poly_idem_of (poly_coe he)
  have basis := poly_partBasis h1 idem
  (poly_proj h1 idem (poly_pinv_partMat h1 basis) (poly_one_part h1 idem basis) hx).leafCount

end

@[poly] theorem poly_toOrder (hx : Poly Γ x) : Poly Γ fun i => toOrder (x i) := by
  classical
  have zero := poly_zero_like hx
  refine poly_of_coe (Poly.congr (a := fun i => if x i ∈ order (K i) then x i else 0) (by poly) fun i => ?_)
  unfold toOrder
  split_ifs <;> rfl

@[poly] theorem poly_fieldIdems (h1 : Poly Γ fun i => (1 : K i)) : Poly Γ fun i => fieldIdems (K i) := by
  have discriminant := poly_disc (poly_tab h1)
  refine .resize_small (by poly [fieldIdems]) ((small_moderate h1).list (n := fun i => rank (K i) + 1) (by poly))
    fun i => ⟨by simpa [fieldIdems] using length_atoms _, fun e he => .of_idem (isPrimIdem_of_mem he).idem⟩

/-- The number of the fields of which `K` is the product is small. -/
theorem bd_fields (h1 : Poly Γ fun i => (1 : K i)) : PBd Γ fun i => (fieldIdems (K i)).length :=
  (enum_rank h1).un.un_succ.bd.of_le fun i => by simpa [fieldIdems] using length_atoms _

@[poly] theorem poly_primitiveIdems (h1 : Poly Γ fun i => (1 : K i)) : Poly Γ fun i => primitiveIdems (K i) := by
  classical
  have idems := poly_fieldIdems h1
  have count : PolyU Γ fun i => (fieldIdems (K i)).length := .of_bd idems.un_length.toPoly (bd_fields h1)
  have connected : Poly (Γ.ext K fun i e => e ∈ fieldIdems (K i)) fun p => connectedTo p.2.1 :=
    Poly.saturate (P := fun p e => e ∈ fieldIdems (K p.1))
      ((small_moderate h1).weaken.mono fun _ _ he => .of_idem (isPrimIdem_of_mem he).idem)
      count.weaken (by poly) (fun p => by simpa using p.2.2)
      (fun _ _ _ _ mem => mem) (by poly) (by poly [Separated])
  refine .resize_small (by poly [primitiveIdems]) ((small_moderate_order h1).list count.bd)
    fun i => ⟨(List.dedup_sublist _).length_le.trans (List.length_map _).le, fun f hf => ?_⟩
  exact .of_idem (congrArg Subtype.val (mem_primitiveIdems.1 hf).2.1)

end QL.LS
