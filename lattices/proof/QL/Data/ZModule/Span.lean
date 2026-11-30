/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.ZModule.Hermite
public import QL.Data.ZModule.Height
public import QL.Data.Matrix.Linear
public import QL.Poly.Given.Arguments

/-! # The class `PZ` and its instances `ℤ^r` and rational vector spaces

Integer combinations, spans and relations of finite families in polynomial time. -/

public section

namespace QL

open Module Submodule Matrix
open scoped Pointwise

section Class
variable {ι : Type}

/-- Integer combinations, spans and relations of finite families are computed in polynomial time. Any element shows the
group and bounds the ranks of its subgroups; the number of vectors counts apart from their size. -/
class PZ (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, ZGen (M i)] [∀ i, LawfulZGen (M i)] [∀ i,
    Enc (M i)] : Prop where
  inj : ∀ i, Enc.Injective (M i)
  rank_le : ∀ i (x : M i) (X : Submodule ℤ (M i)), finrank ℤ X ≤ leafCount x
  indices : (Ctx.fam M).Bdd fun p m => ∀ X : Submodule ℤ (M p.1), leafCount (List.finRange (finrank ℤ X)) ≤ m
  zero : Poly (.fam M) fun p => (0 : M p.1)
  comb : Poly ((Ctx.fam fun p : ι × ℕ => M p.1).all fun p => (Fin p.1.2 → M p.1.1) × (Fin p.1.2 → ℤ))
    fun p => latticePoint p.2.1.1 p.2.1.2
  span : Poly (((Ctx.fam M).all fun p => List (M p.1)).allow fun p => p.2.1.length) fun p =>
    Submodule.span ℤ {x | x ∈ p.2.1}
  ker : Poly (((Ctx.fam fun p : ι × ℕ => M p.1).all fun p => Fin p.1.2 → M p.1.1).allow fun p => p.1.1.2) fun p =>
    LinearMap.ker (latticePoint p.2.1)

instance (priority := low) PZ.comap {κ : Type} (π : κ → ι) {M : ι → Type} [∀ i, AddCommGroup (M i)]
    [∀ i, ZGen (M i)] [∀ i, LawfulZGen (M i)] [∀ i, Enc (M i)] [h : PZ M] : PZ fun k => M (π k) where
  inj _ := h.inj _
  rank_le _ := h.rank_le _
  indices := have ⟨_, hm, le⟩ := h.indices
    ⟨_, hm.via (Γ := .fam fun k => M (π k)) (fun p => ⟨π p.1, p.2⟩) .sz, fun p => le ⟨π p.1, p.2⟩⟩
  zero := h.zero.callFam (f := fun _ _ => 0) .famVar
  comb := (h.comb.comapFam₂ (Prod.map π id) :)
  span := PolyT.same (Γ := ((Ctx.fam fun k => M (π k)).all fun p => List (M (π p.1))).allow fun p => p.2.1.length)
    h.span (fun p => ⟨⟨π p.1.1, p.1.2⟩, p.2⟩) (fun _ => rfl) fun _ => rfl
  ker := PolyT.same
    (Γ := ((Ctx.fam fun p : κ × ℕ => M (π p.1)).all fun p => Fin p.1.2 → M (π p.1.1)).allow fun p => p.1.1.2)
    h.ker (fun p => ⟨⟨p.1.1.map π id, p.1.2⟩, p.2⟩) (fun _ => rfl) fun _ => rfl

end Class

/-- The encoding determines a finitely generated subgroup. -/
theorem enc_zsub_inj {M : Type} [AddCommGroup M] [ZGen M] [LawfulZGen M] [Enc M] [Enc.Injective M] {X Y : Submodule ℤ
    M} (hX : X.FG)
    (hY : Y.FG) : enc X = enc Y ↔ X = Y := by
  refine ⟨fun h => ?_, congrArg _⟩
  have same_basis : List.ofFn (zgen X) = List.ofFn (zgen Y) := congrArg Prod.snd (Enc.Injective.inj (α := M × List M) h)
  rw [← span_ofFn_zgen hX, ← span_ofFn_zgen hY, same_basis]

instance {r : ℕ} : Enc.Injective (Submodule ℤ (Fin r → ℤ)) :=
  ⟨fun _ _ => (enc_zsub_inj .of_finite .of_finite).1⟩

variable {Γ : Ctx} {M J : Γ.ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, ZGen (M i)] [∀ i, LawfulZGen (M i)]
  [∀ i, Enc (M i)] [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] {X : ∀ i, Submodule ℤ (M i)} {n : Γ.ι → ℕ}

namespace Poly

/-! ## The instances -/

section Int

private theorem span_withOne {n r : ℕ} (g : Fin n → Fin r → ℤ) :
    span ℤ {x | x ∈ (List.finRange n).map (withOne g).row} = QL.rowSpan (withOne g) :=
  congrArg _ (Set.ext fun _ => by simp)

theorem enum_add {m : Γ.ι → ℕ} (hm : PolyEnum Γ fun i => Fin (m i)) (hn : PolyEnum Γ fun i => Fin (n i)) :
    PolyEnum Γ fun i => Fin (m i + n i) :=
  resize (PolyEnum.fin (hm.un.un_add hn.un))
    (((PBd.const 6).mul (hm.leafCount.add hn.leafCount)).of_le fun _ => leafCount_finRange_add_le ..)

variable {r : Γ.ι → ℕ} {g : ∀ i, Fin (n i) → Fin (r i) → ℤ} (hr : PolyEnum Γ fun i => Fin (r i)) (hg : Poly Γ g)
include hr hg

private theorem comb_int {z} (hz : Poly Γ z) : Poly Γ fun i => latticePoint (g i) (z i) := by
  refine (vecMul (const 1) hr hz hg.matrix_of).congr fun _ => funext fun _ => ?_
  simp [latticePoint_apply, Matrix.vecMul, _root_.dotProduct]

omit hr in
theorem withOne : Poly Γ fun i => withOne (g i) :=
  have hn := hg.enum_of_fun
  lam hn ((hg.weaken.app var).fin_append (pi_single hn.weaken var (const 1) (const 0)))

omit hg in
private theorem relationPart (hn : PolyEnum Γ fun i => Fin (n i)) :
    Poly (Γ.all fun i => Fin (r i + n i) → ℤ) fun p => relationPart p.2.1 := by
  have row : Poly (Γ.all fun i => Fin (r i + n i) → ℤ) fun p => p.2.1 := var
  have left_zero : Poly (Γ.all fun i => Fin (r i + n i) → ℤ) fun p => ∀ j, p.2.1 (.castAdd _ j) = 0 :=
    forall_enum hr.weaken ((row.weaken.app var.fin_castAdd).eq (const 0))
  refine lam hn.weaken (ite' left_zero.weaken ?_ (const 0))
  exact row.weaken.app (hr.un.toPoly.weaken.weaken.fin_natAdd var)

omit hr hg in
private theorem weight_withOne {n r : ℕ} (g : Fin n → Fin r → ℤ) :
    Weight ((List.finRange n).map (QL.withOne g).row) (QL.leafCount g + n * n.size) := by
  have left (l) : (fun c => (QL.withOne g).row l (.castAdd n c)) = g l := funext fun c => by simp [QL.withOne]
  refine .of_sum (fun x => QL.leafCount (fun c => x (.castAdd n c)) + n.size) (List.forall_mem_map.2 fun l _ => ?_) ?_
  · rw [left]
    refine ⟨?_, abs_withOne_le (one_le_pow₀ one_le_two) fun c =>
      abs_le_of_leafCount ((leafCount_apply_le (g l) c).trans (Nat.le_add_right ..))⟩
    have cols : r < 2 ^ QL.leafCount (g l) := (dim_le_leafCount (g l)).trans_lt Nat.lt_two_pow_self
    have sum_le : r + n ≤ 2 ^ (QL.leafCount (g l) + n.size) := by
      rw [pow_add]
      nlinarith [n.lt_size_self]
    exact_mod_cast sum_le
  · simp only [List.map_map, Function.comp_def, left, List.sum_map_add, List.map_const', List.sum_replicate_nat,
      List.length_finRange]
    exact Nat.add_le_add_right (sum_leafCount_le g) _

/-- The relations are read off the Hermite normal form of `(g | 1)`, whose entries have `5 W` bits. -/
private theorem ker_of_weight {b W : Γ.ι → ℕ} (hn : PolyEnum Γ fun i => Fin (n i)) (count : PBd Γ n)
    (dims : PBd Γ fun i => r i + n i) (hb : PBd Γ b) (bounded : ∀ i l c, |g i l c| ≤ 2 ^ b i) (hW : PBd Γ W)
    (weight : ∀ i, Weight ((List.finRange (n i)).map (QL.withOne (g i)).row) (W i)) :
    Poly Γ fun i => LinearMap.ker (latticePoint (g i)) := by
  have bits := (PBd.const 5).mul hW
  have rows : Poly Γ fun i => (List.finRange (n i)).map (QL.withOne (g i)).row :=
    values (f := fun i => (QL.withOne (g i)).row) (withOne hg)
  let Z i := span ℤ {x | x ∈ (List.finRange (n i)).map (QL.withOne (g i)).row}
  have rank i : finrank ℤ (Z i) ≤ n i := by
    rw [show Z i = _ from span_withOne _]
    exact (finrank_range_le_card (R := ℤ) (QL.withOne (g i)).row).trans_eq (Fintype.card_fin _)
  have short : Small Γ _ fun i x => x ∈ (List.finRange (n i)).map (QL.withOne (g i)).row :=
    (Small.finPi dims (.int_abs_le_two_pow hb)).mono fun i => List.forall_mem_map.2 fun l _ =>
      abs_withOne_le (one_le_pow₀ one_le_two) (bounded i l)
  have hZ : Poly Γ Z := intSpan_weight (enum_add hr hn) dims rows (count.of_le (by simp)) short hW weight
    (count.mul (enum_add hr hn).leafCount) (fun i => Nat.mul_le_mul_right _ (rank i)) (count.mul dims)
    fun i => Nat.mul_le_mul_right _ (rank i)
  have basis i := (weight i).abs_zgen_le
  let L i := (List.ofFn (QL.zgen (Z i))).map QL.relationPart
  have length i : (L i).length ≤ n i := by simpa [L] using rank i
  have entries i : ∀ x ∈ L i, ∀ c, |x c| ≤ 2 ^ (5 * W i) := by
    refine List.forall_mem_map.2 (List.forall_mem_ofFn_iff.2 fun k c => ?_)
    unfold QL.relationPart
    split
    exacts [basis i k _, by simp]
  have hL : Poly Γ L := (hZ.zgen_list.list_map_small (count.of_le (by simpa using rank))
    ((Small.finPi dims (.int_abs_le_two_pow bits)).mono fun i => List.forall_mem_ofFn_iff.2 (basis i))
    (relationPart hr hn).ofAll).resize_small ((Small.finPi count (.int_abs_le_two_pow bits)).list count)
      fun i => ⟨length i, entries i⟩
  refine (intSpan_bits hn count hL (count.of_le length) bits entries).congr fun i => ?_
  rw [show LinearMap.ker _ = relations (g i) from rfl, relations_int, ← span_withOne]
  exact congrArg (span ℤ) (Set.ext fun _ => by simp only [L, List.map_ofFn, Set.mem_ofPred, List.mem_ofFn]; rfl)

private theorem ker_int (count : PBd Γ n) : Poly Γ fun i => LinearMap.ker (latticePoint (g i)) :=
  ker_of_weight hr hg (.fin (hg.un_dim.resize count.leafCount_un)) count (hr.un.bd.add count) hg.leafCount
    (fun i => abs_entry_le_leafCount (of (g i))) (hg.leafCount.add (count.mul count.lg)) fun _ => weight_withOne _

omit hg in
private theorem span_int {l : ∀ i, List (Fin (r i) → ℤ)} (hl : Poly Γ l) (count : PBd Γ fun i => (l i).length) :
    Poly Γ fun i => span ℤ {x | x ∈ l i} :=
  have dim := hr.un.bd
  have rank i : finrank ℤ (span ℤ {x | x ∈ l i}) ≤ r i := (finrank_le _).trans_eq (finrank_fin_fun ℤ)
  intSpan_weight hr dim hl count (.mem hl) hl.leafCount (fun _ => .leafCount _) (dim.mul hr.leafCount)
    (fun i => Nat.mul_le_mul_right _ (rank i)) (dim.mul dim) fun i => Nat.mul_le_mul_right _ (rank i)

end Int

end Poly

open Poly in
instance PZ.int {ι : Type} {r : ι → ℕ} : PZ fun i => Fin (r i) → ℤ where
  inj _ := inferInstance
  rank_le _ x X := (X.finrank_le.trans_eq (finrank_fin_fun ℤ)).trans (dim_le_leafCount x)
  indices := ⟨_, .sz, fun p X =>
    (leafCount_finRange_mono (X.finrank_le.trans_eq (finrank_fin_fun ℤ))).trans (leafCount_enum_le p.2)⟩
  zero := pi_zero famVar.enum_of_fun (const 0)
  comb := comb_int (famVar (β := fun p : ι × ℕ => Fin (r p.1) → ℤ)).enum_of_fun.weaken var.fst var.snd
  span := span_int ((famVar (β := fun i => Fin (r i) → ℤ)).enum_of_fun.weaken.allow _) (var.allow _) (.allowed ..)
  ker := ker_int ((famVar (β := fun p : ι × ℕ => Fin (r p.1) → ℤ)).enum_of_fun.weaken.allow _) (var.allow _)
    (.allowed ..)

namespace Poly

section Rat
variable {V : Γ.ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] [∀ i, QCoord (V i)] [∀ i, Enc (V i)]
  [PCoord V] {x : ∀ i, V i} {g : ∀ i, Fin (n i) → V i} (hx : Poly Γ x)
include hx

private theorem zero_rat : Poly Γ fun i => (0 : V i) := by
  refine resize (hx.of_qcoord ((pi_zero hx.qcoord.enum_of_fun (const 0)).congr fun _ => (map_zero _).symm))
    ((hx.leafCount.add (hx.leafCount.mul (.const (QL.leafCount (0 : ℚ))))).of_le fun i => ?_)
  refine (PCoord.le_vals i (x i) 0).trans (Nat.add_le_add_left ?_ _)
  simpa [vals] using Nat.mul_le_mul_right _ (PCoord.vals_le i (x i)).1

omit hx in
/-- The zero vector bounds the dimension. -/
theorem _root_.QL.PBd.qdim (hx : Poly Γ x) : PBd Γ fun i => QCoord.dim (V i) :=
  hx.leafCount.of_le fun i => (PCoord.vals_le i _).1

omit hx

variable {l : ∀ i, List (V i)}

include hx in
private theorem comb_rat (hg : Poly Γ g) {z} (hz : Poly Γ z) : Poly Γ fun i => latticePoint (g i) (z i) := by
  have hν := hx.qcoord.enum_of_fun
  have rows : Poly Γ fun i j => QL.qcoord (g i j) := hg.fun_map (φ := fun _ v => QL.qcoord v) (var.qcoord_of hν.weaken)
  have bits := (hz.leafCount.add hg.leafCount).add hg.un_dim.bd
  have height i := (coordHt_family (g i)).combinations (b := QL.leafCount (z i))
  have member i : ∃ y : Fin (n i) → ℤ, (∀ t, |y t| ≤ 2 ^ QL.leafCount (z i)) ∧
      latticePoint (g i) (z i) = latticePoint (g i) y := ⟨_, fun t => abs_le_of_leafCount (leafCount_apply_le _ t), rfl⟩
  refine (hx.of_qcoord ((vecMul (const 1) hν hz.fun_intCast rows.matrix_of).congr fun _ => ?_)).resize_small
    (.coords hx.zero_rat (.qdim hx) bits bits)
    fun i j => ⟨(height i).den_le _ (member i) j, (height i).abs_le _ (member i) j⟩
  funext
  simp [latticePoint_apply, Matrix.vecMul, _root_.dotProduct, map_zsmul]

/-- The least common multiple of the denominators. -/
private theorem zDen_list (hl : Poly Γ l) : Poly Γ fun i => zDen (span ℤ {x | x ∈ l i}) := by
  have denominators : Poly Γ fun i => (l i).flatMap fun v => Enumeration.list.map fun j => (QL.qcoord v j).den :=
    hl.list_flatMap (var.qcoord.fun_map (φ := fun _ => Rat.den) var.rat_den).values
  refine denominators.nat_list_lcm.congr fun i => eq_of_forall_dvd fun d => ?_
  rw [← Set.range_list_get, QL.zDen_span, Matrix.den_dvd_iff]
  simp only [List.foldr_lcm_dvd, List.forall_mem_flatMap, List.forall_mem_map, List.forall_mem_iff_get (l := l i),
    Enumeration.complete, true_imp_iff, Matrix.of_apply]

theorem zDen {X : ∀ i, Submodule ℤ (V i)} (hX : Poly Γ X) (fg : ∀ i, (X i).FG) : Poly Γ fun i => zDen (X i) :=
  (zDen_list hX.zgen_list).congr fun i => congrArg _ (span_ofFn_zgen (fg i))

/-- The relations between `n` vectors of height `m`: the bounds are polynomials in `n`, `m` and the dimension. -/
theorem zker_of_ht {m : Γ.ι → ℕ} (h0 : Poly Γ fun i => (0 : V i)) (dim : PBd Γ fun i => QCoord.dim (V i))
    (hn : PolyEnum Γ fun i => Fin (n i)) (count : PBd Γ n) (hg : Poly Γ g) (hm : PBd Γ m)
    (height : ∀ i, CoordHt (m i) (Set.range (g i))) (hν : Known h0.enum_dim := by poly) :
    Poly Γ fun i => LinearMap.ker (latticePoint (g i)) := by
  replace hg := hg.resize_min (.finPi count (.coords h0 dim hm hm)) fun i l j =>
    ⟨(height i).den_le _ ⟨l, rfl⟩ j, (height i).abs_le _ ⟨l, rfl⟩ j⟩
  have fg i : (span ℤ (Set.range (g i))).FG := fg_span (Set.finite_range _)
  have den : Poly Γ fun i => QL.zDen (span ℤ (Set.range (g i))) :=
    resize_small ((zDen_list hg.values).congr fun _ => congrArg _ (congrArg _ (Set.ext fun _ => by simp)))
      (.nat_le_two_pow hm) fun i => (height i).zDen_le (fg i)
  have entries i l := (height i).abs_zNum_le (fg i) _ ⟨l, rfl⟩
  have digits := hm.add hm
  have dims := dim.add count
  have numerators := (hg.fun_map (φ := fun i => QL.zNum (QL.zDen (span ℤ (Set.range (g i)))))
    (zNum den.weaken var (weaken hν))) |>.resize_min (.finPi count (.finPi dim (.int_abs_le_two_pow digits))) entries
  refine (ker_of_weight hν numerators hn count dims digits entries (count.mul (digits.add dims)) fun i => ?_).congr
    fun _ => (relations_rat _ rfl).symm
  simpa using Weight.of_le (l := (List.finRange (n i)).map (QL.withOne _).row)
    (List.forall_mem_map.2 fun l _ => abs_withOne_le (one_le_pow₀ one_le_two) (entries i l))

include hx in
private theorem ker_rat (hg : Poly Γ g) (count : PBd Γ n) : Poly Γ fun i => LinearMap.ker (latticePoint (g i)) :=
  zker_of_ht hx.zero_rat (.qdim hx) (.fin (hg.un_dim.resize count.leafCount_un)) count hg hg.leafCount
    (fun i => coordHt_family (g i)) hx.qcoord.enum_of_fun

omit [∀ i, Enc (V i)] [PCoord V] in
/-- The basis of a span, from the HNF basis of the numerators. -/
private theorem ofFn_zgen_span {i} (l : List (V i)) {d} (hd : d = QL.zDen (span ℤ (Set.range l.get))) :
    (List.ofFn (QL.zgen (span ℤ {x | x ∈ l.map (QL.zNum d)}))).map (QL.zDiv (V i) d) =
      List.ofFn (QL.zgen (span ℤ {x | x ∈ l})) := by
  subst hd
  have numerators (d) : {x | x ∈ l.map (QL.zNum d)} = Set.range fun k => QL.zNum d (l.get k) := by
    ext
    exact List.mem_map.trans (by simp only [List.mem_iff_get, Set.mem_range, exists_exists_eq_and])
  have rank_eq := finrank_zInt (fg_span (R := ℤ) (Set.finite_range l.get))
  rw [numerators, ← Set.range_list_get, List.map_ofFn, zgen_rat, QL.zgen_int]
  unfold zBasis
  rw [zInt_span _ rfl] at rank_eq ⊢
  generalize finrank ℤ (span ℤ (Set.range l.get)) = r at rank_eq
  subst rank_eq
  rfl

/-- The span of `c` vectors of height `m`: the bounds are polynomials in `c`, `m` and the dimension. -/
theorem zspan_list_of_ht {m : Γ.ι → ℕ} (h0 : Poly Γ fun i => (0 : V i)) (dim : PBd Γ fun i => QCoord.dim (V i))
    (hl : Poly Γ l) (count : PBd Γ fun i => (l i).length) (hm : PBd Γ m) (height : ∀ i, CoordHt (m i) {x | x ∈ l i})
    (hν : Known h0.enum_dim := by poly) : Poly Γ fun i => span ℤ {x | x ∈ l i} := by
  have fg i : (span ℤ {x | x ∈ l i}).FG := fg_span (List.finite_toSet _)
  have den := (zDen_list hl).resize_small (.nat_le_two_pow hm) fun i => (height i).zDen_le (fg i)
  have numerators := intSpan_bits hν dim
    (hl.list_map (f := fun i => QL.zNum (QL.zDen (span ℤ {x | x ∈ l i}))) (zNum den.weaken var (weaken hν)))
    (count.of_le (by simp)) (hm.add hm) fun i => List.forall_mem_map.2 ((height i).abs_zNum_le (fg i))
  refine resize_small ((h0.mk (numerators.zgen_list.list_map
    (f := fun i => QL.zDiv (V i) (QL.zDen (span ℤ {x | x ∈ l i}))) (zDiv h0.weaken den.weaken var))).of_enc fun i =>
      congrArg (fun l => QL.enc ((0 : V i), l)) (ofFn_zgen_span (l i) (by rw [Set.range_list_get])))
    (.basis h0 dim (dim.basisBits hm)) fun i => ⟨fg i, (height i).basis (fg i) rfl⟩

include hx in
private theorem span_rat (hl : Poly Γ l) (count : PBd Γ fun i => (l i).length) :
    Poly Γ fun i => span ℤ {x | x ∈ l i} :=
  zspan_list_of_ht hx.zero_rat (.qdim hx) hl count hl.leafCount (fun i => coordHt_list (l i))
    hx.qcoord.enum_of_fun

end Rat

end Poly

open Poly in
instance PZ.rat {ι : Type} {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] [∀ i, QCoord (V i)]
    [∀ i, Enc (V i)] [PCoord V] : PZ V where
  inj := PCoord.inj
  rank_le i x X := (finrank_le_qdim X).trans (PCoord.vals_le i x).1
  indices := ⟨_, famVar.qcoord.enum_of_fun.leafCount, fun _ X => leafCount_finRange_mono (finrank_le_qdim X)⟩
  zero := famVar.zero_rat
  comb := comb_rat (famVar (β := fun p : ι × ℕ => V p.1)).weaken var.fst var.snd
  span := span_rat (famVar.weaken.allow _) (var.allow _) (.allowed ..)
  ker := ker_rat ((famVar (β := fun p : ι × ℕ => V p.1)).weaken.allow _) (var.allow _) (.allowed ..)

end QL
