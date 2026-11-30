/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Field.Near

/-! # Fractional ideals in polynomial time, however they are written

The field is given by its multiplication table, and an ideal is computed through its additive group. The hypothesis
`h1 : Poly Γ fun i => (1 : K i)` says that the field is known. -/

public section

namespace QL.NumberFields

open NumberField Module Matrix FractionalIdeal TableAlg
open scoped nonZeroDivisors

attribute [local instance] toQCoord pCoord pField

section One

variable {K : Type} [Field K] [NumberField K] [Enc K] {n : ℕ} {β : Basis (Fin n) ℚ K} [TableAlg K β]
  {I : FractionalIdealOf K}

theorem isIdealBasis_rankBasis (hI : I ≠ 0) : IsIdealBasis I (rankBasis n (grp I)) :=
  have rank : finrank ℤ (grp I) = n := (finrank_grp hI).trans ((finrank_eq_card_basis β).trans (Fintype.card_fin n))
  isIdealBasis_of_span hI ((LinearIndependent.iff_fractionRing ℤ ℚ).1 (linearIndependent_rankBasis (fg_grp I) rank))
    (span_rankBasis (fg_grp I) rank.le)

theorem rankBasis_zero : rankBasis n (grp (0 : FractionalIdealOf K)) = 0 :=
  funext fun i => by simpa [grp] using rankBasis_mem (fg_grp (0 : FractionalIdealOf K)) i

private theorem span_rankBasis_grp (I : FractionalIdealOf K) : Submodule.span ℤ
    (Set.range (rankBasis n (grp I))) = grp I :=
  span_rankBasis (fg_grp I) (finrank_le_qdim _)

private theorem grp_vee (I : FractionalIdealOf K) :
    Submodule.span ℤ (Set.range (traceDualBasis (rankBasis n (grp I)))) = grp (vee I) := by
  rcases eq_or_ne I 0 with rfl | h
  · rw [rankBasis_zero, vee, _root_.inv_zero, zero_mul]
    refine (Submodule.span_eq_bot.2 (Set.forall_mem_range.2 fun i => ?_)).trans (by simp [grp])
    simp [traceDualBasis]
  · exact (isIdealBasis_rankBasis h).traceDual.span_eq

private theorem ht_traceMatrix {m a : ℕ} {b : Fin m → K} (h : HtOn a (· ∈ Set.range b)) :
    Ht (n + (a + a)) (Algebra.traceMatrix ℚ b) :=
  (h.mul h).trace.ht fun j l => ⟨_, ⟨_, _, ⟨j, rfl⟩, ⟨l, rfl⟩, rfl⟩, rfl⟩

private theorem htOn_traceDualBasis {m a : ℕ} {b : Fin m → K} (h : HtOn a (· ∈ Set.range b)) :
    HtOn (m * (2 * (n + (a + a)) + m) + a + m) (· ∈ Set.range (traceDualBasis b)) := by
  refine (((HtOn.ratCast' (K := K) (ht_traceMatrix h).inv).dot h
    ((Fintype.card_fin m).trans_le m.lt_two_pow_self.le)).of_le (by rw [Fintype.card_fin])).mono ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨fun l => (Algebra.traceMatrix ℚ b)⁻¹ j l, b, fun l => ⟨_, ⟨j, l, rfl⟩, rfl⟩, fun l => ⟨l, rfl⟩,
    by simp only [traceDualBasis, Rat.smul_def, dotProduct]⟩

private theorem htOn_range {m : ℕ} (b : Fin m → K) : HtOn (leafCount b) (· ∈ Set.range b) :=
  (HtOn.values b).mono fun _ h => h.imp fun _ => .symm

private theorem Near.htOn_rankBasis [Maximal K] {a e : ℕ} (h : Near a I) (le : n + head K + slack K ≤ e) :
    HtOn (e + a) (· ∈ Set.range (rankBasis n (grp I))) := by
  rcases eq_or_ne I 0 with rfl | ne
  · exact ⟨1, one_pos, Nat.one_le_two_pow, fun _ ⟨j, e⟩ => by simpa [← e, rankBasis_zero] using Tame.zero (R := K)⟩
  have rank : finrank ℤ (grp I) = n := (finrank_grp ne).trans ((finrank_eq_card_basis β).trans (Fintype.card_fin n))
  refine ((HtOn.of_coord (K := K) h.coordHt).of_le (by omega)).mono ?_
  rintro _ ⟨j, rfl⟩ l
  exact ⟨_, ⟨j.cast rank.symm, (rankBasis_of_lt (rank.symm ▸ j.2)).symm⟩, l, rfl⟩

private theorem isIdealBasis_table [Maximal K] : IsIdealBasis (1 : FractionalIdealOf K) β :=
  isIdealBasis_of_span one_ne_zero β.linearIndependent
    (span_basis.trans ((orderGrp_eq K).trans (congrArg _ coe_one.symm)))

theorem absNorm_eq [Maximal K] (I : FractionalIdealOf K) :
    absNorm I = |(of fun i j => β.equivFun (rankBasis n (grp I) j) i).det| := by
  rcases eq_or_ne I 0 with rfl | h
  · have : Nonempty (Fin n) := β.index_nonempty
    simp [rankBasis_zero, show (of fun _ _ : Fin n => (0 : ℚ)) = 0 from rfl]
  · exact (isIdealBasis_rankBasis h).absNorm_eq isIdealBasis_table

private theorem dim_le : n + head K + slack K ≤ 2 * leafCount (1 : K) := by
  have pos : 0 < n := (Fintype.card_fin n).symm.trans (finrank_eq_card_basis β).symm ▸ finrank_pos
  linarith [(Nat.le_mul_of_pos_left _ pos).trans (slack_le K), dim_add_head_le (1 : K),
    TableAlg.dim_le_leafCount (1 : K)]

end One

/-- An ideal and its additive group are computed from each other, and ideals near the ring of integers are short. -/
class PIdeal {ι : Type} (K : ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Enc (K i)]
    {n : outParam (ι → ℕ)} {β : outParam (∀ i, Basis (Fin (n i)) ℚ (K i))} [∀ i, TableAlg (K i) (β i)]
    [∀ i, Enc (FractionalIdealOf (K i))] : Prop where
  grp {Γ : Ctx} (π : Γ.ι → ι) {I : ∀ i, FractionalIdealOf (K (π i))} :
    (Poly Γ fun i => (1 : K (π i))) → Poly Γ I → Poly Γ fun i => grp (I i)
  of_grp {Γ : Ctx} (π : Γ.ι → ι) {I : ∀ i, FractionalIdealOf (K (π i))} :
    (Poly Γ fun i => NumberFields.grp (I i)) → Poly Γ I
  near {Γ : Ctx} (π : Γ.ι → ι) {I : ∀ i, FractionalIdealOf (K (π i))} :
    (Poly Γ fun i => (1 : K (π i))) → Poly Γ I → Γ.Bdd fun i m => Near m (I i)
  small {Γ : Ctx} (π : Γ.ι → ι) {m : Γ.ι → ℕ} : (Poly Γ fun i => (1 : K (π i))) → PBd Γ m →
    Small Γ (fun i => FractionalIdealOf (K (π i))) fun i => Near (m i)

variable {Γ : Ctx} {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Enc (K i)] {n : Γ.ι → ℕ}
  {β : ∀ i, Basis (Fin (n i)) ℚ (K i)} [∀ i, TableAlg (K i) (β i)] [PTableAlg K β] [∀ i, Maximal (K i)]
  {m : Γ.ι → ℕ} {b : ∀ i, Fin (m i) → K i} {x : ∀ i, K i} (h1 : Poly Γ fun i => (1 : K i))

/-! ## Dual families -/

section
include h1 β

omit [∀ i, Maximal (K i)] in
/-- The dual family, when the inverse of the matrix of the trace form is at hand. -/
theorem poly_dualFam_of (hb : Poly Γ b) (inverse : Poly Γ fun i => (Algebra.traceMatrix ℚ (b i))⁻¹) :
    Poly Γ fun i => traceDualBasis (b i) := by
  have hm := hb.enum_of_fun
  refine .resize_htVec h1 hm ?_ (fun i => (htOn_traceDualBasis (htOn_range (b i))).mono fun _ h => h.imp fun _ => .symm)
    (by poly [traceDualBasis])
  have := bd_dim h1
  have := hm.un.bd
  poly

variable {a e : Γ.ι → ℕ} (he : PBd Γ e) (le : ∀ i, n i + head (K i) + slack (K i) ≤ e i)
  (hν : PolyEnum Γ fun i => Fin (n i))

omit [PTableAlg K β] [∀ i, Maximal (K i)] h1 in
include he le in
private theorem bd_dim_of : PBd Γ n := he.of_le fun i => (le_self_add.trans le_self_add).trans (le i)

omit [PTableAlg K β] [∀ i, Maximal (K i)] in
private theorem small_of_htOn {S : ∀ i, K i → Prop} (dim : PBd Γ n) (ha : PBd Γ a) (h : ∀ i, HtOn (a i) (S i)) :
    Small Γ K S :=
  .of_le (((PBd.const 2).mul h1.leafCount).add (((PBd.const 6).mul dim).mul (ha.add (.const 1))))
    fun i _ => (h i).leafCount_le_dim

omit [∀ i, Maximal (K i)] in
/-- The products of the members of two families of known height. -/
private theorem poly_products {a' m' : Γ.ι → ℕ} {c : ∀ i, Fin (m' i) → K i} (dim : PBd Γ n) (hb : Poly Γ b)
    (hc : Poly Γ c) (ha : PBd Γ a) (ha' : PBd Γ a') (left : ∀ i, HtOn (a i) (· ∈ Set.range (b i)))
    (right : ∀ i, HtOn (a' i) (· ∈ Set.range (c i))) :
    Poly (Γ.all fun i => Fin (m i) × Fin (m' i)) fun p => b p.1 p.2.1.1 * c p.1 p.2.1.2 :=
  (((hb.weaken.app Poly.var.fst).resize_small (small_of_htOn h1.weaken dim.weaken ha.weaken fun p => left p.1)
    fun _ => ⟨_, rfl⟩).ring_mul
    ((hc.weaken.app Poly.var.snd).resize_small (small_of_htOn h1.weaken dim.weaken ha'.weaken fun p => right p.1)
      fun _ => ⟨_, rfl⟩) h1.weaken).resize_small
    (small_of_htOn h1.weaken dim.weaken (ha.add ha').weaken fun p => (left p.1).mul (right p.1))
    fun _ => ⟨_, _, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl⟩

omit [∀ i, Maximal (K i)] in
private theorem dualFam_of_ht (dim : PBd Γ n) (hb : Poly Γ b) (places : PolyEnum Γ fun i => Fin (m i)) (hm : PBd Γ m)
    (ha : PBd Γ a) (height : ∀ i, HtOn (a i) (· ∈ Set.range (b i))) : Poly Γ fun i => traceDualBasis (b i) := by
  have digits := dim.add (ha.add ha)
  have inverse := hm.mul (((PBd.const 2).mul digits).add hm)
  have traces : Poly Γ fun i => Algebra.traceMatrix ℚ (b i) :=
    (Poly.matrix_ext places places (poly_trace (poly_products h1 dim hb hb ha ha height height) h1.weaken)).resize_ratHt
      hm hm digits fun i => ht_traceMatrix (height i)
  exact (poly_dualFam_of h1 hb ((traces.matrix_inv (.const 1) places).resize_ratHt hm hm inverse
    fun i => (ht_traceMatrix (height i)).inv.mono (by rw [Fintype.card_fin]))).resize_small
    (.finPi hm (small_of_htOn h1 dim ((inverse.add ha).add hm) fun i => htOn_traceDualBasis (height i)))
    fun _ j => ⟨j, rfl⟩

omit [∀ i, Maximal (K i)] in
@[poly] theorem poly_dualFam (hb : Poly Γ b) : Poly Γ fun i => traceDualBasis (b i) :=
  dualFam_of_ht h1 (bd_dim h1) hb hb.enum_of_fun hb.enum_of_fun.un.bd hb.leafCount fun i => htOn_range (b i)

omit [∀ i, Maximal (K i)] in
include he le hν in
/-- The group spanned by a family of known height. -/
private theorem poly_span_of_ht {κ : Γ.ι → Type} [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)] {g : ∀ i, κ i → K i}
    (hg : Poly Γ g) (count : PBd Γ fun i => Enumeration.card (κ i)) (ha : PBd Γ a)
    (height : ∀ i, HtOn (a i) (· ∈ Set.range (g i))) : Poly Γ fun i => Submodule.span ℤ (Set.range (g i)) :=
  have same i : {x | x ∈ Enumeration.list.map (g i)} = Set.range (g i) := Set.ext fun _ => by simp
  (Poly.zspan_list_of_ht h1.ring_zero (bd_dim_of he le) hg.values (count.of_le fun _ => (List.length_map _).le)
    (ha.add he) (fun i => same i ▸ ((height i).coord_slack.of_le (by have := le i; omega)).mono
      fun _ ⟨x, hx, j, eq⟩ => ⟨x, j, hx, eq⟩) hν).congr fun i => congrArg _ (same i)

end

/-! ## Ideals -/

variable [∀ i, Enc (FractionalIdealOf (K i))] [PIdeal K] {I J : ∀ i, FractionalIdealOf (K i)}

include h1 β

section
omit [PTableAlg K β] [∀ i, Maximal (K i)]

theorem small_near (hm : PBd Γ m) : Small Γ (fun i => FractionalIdealOf (K i)) fun i => Near (m i) :=
  PIdeal.small id h1 hm

theorem exists_near (hI : Poly Γ I) : Γ.Bdd fun i m => Near m (I i) := PIdeal.near id h1 hI

end

section
variable {a e : Γ.ι → ℕ} (ha : PBd Γ a) (near : ∀ i, Near (a i) (I i))
include ha near

omit [∀ i, Enc (FractionalIdealOf (K i))] [PIdeal K] in
private theorem resize_grp (dim : PBd Γ n) (h : Poly Γ fun i => grp (I i)) : Poly Γ fun i => grp (I i) :=
  h.resize_small (small_coordHt h1 dim (by poly)) fun i => ⟨fg_grp _, (near i).coordHt⟩

/-- An ideal near the ring of integers, from its group: both are short. -/
private theorem of_grp_near (dim : PBd Γ n) (h : Poly Γ fun i => grp (I i)) : Poly Γ I :=
  (PIdeal.of_grp id (resize_grp h1 ha near dim h)).resize_small (small_near h1 ha) near

omit [∀ i, Enc (FractionalIdealOf (K i))] [PIdeal K]

variable (he : PBd Γ e) (le : ∀ i, n i + head (K i) + slack (K i) ≤ e i) (hν : PolyEnum Γ fun i => Fin (n i))
  (hI : Poly Γ fun i => grp (I i))
include he le hν hI

private theorem grp_dual : Poly Γ fun i => grp (vee (I i)) := by
  have dim := bd_dim_of he le
  have height i := (near i).htOn_rankBasis (le i)
  have digits := he.add ha
  have basis := ((resize_grp h1 ha near dim hI).rankBasis hν).resize_small
    (.finPi dim (small_of_htOn h1 dim digits height)) fun _ j => ⟨j, rfl⟩
  exact (poly_span_of_ht h1 he le hν (dualFam_of_ht h1 dim basis hν dim digits height) (dim.of_le (by simp))
    (((dim.mul (((PBd.const 2).mul (dim.add (digits.add digits))).add dim)).add digits).add dim)
    fun i => htOn_traceDualBasis (height i)).congr fun _ => grp_vee _

private theorem grp_mul {a' : Γ.ι → ℕ} (ha' : PBd Γ a') (near' : ∀ i, Near (a' i) (J i))
    (hJ : Poly Γ fun i => grp (J i)) : Poly Γ fun i => grp (I i * J i) :=
  have dim := bd_dim_of he le
  have left i := (near i).htOn_rankBasis (le i)
  have right i := (near' i).htOn_rankBasis (le i)
  have products := poly_products h1 dim ((resize_grp h1 ha near dim hI).rankBasis hν)
    ((resize_grp h1 ha' near' dim hJ).rankBasis hν) (he.add ha) (he.add ha') left right
  (poly_span_of_ht h1 he le hν (.lam (hν.prod hν) products)
    ((dim.mul dim).of_le (by simp [Enumeration.card_eq])) ((he.add ha).add (he.add ha')) fun i =>
      ((left i).mul (right i)).mono fun _ ⟨p, e⟩ => ⟨_, _, ⟨p.1, rfl⟩, ⟨p.2, rfl⟩, e.symm⟩).congr fun i =>
    (span_mul_eq (span_rankBasis_grp (I i)) (span_rankBasis_grp (J i))).trans (congrArg _ (coe_mul ..).symm)

end

section
variable {e : Γ.ι → ℕ} (he : PBd Γ e) (le : ∀ i, n i + head (K i) + slack (K i) ≤ e i)
  (hν : PolyEnum Γ fun i => Fin (n i))
include he le hν

/-- The ideal that a family spans, given the indices of the basis and a bound for the degree and the description of the
field. -/
theorem poly_spanIdeal_of_dim (hb : Poly Γ b) (places : PolyEnum Γ fun i => Fin (m i)) :
    Poly Γ fun i => spanIdeal (b i) :=
  have dim := bd_dim_of he le
  have left i : HtOn (leafCount (1 : K i)) (· ∈ Set.range (β i)) := (htOn_basis 1).mono fun _ h => h.imp fun _ => .symm
  have right i := htOn_range (b i)
  have products := poly_products h1 dim (poly_basis h1) hb h1.leafCount hb.leafCount left right
  of_grp_near h1 ((dim.mul ((PBd.const 2).mul hb.leafCount)).add hb.leafCount)
    (fun i => .of_span (right i) (coe_spanIdeal _).symm) dim
    ((poly_span_of_ht h1 he le hν (.lam (hν.prod places) products)
      ((dim.mul places.un.bd).of_le (by simp [Enumeration.card_eq])) (h1.leafCount.add hb.leafCount) fun i =>
        ((left i).mul (right i)).mono fun _ ⟨p, e⟩ => ⟨_, _, ⟨p.1, rfl⟩, ⟨p.2, rfl⟩, e.symm⟩).congr fun i =>
      (span_smul_eq (span_basis.trans (orderGrp_eq (K i))) rfl).trans
        (congrArg _ ((Submodule.one_smul _).trans (coe_spanIdeal _).symm)))

/-- The product, given the same. -/
theorem poly_ideal_mul_of_dim (hI : Poly Γ I) (hJ : Poly Γ J) : Poly Γ fun i => I i * J i :=
  have ⟨_, ha, left⟩ := exists_near h1 hI
  have ⟨_, hb, right⟩ := exists_near h1 hJ
  of_grp_near h1 (ha.add hb) (fun i => (left i).mul (right i)) (bd_dim_of he le)
    (grp_mul h1 ha left he le hν (PIdeal.grp id h1 hI) hb right (PIdeal.grp id h1 hJ))

/-- The inverse, given the same and the codifferent with its distance from the ring of integers. -/
theorem poly_inv_of_dim (hc : Poly Γ fun i => codifferent (K i))
    (short : Γ.Bdd fun i m => Near m (codifferent (K i))) (hI : Poly Γ I) : Poly Γ fun i => (I i)⁻¹ :=
  have ⟨_, ha, near⟩ := exists_near h1 hI
  have ⟨_, hb, dual⟩ := short
  of_grp_near h1 ha (fun i => (near i).inv) (bd_dim_of he le)
    ((grp_dual h1 (ha.add hb) (fun i => (near i).mul (dual i)) he le hν
      (grp_mul h1 ha near he le hν (PIdeal.grp id h1 hI) hb dual (PIdeal.grp id h1 hc))).congr fun _ => by
        rw [vee, mul_inv, inv_mul_cancel_right₀ codifferent_ne_zero])

end

theorem poly_grp (hI : Poly Γ I) : Poly Γ fun i => grp (I i) :=
  have ⟨_, ha, near⟩ := exists_near h1 hI
  resize_grp h1 ha near (bd_dim h1) (PIdeal.grp id h1 hI)

@[poly] theorem poly_spanIdeal (hb : Poly Γ b) : Poly Γ fun i => spanIdeal (b i) :=
  poly_spanIdeal_of_dim h1 ((PBd.const 2).mul h1.leafCount) (fun _ => dim_le) (enum_dim h1) hb hb.enum_of_fun

@[poly] theorem poly_mem_ideal (hx : Poly Γ x) (hI : Poly Γ I) : Poly Γ fun i => x i ∈ I i :=
  .zmem hx (poly_grp h1 hI) fun _ => fg_grp _

@[poly] theorem poly_ideal_mul (hI : Poly Γ I) (hJ : Poly Γ J) : Poly Γ fun i => I i * J i :=
  poly_ideal_mul_of_dim h1 ((PBd.const 2).mul h1.leafCount) (fun _ => dim_le) (enum_dim h1) hI hJ

omit [PTableAlg K β] [∀ i, Maximal (K i)] in
@[poly] theorem poly_ideal_eq_zero (hI : Poly Γ I) : Poly Γ fun i => I i = 0 :=
  (((PIdeal.grp id h1 hI).un_zrank.toPoly).eq (.const 0)).congr_iff fun i =>
    ⟨fun e => by_contra fun ne => finrank_pos.ne' ((finrank_grp ne).symm.trans e), fun e => by
      rw [e, grp, coe_zero, Submodule.restrictScalars_bot, finrank_bot]⟩

@[poly] theorem poly_absNorm (hI : Poly Γ I) : Poly Γ fun i => absNorm (I i) := by
  have hn := enum_dim h1
  simp only [absNorm_eq]
  have basis := (poly_grp h1 hI).rankBasis hn
  poly

omit [∀ i, Enc (FractionalIdealOf (K i))] [PIdeal K] in
/-- The codifferent is spanned by the family dual to the integral basis. -/
private theorem exists_near_codifferent : Γ.Bdd fun i m => Near m (codifferent (K i)) := by
  have htOn_basis_range i : HtOn (leafCount (1 : K i)) (· ∈ Set.range (β i)) :=
    (htOn_basis 1).mono fun _ h => h.imp fun _ => .symm
  have near i := Near.of_span (I := codifferent (K i)) (htOn_traceDualBasis (htOn_basis_range i))
    ((coe_spanIdeal _).symm.trans (congrArg _ ((spanIdeal_eq isIdealBasis_table.traceDual).trans vee_one)))
  have := bd_dim h1
  have := h1.leafCount
  exact ⟨_, by poly, near⟩

@[poly low] theorem poly_codifferent : Poly Γ fun i => codifferent (K i) :=
  have ⟨_, hb, dual⟩ := exists_near_codifferent h1
  of_grp_near h1 hb dual (bd_dim h1) ((h1.ring_zero.zspan_range (poly_dualFam h1 (poly_basis h1))).congr fun _ =>
    isIdealBasis_table.traceDual.span_eq.trans (congrArg grp vee_one))

end QL.NumberFields
