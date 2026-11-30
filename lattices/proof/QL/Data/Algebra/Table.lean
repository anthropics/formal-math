/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Height.Matrix
public import QL.Data.ZModule.Coord
import QL.Data.Matrix.Det
public import QL.NumberField.Order.House
public import QL.Algebra.Basis.Table

/-! # Computing in a rational algebra that is given by its multiplication table

An element shows the algebra, so that one program multiplies in all algebras of a family. The hypothesis
`h1 : Poly Γ fun i => (1 : K i)` says that the algebra is known. -/

public section

namespace QL

open Module Matrix

/-! ## Coordinates -/

/-- `b` is a basis of an order of the reduced algebra `K`. -/
class OrderBasis (K : Type) [CommRing K] [Algebra ℚ K] {n : outParam ℕ} (b : outParam (Basis (Fin n) ℚ K)) where
  /-- the order -/
  order (K) : Subring K
  mem_order : ∀ x, x ∈ order ↔ ∀ i, ∃ z : ℤ, b.equivFun x i = z
  reduced (K) : IsReduced K

/-- An element of `K` is written by its coordinates in `b`, which is a basis of an order, and perhaps a description of
`K`. This is long enough to absorb the comparison of the coordinates with the conjugates. -/
class TableAlg (K : Type) [CommRing K] [Algebra ℚ K] [Module.Finite ℚ K] [Enc K] {n : outParam ℕ}
    (b : outParam (Basis (Fin n) ℚ K)) extends OrderBasis K b where
  /-- the length of the description of `K` -/
  head (K) : ℕ
  leafCount_eq : ∀ x : K, leafCount x = head + leafCount (b.equivFun x)
  inj : Enc.Injective K
  sum_house_basis_le (K) : ∑ i, house K (b i) ≤ 2 ^ (n + head)
  /-- the bits that a coordinate may have more than the conjugates -/
  slack (K) : ℕ
  slack_le (K) : n * (2 * slack) ≤ 2 * n + head
  abs_coord_le : ∀ x i, |(b.equivFun x i : ℝ)| ≤ 2 ^ slack * house K x

/-- The description of `K` is as long as a multiplication table in dimension `n`. -/
class TableAlg.Padded (K : Type) [Enc K] (n : outParam ℕ) : Prop where
  cube_le : ∀ x : K, n ^ 3 ≤ leafCount x

namespace TableAlg

export OrderBasis (order mem_order reduced)

section One

variable {K : Type} [CommRing K] [Algebra ℚ K] [Module.Finite ℚ K] [Enc K] {n : ℕ} {b : Basis (Fin n) ℚ K}
  [TableAlg K b]
include b

instance (priority := low - 1) : Enc.Injective K := inj

theorem leafCount_coord_le (x : K) : leafCount (b.equivFun x) ≤ leafCount x := leafCount_eq x ▸ Nat.le_add_left ..

/-- The description and the positions of the coordinates are written beside the coordinates. -/
private theorem add_sum_le (x : K) : n + head K + ∑ i, leafCount (b.equivFun x i) ≤ leafCount x := by
  have := length_lt_leafCount (List.finRange n)
  rw [leafCount_eq, leafCount_fun, Fin.sum_univ_def]
  change _ ≤ _ + (leafCount (List.finRange n) + ((List.finRange n).map _).sum)
  rw [List.length_finRange] at this
  omega

theorem dim_add_head_le (x : K) : n + head K ≤ leafCount x := le_self_add.trans (add_sum_le x)

theorem dim_le_leafCount (x : K) : n ≤ leafCount x := le_self_add.trans (dim_add_head_le x)

omit [CommRing K] [Algebra ℚ K] [Module.Finite ℚ K] [TableAlg K b] b in
theorem dim_pow_le [Padded K n] (x : K) {k : ℕ} (hk : k ≤ 3) : n ^ k ≤ leafCount x := by
  obtain rfl | pos := n.eq_zero_or_pos
  · exact (Nat.pow_le_pow_left zero_le_one k).trans ((one_pow k).trans_le (BinaryTree.size_pos _))
  · exact (Nat.pow_le_pow_right pos hk).trans (Padded.cube_le x)

theorem leafCount_le_of_coord {x : K} {c : ℕ} (h : ∀ i, leafCount (b.equivFun x i) ≤ c) (y : K) :
    leafCount x ≤ leafCount y + n * c := by
  have := leafCount_fun_le (f := b.equivFun x) h
  have := leafCount_enum_le (b.equivFun y)
  rw [Enumeration.card_fin] at *
  rw [leafCount_eq x, leafCount_eq y]
  omega

theorem leafCount_basis_le (j) : leafCount (b j) ≤ 9 * leafCount (1 : K) := by
  have := leafCount_le_of_coord (x := b j) (c := 8) (fun l => by rw [b.equivFun_self]; split <;> decide) 1
  have := dim_le_leafCount (1 : K)
  omega

theorem leafCount_le_of_htOn {x : K} {a : ℕ} (h : HtOn a fun q => ∃ l, q = b.equivFun x l) (y : K) :
    leafCount x ≤ leafCount y + n * (6 * a + 8) := by
  have ht : Ht a (of fun _ : Unit => b.equivFun x) := h.mono fun _ ⟨_, j, e⟩ => ⟨j, e⟩
  exact leafCount_le_of_coord (fun j => (leafCount_rat_le_of_le (ht.den_le () j) (ht.abs_le () j)).trans_eq (by ring)) y

theorem natCast_mul_mem_order {d : ℕ} {x : K} : d * x ∈ order K ↔ ∀ i, ∃ z : ℤ, d * b.equivFun x i = z := by
  simp only [mem_order, equivFun_natCast_mul]

theorem leafCount_le_of_house {x : K} {d j k : ℕ} (pos : 0 < d) (mem : d * x ∈ order K) (hd : d ≤ 2 ^ j)
    (hx : house K x ≤ 2 ^ k) (y : K) : leafCount x ≤ 2 * leafCount y + n * (4 * j + 2 * k) := by
  have coord (i) : leafCount (b.equivFun x i) ≤ 4 * j + 2 * (slack K + k) + 8 := by
    refine leafCount_rat_le_of_le ?_ ?_
    · obtain ⟨z, hz⟩ := natCast_mul_mem_order.1 mem i
      exact (Rat.den_le_of_mul_eq pos hz).trans hd
    · have : |(b.equivFun x i : ℝ)| ≤ 2 ^ (slack K + k) := by grw [abs_coord_le, hx, pow_add]
      exact_mod_cast this
  have size := leafCount_fun_le (f := b.equivFun x) coord
  have values := Finset.card_nsmul_le_sum .univ _ 5 fun i _ => five_le_leafCount (b.equivFun y i)
  have parts := leafCount_fun (b.equivFun y)
  rw [Enumeration.sum_map_list] at parts
  rw [Finset.card_fin, smul_eq_mul] at values
  grw [leafCount_eq x, leafCount_eq y, size, parts, ← values, Enumeration.card_fin]
  have := slack_le K
  ring_nf at this ⊢
  omega

theorem leafCount_one_le (x : K) : leafCount (1 : K) ≤ 2 * leafCount x := by
  simpa using leafCount_le_of_house (d := 1) (j := 0) (k := 0) one_pos (by simp) le_rfl (by simpa using house_one_le) x

private theorem house_le_of_coord {x : K} {m : ℕ} (h : ∀ i, |(b.equivFun x i : ℝ)| ≤ 2 ^ m) :
    house K x ≤ 2 ^ m * 2 ^ (n + head K) :=
  calc house K x ≤ ∑ i, house K (b.equivFun x i • b i) := by
        conv_lhs => rw [← b.sum_equivFun x]
        exact Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) ..
    _ ≤ ∑ i, 2 ^ m * house K (b i) := by
        gcongr with i
        grw [house_smul, h]
    _ ≤ _ := by grw [← Finset.mul_sum, sum_house_basis_le]

theorem house_le_leafCount (x : K) : house K x ≤ 2 ^ leafCount x := by
  refine (house_le_of_coord fun i => cast_abs_le_of_leafCount (Finset.single_le_sum
    (f := fun j => leafCount (b.equivFun x j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))).trans ?_
  rw [← pow_add, add_comm]
  exact pow_le_pow_right₀ one_le_two (add_sum_le x)

/-- The elements of the order, with the largest absolute value of a conjugate. -/
noncomputable instance : Height K where
  int := order K
  nrm := house K
  nrm_one := house_one_le
  exists_den x := by
    obtain ⟨d, pos, le, h⟩ := HtOn.values (b.equivFun x)
    exact ⟨d, pos, le.trans (Nat.pow_le_pow_right two_pos (leafCount_coord_le x)),
      natCast_mul_mem_order.2 fun i => (h _ ⟨i, rfl⟩).den⟩
  nrm_le := house_le_leafCount
  nrm_le_mul x d pos := by
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, house_smul, Rat.cast_natCast, Nat.abs_cast]
    exact le_mul_of_one_le_left (apply_nonneg ..) (mod_cast pos)
  bits_le x y d M pos mem hM := by
    have := leafCount_le_of_house pos mem d.lt_size_self.le (hM.trans (mod_cast M.lt_size_self.le)) y
    have := Nat.mul_le_mul_right (4 * d.size + 2 * M.size) (dim_le_leafCount y)
    nlinarith

theorem tame_iff {d M : ℕ} {x : K} : Tame d M x ↔ d * x ∈ order K ∧ house K x ≤ M :=
  ⟨fun h => ⟨h.den, h.nrm⟩, fun h => ⟨h.1, h.2⟩⟩

theorem tame_basis (y : K) (i) : Tame 1 (2 ^ leafCount y) (b i) := by
  refine ⟨natCast_mul_mem_order.2 fun j => ⟨if i = j then 1 else 0, by simp⟩, ?_⟩
  have le : house K (b i) ≤ ∑ j, house K (b j) := Finset.single_le_sum (fun _ _ => apply_nonneg ..) (Finset.mem_univ i)
  exact_mod_cast (le.trans (sum_house_basis_le K)).trans (pow_le_pow_right₀ one_le_two (dim_add_head_le y))

theorem htOn_basis (y : K) : HtOn (leafCount y) fun x => ∃ i, x = b i :=
  ⟨1, one_pos, Nat.one_le_two_pow, fun _ ⟨i, e⟩ => e ▸ tame_basis y i⟩

theorem _root_.QL.HtOn.coord_slack {m : ℕ} {S : K → Prop} (h : HtOn m S) :
    HtOn (m + slack K) fun q => ∃ x i, S x ∧ q = b.equivFun x i := by
  obtain ⟨d, pos, le, tame⟩ := h
  refine ⟨d, pos, le.trans (Nat.pow_le_pow_right two_pos le_self_add), ?_⟩
  rintro _ ⟨x, i, hx, rfl⟩
  refine ⟨natCast_mul_mem_order.1 (tame x hx).den i, (abs_coord_le x i).trans ?_⟩
  push_cast [pow_add, mul_comm (2 ^ m : ℝ)]
  gcongr
  exact_mod_cast (tame x hx).nrm

theorem _root_.QL.HtOn.coord {m : ℕ} {S : K → Prop} (h : HtOn m S) (y : K) :
    HtOn (leafCount y + m) fun q => ∃ x i, S x ∧ q = b.equivFun x i := by
  obtain rfl | pos := n.eq_zero_or_pos
  · exact ⟨1, one_pos, Nat.one_le_two_pow, fun _ ⟨_, i, _⟩ => i.elim0⟩
  · exact h.coord_slack.of_le (by
      have := (Nat.le_mul_of_pos_left _ pos).trans (slack_le K)
      have := dim_add_head_le y
      omega)

/-- The height of an element from that of its coordinates. -/
theorem _root_.QL.HtOn.of_coord {m : ℕ} {S : ℚ → Prop} (h : HtOn m S) :
    HtOn (n + head K + m) fun x : K => ∀ i, S (b.equivFun x i) := by
  obtain ⟨d, pos, le, tame⟩ := h
  refine ⟨d, pos, le.trans (Nat.pow_le_pow_right two_pos le_add_self), fun x hx =>
    ⟨natCast_mul_mem_order.2 fun i => (tame _ (hx i)).den, ?_⟩⟩
  push_cast [pow_add _ (n + _)]
  exact (house_le_of_coord fun i => mod_cast (tame_rat.1 (tame _ (hx i))).2).trans_eq (mul_comm ..)

theorem _root_.QL.HtOn.leafCount_le_dim {m : ℕ} {S : K → Prop} (h : HtOn m S) {x : K} (hx : S x) :
    leafCount x ≤ 2 * leafCount (1 : K) + 6 * n * (m + 1) := by
  obtain ⟨d, pos, le, tame⟩ := h
  exact (leafCount_le_of_house pos (tame x hx).den le (mod_cast (tame x hx).nrm) 1).trans (by nlinarith)

private theorem trace_mem_int {x : K} (hx : x ∈ order K) : ∃ z : ℤ, Algebra.trace ℚ K x = z := by
  choose z hz using fun i => (mem_order _).1
    (mul_mem hx (by simpa using (tame_iff.1 (tame_basis x i)).1 : b i ∈ order K)) i
  exact ⟨∑ i, z i, by simp [Algebra.trace_eq_matrix_trace b, trace, Algebra.leftMulMatrix_eq_repr_mul, ← hz]⟩

theorem _root_.QL.HtOn.trace {m : ℕ} {S : K → Prop} (h : HtOn m S) :
    HtOn (n + m) fun q => ∃ x, S x ∧ q = Algebra.trace ℚ K x := by
  have := reduced K
  obtain ⟨d, pos, le, tame⟩ := h
  refine ⟨d, pos, le.trans (Nat.pow_le_pow_right two_pos le_add_self), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine tame_rat.2 ⟨by simpa [← nsmul_eq_mul] using trace_mem_int (tame x hx).den, ?_⟩
  have bound := abs_trace_le x
  grw [finrank_eq_card_basis b, Fintype.card_fin, Nat.cast_le_two_pow, (tame_iff.1 (tame x hx)).2] at bound
  rw [pow_add]
  exact_mod_cast bound

theorem ht_leftMulMatrix (x : K) : Ht (3 * leafCount x) (Algebra.leftMulMatrix b x) :=
  ((((HtOn.elem x).mul (htOn_basis x)).coord x).ht fun l j =>
    ⟨_, l, ⟨x, b j, rfl, ⟨j, rfl⟩, rfl⟩, Algebra.leftMulMatrix_eq_repr_mul ..⟩).mono (by omega)

theorem leafCount_lt_of_coords {x y z : K} {c : ℕ}
    (h : ∀ j, leafCount (b.equivFun z j) ≤ c * (leafCount (b.equivFun x j) + leafCount (b.equivFun y j))) :
    leafCount z < (2 * c + 2) * (max (leafCount x) (leafCount y) + 1) := by
  have sum_le (x : K) : ∑ j, leafCount (b.equivFun x j) ≤ leafCount x := le_add_self.trans (add_sum_le x)
  have rest : head K + leafCount (Enumeration.list : List (Fin n)) ≤ leafCount x :=
    leafCount_eq x ▸ Nat.add_le_add_left (leafCount_enum_le _) _
  grw [leafCount_eq z, leafCount_fun, Enumeration.sum_map_list, h, ← Finset.mul_sum, Finset.sum_add_distrib, sum_le,
    sum_le,
    ← add_assoc, rest]
  nlinarith [le_max_left (leafCount x) (leafCount y), le_max_right (leafCount x) (leafCount y)]

private theorem leafCount_inverse_le (x : K) :
    leafCount (Ring.inverse x) ≤ 42 * (n ^ 2 * leafCount x) + 21 * (leafCount (1 : K) * leafCount (1 : K)) := by
  have inverse := (ht_leftMulMatrix x).inv
  rw [Fintype.card_fin] at inverse
  have coords := inverse.mulVec (.values (b.equivFun 1)) (card_le_two_pow_leafCount (b.equivFun 1))
  rw [← equivFun_inverse] at coords
  have := leafCount_le_of_htOn coords 1
  have := Nat.mul_le_mul_left (n ^ 2) (dim_le_leafCount x)
  have := Nat.mul_le_mul (dim_le_leafCount (1 : K)) (leafCount_coord_le (1 : K))
  have := Nat.le_mul_self (leafCount (1 : K))
  have := dim_le_leafCount (1 : K)
  linarith

end One

end TableAlg

/-- The coordinates, the entries of the multiplication table and the unit are read off any element in polynomial time,
and an element is written from its coordinates. -/
class PTableAlg {ι : Type} (K : ι → Type) [∀ i, CommRing (K i)] [∀ i, Algebra ℚ (K i)] [∀ i, Enc (K i)]
    {n : outParam (ι → ℕ)} (b : outParam (∀ i, Basis (Fin (n i)) ℚ (K i))) : Prop where
  coord : Poly (.fam K) fun p => (b p.1).equivFun p.2
  symm : Poly ((Ctx.fam K).all fun p => Fin (n p.1) → ℚ) fun p => (b p.1.1).equivFun.symm p.2.1
  entry : Poly ((Ctx.fam K).all fun p => Fin (n p.1) × Fin (n p.1) × Fin (n p.1)) fun p =>
    (b p.1.1).equivFun (b p.1.1 p.2.1.1 * b p.1.1 p.2.1.2.1) p.2.1.2.2
  coord_one : Poly (.fam K) fun p => (b p.1).equivFun 1
  /-- a bound for the number of entries of a vector, a matrix or a table from a bound for the length of the unit -/
  dim_pow {Γ : Ctx} (π : Γ.ι → ι) {k : ℕ} : k ≤ 3 → (PBd Γ fun i => leafCount (1 : K (π i))) →
    PBd Γ fun i => n (π i) ^ k

namespace TableAlg

instance (priority := low) _root_.QL.PTableAlg.comap {ι κ : Type} (π : κ → ι) {K : ι → Type} [∀ i, CommRing (K i)]
    [∀ i, Algebra ℚ (K i)] [∀ i, Enc (K i)] {n : ι → ℕ} {b : ∀ i, Basis (Fin (n i)) ℚ (K i)} [h : PTableAlg K b] :
    PTableAlg (fun k => K (π k)) fun k => b (π k) where
  coord := (h.coord.comapFam π :)
  symm := (h.symm.comapFam₂ π :)
  entry := (h.entry.comapFam₂ π :)
  coord_one := (h.coord_one.comapFam π :)
  dim_pow π' := h.dim_pow fun i => π (π' i)

theorem pCoord {ι : Type} {K : ι → Type} [∀ i, CommRing (K i)] [∀ i, Algebra ℚ (K i)] [∀ i, Module.Finite ℚ (K i)]
    [∀ i, Enc (K i)] {n : ι → ℕ} {b : ∀ i, Basis (Fin (n i)) ℚ (K i)} [∀ i, TableAlg (K i) (b i)] [h : PTableAlg K b] :
    letI : ∀ i, QCoord (K i) := fun i => ⟨n i, (b i).equivFun⟩; PCoord K :=
  letI : ∀ i, QCoord (K i) := fun i => ⟨n i, (b i).equivFun⟩
  have parts : ∀ i (x : K i), leafCount ((b i).equivFun x) = leafCount (List.finRange (n i)) + vals x :=
    fun _ => leafCount_qcoord
  { inj _ := inferInstance
    coord := h.coord
    symm := h.symm
    vals_le i x := ⟨dim_le_leafCount x, ((Nat.le_add_left ..).trans_eq (parts i x).symm).trans (leafCount_coord_le x)⟩
    le_vals i x y := by
      rw [leafCount_eq x, leafCount_eq y, parts, parts]
      omega }

section Rules

variable {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, Algebra ℚ (K i)] [∀ i, Module.Finite ℚ (K i)]
  [∀ i, Enc (K i)] {n : Γ.ι → ℕ} {b : ∀ i, Basis (Fin (n i)) ℚ (K i)} [∀ i, TableAlg (K i) (b i)] [PTableAlg K b]
  {x y : ∀ i, K i}
include b

omit [∀ i, Module.Finite ℚ (K i)] [∀ i, TableAlg (K i) (b i)] in
@[poly] theorem poly_coord (hx : Poly Γ x) : Poly Γ fun i => (b i).equivFun (x i) :=
  PTableAlg.coord.callFam (f := fun i => (b i).equivFun) (π := id) hx

theorem poly_of_coord (hx : Poly Γ x) (hy : Poly Γ fun i => (b i).equivFun (y i)) : Poly Γ y :=
  letI : ∀ i, QCoord (K i) := fun i => ⟨n i, (b i).equivFun⟩
  have := pCoord (K := K)
  hx.of_qcoord hy

omit [∀ i, Module.Finite ℚ (K i)] [∀ i, TableAlg (K i) (b i)] in
theorem enum_dim (hx : Poly Γ x) : PolyEnum Γ fun i => Fin (n i) := (poly_coord hx).enum_of_fun

omit [∀ i, Module.Finite ℚ (K i)] [∀ i, TableAlg (K i) (b i)] in
theorem bd_dim_pow (h1 : Poly Γ fun i => (1 : K i)) {k : ℕ} (hk : k ≤ 3) : PBd Γ fun i => n i ^ k :=
  PTableAlg.dim_pow id hk h1.leafCount

omit [PTableAlg K b] in
/-- An element is small if its coordinates are. -/
theorem small_coord (h1 : Poly Γ fun i => (1 : K i)) {m : Γ.ι → ℕ} (hn : PBd Γ fun i => n i * m i) :
    Small Γ K fun i x => HtOn (m i) fun q => ∃ j, q = (b i).equivFun x j := by
  refine .of_le (((PBd.const 9).mul h1.leafCount).add ((PBd.const 6).mul hn)) fun i x h => ?_
  have := leafCount_le_of_htOn h 1
  have := dim_le_leafCount (1 : K i)
  linarith

@[poly] theorem poly_basis (h1 : Poly Γ fun i => (1 : K i)) : Poly Γ fun i j => b i j := by
  have dim : PolyEnum Γ fun i => Fin (n i) := enum_dim h1
  have unit : Small Γ K fun i x => ∃ j, x = b i j :=
    .of_le ((PBd.const 9).mul h1.leafCount) fun i _ ⟨j, e⟩ => e ▸ leafCount_basis_le j
  refine .resize_small (.lam dim (poly_of_coord h1.weaken ?_)) (.pi dim unit) fun i j => ⟨j, rfl⟩
  exact (Poly.pi_single dim.weaken .var (.const (1 : ℚ)) (.const 0)).congr fun p => by
    ext
    simp [Pi.single_apply, eq_comm]

theorem poly_one (hx : Poly Γ x) : Poly Γ fun i => (1 : K i) :=
  (poly_of_coord hx (PTableAlg.coord_one.callFam (f := fun i _ => (b i).equivFun 1) (π := id) hx)).resize
    (((PBd.const 2).mul hx.leafCount).of_le fun i => leafCount_one_le (x i))

omit [∀ i, Module.Finite ℚ (K i)] [∀ i, TableAlg (K i) (b i)] in
private theorem poly_entry {j k l : ∀ i, Fin (n i)} (hx : Poly Γ x) (h : Poly Γ fun i => (j i, k i, l i)) :
    Poly Γ fun i => (b i).equivFun (b i (j i) * b i (k i)) (l i) :=
  ((PTableAlg.entry (K := K)).callFam₂ (π := id) hx h :)

omit [∀ i, Module.Finite ℚ (K i)] [∀ i, TableAlg (K i) (b i)] in
/-- A square matrix on the coordinates has at most as many entries as the unit has bits. -/
private theorem small_square (h1 : Poly Γ fun i => (1 : K i)) {m : Γ.ι → ℕ} (hm : PBd Γ m) :
    Small Γ (fun i => Matrix (Fin (n i)) (Fin (n i)) ℚ) fun i A => Ht (m i) A := by
  obtain ⟨e, he, le⟩ := Small.rat hm hm
  have dim := bd_dim_pow h1 (k := 1) (by decide)
  have square := bd_dim_pow h1 (k := 2) (by decide)
  have cube := bd_dim_pow h1 (k := 3) le_rfl
  refine .of_le (((((PBd.const 3).mul square).add (.const 1)).add (((PBd.const 3).mul cube).add dim)).add
    (square.mul he)) fun i A h => (leafCount_matrix_le_of_le fun j k => le i _ ⟨h.den_le j k, h.abs_le j k⟩).trans ?_
  grw [leafCount_enum_fin_le, Enumeration.card_fin]
  exact le_of_eq (by ring)

/-- An entry of the matrix of the multiplication by `x`. -/
private theorem poly_cell {l j : ∀ i, Fin (n i)} (h1 : Poly Γ fun i => (1 : K i))
    (hx : Poly Γ fun i => (b i).equivFun (x i)) (hl : Poly Γ l) (hj : Poly Γ j) :
    Poly Γ fun i => Algebra.leftMulMatrix (b i) (x i) (l i) (j i) := by
  simp only [leftMulMatrix_eq_table]
  exact .dotProduct_of_htOn (.const 1) (enum_dim h1) (hx.weaken.app .var)
    (poly_entry h1.weaken (Poly.var.mk (hj.weaken.mk hl.weaken))) hx.leafCount
    (h1.leafCount.add (h1.leafCount.add h1.leafCount)) (fun _ => .values _) fun i =>
      (((htOn_basis 1).mul (htOn_basis 1)).coord 1).mono fun _ ⟨k, e⟩ =>
        ⟨_, l i, ⟨_, _, ⟨k, rfl⟩, ⟨j i, rfl⟩, rfl⟩, e⟩

@[poly] theorem poly_leftMulMatrix (hx : Poly Γ x) (h1 : Known (poly_one hx) := by poly) :
    Poly Γ fun i => Algebra.leftMulMatrix (b i) (x i) :=
  have dim := enum_dim h1
  .resize_min (small_square h1 (by poly)) (fun i => ht_leftMulMatrix (x i))
    (.matrix_ext dim dim (poly_cell (Poly.weaken h1) (poly_coord hx).weaken .var₁ .var₂))

private theorem poly_mul (hx : Poly Γ x) (hy : Poly Γ y) (h1 : Poly Γ fun i => (1 : K i)) :
    Poly Γ fun i => x i * y i := by
  have dim : PBd Γ n := (h1.leafCount.min hx.leafCount).of_le fun _ => le_min (dim_le_leafCount _) (dim_le_leafCount _)
  have left := poly_coord hx
  have right := poly_coord hy
  have product : Poly Γ fun i => Algebra.leftMulMatrix (b i) (x i) *ᵥ (b i).equivFun (y i) :=
    .lam (enum_dim h1) (.dotProduct_of_htOn (.const 1) (enum_dim h1).weaken
      (poly_cell h1.weaken.weaken left.weaken.weaken Poly.var.weaken .var) (right.weaken.weaken.app .var)
      ((PBd.const 3).mul hx.leafCount).weaken right.leafCount.weaken
      (fun p => HtOn.mono (ht_leftMulMatrix (x p.1)) fun _ ⟨j, e⟩ => ⟨_, j, e⟩) fun _ => .values _)
  exact .resize (poly_of_coord h1 (product.congr fun _ => (equivFun_mul ..).symm))
    (PBd.of_le (by poly) fun i => ((HtOn.elem (x i)).mul_elem (y i)).leafCount_le_dim rfl)

theorem poly_norm (hx : Poly Γ x) (h1 : Known (poly_one hx) := by poly) : Poly Γ fun i => Algebra.norm ℚ (x i) := by
  simp only [Algebra.norm_eq_matrix_det (b _)]
  exact .det (.const 1) (poly_leftMulMatrix hx h1) (enum_dim h1)

@[poly] theorem poly_inverse (hx : Poly Γ x) (h1 : Known (poly_one hx) := by poly) :
    Poly Γ fun i => Ring.inverse (x i) := by
  replace h1 : Poly Γ fun i => (1 : K i) := h1
  have square := bd_dim_pow h1 (k := 2) (by decide)
  refine .resize (poly_of_coord h1 ?_) (PBd.of_le (by poly) fun i => leafCount_inverse_le (x i))
  simp only [equivFun_inverse]
  exact .mulVec (.const 1) ((poly_leftMulMatrix hx h1).matrix_inv (.const 1) (enum_dim h1)) (poly_coord h1)
    (enum_dim h1)

theorem poly_smul {c : Γ.ι → ℚ} (hc : Poly Γ c) (hx : Poly Γ x) (h1 : Known (poly_one hx) := by poly) :
    Poly Γ fun i => c i • x i :=
  poly_of_coord h1 ((hc.smul_vec (poly_coord hx) (.const 1) (enum_dim h1)).congr fun _ => (map_smul ..).symm)

@[poly] theorem poly_trace (hx : Poly Γ x) (h1 : Known (poly_one hx) := by poly) :
    Poly Γ fun i => Algebra.trace ℚ (K i) (x i) := by
  refine .resize_htOn (.const 1) (hx.leafCount.add hx.leafCount) (fun i => ((HtOn.elem (x i)).trace.of_le
    (Nat.add_le_add_right (dim_le_leafCount (x i)) _)).mono fun _ e => ⟨_, rfl, e⟩) ?_
  simp only [Algebra.trace_eq_matrix_trace (b _)]
  exact (poly_leftMulMatrix hx h1).share fun matrix =>
    .finset_sum (.const 1) (.finset_univ (enum_dim h1).weaken) (matrix.weaken.mapp .var .var)

end Rules

variable {ι : Type} {n : ι → ℕ}

theorem pRing {K : ι → Type} [∀ i, CommRing (K i)] [∀ i, Algebra ℚ (K i)] [∀ i, Module.Finite ℚ (K i)]
    [∀ i, Enc (K i)] {b : ∀ i, Basis (Fin (n i)) ℚ (K i)} [∀ i, TableAlg (K i) (b i)] [PTableAlg K b] : PRing K where
  height _ := ⟨inferInstance⟩
  inj _ := inferInstance
  add :=
    have h := Poly.ringVar (R := K) (β := fun i => K i × K i)
    poly_of_coord h.fst (((poly_coord h.fst).pi_add (poly_coord h.snd) (Poly.var₁.rat_add .var₂)).congr
      fun _ => (map_add ..).symm)
  mul :=
    have h := Poly.ringVar (R := K) (β := fun i => K i × K i)
    poly_mul h.fst h.snd ((poly_one h.fst).resize .ringOne)
  neg :=
    have h := Poly.ringVar (R := K) (β := K)
    poly_of_coord h (((poly_coord h).pi_neg Poly.var.rat_neg).congr fun _ => (map_neg ..).symm)
  one := poly_one (Poly.famVar (β := K))

theorem pField {K : ι → Type} [∀ i, Field (K i)] [∀ i, Algebra ℚ (K i)] [∀ i, Module.Finite ℚ (K i)]
    [∀ i, Enc (K i)] {b : ∀ i, Basis (Fin (n i)) ℚ (K i)} [∀ i, TableAlg (K i) (b i)] [PTableAlg K b] : PField K where
  toPRing := pRing
  inv :=
    have h := Poly.ringVar (R := K) (β := K)
    (poly_inverse h ((poly_one h).resize .ringOne)).congr fun _ => Ring.inverse_eq_inv _

end TableAlg

end QL
