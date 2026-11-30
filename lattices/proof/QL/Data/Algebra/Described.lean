/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Algebra.Table
public import QLStatement.Base.Number.Description
import QL.Data.Matrix.Det
import QL.Algebra.Basis.Eigenvalue

/-! # Orders whose elements carry the description of the order (`orderHeader`) -/

public section

namespace QL

open Module Matrix TableAlg

/-- An element is written by the description of the order and its coordinates; the data bound the multiplication
table. -/
class Described (K : Type) [CommRing K] [Algebra ℚ K] [Enc K] {n : outParam ℕ} (b : outParam (Basis (Fin n) ℚ K))
    extends OrderBasis K b where
  /-- the data from which the order is known -/
  data (K) : BinaryTree
  enc_eq : ∀ x : K, enc x = enc (orderHeader b data, b.equivFun x)
  abs_table_le : ∀ i j l, |b.equivFun (b i * b j) l| ≤ 2 ^ leafCount data
  cube_le (K) : n ^ 3 ≤ leafCount data

namespace Described

section One

variable {K : Type} [CommRing K] [Algebra ℚ K] [Module.Finite ℚ K] {n : ℕ} {b : Basis (Fin n) ℚ K}

variable [Enc K] [Described K b]

theorem house_basis_le (i) : house K (b i) ≤ 2 ^ (n + leafCount (data K)) := by
  have entry (l j) : ‖algebraMap ℚ ℂ (Algebra.leftMulMatrix b (b i) l j)‖ ≤ 2 ^ leafCount (data K) := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, eq_ratCast, Complex.norm_ratCast]
    rw [← Rat.cast_abs]
    exact (Rat.cast_le.2 (abs_table_le i j l)).trans_eq (by simp)
  refine house_le (by positivity) fun σ => norm_map_le_of_rows (R := ℚ) (x := b i) b σ.toRatAlgHom fun l => ?_
  grw [Finset.sum_le_card_nsmul _ _ _ fun j _ => entry l j, Finset.card_fin, nsmul_eq_mul, Nat.cast_le_two_pow, pow_add]

omit [Module.Finite ℚ K] in
private theorem size_header : leafCount (orderHeader b (data K)) = leafCount (data K) +
    (leafCount (Algebra.traceMatrix ℚ b)⁻¹ + (leafCount (b.equivFun 1) + (orderPadding b (data K) + 1))) := by
  simp [leafCount, orderHeader, enc]

noncomputable instance : TableAlg K b where
  head := leafCount (orderHeader b (data K))
  leafCount_eq x := congrArg BinaryTree.size (enc_eq x)
  inj := ⟨fun x y h => b.equivFun.injective
    (Enc.Injective.inj (BinaryTree.cons.inj ((enc_eq x).symm.trans (h.trans (enc_eq y)))).2)⟩
  sum_house_basis_le := private by
    grw [Finset.sum_le_card_nsmul _ _ _ fun i _ => house_basis_le i, Finset.card_fin, nsmul_eq_mul,
      Nat.cast_le_two_pow, ← pow_add, size_header, orderPadding]
    exact pow_le_pow_right₀ one_le_two (by ring_nf; omega)
  slack := leafCount (Algebra.traceMatrix ℚ b)⁻¹ + leafCount (data K) + 3 * n
  slack_le := private by
    rw [size_header, orderPadding]
    ring_nf
    omega
  abs_coord_le x i := private by
    have := reduced K
    grw [abs_equivFun_le b (fun i j => cast_abs_le_of_leafCount (leafCount_entry_le _ i j)) house_basis_le,
      Fintype.card_fin, Nat.cast_le_two_pow]
    exact le_of_eq (by ring)

omit [Module.Finite ℚ K] in
private theorem leafCount_eq (x : K) : leafCount x = leafCount (data K) + (leafCount (Algebra.traceMatrix ℚ b)⁻¹ +
    (leafCount (b.equivFun 1) + (orderPadding b (data K) + 1))) + leafCount (b.equivFun x) :=
  size_header (K := K) ▸ congrArg BinaryTree.size (enc_eq x)

omit [Module.Finite ℚ K] in
include b in
theorem leafCount_data_le (x : K) : leafCount (data K) ≤ leafCount x := by
  rw [leafCount_eq x]
  omega

omit [Module.Finite ℚ K] in
include b in
theorem dim_pow_four_le (x : K) : 8 * n ^ 4 ≤ leafCount x :=
  calc 8 * n ^ 4 = 8 * n * n ^ 3 := by ring
    _ ≤ orderPadding b (data K) := Nat.mul_le_mul_left _ ((cube_le K).trans
      ((Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))))
    _ ≤ leafCount x := by rw [leafCount_eq x]; omega

/-- The unit is at most `n` times as long as the data and the inverse of the trace form. -/
theorem leafCount_one_le_data : leafCount (1 : K) ≤
    80 * ((n + 1) * (leafCount (Algebra.traceMatrix ℚ b)⁻¹ + leafCount (data K) + n + 1)) := by
  have coords := leafCount_fin_fun_le (f := b.equivFun (1 : K)) fun i => leafCount_rat_le_of_le (j := 0)
    (k := leafCount (Algebra.traceMatrix ℚ b)⁻¹ + leafCount (data K) + 3 * n)
    (by obtain ⟨z, hz⟩ := (OrderBasis.mem_order (1 : K)).1 (one_mem _) i; simp [hz])
    (Rat.cast_le.1 (((abs_coord_le (1 : K) i).trans (mul_le_of_le_one_right (by positivity) house_one_le)).trans_eq'
      (Rat.cast_abs _).symm |>.trans_eq (by push_cast; rfl)))
  grw [leafCount_eq, coords, orderPadding]
  ring_nf
  omega

instance : Padded K n := ⟨fun x => (cube_le K).trans (leafCount_data_le x)⟩

end One

variable {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, Algebra ℚ (K i)] {n : Γ.ι → ℕ}
  {b : ∀ i, Basis (Fin (n i)) ℚ (K i)}

/-- The trace form is computed from the multiplication table. -/
theorem poly_traceMatrix {t : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} (table : Poly Γ t)
    (e : ∀ i j k, (b i).equivFun (b i j * b i k) = t i j k) : Poly Γ fun i => Algebra.traceMatrix ℚ (b i) := by
  have dim := table.enum_of_fun
  refine Poly.congr (a := fun i => of fun j k => ∑ l, t i j k l * ∑ m, t i l m m) (by poly) fun i => ?_
  ext j k
  simp only [of_apply, ← e]
  exact (trace_eq_table ..).symm

/-- The inverse of the trace form, from the height of the table. -/
theorem ht_traceInverse {K : Type} [CommRing K] [Algebra ℚ K] {n m : ℕ} {b : Basis (Fin n) ℚ K}
    {t : Fin n → Fin n → Fin n → ℚ} (e : ∀ j k, b.equivFun (b j * b k) = t j k)
    (entries : HtOn m fun x => ∃ j k l, x = t j k l) : Ht (n * (4 * m + 5 * n)) (Algebra.traceMatrix ℚ b)⁻¹ := by
  have card : Fintype.card (Fin n) ≤ 2 ^ n := by simpa using Nat.lt_two_pow_self.le
  have traces : Ht _ (Algebra.traceMatrix ℚ b) := (entries.dot (entries.dot .one card) card).ht fun j k =>
    ⟨t j k, fun l => ∑ m, t l m m, fun l => ⟨j, k, l, rfl⟩, fun l => ⟨(t l · ·).uncurry ∘ fun m => (m, m), 1,
      fun m => ⟨l, m, m, rfl⟩, fun _ => rfl, by simp [dotProduct]⟩, by simpa [← e, dotProduct] using trace_eq_table b _⟩
  exact traces.inv.mono (by rw [Fintype.card_fin]; nlinarith)

/-- The inverse of the trace form is at most quadratic in the table, which has `n ^ 3` entries. -/
theorem leafCount_traceInverse_le {K : Type} [CommRing K] [Algebra ℚ K] {n : ℕ} {b : Basis (Fin n) ℚ K}
    {t : Fin n → Fin n → Fin n → ℚ} (e : ∀ j k, b.equivFun (b j * b k) = t j k) :
    leafCount (Algebra.traceMatrix ℚ b)⁻¹ ≤ 70 * leafCount t ^ 2 := by
  have cube : n * (n * n) ≤ leafCount t := mul_mul_le_leafCount fun j => of (t j)
  have dim : n < leafCount t := dim_lt_leafCount t
  have entries : HtOn (leafCount t) fun x => ∃ j k l, x = t j k l :=
    ((HtOn.entries (Enumeration.list.map fun j => of (t j))).of_le (leafCount_values_le t)).mono
      fun _ ⟨j, e⟩ => ⟨_, List.mem_map_of_mem (Enumeration.complete j), e⟩
  have inverse := ht_traceInverse e entries
  refine (leafCount_matrix_le_of_le fun j k =>
    leafCount_rat_le_of_le (inverse.den_le j k) (inverse.abs_le j k)).trans ?_
  grw [leafCount_enum_fin_le, Enumeration.card_fin]
  have square : n * n ≤ leafCount t := (Nat.mul_le_mul_left n (Nat.le_mul_self n)).trans cube
  nlinarith [Nat.mul_le_mul cube (le_refl (leafCount t)), Nat.mul_le_mul cube dim.le]

/-- The inverse of the trace matrix is computed from the table. -/
theorem poly_traceMatrix_inv {t : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} (table : Poly Γ t)
    (e : ∀ i j k, (b i).equivFun (b i j * b i k) = t i j k) : Poly Γ fun i => (Algebra.traceMatrix ℚ (b i))⁻¹ :=
  ((poly_traceMatrix table e).matrix_inv (.const 1) table.enum_of_fun).resize
    (((PBd.const 70).mul (table.leafCount.pow 2)).of_le fun i => leafCount_traceInverse_le (e i))

variable [∀ i, Enc (K i)] [∀ i, Described (K i) (b i)] {x : ∀ i, K i}

private theorem poly_header (hx : Poly Γ x) : Poly Γ fun i => orderHeader (b i) (data (K i)) :=
  (hx.of_enc fun i => enc_eq (x i)).fst

include b in
theorem poly_data (hx : Poly Γ x) : Poly Γ fun i => data (K i) := (poly_header hx).fst

/-- The inverse of the matrix of the trace form is read off any element. -/
theorem poly_traceInverse (hx : Poly Γ x) : Poly Γ fun i => (Algebra.traceMatrix ℚ (b i))⁻¹ := (poly_header hx).snd.fst

variable [∀ i, Module.Finite ℚ (K i)]

/-- The order is known from its data and its multiplication table. -/
theorem poly_one_of_table {t : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} (hd : Poly Γ fun i => data (K i))
    (table : Poly Γ t) (e : ∀ i j k, (b i).equivFun (b i j * b i k) = t i j k) : Poly Γ fun i => (1 : K i) := by
  have inverse := poly_traceMatrix_inv table e
  have dim := table.enum_of_fun
  have pad : PolyU Γ fun i => orderPadding (b i) (data (K i)) := by poly [orderPadding, dim.un]
  have unit : Poly Γ fun i => (b i).equivFun 1 := by
    refine Poly.congr (a := fun i => (Algebra.traceMatrix ℚ (b i))⁻¹ *ᵥ fun j => ∑ m, t i j m m)
      (.mulVec (.const 1) inverse (by poly) dim) fun i => ?_
    have := reduced (K i)
    rw [equivFun_eq_inv_mulVec (b i) 1]
    congr 1
    ext j
    simp [trace_eq_table (b i), ← e]
  exact (((hd.mk (inverse.mk (unit.mk pad))).mk unit).of_enc fun i => (enc_eq 1).symm).resize
    (PBd.of_le (by poly [dim.un.bd, inverse.leafCount, hd.leafCount]) fun _ => leafCount_one_le_data)

/-- The rules of `TableAlg` hold if the multiplication table is read off the data. -/
theorem pTableAlg {ι : Type} {K : ι → Type} [∀ i, CommRing (K i)] [∀ i, Algebra ℚ (K i)] [∀ i, Module.Finite ℚ (K i)]
    [∀ i, Enc (K i)] {n : ι → ℕ} {b : ∀ i, Basis (Fin (n i)) ℚ (K i)} [∀ i, Described (K i) (b i)]
    (entry : Poly ((Ctx.fam K).all fun p => Fin (n p.1) × Fin (n p.1) × Fin (n p.1)) fun p =>
      (b p.1.1).equivFun (b p.1.1 p.2.1.1 * b p.1.1 p.2.1.2.1) p.2.1.2.2) : PTableAlg K b where
  coord := ((Poly.famVar (β := K)).of_enc fun p => enc_eq p.2).snd
  symm := ((poly_header Poly.famVar.weaken).mk .var).of_enc fun p => by
    rw [enc_eq (K := K p.1.1), LinearEquiv.apply_symm_apply]
  entry := entry
  coord_one := (poly_header .famVar).snd.snd.fst
  dim_pow _ _ le one := one.of_le fun _ => dim_pow_le 1 le

end Described

end QL
