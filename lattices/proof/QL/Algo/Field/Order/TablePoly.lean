/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Field.Order.Table
public import QL.Data.Sizes.Rules
import QL.Data.Algebra.Table

/-! # The operations on tables take polynomial time -/

public section

namespace QL.LS

open Matrix

variable {Γ : Ctx} {n M k : Γ.ι → ℕ} {t : ∀ i, Tab (n i) (n i)} {x : ∀ i, Vec (n i)}

/-! ## Heights -/

section Heights
variable {n m : ℕ} (t : Tab n m)

theorem htOn_tab : HtOn (leafCount t) fun z => ∃ k i j, z = t k i j := by
  refine ⟨1, one_pos, Nat.one_le_two_pow, ?_⟩
  rintro _ ⟨k, i, j, rfl⟩
  exact tame_int.2 ((abs_entry_le_leafCount (t k) i j).trans
    (mod_cast Nat.pow_le_pow_right two_pos (leafCount_apply_le t k)))

theorem htOn_tab_rat : HtOn (leafCount t) fun q : ℚ => ∃ k i j, q = t k i j := by
  obtain ⟨_, -, -, tame⟩ := htOn_tab t
  refine ⟨1, one_pos, Nat.one_le_two_pow, ?_⟩
  rintro _ ⟨k, i, j, rfl⟩
  exact tame_rat.2 ⟨⟨_, one_mul _⟩, mod_cast tame_int.1 (tame _ ⟨k, i, j, rfl⟩)⟩

theorem ht_comb (x : Vec n) : Ht (leafCount x + leafCount t + leafCount x) (comb t x) :=
  ((HtOn.values x).dot (htOn_tab t) (card_le_two_pow_leafCount x)).ht fun i j =>
    ⟨x, (t · i j), fun k => ⟨k, rfl⟩, fun k => ⟨k, i, j, rfl⟩, Matrix.sum_apply ..⟩

theorem htOn_mulV (x : Vec n) (y : Vec m) :
    HtOn (leafCount x + leafCount t + leafCount x + leafCount y + leafCount y) fun z => ∃ i, z = mulV t x y i :=
  (ht_comb t x).mulVec (.values y) (card_le_two_pow_leafCount y)

variable (t : Tab n n)

theorem ht_traceMat_of {b : ℕ} (h : HtOn b fun z => ∃ k i j, z = t k i j) : Ht (b + b + (n + n)) (traceMat t) := by
  have pairs : Fintype.card (Fin n × Fin n) ≤ 2 ^ (n + n) := by
    grw [Fintype.card_prod, Fintype.card_fin, pow_add, ← Nat.lt_two_pow_self.le]
  refine (h.dot h pairs).ht fun i j => ⟨fun p => t i p.1 p.2, fun p => t j p.2 p.1,
    fun p => ⟨_, _, _, rfl⟩, fun p => ⟨_, _, _, rfl⟩, ?_⟩
  simp [traceMat, trace, mul_apply, dotProduct, Fintype.sum_prod_type]

theorem ht_traceMat : Ht (leafCount t + leafCount t + (n + n)) (traceMat t) := ht_traceMat_of t (htOn_tab t)

theorem htOn_disc : HtOn (n * (leafCount t + leafCount t + (n + n) + n)) (· = disc t) := by
  simpa only [Fintype.card_fin, of_apply, disc] using HtOn.mono (ht_traceMat t).det fun _ e => ⟨(), (), e⟩

/-- The HNF basis of a lattice that contains `q ℤ^m` has its entries between `0` and `q`. -/
theorem abs_zgen_le {X : Submodule ℤ (Vec m)} {q : ℤ} (pos : 0 < q) (h : ∀ z, q • z ∈ X) (i j) : |zgen X i j| ≤ q :=
  have ⟨hnf, span⟩ := hnfBasis_spec (P := X) rfl
  have ⟨low, high⟩ := hnf.entry_mem pos (span.symm ▸ h) i j
  (abs_of_nonneg low).trans_le high

theorem abs_rankBasis_le {r : ℕ} {X : Submodule ℤ (Vec m)} {q : ℤ} (pos : 0 < q) (h : ∀ z, q • z ∈ X) (i j) :
    |rankBasis r X i j| ≤ q :=
  (lt_or_ge i.1 (Module.finrank ℤ X)).elim (rankBasis_of_lt · ▸ abs_zgen_le pos h _ j) (rankBasis_of_le · ▸ pos.le)

theorem abs_powV_le (t : Tab n n) {M k : ℕ} (hM : M ≠ 0) (hk : k ≠ 0) (x : Vec n) (j) : |powV t M x k j| ≤ M := by
  rw [powV, binPow]
  cases bits : k.bits with
  | nil => exact absurd (Nat.size_eq_zero.1 (k.size_eq_bits_len.symm.trans (congrArg _ bits))) hk
  | cons bit l =>
    rw [List.foldr_cons]
    split <;> exact abs_modV_le hM _ j

theorem smul_mem_colSpan (q : ℤ) (z : Vec m) : q • z ∈ colSpan (q • (1 : Mat m m)) := ⟨z, by simp⟩

end Heights

/-! ## The rules -/

@[poly] theorem poly_comb {m : Γ.ι → ℕ} {s : ∀ i, Tab (n i) (m i)} (hs : Poly Γ s) (hx : Poly Γ x)
    (hm : PolyEnum Γ fun i => Fin (m i)) : Poly Γ fun i => comb (s i) (x i) :=
  .resize_ht (.const 1) hm hm (by poly) (fun i => ht_comb (s i) (x i)) (by poly [comb])

@[poly] theorem poly_mulV {y : ∀ i, Vec (n i)} (ht : Poly Γ t) (hx : Poly Γ x) (hy : Poly Γ y) :
    Poly Γ fun i => mulV (t i) (x i) (y i) :=
  .mulVec (.const 1) (poly_comb ht hx ht.enum_of_fun) hy ht.enum_of_fun

/-- The table shows the number of entries of the matrices that act on the ring. -/
theorem bd_matCells (ht : Poly Γ t) : PBd Γ fun i => Enumeration.card (Fin (n i)) * Enumeration.card (Fin (n i)) :=
  ht.leafCount.of_le fun i => by
    rw [Enumeration.card_fin]
    exact (Nat.mul_le_mul_left _ (Nat.le_mul_self _)).trans (mul_mul_le_leafCount (t i))

@[poly] theorem poly_traceMat (ht : Poly Γ t) : Poly Γ fun i => traceMat (t i) :=
  have hn := ht.enum_of_fun
  .resize_ht (.const 1) hn hn (by poly) (fun i => ht_traceMat (t i)) (by poly [traceMat]) (bd_matCells ht)

@[poly] theorem poly_disc (ht : Poly Γ t) : Poly Γ fun i => disc (t i) :=
  .det (.const 1) (poly_traceMat ht) ht.enum_of_fun (bd_matCells ht)

@[poly] theorem poly_numV {ι : Γ.ι → Type} [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] {v : ∀ i, ι i → ℚ}
    (hv : Poly Γ v) :
    Poly Γ fun i => numV (v i) :=
  hv.fun_map (φ := fun _ (a : ℚ) => a.num) (by poly)

@[poly] theorem poly_oneV (ht : Poly Γ t) : Poly Γ fun i => oneV (t i) :=
  have traces := ht.fun_map (φ := fun i (A : Mat (n i) (n i)) => A.trace) (by poly)
  poly_numV (.mulVec (.const 1)
    ((poly_traceMat ht).matrix_intCast.matrix_inv (.const 1) ht.enum_of_fun (bd_matCells ht))
    traces.fun_intCast ht.enum_of_fun)

@[poly] theorem poly_modV (hM : Poly Γ M) (hx : Poly Γ x) : Poly Γ fun i => modV (M i) (x i) :=
  hx.fun_map (φ := fun i (a : ℤ) => a % M i) (by poly)

@[poly] theorem poly_height {m : Γ.ι → ℕ} {s : ∀ i, Tab (n i) (m i)} (hs : Poly Γ s)
    (hm : PolyEnum Γ fun i => Fin (m i)) : Poly Γ fun i => height (s i) := by
  poly [height]

@[poly] theorem poly_gramOf {c : ∀ i, Mat (n i) (n i)} (ht : Poly Γ t) (hc : Poly Γ c) :
    Poly Γ fun i => gramOf (t i) (c i) :=
  (Poly.const 1).matrix_mul ht.enum_of_fun (poly_traceMat ht) hc

/-- A table with small entries is small; `t` shows its format. -/
theorem small_tab (ht : Poly Γ t) {b : Γ.ι → ℕ} (hb : PBd Γ b) :
    Small Γ (fun i => Tab (n i) (n i)) fun i s => ∀ k j l, |s k j l| ≤ 2 ^ b i := by
  obtain ⟨c, hc, le⟩ := Small.int_abs_le_two_pow hb
  exact .of_le (ht.leafCount.mul (hc.add (.const 1))) fun i s h => leafCount_fun_le_mul fun k =>
    leafCount_fun_le_mul fun j =>
    leafCount_fun_le_mul fun l =>
      (le i _ (h k j l)).trans (le_self_add.trans (Nat.le_mul_of_pos_left _ (BinaryTree.size_pos _)))

/-- Repeated squaring takes polynomial time if all products are small. -/
theorem poly_binPow {σ : Γ.ι → Type} [∀ i, Enc (σ i)] {mul : ∀ i, σ i → σ i → σ i} {one z : ∀ i, σ i}
    (hmul : Poly (Γ.all fun i => σ i × σ i) fun p => mul p.1 p.2.1.1 p.2.1.2)
    (small : Small Γ σ fun i w => ∃ u v, w = mul i u v) (h₁ : Poly Γ one) (hz : Poly Γ z) (hk : Poly Γ k) :
    Poly Γ fun i => binPow (mul i) (one i) (z i) (k i) := by
  replace hmul := hmul.resize_small small.weaken fun _ => ⟨_, _, rfl⟩
  refine Poly.foldr (f := fun i bit s => if bit then mul i (mul i s s) (z i) else mul i s s) hk.nat_bits h₁ (by poly)
    ((h₁.small.or small).mono ?_)
  rintro i _ ⟨u, _ | ⟨bit, v⟩, -, rfl⟩
  · exact .inl rfl
  · exact .inr (by rw [List.foldr_cons]; split <;> exact ⟨_, _, rfl⟩)

/-- `powV` takes polynomial time for `M ≠ 0`. -/
@[poly] theorem poly_powV (ht : Poly Γ t) (one : Poly Γ fun i => oneV (t i)) (hM : Poly Γ M) (hx : Poly Γ x)
    (hk : Poly Γ k) (h0 : ∀ i, M i ≠ 0) : Poly Γ fun i => powV (t i) (M i) (x i) (k i) := by
  have reduced : Small Γ (fun i => Vec (n i)) fun i y => ∀ j, |y j| ≤ M i :=
    .pi ht.enum_of_fun (.int_abs_le hM.int_natCast)
  refine poly_binPow (mul := fun i y z => modV (M i) (mulV (t i) y z)) (by poly) (reduced.mono ?_) (by poly) hx hk
  rintro i _ ⟨u, v, rfl⟩
  exact abs_modV_le (h0 i) _

@[poly] theorem poly_colSpan {m : Γ.ι → ℕ} {Y : ∀ i, Mat (m i) (n i)} (hY : Poly Γ Y)
    (hn : PolyEnum Γ fun i => Fin (n i)) : Poly Γ fun i => colSpan (Y i) :=
  hY.share fun hY => (Poly.rowSpan hY.enum_of_matrix (.transpose hn.weaken hY)).congr fun i => Submodule.ext fun _ => by
    simp [Matrix.mem_span_row, colSpan, vecMul_transpose]

/-- A lattice that contains `q ℤ ^ n` is small. -/
theorem small_lattice {q : Γ.ι → ℤ} (dim : PolyEnum Γ fun i => Fin (n i)) (hn : PBd Γ n) (hq : Poly Γ q)
    (pos : ∀ i, 0 < q i) : Small Γ (fun i => Submodule ℤ (Vec (n i))) fun i X => ∀ z : Vec (n i), q i • z ∈ X := by
  have rows := (Small.finPi hn (.int_abs_le hq)).list hn
  refine ((Poly.pi_zero dim (.const (0 : ℤ))).small.prod rows).of_leafCount_le fun i X mem =>
    ⟨(0, List.ofFn (zgen X)), ⟨rfl, ?_, List.forall_mem_ofFn_iff.2 (abs_zgen_le (pos i) mem)⟩, le_rfl⟩
  exact List.length_ofFn.trans_le ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℤ))

@[poly high] theorem poly_colSpan_smul {q : Γ.ι → ℤ} (ht : Poly Γ t) (hq : Poly Γ q) (pos : ∀ i, 0 < q i) :
    Poly Γ fun i => colSpan (q i • (1 : Mat (n i) (n i))) :=
  (poly_colSpan (by poly) ht.enum_of_fun).resize_small (small_lattice ht.enum_of_fun ht.enum_of_fun.un.bd hq pos)
    fun _ => smul_mem_colSpan _

end QL.LS
