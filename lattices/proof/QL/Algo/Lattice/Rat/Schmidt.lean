/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Short.Tactic
import QL.Data.Matrix.Det
public import QL.Data.Matrix.Basic
import QL.LinAlg.Positive.Factor
import QL.Poly.Tactic.Reuse.Keep
public import QL.LinAlg.Gram.Elimination

/-! # The Gram-Schmidt data of a rational Gram matrix, in polynomial time -/

public section

namespace QL

open Matrix

theorem leafCount_comp_fin_le {α : Type} [Enc α] {m n : ℕ} (f : Fin n → α) {e : Fin m → Fin n} (h : e.Injective) :
    leafCount (f ∘ e) ≤ leafCount f := by
  rw [leafCount_fun, leafCount_fun]
  refine add_le_add (leafCount_finRange_mono ?_) (Enumeration.sum_map_list_comp_le h fun j => leafCount (f j))
  simpa using Fintype.card_le_of_injective e h

theorem leafCount_submatrix_fin_le {α : Type} [Enc α] {m m' n n' : ℕ} (A : Matrix (Fin n) (Fin n') α)
    {e : Fin m → Fin n}
    {e' : Fin m' → Fin n'} (h : e.Injective) (h' : e'.Injective) : leafCount (A.submatrix e e') ≤ leafCount A :=
  calc leafCount (A.submatrix e e') ≤ leafCount (A.row ∘ e) * (0 + 1) :=
        leafCount_fun_le_mul (g := (A.submatrix e e').row) fun _ =>
          (leafCount_comp_fin_le _ h').trans_eq (mul_one _).symm
    _ ≤ leafCount A := (mul_one _).trans_le (leafCount_comp_fin_le A.row h)

namespace Poly

variable {Γ : Ctx} {n : Γ.ι → ℕ}

variable {G : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {x : ∀ i, Fin (n i) → ℚ} {j k : ∀ i, Fin (n i)}

section
variable {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] {G : ∀ i, Matrix (ι i) (ι i) ℚ}
  {x y : ∀ i, ι i → ℚ}

@[poly] theorem bilin (hG : Poly Γ G) (hx : Poly Γ x) (hy : Poly Γ y) : Poly Γ fun i => (G i).bilin (x i) (y i) := by
  poly [bilin_apply]

@[poly] theorem quad (hG : Poly Γ G) (hx : Poly Γ x) : Poly Γ fun i => quad (G i) (x i) :=
  hx.share fun hx => bilin hG.weaken hx hx

end

@[poly] theorem lead (hG : Poly Γ G) {m : Γ.ι → ℕ} {h : ∀ i, m i ≤ n i} (hm : Poly Γ m) :
    Poly Γ fun i => lead (G i) (h i) := by
  have indices : PolyEnum Γ fun i => Fin (m i) := resize (PolyEnum.fin (.of_le hm hG.un_dim h))
    (hG.enum_of_matrix.leafCount.of_le fun i => leafCount_finRange_mono (h i))
  exact resize (by poly [QL.lead]) (hG.leafCount.of_le fun _ =>
    leafCount_submatrix_fin_le _ (Fin.castLE_injective _) (Fin.castLE_injective _))

private theorem enum_upTo (hn : PolyEnum Γ fun i => Fin (n i)) (hk : Poly Γ k) : PolyEnum Γ fun i => Fin (k i + 1) :=
  resize (PolyEnum.fin (.of_le (by poly) hn.un fun i => (k i).2))
    (hn.leafCount.of_le fun i => leafCount_finRange_mono (k i).2)

private theorem rowSel_injective {n k : ℕ} {j : Fin n} (h : k ≤ j) : (rowSel (h.trans_lt j.2) j).Injective := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ e
  simp only [rowSel] at e
  split_ifs at e <;> simp only [Fin.ext_iff, Fin.val_castLE] at * <;> omega

@[poly] theorem gsSq (hG : Poly Γ G) (h0 : ∀ i k, gsSq (G i) k ≠ 0) (hk : Poly Γ k) :
    Poly Γ fun i => gsSq (G i) (k i) := by
  have quotient : Poly Γ fun i => (QL.lead (G i) (k i).2).det / (QL.lead (G i) (k i).2.le).det := by poly
  refine quotient.congr fun i => ?_
  rw [det_lead_succ (h0 i), mul_div_cancel_left₀ _ (det_lead_ne_zero (h0 i) _)]

private theorem isMinor_lead {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (h : k ≤ n) : IsMinor G (QL.lead G h).det :=
  ⟨_, _, _, _, _, Fin.castLE_injective h, fun _ _ => ⟨_, .inl rfl⟩, rfl⟩

private theorem isMinor_bordered {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) {a : Fin n} (h : k ≤ a) (b : Fin n) :
    IsMinor G (bordered G (h.trans_lt a.2) a (G.col b)).det :=
  bordered_col G .. ▸ ⟨_, _, _, _, _, rowSel_injective h, fun _ _ => ⟨_, .inl rfl⟩, rfl⟩

/-- The coefficients `μ_jk` are quotients of minors, with a denominator that depends on `k` only. -/
theorem _root_.QL.HtOn.gsMu {n b : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} (h0 : ∀ k, QL.gsSq G k ≠ 0) (k : Fin n)
    (minors : HtOn b (IsMinor G) := by exact .minors _) : HtOn (b + b) fun q => ∃ j, q = QL.gsMu G j k := by
  obtain ⟨D, pos, small, minors⟩ := minors
  refine (HtOn.div pos small (minors _ (isMinor_lead G k.2))).mono ?_
  rintro _ ⟨j, rfl⟩
  by_cases lt : k < j
  · refine ⟨_, minors _ (isMinor_bordered G lt.le k), ?_⟩
    rw [← gsMu_mul_det h0 lt, mul_div_cancel_right₀ _ (det_lead_ne_zero h0 _)]
  · exact ⟨0, .zero, by rw [gsMu_eq_zero _ (not_lt.1 lt), zero_div]⟩

/-- The same for the coefficients of a Gram-Schmidt vector. -/
theorem _root_.QL.HtOn.gsCoef {n b : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} (h0 : ∀ k, QL.gsSq G k ≠ 0) (k : Fin n)
    (minors : HtOn b (IsMinor G) := by exact .minors _) : HtOn (b + b) fun q => ∃ l, q = QL.gsCoef G k l := by
  obtain ⟨D, pos, small, minors⟩ := minors
  refine (HtOn.div pos small (minors _ (isMinor_lead G k.2.le))).mono ?_
  rintro _ ⟨l, rfl⟩
  have replaced : IsMinor G (bordered G k.2 k (Pi.single l 1)).det := by
    refine ⟨_, _, _, _, _, rowSel_injective le_rfl, fun a b => ⟨b.castLE k.2, ?_⟩, rfl⟩
    rw [bordered, of_apply, Pi.single_apply]
    split_ifs
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]
  refine ⟨_, minors _ replaced, ?_⟩
  rw [← gsDual_mul_det h0, mul_div_cancel_right₀ _ (det_lead_ne_zero h0 _), gsCoef_apply]

@[poly] theorem gsMu (hG : Poly Γ G) (h0 : ∀ i k, QL.gsSq (G i) k ≠ 0) (hj : Poly Γ j) (hk : Poly Γ k) :
    Poly Γ fun i => gsMu (G i) (j i) (k i) := by
  have indices := enum_upTo hG.enum_of_matrix hk
  have quotient : Poly Γ fun i =>
      if k i < j i then ((G i).submatrix (rowSel (k i).2 (j i)) (rowSel (k i).2 (k i))).det /
        (QL.lead (G i) (k i).2).det else 0 := by
    poly [rowSel]
  have twice := (PBd.const 2).mul hG.leafCount
  refine resize_htOn (const 1) (twice.add twice) (fun i => (HtOn.gsMu (h0 i) (k i)).mono fun _ e => ⟨_, e⟩)
    (quotient.congr fun i => ?_)
  split_ifs with h
  · rw [← bordered_col, ← gsMu_mul_det (h0 i) h, mul_div_cancel_right₀ _ (det_lead_ne_zero (h0 i) _)]
  · exact (gsMu_eq_zero _ (not_lt.1 h)).symm

/-- The center, from the coefficients `μ_jk` in the column `k`. -/
theorem gsCenter_of_column (hG : Poly Γ G) (h0 : ∀ i k, QL.gsSq (G i) k ≠ 0) (hx : Poly Γ x)
    (column : Poly (Γ.all fun i => Fin (n i)) fun p => QL.gsMu (G p.1) p.2.1 (k p.1)) :
    Poly Γ fun i => gsCenter (G i) (x i) (k i) := by
  have twice := (PBd.const 2).mul hG.leafCount
  have sum : Poly Γ fun i => ∑ j, QL.gsMu (G i) j (k i) * x i j := hx.share fun hx => finset_sum (const 1)
    (finset_univ hG.weaken.enum_of_matrix) ((column.le Ctx.Le.refl.ext.all).rat_mul (hx.weaken.app var))
  have height i := ((HtOn.gsMu (h0 i) (k i)).dot (.values (x i)) (card_le_two_pow_leafCount (x i))).neg
  exact sum.rat_neg.resize_small
    (.htOn (const 1) (((twice.add twice).add hx.leafCount).add hx.leafCount) height)
    fun i => ⟨_, ⟨_, _, fun j => ⟨j, rfl⟩, fun j => ⟨j, rfl⟩, rfl⟩, rfl⟩

@[poly] theorem gsCenter (hG : Poly Γ G) (h0 : ∀ i k, QL.gsSq (G i) k ≠ 0) (hx : Poly Γ x) (hk : Poly Γ k) :
    Poly Γ fun i => gsCenter (G i) (x i) (k i) :=
  gsCenter_of_column hG h0 hx (hG.weaken.gsMu (fun _ => h0 _) var hk.weaken)

/-! ### The tables of the numbers, by one elimination -/

section
variable (hG : Poly Γ G) (h0 : ∀ i k, QL.gsSq (G i) k ≠ 0)
include hG h0

omit hG h0 in
/-- Quotients of minors are small. -/
private theorem small_of_minors {A : Γ.ι → ℚ → Prop} (minors : LowOn Γ fun i => IsMinor (G i))
    (h : ∀ i b q, HtOn b (IsMinor (G i)) → A i q → HtOn (b + b) (· = q)) : Small Γ (fun _ => ℚ) A :=
  have ⟨b, hb, ht⟩ := minors
  .of_le (m := fun i => QL.leafCount (1 : ℚ) * (24 * (b i + b i) + 36)) (by poly)
    fun i q hq => (h i _ q (ht i) hq).leafCount_le rfl

theorem gsMu_small (minors : Known (Low.minors_of_poly hG) := by poly) :
    Small Γ (fun _ => ℚ) fun i q => ∃ j k, q = QL.gsMu (G i) j k :=
  small_of_minors minors fun i _ _ ht ⟨j, k, e⟩ => (HtOn.gsMu (h0 i) k ht).mono fun _ e' => ⟨j, e'.trans e⟩

omit hG in
theorem gsCoef_small (minors : LowOn Γ fun i => IsMinor (G i)) :
    Small Γ (fun _ => ℚ) fun i q => ∃ k l, q = QL.gsCoef (G i) k l :=
  small_of_minors minors fun i _ _ ht ⟨k, l, e⟩ => (HtOn.gsCoef (h0 i) k ht).mono fun _ e' => ⟨l, e'.trans e⟩

omit hG in
private theorem pivoted_small (minors : LowOn Γ fun i => IsMinor (G i)) :
    Small Γ (fun _ => ℚ) fun i q => ∃ m a b, q = QL.pivoted (G i) m a b := by
  refine small_of_minors minors ?_
  rintro i _ _ ⟨D, pos, small, minors⟩ ⟨m, a, b, rfl⟩
  have le : min m (min a b) ≤ a := (min_le_right ..).trans (min_le_left ..)
  refine (HtOn.div pos small (minors _ (isMinor_lead _ (le.trans a.2.le)))).mono fun _ e =>
    ⟨_, minors _ (isMinor_bordered _ le b), ?_⟩
  rw [e, ← pivoted_mul_det (h0 i) _ rfl, mul_div_cancel_right₀ _ (det_lead_ne_zero (h0 i) _)]

omit hG in
theorem gsSq_small (minors : LowOn Γ fun i => IsMinor (G i)) :
    Small Γ (fun _ => ℚ) fun i q => ∃ k, q = QL.gsSq (G i) k :=
  (pivoted_small h0 minors).mono fun _ _ ⟨k, e⟩ => ⟨_, k, k, e.trans (pivoted_diag _ k.2.le).symm⟩

/-- The elimination: one pivot after the other. -/
private theorem pivoted (hE : PolyEnum Γ fun i => Fin (n i))
    (cells : PBd Γ fun i => Enumeration.card (Fin (n i)) * Enumeration.card (Fin (n i)))
    (minors : LowOn Γ fun i => IsMinor (G i)) : Poly Γ fun i => pivoted (G i) (n i) := by
  have step i u k v (split : List.finRange (n i) = u ++ k :: v) :
      pivotOn (QL.pivoted (G i) u.length) k = QL.pivoted (G i) (u ++ [k]).length := by
    have index : (k : ℕ) = u.length := by simpa [Fin.ext_iff] using (List.getElem_of_append split rfl).symm
    rw [List.length_append, List.length_singleton, ← index, pivotOn_pivoted]
  have state i {u v} := List.foldl_prefix_induction (f := pivotOn) (u := u) (v := v)
    (fun u M => M = QL.pivoted (G i) u.length) (pivoted_zero (G i)).symm fun u k v _ split e => e ▸ step i u k v split
  refine (foldl_inv (l := fun i => List.finRange (n i)) (f := fun _ => pivotOn)
    (fun i u M => M = QL.pivoted (G i) u.length) hE hG (fun _ => (pivoted_zero _).symm)
    (fun i u k v _ split e => e ▸ step i u k v split) ((Small.like hG (pivoted_small h0 minors) cells).mono ?_)
    (by poly [pivotOn])).congr fun i => ?_
  · rintro i _ ⟨u, -, rfl⟩ a b
    exact ⟨_, a, b, rfl⟩
  · simpa using state i (List.append_nil _).symm

omit hG h0 in
private theorem gsMu_of_pivoted (hE : PolyEnum Γ fun i => Fin (n i)) (table : Poly Γ fun i => QL.pivoted (G i) (n i)) :
    Poly Γ fun i => of (QL.gsMu (G i)) := by
  have quotients : Poly Γ fun i => of fun j k =>
      if k < j then QL.pivoted (G i) (n i) j k / QL.pivoted (G i) (n i) k k else 0 := by poly
  exact quotients.congr fun i => Matrix.ext fun _ k => (gsMu_eq_pivoted _ k.2.le).symm

omit hG h0 in
private theorem gsSq_of_pivoted (table : Poly Γ fun i => QL.pivoted (G i) (n i)) : Poly Γ fun i => QL.gsSq (G i) :=
  table.diag.congr fun _ => funext fun a => pivoted_diag _ a.2.le

/-- The coefficients `μ_jk`. -/
theorem gsMu_fun (hn : Known hG.enum_of_matrix := by poly) (cells : Known (PBd.cells hG) := by poly)
    (minors : Known (Low.minors_of_poly hG) := by poly) :
    Poly Γ fun i => of (QL.gsMu (G i)) :=
  (gsMu_of_pivoted hn (pivoted hG h0 hn cells minors)).resize_shape hG (gsMu_small hG h0 minors)
    (fun _ j k => ⟨j, k, rfl⟩) cells

/-- The squared lengths. -/
theorem gsSq_fun (hn : Known hG.enum_of_matrix := by poly) (cells : Known (PBd.cells hG) := by poly)
    (minors : Known (Low.minors_of_poly hG) := by poly) :
    Poly Γ fun i => QL.gsSq (G i) :=
  (gsSq_of_pivoted (pivoted hG h0 hn cells minors)).resize_small (.pi hn (gsSq_small h0 minors)) fun _ a => ⟨a, rfl⟩

/-- Both tables. -/
theorem gsTables (hn : Known hG.enum_of_matrix := by poly) (cells : Known (PBd.cells hG) := by poly)
    (minors : Known (Low.minors_of_poly hG) := by poly) :
    Poly Γ fun i => (of (QL.gsMu (G i)), QL.gsSq (G i)) :=
  (gsMu_fun hG h0 hn cells minors).mk (gsSq_fun hG h0 hn cells minors)

/-- The coefficients of the Gram-Schmidt vectors: the inverse of the unitriangular matrix of the `μ_jk`. -/
theorem gsCoef_fun (hn : Known hG.enum_of_matrix := by poly) (cells : Known (PBd.cells hG) := by poly)
    (minors : Known (Low.minors_of_poly hG) := by poly) :
    Poly Γ fun i => QL.gsCoef (G i) := by
  have triangle := (matrix_one (const 1) hn).matrix_add (gsMu_fun hG h0 hn cells minors)
  have inverse := triangle.matrix_inv (const 1) hn
  have table : Poly Γ fun i => of (QL.gsCoef (G i)) := inverse.congr fun i => inv_eq_right_inv <| by
    ext j k
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, of_apply, gsCoef_eq]
    simp [mul_apply, one_apply, Pi.single_apply, eq_comm]
  exact table.resize_shape hG (gsCoef_small h0 minors) (fun _ k l => ⟨k, l, rfl⟩) cells

/-- The Gram-Schmidt vectors and their squared lengths. -/
theorem gsVectors (hn : Known hG.enum_of_matrix := by poly) (cells : Known (PBd.cells hG) := by poly)
    (minors : Known (Low.minors_of_poly hG) := by poly) :
    Poly Γ fun i => (QL.gsCoef (G i), QL.gsSq (G i)) :=
  (gsCoef_fun hG h0 hn cells minors).mk (gsSq_fun hG h0 hn cells minors)

end

end Poly

end QL
