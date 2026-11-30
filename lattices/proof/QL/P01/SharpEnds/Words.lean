/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Poly.Tactic.Enc.Derive
public import QL.P01.Sharp.Circuit.Trusted
public import QL.Data.Matrix.Low
import QL.Data.ZModule.Vectors
import QL.P01.Pair.Poly
import QL.Data.Matrix.Elim
import QL.P01.LongCircuits.Bridge
import QL.P01.Sharp.Circuit.Bridge
import QL.P01.Pair.Integral

/-! # The queries of Theorems 31.2 and 31.4 from the data of the trusted statements -/

public section

namespace QL.Iso

open Matrix QL.Pair QL.Sharp
open scoped Pointwise

/-! ## They are valid -/

private theorem PairData.Valid.basis {x : PairData} (h : x.Valid) : IsBasis (ratM x.B) (ratL (rows x.B)) ℚ :=
  ⟨linearIndependent_rows_of_det_ne_zero ((det_map_ne_zero Int.cast_injective).2 h.2.2.1), (ratL_rows _).symm⟩

theorem PairData.Valid.query {x : PairData} (h : x.Valid) : x.query.Valid := by
  have hB : IsUnit (ratM x.B).det := ((det_map_ne_zero Int.cast_injective).2 h.2.2.1).isUnit
  have e : act (ratM x.B)ᵀ (integerVectors _) = ratL (rows x.B) := h.basis.act_std
  exact ⟨⟨h.2.1, (e ▸ isLattice_act (mul_nonsing_inv _ (isUnit_det_transpose _ hB)) : (ratL _).IsLattice ℚ),
    (inferInstance : (integerVectors _).IsLattice ℚ), ratL_le_std, ⟨⟨0, h.1⟩⟩⟩, h.2.2.2⟩

theorem FrameData.Valid.query {x : FrameData} {R₁ R₂ : ℚ} (h : x.Valid R₁ R₂) :
    x.query.Valid ∧ x.query.R ≤ max 1 √(R₁ * R₂ : ℚ) := by
  have first := h.frame.gsNormSq_le h.pair.2.1 h.pair.1
  have product :=
    mul_le_mul first (h.frame'.gsNormSq_le h.pair.2.1 h.pair.1) gsNormSq_nonneg (gsNormSq_nonneg.trans first)
  refine ⟨⟨h.pair.query, h.frame.least, h.frame'.least, isBasis_one, h.pair.basis⟩,
    (Real.sqrt_le_sqrt (Rat.cast_le.2 (max_le_max_left 1 product))).trans_eq ?_⟩
  rw [Rat.cast_max, Real.sqrt_monotone.map_max, Rat.cast_one, Real.sqrt_one]

/-! ## They are computed -/

variable {Γ : Ctx} {r : Γ.ι → ℕ} (hr : PolyU Γ r)
include hr

theorem poly_ratL_rows {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ} (hB : Poly Γ B)
    (low : Known (Low.of_poly hB) := by poly) : Poly Γ fun i => ratL (rows (B i)) := by
  obtain ⟨m, hm, ht⟩ := Low.intCast (R := fun _ => ℚ) low
  refine (Poly.zspan_range_of_ht (.pi_zero (.fin hr) (.const 0))
    (hr.bd.of_le fun _ => ((mul_one _).trans (Enumeration.card_fin _)).le) hB.matrix_intCast.rows hr.bd hm
    fun i => coordHt_vec.2 ?_).congr fun _ => (ratL_rows _).symm
  exact HtOn.mono (ht i) fun _ ⟨_, ⟨j, row⟩, k, entry⟩ => ⟨j, k, entry.trans (congrFun row.symm k)⟩

theorem poly_span_matrices {l : ∀ i, List (Matrix (Fin (r i)) (Fin (r i)) ℚ)} (hl : Poly Γ l) :
    Poly Γ fun i => Submodule.span ℤ {X | X ∈ l i} :=
  (Poly.matrix_zero (.fin hr) (.fin hr) (.const 0)).zspan_list_of_ht ((hr.bd.mul hr.bd).of_le fun i =>
    show Enumeration.card _ * (Enumeration.card _ * 1) ≤ _ by rw [Enumeration.card_fin, mul_one]) hl (.length hl)
    hl.leafCount fun i => coordHt_list (V := fun i => Matrix (Fin (r i)) (Fin (r i)) ℚ) (l i)

omit hr

attribute [fields] encPairData encFrameData encGroupData

theorem PairData.of_input {x : Γ.ι → PairData} (h : Poly Γ fun i => (x i).input) : Poly Γ x :=
  poly_of h.fst.enum_of_matrix.un h.fst h.snd.fst h.snd.snd

theorem FrameData.of_input {x : Γ.ι → FrameData} (h : Poly Γ fun i => (x i).input) : Poly Γ x :=
  have rest := h.snd.snd
  poly_of (PairData.of_input (h.fst.mk (h.snd.fst.mk rest.snd.snd))) rest.fst rest.snd.fst

theorem GroupData.of_input {x : Γ.ι → GroupData} (h : Poly Γ fun i => (x i).input) : Poly Γ x :=
  have rest := h.snd.snd.snd.snd
  poly_of (FrameData.of_input (h.fst.mk (h.snd.fst.mk (h.snd.snd.fst.mk (h.snd.snd.snd.fst.mk rest.fst)))))
    rest.snd.fst rest.snd.snd

theorem PairData.poly_query {x : Γ.ι → PairData} (hx : Poly Γ x) : Poly Γ fun i => (x i).query :=
  PairQuery.poly_of (polyU_r hx) (poly_S hx) (poly_std_like (poly_S hx))
    (poly_ratL_rows (polyU_r hx) (poly_B hx)) (poly_ε hx)

/-- The number `k` is read off the basis of `N`. -/
theorem PairData.un_kOf {x : Γ.ι → PairData} (hx : Poly Γ x) : PolyU Γ fun i => kOf (x i).query.L (x i).query.N :=
  have rank : Poly Γ fun i => rankTwo (x i).B := by poly [rankTwo]
  ((Poly.un_const 1).un_max (.of_le rank (polyU_r hx) fun _ => Matrix.rank_le_width _)).congr
    fun _ => congrArg _ kOf_rows.symm

theorem FrameData.poly_query {x : Γ.ι → FrameData} (hx : Poly Γ x) : Poly Γ fun i => (x i).query :=
  have hB := PairData.poly_B (poly_toPairData hx)
  FrameQuery.poly_of (PairData.poly_query (poly_toPairData hx)) (poly_V hx).matrix_intCast.rows (poly_V' hx).rows
    (Poly.matrix_one (.const (1 : ℚ)) hB.enum_of_matrix).rows hB.matrix_intCast.rows

end QL.Iso
