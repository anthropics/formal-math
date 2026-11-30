/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Pair.Integral
import QL.LinAlg.Form.Integer

/-! # A summand of an integral lattice equals its dual if and only if it represents its linear forms -/

public section

namespace QL.IntLat

open Matrix
open Pair (ratL isUnimodular_ratL)
open LinearMap.BilinForm (eq_bot_of_le_perp isSummand_iff_exists mem_perp)

variable {r : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} {P : Submodule ℤ (Fin r → ℤ)}

private theorem isUnimodular_ratL_of (hG : Matrix.PosDef G) (h : P01.IsUnimodular G P) :
    (ratM G).bilin.IsUnimodular (ratL P) := by
  refine isUnimodular_ratL.2 fun y mem dual => ?_
  choose n hn using fun v : P => dual v v.2
  have add (v w : P) : n (v + w) = n v + n w := by
    rw [← Int.cast_inj (α := ℚ), Int.cast_add, ← hn, ← hn, ← hn, Submodule.coe_add, map_add, map_add]
  have zero : n 0 = 0 := by simpa using add 0 0
  obtain ⟨u, hu, represents⟩ := h (AddMonoidHom.toIntLinearMap ⟨⟨n, zero⟩, add⟩)
  have diff := sub_mem mem (Submodule.subset_span ⟨u, hu, rfl⟩)
  refine ⟨u, hu, (sub_eq_zero.1 (hG.map_intCast.isInner.eq_zero
    ((Submodule.span_le (p := LinearMap.ker ((ratM G).bilin _))).2 ?_ diff))).symm⟩
  rintro _ ⟨v, hv, rfl⟩
  have value : n ⟨v, hv⟩ = G.bilin v u := represents ⟨v, hv⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.map_sub₂, hn ⟨v, hv⟩, value, bilin_map,
    hG.isSymm.bilin_comm, eq_intCast, sub_self]

private theorem isUnimodular_of_ratL (hG : Matrix.PosDef G) (summand : G.bilin.IsSummand P ⊤)
    (h : (ratM G).bilin.IsUnimodular (ratL P)) : P01.IsUnimodular G P := by
  intro f
  have compl : IsCompl P (G.bilin.perp P) :=
    ⟨disjoint_iff.2 (eq_bot_of_le_perp hG.isInner.isAnisotropic inf_le_left inf_le_right),
      codisjoint_iff.2 (by simpa [LinearMap.BilinForm.IsSummand] using summand)⟩
  -- `g` extends `f` by zero on `P^⊥`, and `b(·, z) = det G · g`
  let g := LinearMap.ofIsCompl compl f 0
  let z := G.adjugate *ᵥ fun i => g fun j => if i = j then 1 else 0
  have bilin_z (v) : G.bilin v z = G.det * g v := by
    rw [bilin_apply, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, dotProduct_smul, g.pi_apply_eq_sum_univ v]
    rfl
  have z_mem : z ∈ P := by
    obtain ⟨u, hu, orth⟩ := (isSummand_iff_exists.1 summand).2 z trivial
    have g_zero : g (z - u) = 0 := LinearMap.ofIsCompl_apply_right compl ⟨_, orth⟩
    have norm_zero : G.bilin (z - u) (z - u) = 0 := by
      rw [map_sub, bilin_z, g_zero, hG.isSymm.bilin_comm, mem_perp.1 orth u hu, mul_zero, sub_zero]
    exact sub_eq_zero.1 (by_contra fun ne => (hG.quad_pos ne).ne' norm_zero) ▸ hu
  have det_ne : (G.det : ℚ) ≠ 0 := mod_cast hG.det_pos.ne'
  have value (v) : (ratM G).bilin ((G.det : ℚ)⁻¹ • ratV z) (ratV v) = g v := by
    rw [LinearMap.map_smul₂, bilin_map, hG.isSymm.bilin_comm, bilin_z, eq_intCast, Int.cast_mul, smul_eq_mul,
      inv_mul_cancel_left₀ det_ne]
  obtain ⟨u, hu, eq⟩ := isUnimodular_ratL.1 h _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, z_mem, rfl⟩)) fun v _ => ⟨_, value v⟩
  refine ⟨u, hu, fun v => ?_⟩
  have := value v
  rw [← show ratV u = _ from eq, bilin_map, hG.isSymm.bilin_comm, eq_intCast, Int.cast_inj] at this
  exact (LinearMap.ofIsCompl_apply_left compl v).symm.trans this.symm

theorem isUnimodularSummand_iff (hG : Matrix.PosDef G) :
    IsUnimodularSummand G P ↔ G.bilin.IsSummand P ⊤ ∧ P01.IsUnimodular G P :=
  and_congr_right fun summand => ⟨isUnimodular_of_ratL hG summand, isUnimodular_ratL_of hG⟩

end QL.IntLat
