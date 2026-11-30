/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Twostep.Correct
import QL.P01.LongCircuits.Bridge
public import QL.P01.Apply.Text
public import QL.P01.CodesText
public import QL.P01.Twostep.Enumerate

/-! # The notions of `QLStatement/P01/Applications` are those of `QL/P01/Twostep`, `QL/P01/Apply` and `QL/P01/Codes` -/

public section

namespace QL.Iso

open Matrix QL.Pair QL.Codes

variable {n : ℕ} {G G' : Matrix (Fin n) (Fin n) ℤ} {B B' S S' : Matrix (Fin n) (Fin n) ℚ} {ε : ℚ}

/-! ## Theorem 41.3 -/

private theorem IsOver.isLattice (h : IsOver G B) : (rows B).IsLattice ℚ :=
  have := isLattice_sharp (L := integerVectors _) h.1.map_intCast
  .of_le_of_isLattice_of_fg ℚ h.2 (Submodule.fg_span (Set.finite_range _))

theorem IsOver.valid (h : IsOver G B) (hn : 2 ≤ n) (hε : SmallEps ε) : TwQuery.Valid ⟨⟨n, G, ε⟩, rows B⟩ :=
  ⟨⟨one_le_two.trans hn, h.1, hε⟩, hn, h.isLattice, h.2⟩

theorem IsOver.valid_isom (h : IsOver G B) (h' : IsOver G' B') (hn : 2 ≤ n) (hε : SmallEps ε) (irr : AbsIrr (tw G B)) :
    IsomQuery.Valid ⟨⟨⟨n, G, ε⟩, rows B⟩, G', rows B'⟩ :=
  ⟨h.valid hn hε, irr, h'.1, h'.isLattice, h'.2⟩

/-! ## Section 42 -/

theorem solves_residue {G₁ G₂ R U : Matrix (Fin n) (Fin n) ℤ} {c : ℤ} (h₁ : Matrix.PosDef G₁) (h₂ : Matrix.PosDef G₂)
    (hU : IsIsometry (ratM G₁) (ratM G₂) U) (hc : 3 ≤ c) (hR : ∀ i j, U i j ≡ R i j [ZMOD c]) :
    ResidueQuery.Solves ⟨n, G₁, G₂, c, R, ε⟩ U :=
  ⟨⟨h₁, h₂, (isUnit_iff_isUnit_det _).1 hU.1,
    map_injective (f := Int.castRingHom ℚ) Int.cast_injective
      (hU.2.symm.trans (by simp only [ratM, Matrix.map_mul, transpose_map])), hc⟩, hR⟩

theorem le_of_isFrame (hG : Matrix.PosDef G) {g : ℚ}
    (h : IsFrame (ratM G) (integerVectors _) (fun i => Pi.single i 1) g)
    (hn : 1 ≤ n) :
    FormQuery.g ⟨n, G, ε⟩ ≤ g :=
  h.gsNormSq_le hG.map_intCast hn

theorem IsCodeLattice.valid {q : ℕ} (h : IsCodeLattice q S) (hq : 2 ≤ q) (hn : 1 ≤ n) (hS' : S'.PosDef)
    (hε : SmallEps ε) : LipQuery.Valid ⟨⟨n, S, ε⟩, q, S'⟩ := by
  obtain ⟨C, hC, B, hB, rfl⟩ := h
  have : NeZero q := ⟨by omega⟩
  have iso : Pair.IsIsometry (ratM (B * Bᵀ)) (integerVectors _) 1 (latA C) (ratM B)ᵀ := by
    refine ⟨by simp only [ratM, Matrix.map_mul, transpose_map, transpose_transpose, Matrix.mul_one], ?_⟩
    rw [latA, ← hB, isBasis_integerVectors.spannedLattice_eq.symm, act, Submodule.map_span, ← Set.range_comp]
    refine (congrArg _ ?_).trans (Submodule.map_span ..).symm
    refine (congrArg _ (funext fun j => ?_)).trans (Set.range_comp ..)
    ext i
    simpa using by rfl
  obtain ⟨E, e⟩ : IsUnit (ratM B)ᵀ := mulVec_surjective_iff_isUnit.1 fun y => by
    refine Submodule.span_le (p := LinearMap.range (ratM B)ᵀ.mulVecLin).2 ?_
      ((Submodule.IsLattice.span_eq_top (M := latA C)).ge trivial)
    rw [← iso.onto]
    exact fun _ ⟨x, _, e⟩ => ⟨x, e⟩
  have e₁ : E.inv * (ratM B)ᵀ = 1 := e ▸ E.inv_val
  exact ⟨⟨hn, iso.form ▸ posDef_conj .one e₁, hε⟩, hq,
    ⟨C, hC, _, iso.inv e₁ (e ▸ E.val_inv)⟩, hS'⟩

end QL.Iso
