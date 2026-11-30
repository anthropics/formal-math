/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Positive.Complex

/-! # Suprema of real functionals and forms over a set of complex vectors -/

public section

namespace QL

open Matrix
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] {Z Z' : Set (ι → ℂ)} {u : ι → ℝ} {F G : Matrix ι ι ℝ} {p : ι → ℂ} {s : ℝ}

@[sign] theorem supFun_nonneg (Z : Set (ι → ℂ)) (u : ι → ℝ) : 0 ≤ supFun Z u := Real.iSup_nonneg fun _ => norm_nonneg _

theorem supForm_nonneg (Z : Set (ι → ℂ)) (hG : G.PosSemidef) : 0 ≤ supForm Z G :=
  Real.iSup_nonneg fun _ => hermitianProduct_nonneg hG _

theorem supFun_le (hs : 0 ≤ s) (h : ∀ p ∈ Z, ‖complexValue u p‖ ≤ s) : supFun Z u ≤ s :=
  Real.iSup_le (fun p => h p p.2) hs

theorem supForm_le (hs : 0 ≤ s) (h : ∀ p ∈ Z, hermitianProduct G p ≤ s) : supForm Z G ≤ s :=
  Real.iSup_le (fun p => h p p.2) hs

omit [Fintype ι] in
private theorem le_iSup_of_isCompact (hZ : IsCompact Z) {f : (ι → ℂ) → ℝ} (hf : Continuous f) (hp : p ∈ Z) :
    f p ≤ ⨆ q : Z, f q :=
  le_ciSup (f := fun q : Z => f q) (Set.image_eq_range f Z ▸ hZ.bddAbove_image hf.continuousOn) ⟨p, hp⟩

theorem le_supFun (hZ : IsCompact Z) (u : ι → ℝ) (hp : p ∈ Z) : ‖complexValue u p‖ ≤ supFun Z u :=
  le_iSup_of_isCompact hZ (continuous_complexValue u).norm hp

theorem le_supForm (hZ : IsCompact Z) (G : Matrix ι ι ℝ) (hp : p ∈ Z) : hermitianProduct G p ≤ supForm Z G :=
  le_iSup_of_isCompact hZ (continuous_hermitianProduct G) hp

theorem supFun_mono (hZ : IsCompact Z) (h : Z' ⊆ Z) (u : ι → ℝ) : supFun Z' u ≤ supFun Z u :=
  supFun_le (supFun_nonneg _ _) fun _ hp => le_supFun hZ u (h hp)

theorem supForm_mono (hZ : IsCompact Z) (hG : G.PosSemidef) (h : F ≤ G) : supForm Z F ≤ supForm Z G :=
  supForm_le (supForm_nonneg _ hG) fun p hp => (hermitianProduct_mono h p).trans (le_supForm hZ G hp)

end QL
