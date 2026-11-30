/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Modules

/-! TRUSTED. No machine here. Extension of scalars for lattices over the ring of integers of a number field (paper 1,
text after Definition 10.4). -/

public section

namespace QL

open NumberField

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] (E' : Type) [Field E'] [Algebra E E'] {ι : Type}

/-- `X ⊗ 𝓞'` in `E'^ι`. -/
@[expose] def extendMod (X : Submodule (𝓞 E) (ι → E)) : Submodule (𝓞 E') (ι → E') :=
  Submodule.span (𝓞 E') ((fun (x : ι → E) i => algebraMap E E' (x i)) '' X)

/-- The metric on `E'^ι` that a metric on `E^ι` induces: `h_w = h_v` for the place `v` below `w`. -/
@[expose] noncomputable def Metric.extend (h : Metric E ι 𝕜) : Metric E' ι 𝕜 :=
  ⟨fun w => h.gram (w.below E), fun _ => h.posDef _, fun w => h.gram_star (w.below E)⟩

theorem extendMod_span (s : Set (ι → E)) : extendMod E' (Submodule.span (𝓞 E) s) =
    Submodule.span (𝓞 E') ((fun (x : ι → E) i => algebraMap E E' (x i)) '' s) :=
  (congrArg (fun p : Submodule (𝓞 E) (ι → E') => Submodule.span (𝓞 E') (p : Set (ι → E')))
    (Submodule.map_span ((Pi.algebraMap ι E E').restrictScalars (𝓞 E)) s)).trans (Submodule.span_span_of_tower ..)

variable {E'} in
theorem fg_extendMod {X : Submodule (𝓞 E) (ι → E)} (hX : X.FG) : (extendMod E' X).FG := by
  obtain ⟨s, rfl⟩ := hX
  exact extendMod_span E' (s : Set (ι → E)) ▸ Submodule.fg_span (s.finite_toSet.image _)

/-- The lattice `M ⊗ 𝓞'` over the ring of integers of an extension `E'` of `E`. -/
@[expose]
noncomputable def HermitianLattice.extend (M : HermitianLattice E ι 𝕜) : HermitianLattice E' ι 𝕜 :=
  ⟨extendMod E' M.carrierModule, fg_extendMod M.finitelyGenerated, M.metric.extend E'⟩

/-- The supremum of the degrees of the saturated submodules of rank `g` of `M ⊗ 𝓞'`, over all finite extensions `E'`
of `E` (Remark 25.18). For `g = 1` it is `-log Λ(M, ℚ̄)` in the notation of Gaudron and Rémond. -/
@[expose] noncomputable def HermitianLattice.absDeg [Fintype ι] (M : HermitianLattice E ι ℂ) (g : ℕ) : EReal :=
  sSup {t | ∃ (E' : Type) (_ : Field E') (_ : NumberField E') (_ : Algebra E E') (W : (M.extend E').Saturated),
    QL.moduleRank W.1 = g ∧ t = ((M.extend E').metric.degree W.1 : ℝ)}

end QL
