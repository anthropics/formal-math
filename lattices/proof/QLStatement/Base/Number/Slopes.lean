/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Slopes

/-! TRUSTED. Rank and degree on a bounded lattice; slopes and polygons (paper 1, Definitions 10.4, 10.9, 10.12). -/

public section

namespace QL

/-- `(g, p g)`, `g ≤ r`, is a vertex of the graph of the concave function `p` on `{0, …, r}`. -/
@[expose] def IsVertex (r : ℕ) (p : ℕ → ℝ) (g : ℕ) : Prop := g = 0 ∨ g = r ∨ p (g - 1) + p (g + 1) < 2 * p g

/-- A rank and a degree on the bounded lattice `α` of the saturated submodules of a lattice. -/
structure Degree (α : Type) [Lattice α] [BoundedOrder α] where
  /-- the rank -/
  rk : α → ℕ
  /-- the degree -/
  deg : α → ℝ
  rk_bot : rk ⊥ = 0
  deg_bot : deg ⊥ = 0
  rk_strictMono : StrictMono rk
  rk_modular : ∀ a b, rk a + rk b = rk (a ⊓ b) + rk (a ⊔ b)
  supermodular : ∀ a b, deg a + deg b ≤ deg (a ⊓ b) + deg (a ⊔ b)
  finite_le : ∀ c : ℝ, {a | c ≤ deg a}.Finite
  exists_rk : ∀ g ≤ rk ⊤, ∃ a, rk a = g

variable {α : Type} [Lattice α] [BoundedOrder α]

namespace Degree

variable (D : Degree α)

/-- The slope `μ(b / a)` of the quotient `b / a` (Definition 10.4, with (Additivity)). -/
@[expose] noncomputable def slope (a b : α) : ℝ := (D.deg b - D.deg a) / ((D.rk b : ℝ) - D.rk a)

/-- `μ_max(b / a)`: the greatest slope of a nonzero saturated submodule of `b / a`; `-∞` if `b / a = 0`. -/
@[expose] noncomputable def muMaxOn (a b : α) : EReal := ⨆ x, ⨆ (_ : a < x ∧ x ≤ b), (D.slope a x : EReal)

/-- `μ_min(b / a)`: the least slope of a nonzero quotient of `b / a`; `∞` if `b / a = 0`. -/
@[expose] noncomputable def muMinOn (a b : α) : EReal := ⨅ x, ⨅ (_ : a ≤ x ∧ x < b), (D.slope x b : EReal)

/-- The maximal slope `μ_max(M)` (Definition 10.4). -/
@[expose] noncomputable def muMax : EReal := D.muMaxOn ⊥ ⊤

/-- The minimal slope `μ_min(M)` (Definition 10.4). -/
@[expose] noncomputable def muMin : EReal := D.muMinOn ⊥ ⊤

/-- `b / a` is nonzero and semistable. -/
@[expose] def SemistableOn (a b : α) : Prop := a < b ∧ ∀ x, a < x → x ≤ b → D.slope a x ≤ D.slope a b

/-- The lattice is nonzero and semistable (Definition 10.4). -/
@[expose] def Semistable : Prop := D.SemistableOn ⊥ ⊤

/-- The point `(rk W, deg W)` of `W`. -/
@[expose] def point (w : α) : ℕ × ℝ := (D.rk w, D.deg w)

/-- The canonical polygon `p_M` (Definition 10.9). These are its values at the integers; between them it is affine
(`upperBoundary_eq`). It is the least concave function above the points (`IsPlot.concave`, `le_majorant`,
`majorant_le`). -/
@[expose] noncomputable def polygon : ℕ → ℝ := majorant (Set.range D.point)

/-- The polygon `p_𝒲` (Definition 10.12), for `0, M ∈ 𝒲`: the least concave function above the points (`IsPlot.concave`,
`le_majorant`, `majorant_le`). -/
@[expose] noncomputable def polygonOf (𝒲 : Finset α) : ℕ → ℝ := majorant (D.point '' 𝒲)

end Degree

end QL
