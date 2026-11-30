/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.Enc
public import CryptoDefs.Blocks
public import QLStatement.Base.Tasks.PermGroup
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! TRUSTED; no machine here. Babai's algorithm for string isomorphism after [HBD17]: the notions that its text reads,
and the task of aligning.

The group `G` acts on one set `Ω`, on the left. The set `Γ` on which a quotient of `G` acts (blocks, parts of a colored
partition, points of a Johnson scheme) is a family of disjoint subsets of `Ω`, so that `φ : G → Sym(Γ)` is the action on
subsets. -/

public noncomputable section

namespace QL.Bab16

open Finset Equiv PermGroup
open Crypto (bitLen)
open scoped Pointwise

/-! ## Numbers -/

/-- The size `k` of the test sets `T` of the local certificates, and a bound for the degree of transitivity. -/
@[expose] def testSize (n : ℕ) : ℕ := 4096 * bitLen n ^ 3

/-- A number that drops when `m ≥ 1` is replaced by at most `2m/3`. -/
@[expose] def descents (m : ℕ) : ℕ := Nat.size (m * m)

/-- A bound for the number of costly descents that remain (Appendix A.2). -/
@[expose] def height (n ν m : ℕ) : ℕ := descents ν * (descents n + 1) + descents m

/-! ## Groups -/

section
variable {H U : Type} [Group H] [MulAction H U]

/-- The pointwise stabilizer `K_(s)`. -/
@[expose] def fixer (K : Subgroup H) (s : Finset U) : Subgroup H := K ⊓ fixingSubgroup H (s : Set U)

/-- `g` induces `π` on `s`. -/
@[expose] def Over {s : Finset U} (g : H) (π : Perm s) : Prop := ∀ a : s, g • (a : U) = π a

variable {s : Finset U} {g h : H} {π ρ : Perm s}

theorem Over.mul (h₁ : Over g π) (h₂ : Over h ρ) : Over (g * h) (π * ρ) := fun a => by
  rw [mul_smul, h₂ a, h₁, Perm.mul_apply]

theorem Over.inv (h : Over g π) : Over g⁻¹ π⁻¹ := fun a => by rw [inv_smul_eq_iff, h]; simp

/-- The permutations of `s` that the members of `K` induce. -/
@[expose] def induced (K : Subgroup H) (s : Finset U) : Subgroup (Perm s) where
  carrier := {π | ∃ g ∈ K, Over g π}
  mul_mem' := fun ⟨_, hg, e⟩ ⟨_, hh, e'⟩ => ⟨_, mul_mem hg hh, e.mul e'⟩
  one_mem' := ⟨1, one_mem _, fun _ => one_smul ..⟩
  inv_mem' := fun ⟨_, hg, e⟩ => ⟨_, inv_mem hg, e.inv⟩

end

/-! ## Structures on `Γ` and bipartite graphs -/

open Classical in
/-- `{a}` if `p` holds, and `∅` otherwise. -/
@[expose] def opt {α : Type} (p : Prop) (a : α) : Finset α := if p then {a} else ∅

variable {Ω : Type} [DecidableEq Ω]

/-- A family of disjoint nonempty sets. -/
@[mk_iff] structure Apart (Γ : Finset (Finset Ω)) : Prop where
  nonempty : ∀ a ∈ Γ, a.Nonempty
  disjoint : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → Disjoint a b

/-- A family of disjoint nonempty sets of one size. -/
@[mk_iff] structure Tiles (Γ : Finset (Finset Ω)) : Prop extends Apart Γ where
  card_eq : ∀ a ∈ Γ, ∀ b ∈ Γ, #a = #b

/-- A structure on `Γ`: the next, smaller family `top`, and for each member of `Γ` a color and a subset of `top`.
Colorings, colored partitions and embedded Johnson schemes have this form. -/
@[ext] structure Shape (Ω : Type) where
  top : Finset (Finset Ω)
  cells : Finset (Finset Ω × ℕ × Finset (Finset Ω))
deriving @[expose] DecidableEq

instance : MulAction (Perm Ω) (Shape Ω) where
  smul g X := ⟨g • X.top, X.cells.image fun p => (g • p.1, p.2.1, g • p.2.2)⟩
  one_smul X := by
    change Shape.mk _ _ = _
    simp
  mul_smul g h X := by
    change Shape.mk _ _ = Shape.mk (g • h • X.top) ((X.cells.image _).image _)
    simp [image_image, mul_smul, Function.comp_def]

/-- The structure with the labels `lab`. -/
@[expose] def Shape.of (Γ top : Finset (Finset Ω)) (lab : Finset Ω → ℕ × Finset (Finset Ω)) : Shape Ω :=
  ⟨top, Γ.image fun a => (a, lab a)⟩

/-- `lab` labels `X`; the color `2` marks the members of `Γ` that make up a member of `top`; every permutation of `top`
comes from an automorphism. -/
structure Shape.Labels (Γ : Finset (Finset Ω)) (X : Shape Ω) (lab : Finset Ω → ℕ × Finset (Finset Ω)) : Prop where
  eq : X = .of Γ X.top lab
  le : ∀ a ∈ Γ, (lab a).1 ≤ #Γ + 3
  sub : ∀ a ∈ Γ, (lab a).2 ⊆ X.top
  union : ∀ B ∈ X.top, B = (Γ.filter fun a => lab a = (2, {B})).sup id
  sym : ∀ c, ∀ A ⊆ X.top, ∀ A' ⊆ X.top, #A = #A' →
    #(Γ.filter fun a => lab a = (c, A)) = #(Γ.filter fun a => lab a = (c, A'))

/-- A bipartite graph `(V₁, V₂; A)`. -/
@[ext] structure Graph (Ω : Type) where
  V₁ : Finset (Finset Ω)
  V₂ : Finset (Finset Ω)
  A : Finset (Finset Ω × Finset Ω)
deriving @[expose] DecidableEq

/-- The neighbors of `v`. -/
@[expose] def Graph.neighbors (X : Graph Ω) (v : Finset Ω) : Finset (Finset Ω) := X.V₂.filter fun w => (v, w) ∈ X.A

/-- The twin class of `v` in `V₁`. -/
@[expose] def Graph.twinClass (X : Graph Ω) (v : Finset Ω) : Finset (Finset Ω) :=
  X.V₁.filter fun w => X.neighbors w = X.neighbors v

/-- The graph on `V₁` and `V₂` with the edges `r`. -/
@[expose] def Graph.of (V₁ V₂ : Finset (Finset Ω)) (r : Finset Ω → Finset Ω → Prop) [DecidableRel r] : Graph Ω :=
  ⟨V₁, V₂, (V₁ ×ˢ V₂).filter fun p => r p.1 p.2⟩

/-- The hypotheses of Proposition 5.7 of [HBD17], with `2 |Γ| / 3` as the bound for `V₂` and for the twin classes, for a
set `V₁` of at least a third of `Γ`; the members of `V₂` are unions of equally many members of `Γ` outside `V₁`. -/
@[mk_iff] structure Graph.Valid (Γ : Finset (Finset Ω)) (X : Graph Ω) : Prop where
  sub : X.V₁ ⊆ Γ
  large : #Γ ≤ 3 * #X.V₁
  small : 3 * #X.V₂ ≤ 2 * #Γ
  tiles : Tiles X.V₂
  union : ∀ B ∈ X.V₂, B = (Γ.filter (· ⊆ B)).sup id
  outside : ∀ B ∈ X.V₂, ∀ v ∈ X.V₁, ¬v ⊆ B
  edges : X.A ⊆ X.V₁ ×ˢ X.V₂
  twins : ∀ v ∈ X.V₁, 3 * #(X.twinClass v) ≤ 2 * #Γ

instance [Enc Ω] : Enc (Shape Ω) := ⟨fun X => enc (X.top, X.cells)⟩

instance [Enc Ω] : Enc (Graph Ω) := ⟨fun X => enc (X.V₁, X.V₂, X.A)⟩

/-! ## The task of aligning -/

/-- Methods for aligning (Section 5.3), which [HBD17] calls trivial or leaves to the reader. They work in `Sym(Γ)` and
see neither the group nor the strings. -/
class Methods : Type 1 where
  /-- generators of the group of the automorphisms of a structure on `Γ` -/
  shapeAuts {Ω : Type} [DecidableEq Ω] [Enc Ω] (Γ : Finset (Finset Ω)) (X : Shape Ω) : List (Perm Γ)
  shapeAuts_spec {Ω : Type} [DecidableEq Ω] [Enc Ω] [Enc.Injective Ω] {Γ : Finset (Finset Ω)} {X : Shape Ω} {g : Perm Ω}
    {π : Perm Γ} : (∃ lab, X.Labels Γ lab) → Over g π → (g • X = X ↔ π ∈ gen (shapeAuts Γ X))
  /-- a permutation that aligns `X` with `Y`, if there is one -/
  shapeAlign {Ω : Type} [DecidableEq Ω] [Enc Ω] (Γ : Finset (Finset Ω)) (X Y : Shape Ω) : Perm Γ
  shapeAlign_spec {Ω : Type} [DecidableEq Ω] [Enc Ω] [Enc.Injective Ω] {Γ : Finset (Finset Ω)} {X : Shape Ω}
    {g : Perm Ω}
    {π : Perm Γ} : (∃ lab, X.Labels Γ lab) → Over g π → π⁻¹ * shapeAlign Γ X (g • X) ∈ gen (shapeAuts Γ X)

export Methods (shapeAuts shapeAlign)

end QL.Bab16
