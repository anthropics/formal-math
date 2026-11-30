/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Components
public import QLStatement.Cited.Text.Groups.HBD17Tools

/-! TRUSTED; no machine here. [HBD17], Sections 2.3, 2.5 and 5: the refinement of Weisfeiler and Leman, the Design Lemma
and Split-or-Johnson; and the descent in Case 2b of Section 6.2.
The mark `[1717, a, b, c]` counts the recorded steps of this text for Section, Theorem or Proposition
`a.b`; for Algorithm 3 it is the printed line.

Where [HBD17] makes an arbitrary choice of points, all choices are gone through and those that give one of the printed
outcomes are kept: the output is the canonical SET of the structures that the choices give. Colors are numbers; «the
reddest» and «the bluest» color is the largest one. The list of the departures from [HBD17] is in the file `HBD17`. -/

public noncomputable section

namespace QL.Bab16

open Finset Equiv PermGroup
open scoped Pointwise

/-! ## Colorings of tuples -/

section
variable {U : Type} {k : ℕ}

/-- `V^k` -/
@[expose] def tuples (V : Finset U) (k : ℕ) : Finset (Fin k → U) := Fintype.piFinset fun _ => V

/-- The tuple `(a₀, …, a_(l-1), u, v, …, v)`. -/
@[expose] def pad (a : Fin k → U) (l : ℕ) (u v : U) : Fin k → U :=
  fun i => if i < l then a i else if i = l then u else v

/-- The vector in step 6 of Algorithm 3, stored as a sparse vector: `r` occurs once for each `z` with
`c(x_j(z)) = r_j` for all `j`. -/
@[expose] def around (V : Finset U) (c : (Fin k → U) → ℕ) (x : Fin k → U) : Multiset (Fin k → ℕ) :=
  V.1.map fun z j => c (Function.update x j z)

/-- The 2-skeleton of `X_a`, for the first `l` entries of `a` (the 1-skeleton if `l = k - 1`). -/
@[expose] def slice (c : (Fin k → U) → ℕ) (a : Fin k → U) (l : ℕ) (u v : U) : ℕ := c (pad a l u v)

/-- The connected components in `C` of the graph of the color `r`. -/
@[expose] def parts (C : Finset U) (c : U → U → ℕ) (r : ℕ) : Finset (Finset U) :=
  comps C fun u v => c u v = r ∨ c v u = r

/-- The points `w` of `C` for which `(x, w)` has the color of `(x, v)`. -/
@[expose] def edgeClass (C : Finset U) (c : U → U → ℕ) (x v : U) : Finset U := C.filter fun w => c x w = c x v

/-- The colors of edges in `C` whose graphs are not connected. -/
@[expose] def disconnected (C : Finset U) (c : U → U → ℕ) : Finset ℕ :=
  (C.offDiag.image fun p => c p.1 p.2).filter fun r => 2 ≤ #(parts C c r)

/-- The class of the coloring `key` of `V` that has more than `2m/3` points, if there is one. -/
@[expose] def bigClass (m : ℕ) (V : Finset U) (key : U → ℕ) : Finset U :=
  V.filter fun v => 2 * m < 3 * #(V.filter fun w => key w = key v)

/-- The colors of the pairs in `C₁ × C₂`. -/
@[expose] def pairColors (C₁ C₂ : Finset U) (c : U → U → ℕ) : Finset ℕ := (C₁ ×ˢ C₂).image fun p => c p.1 p.2

/-- The colors in `C₁ × C₂` whose degree at a point of `C₂` exceeds `2m/3`. -/
@[expose] def violets (m : ℕ) (C₁ C₂ : Finset U) (c : U → U → ℕ) : Finset ℕ :=
  C₂.biUnion fun w => (bigClass m C₁ (c · w)).image (c · w)

/-- The colors of edges in `C` whose degree is at most `|C|/2`. -/
@[expose] def blues (C : Finset U) (c : U → U → ℕ) : Finset ℕ :=
  (C.offDiag.image fun p => c p.1 p.2).filter fun r => ∀ y ∈ C, 2 * #(C.filter (c · y = r)) ≤ #C

/-- The reddest class with more than `|V|/3` points; if there is none, the reddest classes until their union has more
than `|V|/3` points. -/
@[expose] def balanced (V : Finset U) (col : U → ℕ) : Finset U :=
  let large := V.filter fun w => #V < 3 * #(V.filter fun v => col v = col w)
  if large.Nonempty then V.filter (col · = large.sup col)
  else V.filter ((V.filter fun w => #V < 3 * #(V.filter fun v => col w ≤ col v)).sup col ≤ col ·)

/-- All edges in `C` have one color. -/
@[expose] def Clique (C : Finset U) (c : U → U → ℕ) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, ∀ u' ∈ C, ∀ v' ∈ C, u ≠ v → u' ≠ v' → c u v = c u' v'

/-- The function Indexer of Algorithm 2: the place of `f x` in the ordered list of the values of `f` on `S` (and `0`
outside `S`). -/
@[expose] def indexer {α β : Type} [DecidableEq α] [Enc β] (S : Finset α) (f : α → β) (x : α) : ℕ :=
  if x ∈ S then #((S.image fun y => enc (f y)).filter (· < enc (f x))) else 0

variable [DecidableEq U]

instance (C : Finset U) (c : U → U → ℕ) : Decidable (Clique C c) :=
  inferInstanceAs (Decidable (∀ u ∈ C, ∀ v ∈ C, ∀ u' ∈ C, ∀ v' ∈ C, u ≠ v → u' ≠ v' → c u v = c u' v'))

/-- The functor `F₂`: the new color of `x` is `(ρ(x), (c(φ(x)))_φ)`. -/
@[expose] def config (V : Finset U) (c : (Fin k → U) → ℕ) : (Fin k → U) → ℕ :=
  indexer (tuples V k) fun x => (fun i j => decide (x i = x j), fun φ : Fin k → Fin k => c (x ∘ φ))

/-- One round of Algorithm 3. -/
@[expose] def refineStep (V : Finset U) (c : (Fin k → U) → ℕ) : (Fin k → U) → ℕ :=
  indexer (tuples V k) fun x => (c x, around V c x)

/-- `u` and `v` are twins: the transposition is an automorphism. -/
@[expose] def Twin (V : Finset U) (c : (Fin k → U) → ℕ) (u v : U) : Prop := ∀ t ∈ tuples V k, c (swap u v ∘ t) = c t

instance (V : Finset U) (c : (Fin k → U) → ℕ) (u v : U) : Decidable (Twin V c u v) :=
  inferInstanceAs (Decidable (∀ t ∈ tuples V k, c (swap u v ∘ t) = c t))

/-- The twin class with more than `2|V|/3` members, if there is one. -/
@[expose] def bigTwin (V : Finset U) (c : (Fin k → U) → ℕ) : Finset U :=
  V.filter fun u => 2 * #V < 3 * #(V.filter (Twin V c u))

/-- A coloring of tuples as it is stored: the list of the tuples with their colors. -/
abbrev Table (U : Type) (k : ℕ) : Type := List ((Fin k → U) × ℕ)

/-- The table of `c` on `V^k`. -/
@[expose] def Table.of [Enc U] (V : Finset U) (c : (Fin k → U) → ℕ) : Table U k :=
  (elems (tuples V k)).map fun t => (t, c t)

/-- The color of a tuple; `0` if it is not in the table. -/
@[expose] def Table.color (T : Table U k) (t : Fin k → U) : ℕ := (T.lookup t).getD 0

end

/-! ## The outcomes -/

variable {Ω : Type} [DecidableEq Ω]

/-- The coloring `key` of `V ⊆ Γ`, with one more color for the rest, if no color is dominant (Section 5.3.1). Colors are
replaced by their ranks. -/
@[expose] def colorOpt (Γ V : Finset (Finset Ω)) (key : Finset Ω → ℕ) : Finset (Shape Ω) :=
  opt (3 * #(Γ \ V) ≤ 2 * #Γ ∧ ∀ v ∈ V, 3 * #(V.filter fun w => key w = key v) ≤ 2 * #Γ)
    (.of Γ ∅ fun a => (if a ∈ V then #(V.filter fun w => key w < key a) + 3 else 0, ∅))

/-- `P` partitions at least a third of `Γ` into at least two sets of one size `≥ 2`. -/
@[mk_iff] structure PartsOK (Γ : Finset (Finset Ω)) (P : Finset (Finset (Finset Ω))) : Prop where
  sub : ∀ p ∈ P, p ⊆ Γ
  disjoint : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p q
  card_eq : ∀ p ∈ P, ∀ q ∈ P, #p = #q
  two_le : ∀ p ∈ P, 2 ≤ #p
  two_le_card : 2 ≤ #P
  rest : 3 * #(Γ \ P.biUnion id) ≤ 2 * #Γ

/-- The partition `P` (Section 5.3.2). -/
@[expose] def partsOpt (Γ : Finset (Finset Ω)) (P : Finset (Finset (Finset Ω))) : Finset (Shape Ω) :=
  opt (PartsOK Γ P) (.of Γ (P.image (·.sup id)) fun a =>
    if a ∈ P.biUnion id then (2, (P.image (·.sup id)).filter (a ⊆ ·)) else (0, ∅))

/-- The largest degree in `V₁`. -/
@[expose] def Graph.deg (X : Graph Ω) : ℕ := X.V₁.sup fun v => #(X.neighbors v)

/-- `V₁` is the set of the `d`-subsets of `V₂`, where `2 ≤ d ≤ |V₂|/10`. -/
@[mk_iff] structure JohnsonOK (Γ : Finset (Finset Ω)) (X : Graph Ω) : Prop where
  valid : X.Valid Γ
  two_le : 2 ≤ X.deg
  le : 10 * X.deg ≤ #X.V₂
  inj : ∀ v ∈ X.V₁, ∀ w ∈ X.V₁, X.neighbors v = X.neighbors w → v = w
  all : #X.V₁ = (#X.V₂).choose X.deg
  deg : ∀ v ∈ X.V₁, #(X.neighbors v) = X.deg

/-- A vertex of `V₁` is labeled by its neighbors, a subset of a member of `V₂` by that member. -/
@[expose] def Graph.label (X : Graph Ω) (a : Finset Ω) : ℕ × Finset (Finset Ω) :=
  if a ∈ X.V₁ then (1, X.neighbors a) else if ∃ B ∈ X.V₂, a ⊆ B then (2, X.V₂.filter (a ⊆ ·)) else (0, ∅)

/-- The Johnson scheme on `V₁` (Section 5.3.3). -/
@[expose] def johnsonOpt (Γ : Finset (Finset Ω)) (X : Graph Ω) : Finset (Shape Ω) :=
  opt (JohnsonOK Γ X) (.of Γ X.V₂ X.label)

/-- The graph `X`, if it meets the hypotheses of Proposition 5.7 and `|V₂| ≤ 2b/3`. -/
@[expose] def graphOpt (Γ : Finset (Finset Ω)) (b : ℕ) (X : Graph Ω) : Finset (Graph Ω) :=
  opt (X.Valid Γ ∧ 3 * #X.V₂ ≤ 2 * b) X

/-- The cyan graph between `C_aqua` and `C_beige`, for `x`, `z`, `y` as in the proof of Theorem 5.3. -/
@[expose] def cyanGraph (C : Finset (Finset Ω)) (c : Finset Ω → Finset Ω → ℕ) (x z y : Finset Ω) : Graph Ω :=
  .of (edgeClass C c x z) (edgeClass C c x y) fun u v => c u v = c z y

/-- The cyan graphs for all `z ∈ C_aqua` and all `y` with `c(x, y), c(z, y) ≠ aqua`. -/
@[expose] def cyanGraphs (Γ C aqua : Finset (Finset Ω)) (c : Finset Ω → Finset Ω → ℕ) (x : Finset Ω) :
    Finset (Graph Ω) :=
  ((aqua ×ˢ C).filter fun p => c x p.2 ≠ c x p.1 ∧ c p.1 p.2 ≠ c x p.1).biUnion fun p =>
    graphOpt Γ #Γ (cyanGraph C c x p.1 p.2)

/-- Case 1 of Section 6.2: the orbits `P` on `Γ`, colored by their lengths. -/
@[expose] def lengthShapes (Γ : Finset (Finset Ω)) (P : Finset (Finset (Finset Ω))) : Finset (Shape Ω) :=
  colorOpt Γ Γ (fun a => (P.filter (a ∈ ·)).sup card) ∪ P.biUnion fun O => partsOpt Γ (P.filter (#· = #O))

/-- The number of twins and the degree. -/
@[expose] def Graph.key (X : Graph Ω) (v : Finset Ω) : ℕ := Nat.pair #(X.twinClass v) #(X.neighbors v)

/-- The graph on the set `V₁'` of the vertices without twins that have the dominant degree, or its complement if that
degree exceeds `|V₂|/2`. -/
@[expose] def Graph.core (Γ : Finset (Finset Ω)) (X : Graph Ω) : Graph Ω :=
  .of (X.V₁.filter fun v => #(X.twinClass v) = 1 ∧ 2 * #Γ < 3 * #(X.V₁.filter fun w => X.key w = X.key v)) X.V₂
    fun u v => (u, v) ∈ X.A ↔ 2 * #(X.neighbors u) ≤ #X.V₂

/-- The partition into twin classes, colored by their sizes and degrees. -/
@[expose] def twinShapes (Γ : Finset (Finset Ω)) (X : Graph Ω) : Finset (Shape Ω) :=
  colorOpt Γ X.V₁ X.key ∪
    X.V₁.biUnion fun v => partsOpt Γ ((X.V₁.filter fun w => X.key w = X.key v).image X.twinClass)

/-- All points of `V₂` are fixed, in some order; a vertex is colored by its neighbors. -/
@[expose] def fixAll (Γ : Finset (Finset Ω)) (X : Graph Ω) : Finset (Shape Ω) :=
  (tuples X.V₂ #X.V₂).biUnion fun t => colorOpt Γ X.V₁ fun v => ∑ i, if (v, t i) ∈ X.A then 2 ^ (i : ℕ) else 0

/-- The coloring (7) of the `d`-tuples, raised by `1`; gray is `0`. -/
@[expose] def Graph.count (X : Graph Ω) (d : ℕ) (t : Fin d → Finset Ω) : ℕ :=
  if t.Injective then #(X.V₁.filter fun v => ∀ i, (v, t i) ∈ X.A) + 1 else 0

/-- The graph on `V₁` and `S ⊆ V₂`. -/
@[expose] def Graph.on (X : Graph Ω) (S : Finset (Finset Ω)) : Graph Ω := .of X.V₁ S fun u v => (u, v) ∈ X.A

open Classical in
/-- The descent to `S` or to its complement (Exercise 5.5). -/
@[expose] def Graph.half (Γ : Finset (Finset Ω)) (X : Graph Ω) (S : Finset (Finset Ω)) : Graph Ω :=
  if (X.on S).Valid Γ then X.on S else X.on (X.V₂ \ S)

/-- The descent to a union of color classes of `V₂` or to its complement. -/
@[expose] def descent (Γ : Finset (Finset Ω)) (X : Graph Ω) (col : Finset Ω → ℕ) : Finset (Graph Ω) :=
  graphOpt Γ #X.V₂ (X.half Γ (balanced X.V₂ col))

/-- The coloring of the pairs from `V₁ ∪ V₂` by the edges and by the coloring `c` of `V₂ × V₂`. -/
@[expose] def Graph.paint (X : Graph Ω) (c : Finset Ω → Finset Ω → ℕ) (u v : Finset Ω) : ℕ :=
  if u ∈ X.V₂ ∧ v ∈ X.V₂ then c u v + 3 else if (u, v) ∈ X.A then 2 else if u ∈ X.V₂ then 1 else 0

section
variable (Γ C₁ C₂ : Finset (Finset Ω)) (c : Finset Ω → Finset Ω → ℕ)

/-- The violet graphs between `C₁` and one of the sets `B_i`. -/
@[expose] def blockGraphs (blocks : Finset (Finset (Finset Ω))) (violet : ℕ) : Finset (Graph Ω) :=
  blocks.biUnion fun B => graphOpt Γ #C₂ (.of C₁ B (c · · = violet))

/-- The graph of Exercise 2.18 between `C₁` and the family of the sets `B_i`. -/
@[expose] def contracted (blocks : Finset (Finset (Finset Ω))) (green : ℕ) : Graph Ω :=
  .of C₁ (blocks.image (·.sup id)) fun u B => ∃ z ∈ C₂, z ⊆ B ∧ c u z = green

/-- The violet graphs between `L_violet(y)` and `L_blue(y)`. -/
@[expose] def blueGraphs (violet blue : ℕ) : Finset (Graph Ω) :=
  C₂.biUnion fun y => graphOpt Γ #C₂ (.of (C₁.filter (c · y = violet)) (C₂.filter (c · y = blue)) (c · · = violet))

end

/-! ## The procedures -/

namespace Text

open Alg

variable {S : Interface} [Enc Ω]

/-- The functor `F₂` (Section 2.3), then Algorithm 3. -/
@[expose] def refinement {U : Type} [DecidableEq U] [Enc U] {k : ℕ} (V : Finset U) (c : (Fin k → U) → ℕ) :
    Alg S (Table U k) := do
  let c₀ ← .step [1717, 2, 3, 1] (Table.of V (config V c))
  let i₀ ← .step [1717, 2, 5, 2] (#V ^ k - #((tuples V k).image c₀.color))
  times i₀ c₀ fun _ c => .step [1717, 2, 5, 7] (Table.of V (refineStep V c.color))

/-- Proposition 5.8 in the case that `X[C₂]` is imprimitive. -/
@[expose] def imprimitive (Γ C₁ C₂ : Finset (Finset Ω)) (c : Finset Ω → Finset Ω → ℕ) (red violet : ℕ) :
    Alg S (Finset (Graph Ω)) := do
  let blocks ← .step [1717, 5, 8, 6] (parts C₂ c red)
  let graphs ← .step [1717, 5, 8, 7] (blockGraphs Γ C₁ C₂ c blocks violet)
  if graphs.Nonempty then return graphs
  else
    let green ← .step [1717, 5, 8, 8] (((pairColors C₁ C₂ c).erase violet).sup id)
    .step [1717, 5, 8, 9] (graphOpt Γ #C₂ (contracted C₁ C₂ c blocks green))

/-- Proposition 5.8 for the configuration `c` on `C₁ ∪ C₂`. -/
@[expose] def coherentSplit (Γ C₁ C₂ : Finset (Finset Ω)) (c : Finset Ω → Finset Ω → ℕ) :
    Alg S (Finset (Shape Ω ⊕ Graph Ω)) := do
  let colors₁ ← .step [1717, 5, 8, 1] (disconnected C₁ c)
  if colors₁.Nonempty then .step [1717, 5, 8, 2] ((partsOpt Γ (parts C₁ c (colors₁.sup id))).disjSum ∅)
  else
    let colors₂ ← .step [1717, 5, 8, 3] (disconnected C₂ c)
    let large ← .step [1717, 5, 8, 4] (violets #Γ C₁ C₂ c)
    if large = ∅ then .step [1717, 5, 8, 5] ((C₂.biUnion fun w => colorOpt Γ C₁ (c · w)).disjSum ∅)
    else if colors₂.Nonempty then disjSum ∅ <$> imprimitive Γ C₁ C₂ c (colors₂.sup id) (large.sup id)
    else
      let blue ← .step [1717, 5, 8, 10] ((blues C₂ c).sup id)
      .step [1717, 5, 8, 11] (disjSum ∅ (blueGraphs Γ C₁ C₂ c (large.sup id) blue))

/-- Proposition 5.7 in the second case of the Design Lemma, which has given the coloring `c` of `V₂ × V₂`. -/
@[expose] def afterDesign (Γ : Finset (Finset Ω)) (X : Graph Ω) (c : Finset Ω → Finset Ω → ℕ) :
    Alg S (Finset (Shape Ω ⊕ Graph Ω)) := do
  let joint ← refinement (X.V₁ ∪ X.V₂) fun t : Fin 2 → Finset Ω => X.paint c (t 0) (t 1)
  let C₂ ← .step [1717, 5, 7, 12] (bigClass #X.V₂ X.V₂ fun v => joint.color ![v, v])
  if C₂ = ∅ then .step [1717, 5, 7, 13] (disjSum ∅ (descent Γ X fun v => joint.color ![v, v]))
  else
    let C₁ ← .step [1717, 5, 7, 14] (bigClass #Γ X.V₁ fun v => joint.color ![v, v])
    if C₁ = ∅ then .step [1717, 5, 7, 15] ((colorOpt Γ X.V₁ fun v => joint.color ![v, v]).disjSum ∅)
    else if ← .step [1717, 5, 7, 16] (decide (#(pairColors C₁ C₂ fun u v => joint.color ![u, v]) ≤ 1)) then
      .step [1717, 5, 7, 17] (disjSum ∅ (graphOpt Γ #X.V₂ (X.on (X.V₂ \ C₂))))
    else coherentSplit Γ C₁ C₂ fun u v => joint.color ![u, v]

/-- Proposition 5.7 for a hypergraph that is not complete: the coloring of the `d`-tuples, then the descent along a
large twin class, or Weisfeiler-Leman and the Design Lemma. -/
@[expose] def incomplete (Γ : Finset (Finset Ω)) (Y : Graph Ω) (d : ℕ) : Alg S (Finset (Shape Ω ⊕ Graph Ω)) := do
  let coloring ← .step [1717, 5, 7, 5] (Table.of Y.V₂ (Y.count d))
  let twins ← .step [1717, 5, 7, 6] (bigTwin Y.V₂ coloring.color)
  if twins.Nonempty then .step [1717, 5, 7, 7] {.inr (Y.half Γ twins)}
  else
    let c ← refinement Y.V₂ coloring.color
    unionOver (elems (tuples Y.V₂ d ×ˢ range d)) fun p => do
      let p ← .step [1717, 5, 7, 8] p
      let C ← .step [1717, 5, 7, 9] (bigClass #Y.V₂ Y.V₂ fun v => slice c.color p.1 p.2 v v)
      if C = ∅ then .step [1717, 5, 7, 10] (disjSum ∅ (descent Γ Y fun v => slice c.color p.1 p.2 v v))
      else if ← .step [1717, 5, 7, 11] (decide (p.2 + 1 < d ∧ ¬Clique C (slice c.color p.1 p.2))) then
        afterDesign Γ Y (slice c.color p.1 p.2)
      else return ∅

/-- Proposition 5.7 up to its call of itself; `2 ^ l > |Γ|`. -/
@[expose] def round (l : ℕ) (Γ : Finset (Finset Ω)) (X : Graph Ω) : Alg S (Finset (Shape Ω ⊕ Graph Ω)) := do
  let X ← .step [1717, 5, 7, 0] X
  if #X.V₂ ≤ 10 * l then .step [1717, 5, 7, 1] ((fixAll Γ X).disjSum ∅)
  else
    let partitions ← .step [1717, 5, 7, 2] (twinShapes Γ X)
    if partitions.Nonempty then return partitions.disjSum ∅
    else
      let Y ← .step [1717, 5, 7, 3] (X.core Γ)
      let scheme ← .step [1717, 5, 7, 4] (johnsonOpt Γ Y)
      if scheme.Nonempty then return scheme.disjSum ∅ else incomplete Γ Y (min Y.deg l)

/-- Proposition 5.7 is applied to the graphs of `s`, and again to the graphs that it gives, until only structures are
left. -/
@[expose] def rounds (l : ℕ) (Γ : Finset (Finset Ω)) (s : Finset (Shape Ω ⊕ Graph Ω)) : Alg S (Finset (Shape Ω)) :=
  loop (fun s : Finset (Shape Ω ⊕ Graph Ω) =>
    if s.toRight = ∅ then .pure (.inr s.toLeft)
    else .inl <$> unionOver (elems s) (Sum.elim (fun Z => .pure {.inl Z}) (round l Γ))) s

/-- Section 5.2 and Theorem 5.3 for the configuration `c` on `C`, up to the call of Proposition 5.7. -/
@[expose] def splitStart (Γ C : Finset (Finset Ω)) (c : Finset Ω → Finset Ω → ℕ) :
    Alg S (Finset (Shape Ω ⊕ Graph Ω)) := do
  let colors ← .step [1717, 5, 2, 1] (disconnected C c)
  if colors.Nonempty then .step [1717, 5, 2, 2] ((partsOpt Γ (parts C c (colors.sup id))).disjSum ∅)
  else unionOver (elems C) fun x => do
    let x ← .step [1717, 5, 3, 1] x
    let aqua ← .step [1717, 5, 3, 2] (bigClass #Γ C (c x))
    if aqua = ∅ then .step [1717, 5, 3, 3] ((colorOpt Γ C (c x)).disjSum ∅)
    else .step [1717, 5, 3, 4] (disjSum ∅ (cyanGraphs Γ C aqua c x))

/-- The end of Section 5.1: the tuples are gone through; the first conclusion of the Design Lemma gives a coloring of
`V`, the second a color class for Split-or-Johnson. -/
@[expose] def designStart (Γ V : Finset (Finset Ω)) {k : ℕ} (c : (Fin k → Finset Ω) → ℕ) :
    Alg S (Finset (Shape Ω ⊕ Graph Ω)) :=
  unionOver (elems (tuples V k ×ˢ range k)) fun p => do
    let p ← .step [1717, 5, 1, 1] p
    let C ← .step [1717, 5, 1, 2] (bigClass #Γ V fun v => slice c p.1 p.2 v v)
    if C = ∅ then .step [1717, 5, 1, 3] ((colorOpt Γ V fun v => slice c p.1 p.2 v v).disjSum ∅)
    else if ← .step [1717, 5, 1, 4] (decide (p.2 + 1 < k ∧ ¬Clique C (slice c p.1 p.2))) then
      splitStart Γ C (slice c p.1 p.2)
    else return ∅

/-- Section 5, the descent from a coloring of `V^k`, `V ⊆ Γ`: Weisfeiler-Leman, the Design Lemma, Split-or-Johnson. -/
@[expose] def shapes (l : ℕ) (Γ V : Finset (Finset Ω)) {k : ℕ} (c : (Fin k → Finset Ω) → ℕ) :
    Alg S (Finset (Shape Ω)) := do
  let coherent ← refinement V c
  rounds l Γ (← designStart Γ V coherent.color)

variable [Fintype Ω] [Enumeration Ω]

/-- The orbits of the stabilizer of the points `a` on the pairs of distinct other points of `Φ`, unless it is doubly
transitive on these points. -/
@[expose] def orbitals (K : List (Perm Ω)) (Φ a : Finset (Finset Ω)) :
    Alg S (Finset (Finset (Finset Ω × Finset Ω))) := do
  let a ← .step [1717, 6, 2, 8] a
  let stabilizer ← fixGens K a
  let P ← orbits stabilizer (Φ \ a).offDiag
  .step [1717, 6, 2, 10] (P.erase (Φ \ a).offDiag)

/-- The sets of `d - 1` points with these orbitals, where `d ≤ k` is the largest number such that the transitive group
`⟨K⟩` is `d`-transitive on `Φ`: the least `d` such that there is an orbital for some `d - 1` points. -/
@[expose] def fixedSets (k : ℕ) (K : List (Perm Ω)) (Φ : Finset (Finset Ω)) :
    Alg S (Option (List (Finset (Finset Ω) × Finset (Finset (Finset Ω × Finset Ω))))) :=
  firstSome (List.range k) fun j => do
    let found ← mapA (elems (Φ.powersetCard j)) fun a => (a, ·) <$> orbitals K Φ a
    .step [1717, 6, 2, 7] (if ∃ p ∈ found, p.2.Nonempty then some found else none)

/-- The descent from a group `⟨K⟩` that is transitive on `Φ ⊆ Γ` and is not a giant (Case 2b of Section 6.2, and the end
of Section 3.1): `d - 1` points are fixed, and the pairs are colored by an orbital of their stabilizer. -/
@[expose] def groupShapes (l k : ℕ) (Γ : Finset (Finset Ω)) (K : List (Perm Ω)) (Φ : Finset (Finset Ω)) :
    Alg S (Finset (Shape Ω)) := do
  let found ← fixedSets k K Φ
  unionOver (found.getD []) fun p => unionOver (elems p.2) fun O => do
    let O ← .step [1717, 6, 2, 11] O
    shapes l Γ (Φ \ p.1) fun t : Fin 2 → Finset Ω => if (t 0, t 1) ∈ O then 1 else 0

end Text

end QL.Bab16
