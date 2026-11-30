/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.Groups.HBD17Split

/-! TRUSTED; no machine here. Babai's algorithm for string isomorphism, after [HBD17], in the form that does not use the
classification of the finite simple groups (end of Section 3.1). The mark `[1717, a, b, c]` counts the recorded
steps of this text for Section `a.b`.

Where the text departs from [HBD17]:
* Without the classification. Test sets have `testSize n = 4096 (lg n + 1)³` points, and `Γ` is small up to eight times
  this size. Theorem 3.1, Section 2.8 and the separate primitive case (Section 4.2; «a little confession») do not occur.
  A primitive group that is not a giant is treated as in Case 2b, also if it is doubly transitive. In Proposition 5.7
  `d = min(d₁, l)`, `V₂` is small up to `10 l` points, and a count replaces Proposition 2.20.
* Adaptations. `G_T` induces `Sym(T)`; the test is whether the image contains `Alt(T)`, with `k!` cosets (6.1). Case 2a
  also treats the odd coset; the known automorphisms are those of `F`. A color is dominant above `2/3` (5.3.1), and all
  thresholds of 5.7 and 5.8 refer to `|Γ|`. The contracted `V₂` of 5.8 consists of unions. Colors are numbered by rank
  (Exercise B.9). In Case 3 a tuple is colored by the first tuple of `x` to which it is related; in Case 2b one orbital
  is taken, as in [Bab16].
* Bookkeeping (Appendix A.1). The tower of systems of blocks is replaced by its top `Γ` and the reference length `ν`;
  strings are not restricted, windows are passed on (end of Section 2.2).
* Choices. A structure that is canonical up to choices is replaced by the set of the structures for all choices, and
  one structure of `x` is aligned with all those of `y`, in place of the cosets in (8). So `S` and `Φ` are not aligned
  first, and the case of Section 6.2 is that of `x`: if `y` is in another case, no alignment or no isomorphism is found.
  Each outcome of Section 5 passes a test of validity before it is kept. In 6.1.2 the certificate for `(T, T')` is
  formed for each pair of tuples with these images.
* Groups. Algorithm 1 is run for generators, cosets, stabilizers, lifts and the test for giants, which tries all
  3-cycles in place of two generators of `Alt(T)`; orbits are found as in Exercise B.2. The degree of transitivity, for
  which no steps are given, is read off the orbitals of the stabilizers. Connected components are single lines.
-/

public noncomputable section

namespace QL.Bab16

open Finset Equiv PermGroup
open Crypto (bitLen)
open scoped Pointwise

/-! ## Cosets and calls -/

/-- The coset `rep ⟨gens⟩`. -/
structure Coset (Ω : Type) where
  gens : List (Perm Ω)
  rep : Perm Ω

/-- The description of a coset, or of the empty set. -/
abbrev Res (Ω : Type) : Type := Option (Coset Ω)

/-- The end of the iterations of Section 6.1: the last coset `A(W) τ` and, if `T` is full, the points that `A(W)`
affects. -/
abbrev Last (Ω : Type) : Type := Option (Coset Ω × Option (Finset Ω))

/-- Equation (1). -/
@[expose] def Res.shift {Ω : Type} (σ : Perm Ω) (r : Res Ω) : Res Ω := r.map fun p => ⟨p.gens, σ * p.rep⟩

/-- A call of the main procedure: generators, window, the family `Γ`, the strings. -/
structure Call (Ω A : Type) where
  S : List (Perm Ω)
  W : Finset Ω
  Γ : Finset (Finset Ω)
  x : Ω → A
  y : Ω → A

/-- A call with its reference length `ν`, the length of the window at the last time that `Γ` was set up. -/
structure State (Ω A : Type) where
  length : ℕ
  call : Call Ω A

section
variable {Ω A : Type} [Enumeration Ω] [Enc Ω]

instance : Enc (Coset Ω) := ⟨fun p => enc (p.gens, p.rep)⟩

instance [Enc A] : Enc (Call Ω A) := ⟨fun c => enc (c.S, c.W, c.Γ, c.x, c.y)⟩

instance [Enc A] : Enc (State Ω A) := ⟨fun s => enc (s.length, s.call)⟩

end

/-- The main procedure, as the parts of the algorithm call it. -/
abbrev callSig (Ω A : Type) : Interface := .fn (Call Ω A) fun _ => Res Ω

/-- The main procedure, as it calls itself. -/
abbrev stateSig (Ω A : Type) : Interface := .fn (State Ω A) fun _ => Res Ω

/-! ## The objects that single lines compute -/

/-- The member of `l'` at the place that `a` has in `l`. -/
@[expose] def Lift.along {V : Type} [DecidableEq V] (l l' : List V) (a : V) : V := l'.getD (l.idxOf a) a

/-- The color of a tuple `t`: the place of the first tuple in `V` to which it is related. -/
@[expose] def indexColor {U : Type} [DecidableEq U] [Enc U] {k : ℕ} (V : Finset U)
    (R : Finset ((Fin k → U) × (Fin k → U))) (t : Fin k → U) : ℕ :=
  (elems (tuples V k)).findIdx fun s => (s, t) ∈ R

section
variable {Ω A : Type} [DecidableEq Ω]

/-- The second call of the chain rule: the answer `p` for the part `O` of the window is known. -/
@[expose] def Call.rest (c : Call Ω A) (O : Finset Ω) (p : Coset Ω) : Call Ω A :=
  ⟨p.gens, c.W \ O, c.Γ, c.x, c.y ∘ p.rep⟩

/-- The window as a family of subsets of `Ω`. -/
@[expose] def singletons (W : Finset Ω) : Finset (Finset Ω) := W.image fun ω => {ω}

/-- A fresh start: the reference length is that of the window, and `Γ` is the window itself. -/
@[expose] def State.fresh (c : Call Ω A) : State Ω A := ⟨#c.W, { c with Γ := singletons c.W }⟩

/-- The state for a call `c` that `s` makes; a window of at most `2ν/3` points starts afresh. -/
@[expose] def State.next (s : State Ω A) (c : Call Ω A) : State Ω A :=
  if 3 * #c.W ≤ 2 * s.length then .fresh c else ⟨s.length, c⟩

/-- The connected components of the graph on `Γ` with the edges `E`, if they are a partition of `Γ`. -/
@[expose] def blockShape [Enc Ω] (Γ : Finset (Finset Ω)) (E : Finset (Finset Ω × Finset Ω)) : Option (Shape Ω) :=
  first? (partsOpt Γ (parts Γ (fun u v => if (u, v) ∈ E then 1 else 0) 1))

end

section
variable {I A : Type} [Enumeration I] [DecidableEq A]

/-- A letter is renamed by the first place at which the string `x` has it. -/
@[expose] def place (x : I → A) (v : A) : Option I := (Enumeration.list : List I).find? fun p => x p = v

/-- The coloring `c'` as a string on `I × I`, with its letters renamed by their places in `c`. -/
@[expose] def renamed (c c' : I → I → A) (p : I × I) : Option (I × I) := place (Function.uncurry c) (c' p.1 p.2)

/-- Generators of the image of `Sym(I)` in `Sym(I × I)`. -/
@[expose] def pairGens (I : Type) [DecidableEq I] [Enumeration I] : List (Perm (I × I)) :=
  (Enumeration.list : List (I × I)).map fun p => prodCongr (swap p.1 p.2) (swap p.1 p.2)

end

/-! ## The procedures -/

namespace Text

open Alg

variable {Ω A : Type} [Fintype Ω] [DecidableEq Ω] [Enumeration Ω] [Enc Ω] [Methods]

/-- The coset that contains the cosets `parts` of one group and is closed under `F`. -/
@[expose] def glue {X : Interface} (F : List (Perm Ω)) (parts : List (Coset Ω)) : Alg X (Res Ω) :=
  parts.head?.elim (.pure none) fun p => do
    let gens ← tidy (F ++ p.gens ++ parts.map fun q => p.rep⁻¹ * q.rep)
    .step [1717, 2, 2, 2] (some ⟨gens, p.rep⟩)

/-- The union (4) of the cosets `Iso_(σ K)`, `σ ∈ σs`, with the known automorphisms `F`. -/
@[expose] def join (F K σs : List (Perm Ω)) (W : Finset Ω) (Γ : Finset (Finset Ω)) (x y : Ω → A) :
    Alg (callSig Ω A) (Res Ω) := do
  let parts ← mapA σs fun σ => do
    let part : Res Ω ← ask (S := callSig Ω A) ⟨K, W, Γ, x, y ∘ σ⟩
    .step [1717, 2, 2, 1] (part.shift σ)
  glue F (parts.filterMap id)

/-- The reduction to the subgroup `⟨S⟩ ∩ H`: to the kernel of the action on a set, as in the transitive case of the
algorithm of Luks, or to the stabilizer of a structure, as in (8). -/
@[expose] def toSubgroup (S : List (Perm Ω)) (H : Subgroup (Perm Ω)) (W : Finset Ω) (Γ : Finset (Finset Ω))
    (x y : Ω → A) : Alg (callSig Ω A) (Res Ω) := do
  let p ← describe H S
  join [] p.2 p.1 W Γ x y

variable (S : List (Perm Ω)) (Δ : Finset Ω) (Γ : Finset (Finset Ω))

/-- One iteration of Sections 6.1.1 and 6.1.2. It knows the old window `W⁻` and the coset `A(W⁻) τ`; it stops if `T` is
not full or if `W` does not grow, and else updates the coset by (9), (11). -/
@[expose] def certRound (x z : Ω → A) (T : Finset (Finset Ω)) (s : Finset Ω × Res Ω) :
    Alg (callSig Ω A) ((Finset Ω × Res Ω) ⊕ Last Ω) := do
  let s ← .step [1717, 6, 1, 2] s
  s.2.elim (.pure (.inr none)) fun p => do
    if ← isGiant p.gens T then
      let points ← affected p.gens T
      let W ← .step [1717, 6, 1, 4] (points ∩ Δ)
      if W = s.1 then return .inr (some (p, some points))
      else
        let update ← toSubgroup p.gens (fixer ⊤ T) W ∅ x (z ∘ p.rep)
        return .inl (W, update.shift p.rep)
    else return .inr (some (p, none))

/-- Sections 6.1.1 and 6.1.2: the set (10), for the strings `x`, `z` in the window `Δ`. -/
@[expose] def cert (x z : Ω → A) (T T' : Finset (Finset Ω)) : Alg (callSig Ω A) (Last Ω) := do
  let p ← describe (MulAction.stabilizer _ T) S
  let start : Res Ω ← .step [1717, 6, 1, 1] ((p.1.find? (· • T = T')).map fun τ => ⟨p.2, τ⟩)
  loop (certRound Δ x z T) (∅, start)

/-- Section 6.1.1: generators of `K(T)` if `T` is full. -/
@[expose] def fullGens (x : Ω → A) (T : Finset (Finset Ω)) : Alg (callSig Ω A) (List (Perm Ω)) := do
  let last ← cert S Δ x x T T
  last.elim (.pure []) fun p => p.2.elim (.pure []) fun points => fixGens p.1.gens pointsᶜ

/-- Section 6.1.2: the test whether the set (12) is not empty. -/
@[expose] def compareCerts (x z : Ω → A) {k : ℕ} (s t : Fin k → Finset Ω) : Alg (callSig Ω A) Bool := do
  let last ← cert S Δ x z (univ.image s) (univ.image t)
  last.elim (.pure false) fun p => do
    let q ← describe (MulAction.stabilizer _ s) p.1.gens
    .step [1717, 6, 1, 6] (q.1.any fun σ => (p.1.rep * σ) • s = t)

/-- Section 6.2: generators of the group `F` that the certificates of fullness generate. -/
@[expose] def allFull (x : Ω → A) : Alg (callSig Ω A) (List (Perm Ω)) := do
  let certificates ← mapA (elems (Γ.powersetCard (testSize (Fintype.card Ω)))) (fullGens S Δ x)
  tidy certificates.flatten

/-- Case 3: the pairs `(s, t)` of `k`-tuples, `s` of distinct points of `V` and `t` in `V'`, for which the set (12) is
not empty. -/
@[expose] def related (x z : Ω → A) (k : ℕ) (V V' : Finset (Finset Ω)) :
    Alg (callSig Ω A) (Finset ((Fin k → Finset Ω) × (Fin k → Finset Ω))) :=
  unionOver (elems (((tuples V k).filter Function.Injective) ×ˢ tuples V' k)) fun p => do
    if ← compareCerts S Δ x z p.1 p.2 then return {p} else return ∅

/-- Case 2a, the case of large symmetry: one alignment of `Φ` with `Φ'`, and the same after the transposition of the
first two points of `Φ`, since `φ(F)` may lack the odd permutations of `Φ`. -/
@[expose] def pullback (F : List (Perm Ω)) (Φ Φ' : Finset (Finset Ω)) (x y : Ω → A) : Alg (callSig Ω A) (Res Ω) := do
  let C ← through Φ S
  let K ← .step [1717, 6, 2, 5] (C.drop #Φ).flatten
  let σs ← .step [1717, 6, 2, 6] (((elems Φ).take 1 ×ˢ (elems Φ).take 2).filterMap fun p =>
    compose C ((elems Φ).map fun a => (a, Lift.along (elems Φ) (elems Φ') (swap p.1 p.2 a))))
  join F K σs Δ ∅ x y

open scoped Sets in
/-- Section 5.3: one structure `X` for `x` is aligned with all structures for `y`. The stabilizer of `X` is the preimage
of `Aut(X) ∩ φ(G)` (Exercise 2.1 (b) in `Sym(Γ)`, since `φ(G)` may lack the odd permutations, then (c)). -/
@[expose] def viaShapes (𝒳 𝒴 : Finset (Shape Ω)) (x y : Ω → A) : Alg (callSig Ω A) (Res Ω) :=
  (first? 𝒳).elim (.pure none) fun X => do
    let C ← through Γ S
    let automorphisms ← .step [1717, 5, 3, 5] (shapeAuts Γ X)
    let p ← describe (induced (gen S) Γ) automorphisms
    let lifts ← .step [1717, 5, 3, 6] (p.2.filterMap (above C) ++ (C.drop #Γ).flatten)
    let H ← tidy lifts
    let τs ← .step [1717, 5, 3, 7] ((elems 𝒴).map fun Y => (Y, shapeAlign Γ X Y))
    let σs ← .step [1717, 5, 3, 8] (τs.filterMap fun τ =>
      (p.1.filterMap fun c => above C (τ.2 * c)).find? (· • X = τ.1))
    join [] H σs Δ X.top x y

/-- Case 3, for the complements `V`, `V'` of the supports. -/
@[expose] def viaRelated (V V' : Finset (Finset Ω)) (x y : Ω → A) : Alg (callSig Ω A) (Res Ω) := do
  let R ← related S Δ x x (testSize (Fintype.card Ω)) V V
  let R' ← related S Δ x y (testSize (Fintype.card Ω)) V V'
  let colors ← .step [1717, 6, 2, 12] (Table.of V (indexColor V R), Table.of V' (indexColor V R'))
  let 𝒳 ← shapes (bitLen (Fintype.card Ω)) Γ V colors.1.color
  let 𝒴 ← shapes (bitLen (Fintype.card Ω)) Γ V' colors.2.color
  viaShapes S Δ Γ 𝒳 𝒴 x y

/-- The cases 3, 1, 2a and 2b of Section 6.2, for the groups `F`, `F'` of the certificates of fullness of `x`, `y`:
`V` are the complements of the supports, `Φ` the orbits of length `> |Γ|/2`. -/
@[expose] def aggregate (F F' : List (Perm Ω)) (x y : Ω → A) : Alg (callSig Ω A) (Res Ω) := do
  let P ← orbits F Γ
  let P' ← orbits F' Γ
  let V ← .step [1717, 6, 2, 2] (ofSize P (· = 1), ofSize P' (· = 1))
  if #Γ < 2 * #V.1 then viaRelated S Δ Γ V.1 V.2 x y
  else
    let Φ ← .step [1717, 6, 2, 3] (ofSize P (#Γ < 2 * ·), ofSize P' (#Γ < 2 * ·))
    if Φ.1 = ∅ then
      let colored ← .step [1717, 6, 2, 4] (lengthShapes Γ P, lengthShapes Γ P')
      viaShapes S Δ Γ colored.1 colored.2 x y
    else if ← isGiant F Φ.1 then pullback S Δ F Φ.1 Φ.2 x y
    else
      let 𝒳 ← groupShapes (bitLen (Fintype.card Ω)) (testSize (Fintype.card Ω)) Γ F Φ.1
      let 𝒴 ← groupShapes (bitLen (Fintype.card Ω)) (testSize (Fintype.card Ω)) Γ F' Φ.2
      viaShapes S Δ Γ 𝒳 𝒴 x y

/-- Section 6: `G` acts on `Γ` as a giant. -/
@[expose] def giantCase (x y : Ω → A) : Alg (callSig Ω A) (Res Ω) := do
  let F ← allFull S Δ Γ x
  let F' ← allFull S Δ Γ y
  aggregate S Δ Γ F F' x y

/-- Section 2.1.2: a system of blocks of size `> 1`, if `G` is imprimitive on `Γ`. -/
@[expose] def blocks {X : Interface} : Alg X (Option (Shape Ω)) :=
  firstSome (elems Γ.offDiag) fun p => do
    let edges ← orbit S p
    .step [1717, 2, 1, 3] (blockShape Γ edges)

/-- Section 3.1: `G` is primitive on `Γ`. If `Γ` is small, the problem is reduced to the kernel as in the algorithm of
Luks; if `G` is a giant on `Γ`, Section 6 applies; if not, the problem is reduced to the stabilizer of one of the
structures that Split-or-Johnson gives. On `I × I` under `Sym(I)`, a family on which the group is a giant is small for
`|I| ≤ 2 ^ 33`. -/
@[expose] def primitiveCase (x y : Ω → A) : Alg (callSig Ω A) (Res Ω) := do
  if #Γ ≤ 8 * testSize (Fintype.card Ω) then toSubgroup S (fixer ⊤ Γ) Δ ∅ x y
  else if ← isGiant S Γ then giantCase S Δ Γ x y
  else
    let 𝒳 ← groupShapes (bitLen (Fintype.card Ω)) (testSize (Fintype.card Ω)) Γ S Γ
    (first? 𝒳).elim (.pure none) fun X => toSubgroup S (MulAction.stabilizer _ X) Δ X.top x y

/-- Section 3.1 and Appendix A.1: `G` is transitive on the window and on `Γ`. As long as it is imprimitive on `Γ`, the
blocks take the place of `Γ`, so that a minimal system of blocks is reached. -/
@[expose] def transCase (x y : Ω → A) : Alg (callSig Ω A) (Res Ω) := do
  (← blocks S Γ).elim (primitiveCase S Δ Γ x y) fun X => ask (S := callSig Ω A) ⟨S, Δ, X.top, x, y⟩

/-- The chain rule (3), for the invariant part `O` of the window. -/
@[expose] def chain (c : Call Ω A) (O : Finset Ω) : Alg (callSig Ω A) (Res Ω) := do
  let first : Res Ω ← ask (S := callSig Ω A) { c with W := O }
  first.elim (.pure none) fun p => do
    let second : Res Ω ← ask (S := callSig Ω A) (c.rest O p)
    .step [1717, 3, 1, 3] (second.shift p.rep)

variable [DecidableEq A] [Enc A] {X : Interface}

/-- String-Isomorphism (Section 3), one level of the recursion. In the transitive case `Γ` is cut down to its orbit of
more than `2|Γ|/3` points. -/
@[expose] def body (s : State Ω A) : Alg (X ⊞ stateSig Ω A) (Res Ω) := do
  let s ← .step [1717, 3, 1, 0] s
  let c := s.call
  let again (c' : Call Ω A) : Alg (X ⊞ stateSig Ω A) (Res Ω) := ask (S := X ⊞ stateSig Ω A) (.inr (s.next c'))
  if #c.W ≤ 1 then .step [1717, 3, 1, 1] (if ∀ ω ∈ c.W, c.y ω = c.x ω then some ⟨c.S, 1⟩ else none)
  else (first? c.W).elim (.pure none) fun ω => do
    let O ← orbit c.S ω
    if O = c.W then
      let P ← orbits c.S c.Γ
      let Γ ← .step [1717, 3, 1, 4] (ofSize P (2 * #c.Γ < 3 * ·))
      let answer ← (transCase c.S c.W Γ c.x c.y).subst again
      .step [1717, 3, 1, 6] answer
    else (chain c O).subst again

/-- `Iso_G(x, y)` for the group with the generators `S`. The depth is a bound that the recursion does not reach. -/
@[expose] def stringIso (x y : Ω → A) : Alg X (Res Ω) := do
  let S ← tidy S
  recurse (stateSig Ω A) body
    ((height (Fintype.card Ω) (Fintype.card Ω) (Fintype.card Ω) + 1) * (Fintype.card Ω + 1)) (.fresh ⟨S, univ, ∅, x, y⟩)

/-- Section 1: an isomorphism of two colorings of `I × I`, if there is one. -/
@[expose] def graphIso {I A : Type} [Fintype I] [DecidableEq I] [Enumeration I] [Enc I] [DecidableEq A]
    (c c' : I → I → A) : Alg X (Option (I → I)) := do
  let strings ← .step [1717, 1, 0, 1] (renamed c c, renamed c c')
  let G ← .step [1717, 1, 0, 2] (pairGens I)
  let isos ← stringIso G strings.1 strings.2
  .step [1717, 1, 0, 3] (isos.map fun r i => (r.rep (i, i)).1)

end Text

end QL.Bab16
