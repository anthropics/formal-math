/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.MV13.Slide

/-! TRUSTED. The algorithms of Micciancio and Voulgaris [MV13, Algorithms 1-4]. Vectors are integer coordinate
vectors, and inner products come from the form `Q`. A tail recursion is a loop.
The marks are `[1313, algorithm, function, line]`, the lines of a function being counted from `1`; line `0`
records what the cited text does not write down (an argument, a scaled list; the Gram matrix and the Gram-Schmidt
data, with a fifth entry `1` or `2`). In Preprocess, `[808, ..]` is slide reduction, and `[82, ..]`, `[86, ..]` are the
LLL algorithm and the nearest plane algorithm (`Routines/Reduce`). Lemmas and sections are those of the cited text. The
function CVP of Algorithm 3 is not here: the papers cite exact CVP only as a task, and no trusted statement names it. -/

public section

namespace QL

namespace Voronoi

variable {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ)

/-- The member of least norm. -/
@[expose] def least (V : List (Fin n → ℤ)) : Fin n → ℤ := (V.argmin (quadZ Q)).getD 0

/-- The multiple `2⟨t,v⟩/‖v‖²` of the half-space of `v` on whose boundary `t` lies. -/
@[expose] def ratio (t : Fin n → ℚ) (v : Fin n → ℤ) : ℚ := 2 * Q.bilin t (ratV v) / quadZ Q v

/-- The member of `V` with the greatest ratio. -/
@[expose] def best (V : List (Fin n → ℤ)) (t : Fin n → ℚ) : Fin n → ℤ := (V.argmax (ratio Q t)).getD 0

/-- The unit vector number `k` (zero if `n ≤ k`). -/
@[expose] def unitVec (n k : ℕ) : Fin n → ℤ := fun i => if i.1 = k then 1 else 0

/-- The vector of the binary digits of `c`. -/
@[expose] def digits (n c : ℕ) : Fin n → ℤ := fun i => if c.testBit i then 1 else 0

/-- Gram-Schmidt data of a basis: the numbers `μⱼᵢ` and `‖bᵢ*‖²`. -/
abbrev Ortho (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℚ × (Fin n → ℚ)

/-- The Gram-Schmidt data of the basis with the Gram matrix `Q`. -/
@[expose] def ortho : Ortho n := (.of (gsMu Q), gsSq Q)

/-- The coefficient `⟨x, bᵢ*⟩ / ⟨bᵢ*, bᵢ*⟩` of `x` along the Gram-Schmidt vector `bᵢ*`. -/
@[expose] def gsCoord (g : Ortho n) (x : Fin n → ℤ) (i : Fin n) : ℚ := x i + ∑ j, g.1 j i * x j

end Voronoi

namespace MV13

open Voronoi Matrix
open Alg (step collect forEach)

variable {S : Interface} {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ)

/-! ## Algorithm 1: CVP with preprocessing -/

/-- One invocation of CVPP2. -/
@[expose] def cvpp2Body (V : List (Fin n → ℤ)) (t : Fin n → ℤ) : Alg S ((Fin n → ℤ) ⊕ (Fin n → ℤ)) := do
  let t ← step [1313, 1, 2, 0] t
  let v ← step [1313, 1, 2, 1] (best Q V (ratV t))
  let inside ← step [1313, 1, 2, 2] (decide (ratio Q (ratV t) v ≤ 1))
  pure (if inside then .inr t else .inl (t - v))

/-- CVPP2. -/
@[expose] def cvpp2 (V : List (Fin n → ℤ)) (t : Fin n → ℤ) : Alg S (Fin n → ℤ) := .loop (cvpp2Body Q V) t

/-- One invocation of CVPP. -/
@[expose] def cvppBody (V : List (Fin n → ℤ)) (t : Fin n → ℤ) : Alg S ((Fin n → ℤ) ⊕ (Fin n → ℤ)) := do
  let t ← step [1313, 1, 1, 0] t
  let α ← step [1313, 1, 1, 1] (ratio Q (ratV t) (best Q V (ratV t)))
  if 1 < α then
    let t' ← cvpp2 Q (← step [1313, 1, 1, 3] (V.map (⌈α / 2⌉ • ·))) t
    pure (.inl t')
  else pure (.inr t)

/-- CVPP. -/
@[expose] def cvpp (V : List (Fin n → ℤ)) (t : Fin n → ℤ) : Alg S (Fin n → ℤ) := .loop (cvppBody Q V) t

/-! ## Algorithm 2: relevant vectors by rank reduction -/

/-- The integers `0, -1, 1, -2, 2, …` -/
@[expose] def zigzag (j : ℕ) : ℤ := if j % 2 = 0 then ((j / 2 : ℕ) : ℤ) else -((j / 2 + 1 : ℕ) : ℤ)

/-- The integers `i` sorted by `|i + α|`: the nearest to `-α`, then alternately on both sides. -/
@[expose] def layer (α : ℚ) (j : ℕ) : ℤ := round (-α) + (if 0 ≤ (round (-α) : ℚ) + α then 1 else -1) * zigzag j

/-- The body of the loop of RankReduce; the state is the number of layers seen and the vector `r`. Here `b` is the last
basis vector, `β = ‖b*‖²` and `τ₂ = τ²`. -/
@[expose] def rankBody (t b : Fin n → ℤ) (τ₂ α β : ℚ) (cvp : (Fin n → ℤ) → Alg S (Fin n → ℤ)) (s : ℕ × (Fin n → ℤ)) :
    Alg S ((ℕ × (Fin n → ℤ)) ⊕ (Fin n → ℤ)) := do
  let i ← step [1313, 2, 1, 4] (layer α s.1)
  let ℓ₂ ← step [1313, 2, 1, 5] ((i + α) ^ 2 * β + τ₂)
  if ℓ₂ < quadZ Q s.2 then
    let r' ← cvp (t + i • b)
    let r ← step [1313, 2, 1, 8] (if quadZ Q r' < quadZ Q s.2 then r' else s.2)
    pure (.inl (s.1 + 1, r))
  else pure (.inr s.2)

/-- The loop of RankReduce, from `r ← t`. -/
@[expose] def rankLoop (t b : Fin n → ℤ) (τ₂ α β : ℚ) (cvp : (Fin n → ℤ) → Alg S (Fin n → ℤ)) : Alg S (Fin n → ℤ) :=
  .loop (rankBody Q t b τ₂ α β cvp) (0, t)

/-- The square of `τ = ‖π⊥(t)‖`, the distance of `t` from the span of `b₀, …, b_k`. -/
@[expose]
def perpSq (g : Ortho n) (k : Fin n) (t : Fin n → ℤ) : ℚ := ∑ i, if k < i then g.2 i * gsCoord g t i ^ 2 else 0

/-- RankReduce for the basis `2b₀, …, 2b_k`, with the Gram-Schmidt data `g` of the `bᵢ`: `τ = ‖π⊥(t)‖`,
`α = ⟨t, 2b_k*⟩ / ⟨2b_k*, 2b_k*⟩`. -/
@[expose] def rankReduce (g : Ortho n) (k : Fin n) (t : Fin n → ℤ) (cvp : (Fin n → ℤ) → Alg S (Fin n → ℤ)) :
    Alg S (Fin n → ℤ) := do
  let τ₂ ← step [1313, 2, 1, 1] (perpSq g k t)
  let α ← step [1313, 2, 1, 2] (gsCoord g t k / 2)
  rankLoop Q t ((2 : ℤ) • unitVec n k) τ₂ α (4 * g.2 k) cvp

/-- VRelevant for the basis `b₀, …, b_k`, the Gram-Schmidt data `g` of the `bᵢ` and the list `V` of the relevant vectors
in rank `k`. The second argument of RankReduce is the basis `2B` of the lattice `2Λ` (Lemma 4.8). -/
@[expose] def vRelevant (g : Ortho n) (k : Fin n) (V : List (Fin n → ℤ)) : Alg S (List (Fin n → ℤ)) := do
  let W ← step [1313, 2, 3, 0] (V.map ((2 : ℤ) • ·))
  collect (2 ^ (k.1 + 1)) fun c => rankReduce Q g k (digits n c) (cvpp Q W)

/-! ## Algorithm 3: the main algorithm -/

/-- The body of the loop of VFilter. -/
@[expose] def filterBody (u : Fin n → ℤ) (V : List (Fin n → ℤ)) : Alg S (List (Fin n → ℤ)) := do
  let u ← step [1313, 3, 3, 2] u
  let passes ← step [1313, 3, 3, 3] (V.all fun v => quadZ Q u < quadZ Q (2 • v - u))
  pure (if passes then V ++ [u] else V)

/-- VFilter. -/
@[expose] def vFilter (U : List (Fin n → ℤ)) : Alg S (List (Fin n → ℤ)) :=
  forEach ((U.filter (· ≠ 0)).mergeSort fun u w => quadZ Q u ≤ quadZ Q w) [] (filterBody Q)

/-- The body of the loop of VoronoiCell. -/
@[expose] def cellBody {m : ℕ} (vRelevant : Fin m → List (Fin n → ℤ) → Alg S (List (Fin n → ℤ))) (k : Fin m)
    (V : List (Fin n → ℤ)) : Alg S (List (Fin n → ℤ)) := do
  let k ← step [1313, 3, 1, 3] k
  let U ← vRelevant k V
  vFilter Q (U ++ U.map (-·))

/-- VoronoiCell on `(ℤⁿ, Q)`, for functions Preprocess and VRelevant; the rounds run in the coordinates of the new
basis `B`, whose Gram matrix `G` and Gram-Schmidt data `g` are formed once. -/
@[expose] def voronoiCell (preprocess : Alg S (Matrix (Fin n) (Fin n) ℤ))
    (vRelevant : Matrix (Fin n) (Fin n) ℚ → Ortho n → Fin n → List (Fin n → ℤ) → Alg S (List (Fin n → ℤ))) :
    Alg S (List (Fin n → ℤ)) := do
  let B ← preprocess
  let G ← step [1313, 3, 1, 0, 1] (rowsGram Q B)
  let g ← step [1313, 3, 1, 0, 2] (ortho G)
  let V ← forEach (List.finRange n).tail (if n = 0 then [] else [unitVec n 0, -unitVec n 0])
    (cellBody G (vRelevant G g))
  pure (V.map (· ᵥ* B))

/-- SVP, for a text `cell` of VoronoiCell. -/
@[expose] def svp (cell : Alg S (List (Fin n → ℤ))) : Alg S (Fin n → ℤ) := do
  let V ← cell
  step [1313, 3, 2, 2] (least Q V)

/-- VoronoiCell with the functions of Algorithm 2, where Preprocess is LLL: the basic algorithm (Section 4). -/
@[expose] def basicCell : Alg S (List (Fin n → ℤ)) := voronoiCell Q (lllText Q) vRelevant

/-! ## Algorithm 4: the optimized functions -/

/-- An array with an entry for each coset of `2Λ_k` in a coset of `Λ_k`; `none` is `∞`. -/
abbrev Table (n : ℕ) : Type := List (Option (Fin n → ℤ))

/-- The index of the coset of `y` modulo `2Λ_k`, counted from zero. -/
@[expose]
def slot (k : ℕ) (y : Fin n → ℤ) : ℕ := Nat.ofBits fun i : Fin k => if h : i.1 < n then y ⟨i, h⟩ % 2 = 1 else false

/-- `A[y mod 2Λ_k]` -/
@[expose] def Table.at (A : Table n) (k : ℕ) (y : Fin n → ℤ) : Option (Fin n → ℤ) := A.getD (slot k y) none

/-- `‖y‖ < ‖a‖` for an entry `a` of an array. -/
@[expose] def shorter (y : Fin n → ℤ) (a : Option (Fin n → ℤ)) : Bool := a.all fun a => quadZ Q y < quadZ Q a

/-- The body of the loop "for `y ∈ u + V`" of VEnum, on the array and the queue. -/
@[expose]
def relaxBody (k : ℕ) (u y : Fin n → ℤ) (s : Table n × Finset (Fin n → ℤ)) : Alg S (Table n × Finset (Fin n → ℤ)) := do
  let test ← step [1313, 4, 1, 8] ((y, s.1.at k y), decide (quadZ Q u ≤ quadZ Q y ∧ shorter Q y (s.1.at k y)))
  pure (if test.2 then (s.1.set (slot k y) (some y), insert y (s.2 \ (s.1.at k y).toFinset)) else s)

/-- A shortest vector of the queue, whose members stand in the array; the first one in the array among equals. -/
@[expose] def dequeue (s : Table n × Finset (Fin n → ℤ)) : Option (Fin n → ℤ) :=
  (s.1.reduceOption.filter (· ∈ s.2)).argmin (quadZ Q)

/-- The body of the loop "while `Q ≠ ∅`" of VEnum. -/
@[expose] def enumBody (k : ℕ) (V : List (Fin n → ℤ)) (s : Table n × Finset (Fin n → ℤ)) :
    Alg S ((Table n × Finset (Fin n → ℤ)) ⊕ Table n) := do
  let first ← step [1313, 4, 1, 6] (dequeue Q s)
  first.elim (pure (.inr s.1)) fun u => do
    pure (.inl (← forEach (V.map (u + ·)) (s.1, s.2.erase u) (relaxBody Q k u)))

/-- VEnum for the multiple `2` and the lattice `Λ_k`. -/
@[expose] def vEnum (k : ℕ) (V : List (Fin n → ℤ)) (t : Fin n → ℤ) : Alg S (Table n) := do
  let y₀ ← step [1313, 4, 1, 3] (← cvpp Q V t)
  .loop (enumBody Q k V) ((List.replicate (2 ^ k) none).set (slot k y₀) (some y₀), {y₀})

/-- The body of the loop "for `t ∈ VEnum(…)`" of VRelevant. -/
@[expose] def improveBody (k : ℕ) (t : Fin n → ℤ) (T : Table n) : Alg S (Table n) := do
  let test ← step [1313, 4, 3, 6] ((t, T.at k t), shorter Q t (T.at k t))
  pure (if test.2 then T.set (slot k t) (some t) else T)

/-- The body of the loop "for `i = 0, 1, …`" of VRelevant; the test is `i ‖b_k*‖ < max_j ‖T[j]‖`, and
`β = ‖b_k*‖²`. -/
@[expose] def layerBody (k : Fin n) (β : ℚ) (V : List (Fin n → ℤ)) (s : ℕ × Table n) :
    Alg S ((ℕ × Table n) ⊕ List (Fin n → ℤ)) := do
  let i ← step [1313, 4, 3, 3] s.1
  if ← step [1313, 4, 3, 4] (s.2.any fun a => a.all fun a => i ^ 2 * β < quadZ Q a) then
    let A ← vEnum Q k V ((i : ℤ) • unitVec n k)
    pure (.inl (i + 1, ← forEach A.reduceOption s.2 (improveBody Q (k + 1))))
  else pure (.inr s.2.reduceOption)

/-- VRelevant of Algorithm 4; `g` holds the Gram-Schmidt data of the basis. -/
@[expose] def vRelevantFast (g : Ortho n) (k : Fin n) (V : List (Fin n → ℤ)) : Alg S (List (Fin n → ℤ)) :=
  .loop (layerBody Q k (g.2 k) V) (0, List.replicate (2 ^ (k.1 + 1)) none)

/-- The block size `⌈n/2⌉`; at least 2, as the bound for slide reduction is used for blocks of two vectors or more. -/
@[expose] def blockSize (n : ℕ) : ℕ := max 2 ((n + 1) / 2)

/-- Preprocess of Algorithm 4: slide reduction of the dual lattice (Lemma 2.1), with the basic algorithm as SVP oracle
(Lemma 5.1); the new basis is the dual of the reduced one, in the reverse order. -/
@[expose] noncomputable def preprocess : Alg S (Matrix (Fin n) (Fin n) ℤ) := do
  let U ← (Slide.slideReduce (blockSize n) Q⁻¹.num).subst (S := Slide.formSig) fun q => svp q.2 (basicCell q.2)
  step [1313, 4, 2, 1] (U⁻¹ᵀ.submatrix Fin.rev id)

/-- VoronoiCell with the functions of Algorithm 4: the optimized algorithm (Section 5). -/
@[expose] noncomputable def fastCell : Alg S (List (Fin n → ℤ)) := voronoiCell Q (preprocess Q) vRelevantFast

end MV13

end QL
