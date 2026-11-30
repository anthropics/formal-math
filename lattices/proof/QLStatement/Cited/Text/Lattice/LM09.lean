/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Draw
public import QLStatement.Base.Tie.Run.Asking

/-! TRUSTED; no machine here. Lyubashevsky and Micciancio, «On bounded distance decoding, unique shortest vectors, and
the minimum distance problem» (Crypto 2009) [LM09]: the reductions of Corollary 2 and Theorems 1, 2 and 4 (3.3, 4.1, 5.1
and 7.1 of the full version) as texts, for lattices of rank `n` in `ℚ^d` (Theorem 4: `d = n`). The marks
`[909, l, ..]` are records in the proof of Lemma `l`, `[909, 10 + t, ..]` in that of Theorem `t` (the cited proofs have
no numbered lines); `[82, ..]` and `[86, ..]` are those of the LLL algorithm and of Babai's, `[900, ..]` those of the
draw of an integer point of a ball (`Base/Routines/Draw`). -/

public section

namespace QL.LM09

open Common Matrix

variable {d n : ℕ}

/-- An oracle for the decoding problem. -/
abbrev decSig (d n : ℕ) : Interface := askSig (RatMatrix d n × RatVector d) fun _ => RatVector d

/-- An oracle for short vectors. -/
abbrev vecSig (d n : ℕ) : Interface := askSig (RatMatrix d n) fun _ => RatVector d

/-- An oracle for the decoding problem of one lattice. -/
abbrev pointSig (d : ℕ) : Interface := askSig (RatVector d) fun _ => RatVector d

/-! ## Lemmas 1 and 3 -/

/-- The shortest vector of the lattice `L(B) ∩ w ℝ` of rank 1, for a lattice vector `w ≠ 0`. -/
@[expose] noncomputable def primitive (B : RatMatrix d n) (w : RatVector d) : RatVector d :=
  (content (icoords B w) : ℚ)⁻¹ • w

/-- The reduction of Lemma 1, from `uSVP_γ` to `uSVP'_γ`. -/
@[expose] noncomputable def unique (B : RatMatrix d n) : Alg (vecSig d n) (Option (RatVector d)) :=
  (Alg.ask (S := vecSig d n) B).bind fun w => .step [909, 1, 1] (w.map (primitive B))

/-- A basis, its Gram-Schmidt coefficients, and the matrix that gives the coordinates of a vector in it. -/
abbrev Frame (d n : ℕ) : Type := RatMatrix d n × RatMatrix n n × RatMatrix n d

/-- What the algorithm of Lemma 3 computes from the lattice alone: the frame of an LLL-reduced basis. -/
@[expose] noncomputable def prepare {S : Interface} (B : RatMatrix d n) : Alg S (Frame d n) := do
  let U ← lllText (colGram B)
  let C ← .step [909, 3, 1] (B * Uᵀ.map (↑))
  let G ← .step [909, 3, 1, 1] (colGram C)
  let μ ← .step [86, 1] (of (gsMu G))
  let D ← .step [909, 3, 1, 2] (C * G⁻¹)ᵀ
  return (C, μ, D)

/-- The rounds of Babai's algorithm for the target `t`. -/
@[expose] noncomputable def planeOn {S : Interface} (F : Frame d n) (t : RatVector d) : Alg S (RatVector d) := do
  let c ← .step [909, 3, 2, 1] (F.2.2 *ᵥ t)
  let z ← Alg.forEach (LLL.below n n) 0 fun i v => .step [86, 2] (planeRound F.2.1 c v i)
  .step [909, 3, 2, 2] (F.1 *ᵥ ratV z)

/-- Lemma 3, on a prepared lattice: the distance from `t` to the output of these rounds, rounded up to a rational
number. -/
@[expose] noncomputable def estimateOn {S : Interface} (F : Frame d n) (t : RatVector d) : Alg S ℚ := do
  let v ← planeOn F t
  let e ← .step [909, 3, 2] (t - v)
  .step [909, 3, 3] (if e = 0 then 0 else rootAbove (e ⬝ᵥ e) 2 3)

/-- The guesses `a / r^i`, `0 ≤ i ≤ N`. -/
@[expose] def guesses (a r : ℚ) (N : ℕ) : List ℚ := (List.range (N + 1)).map fun i => a / r ^ i

open Classical in
/-- `v`, if it is a lattice vector (the oracle may answer anything outside its promise). -/
@[expose] noncomputable def member (B : RatMatrix d n) (v : RatVector d) : Option (RatVector d) :=
  if v ∈ qlat B then some v else none

/-! ## Lemma 5, Corollary 2 and Theorem 1 -/

/-- The set `S` of the proof of Lemma 5, for all guesses `δ` of `d/√n` there. -/
@[expose] def shifts (n : ℕ) (a : ℚ) (t : RatVector d) : List (RatVector d) :=
  (guesses a 2 (d + n + 1)).flatMap fun δ => (List.finRange d).flatMap fun i => [t - Pi.single i δ, t + Pi.single i δ]

/-- The number of members of `shifts`: `2 d` for each guess. -/
@[expose] def shiftCount (d n : ℕ) : ℕ := (d + n + 2) * (d * 2)

/-- The matrix (2) of the proof of Theorem 1. -/
@[expose] def embed (B : RatMatrix d n) (t : RatVector d) (μ : ℚ) : RatMatrix (d + 1) (n + 1) :=
  .of (Fin.snoc (α := fun _ => Fin (n + 1) → ℚ) (fun i => Fin.snoc (α := fun _ => ℚ) (B i) (t i))
    (Fin.snoc (α := fun _ => ℚ) 0 μ))

/-- The values `μ = a (1 + 1/d)^(-i)`, `0 ≤ i ≤ log_(1+1/d) 2ⁿ`, for `a > 0`. As `a` is an upper bound for the distance,
the values decrease. -/
@[expose] def radii (d n : ℕ) (a : ℚ) : List ℚ := (guesses a (1 + 1 / d) (d * n)).filter fun μ => 0 < μ ∧ a ≤ 2 ^ n * μ

/-- From the shortest vector `±(v - t, -μ)` of the embedding lattice, the vector `v`. -/
@[expose] noncomputable def unembed (B : RatMatrix d n) (t : RatVector d) (w : RatVector (d + 1)) :
    Option (RatVector d) :=
  member B (if w (.last d) < 0 then t + Fin.init w else t - Fin.init w)

section
variable (B : RatMatrix d n) (F : Frame d n)

/-- The reduction of Lemma 5: the oracle is called on the members of the sets `S`; the closest answer is kept. All calls
are on the lattice of `B`, which is prepared once (`F`). -/
@[expose] noncomputable def selfVia (t : RatVector d) : Alg (pointSig d) (Option (RatVector d)) := do
  .tick
  let a ← estimateOn F t
  let S ← .step [909, 5, 2] (shifts n a t)
  let l ← cands S id fun _ => member B
  .step [909, 5, 3] (closest t l)

/-- Corollary 1: Lemma 5 is combined with itself `k` times. -/
@[expose] noncomputable def roundsOn : ℕ → RatVector d → Alg (pointSig d) (Option (RatVector d))
  | 0, t => .ask (S := pointSig d) t
  | k + 1, t => (selfVia B F t).subst (roundsOn k)

/-- The embedding, for all guesses of `μ`. A target in the lattice (`μ = 0`) is its own closest vector. -/
@[expose] noncomputable def embedVia (t : RatVector d) : Alg (vecSig (d + 1) (n + 1)) (Option (RatVector d)) := do
  .tick
  let a ← estimateOn F t
  let M ← .step [909, 11, 2] (radii d n a)
  let l ← cands M (embed B t) fun _ => unembed B t
  .step [909, 11, 3] (if a = 0 then some t else closest t l)

end

/-- The reduction of Corollary 2, in `k` rounds. -/
@[expose] noncomputable def selfRounds (k : ℕ) (x : RatMatrix d n × RatVector d) :
    Alg (decSig d n) (Option (RatVector d)) := do
  .tick
  let F ← prepare x.1
  (roundsOn x.1 F k x.2).subst fun t => .ask (S := decSig d n) (x.1, t)

/-- The reduction of Theorem 1: Corollary 2, of which one round suffices, in front of the embedding. -/
@[expose] noncomputable def bddUnique (x : RatMatrix d n × RatVector d) :
    Alg (vecSig (d + 1) (n + 1)) (Option (RatVector d)) := do
  .tick
  let F ← prepare x.1
  (roundsOn x.1 F 1 x.2).subst (embedVia x.1 F)

/-- Theorem 1 with Lemma 1: the oracle solves `uSVP'_γ`. -/
@[expose] noncomputable def bddVia (x : RatMatrix d n × RatVector d) :
    Alg (vecSig (d + 1) (n + 1)) (Option (RatVector d)) :=
  (bddUnique x).subst unique

/-! ## Theorem 2 -/

/-- The smallest prime greater than `g`, by trial division. -/
@[expose] def nextPrime (g : ℕ) : ℕ := ((List.range (2 * g + 3)).find? fun p => g < p ∧ p.Prime).getD 2

/-- The pairs `(i, j)`, `1 ≤ j ≤ p - 1`. -/
@[expose] def pairs (n p : ℕ) : List (Fin n × ℕ) :=
  (List.finRange n).flatMap fun i => (List.range (p - 1)).map fun j => (i, j + 1)

/-- The query `(B^(i), j b_i)`; in `B^(i)` the `i`-th vector is multiplied by `p`. -/
@[expose] def coset (B : RatMatrix d n) (p : ℕ) (x : Fin n × ℕ) : RatMatrix d n × RatVector d :=
  (GMSS99.scaleCol B x.1 p, (x.2 : ℚ) • B.col x.1)

open Classical in
/-- `w_(i,j) = v_(i,j) - j b_i` for the answer `v` to the query `q = (B^(i), j b_i)`, if it is not zero. An answer
outside the lattice of the query is discarded (most queries are outside the promise). -/
@[expose] noncomputable def uncoset (q : RatMatrix d n × RatVector d) (v : RatVector d) : Option (RatVector d) :=
  if v ∈ qlat q.1 ∧ v ≠ q.2 then some (v - q.2) else none

/-- The reduction of Theorem 2 with the smallest prime greater than `g`. -/
@[expose] noncomputable def usvpVia (g : ℕ) (B : RatMatrix d n) : Alg (decSig d n) (Option (RatVector d)) := do
  .tick
  let p ← .step [909, 12, 1] (nextPrime g)
  let Q ← .step [909, 12, 1, 1] ((pairs n p).map (coset B p))
  let w ← (cands Q id uncoset).bind (.step [909, 12, 2])
  .step [909, 12, 3] (shortest w)

/-! ## Theorem 4, for lattices of full rank

Printed: «a uniformly random point `s` in `B(0, d √(n / log n))`». So that `s` is rational and drawn from random bits,
it is taken from a grid that contains the lattice, in a union of small cubes inside this ball (their corners lie in a
ball that is smaller by the factor `32 n / (32 n + 1)`, with `log n` rounded up), and each draw is uniform up to
`2^(-3n-6)`. -/

/-- The squared radius `⌈log n⌉ n (32 n)²` of the ball of the cubes, in units of `Δ`. -/
@[expose] def radiusSq (n : ℕ) : ℕ := Nat.clog 2 n * n * (32 * n) ^ 2

/-- The side `Δ` of the cubes. -/
@[expose] def side (x : RatMatrix n n × ℚ) : ℚ := x.2 / (Nat.clog 2 n * (32 * n + 1) : ℕ)

/-- The number `W` of grid points along a side of a cube; the grid `(Δ / W) ℤ^n` contains the lattice. -/
@[expose] def fine (x : RatMatrix n n × ℚ) : ℕ := (side x).num.toNat * x.1.den

/-- The point of the grid with the offset `o` in the cube `g`. -/
@[expose]
def gridPoint (x : RatMatrix n n × ℚ) (g : Fin n → ℤ) (o : Fin n → ℕ) : RatVector n :=
  side x • fun i => (g i + o i / fine x : ℚ)

/-- The point `s`: a cube, drawn by means of the table `T`, and a grid point in it. -/
@[expose] def ballPoint (T : List (List ℕ)) (x : RatMatrix n n × ℚ) : Alg coinSig (RatVector n) :=
  (Draw.ballFrom (Draw.unif · (3 * n + 6)) T n (radiusSq n)).bind fun g =>
    (Alg.tab fun _ => Draw.unif (fine x) (3 * n + 6)).bind fun o => .step [909, 14, 1] (gridPoint x g o)

/-- One round: does the oracle, called on `t = s mod B`, return anything but `t - s`? The matrix `D` is `B⁻¹`. -/
@[expose] noncomputable def gapRound (T : List (List ℕ)) (D : RatMatrix n n) (x : RatMatrix n n × ℚ) :
    Alg (Ask (RatMatrix n n × RatVector n) fun _ => RatVector n) Bool := do
  let s ← (ballPoint T x).coined
  let t ← .step [909, 14, 2] (x.1 *ᵥ fun i => Int.fract ((D *ᵥ s) i))
  let v ← query (x.1, t)
  .step [909, 14, 3] (decide (v ≠ some (t - s)))

/-- The number of rounds is `n / δ'`. On a YES instance a round exposes the oracle with probability at least
`δ' = 1 / (32 n²)`: Lemma 4 (printed with `1 / n^c`) holds with `1 / (8 n²)`, which is halved once for the guess of the
oracle and once for the errors of the draws. -/
@[expose] def gapRounds (n : ℕ) : ℕ := n * (32 * n ^ 2)

/-- The algorithm of Theorem 4: YES if and only if the oracle returns anything but `t - s` in some round. -/
@[expose] noncomputable def gapVia (x : RatMatrix n n × ℚ) :
    Alg (Ask (RatMatrix n n × RatVector n) fun _ => RatVector n) (Option Bool) := do
  let T ← Draw.ballTable n (radiusSq n)
  let D ← .step [909, 14, 0] x.1⁻¹
  let l ← Alg.collect (gapRounds n) fun _ => gapRound T D x
  .step [909, 14, 4] (some (l.any id))

end QL.LM09
