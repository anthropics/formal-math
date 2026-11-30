/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Lists

/-! TRUSTED. Slide reduction [GN08, Algorithms 1 to 4], for every rank [MV13, Section 2], with `ε = 1/3`. The lattice
is `ℤⁿ` with an integral Gram matrix; a basis is the matrix of its rows; indices begin at `0`. A basis is kept with its
GSO `μ`, `D²` as an `LLL.Data`. The marks are `[808, algorithm, line]`; what the cited text does not write down (the
state of a loop, a Gram matrix, a projection) is recorded under the number of a neighboring line. The marks `[82, ..]`
and `[86, ..]` are those of the LLL algorithm and of the nearest plane algorithm (`Routines/Reduce`).

The following lines are used in a form of our own. Algorithm 3: line 8 runs over all powers of two `p < k`, line 9 over
`q + p < k`, and line 12 has `M_q` on the right. Algorithm 4: line 2 runs up to `k = j + 1`; in lines 10 to 13 the
vector `b_k` is zero after line 6, and `U` is the exchange of `b_k` and `b_(k-1)`; line 22 returns `b_l, …, b_(j+1)`. -/

public section

namespace QL.Slide

open Matrix RatLat Submodule
open Alg (ask forEach step)
open P02 (rowsOf)

variable {S : Interface} {n m k : ℕ}

/-! ## Blocks, projections, size reduction -/

/-- The basis `B` of the lattice with the Gram matrix `Q`, with its GSO. -/
@[expose] def gso (Q : Matrix (Fin n) (Fin n) ℚ) (B : Matrix (Fin n) (Fin n) ℤ) : LLL.Data n ℚ :=
  ⟨B, 1 + of (gsMu (rowsGram Q B)), gsSq (rowsGram Q B)⟩

/-- The inner matrix `μ_[a+1, a+m]`. -/
@[expose] def innerMu (s : LLL.Data n ℚ) (a m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  if h : m + a ≤ n then of fun i j => s.μ ((i.addNat a).castLE h) ((j.addNat a).castLE h) else 1

/-- The diagonal of `D²_[a+1, a+m]`. -/
@[expose] def innerSq (s : LLL.Data n ℚ) (a m : ℕ) : Fin m → ℚ :=
  if h : m + a ≤ n then fun i => s.B ((i.addNat a).castLE h) else 1

/-- The columns are the unit vectors `a, …, a + m - 1`. -/
@[expose] def shift (n m a : ℕ) : Matrix (Fin n) (Fin m) ℤ := of fun i j => if (i : ℕ) = j + a then 1 else 0

/-- The matrix that acts as `U` on the basis vectors `a, …, a + m - 1` and keeps the others. -/
@[expose] def emb (n a : ℕ) (U : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  1 + shift n m a * (U - 1) * (shift n m a)ᵀ

/-- `‖π(x)‖²` for the projection with the matrix `π`. -/
@[expose] noncomputable def projSq (Q π : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℤ) : ℚ := quad Q (π *ᵥ toQ x)

/-- Line 6 of Algorithm 4: size reduction of `x` against the linearly independent family `l`. -/
@[expose] noncomputable def sizeReduceText (Q : Matrix (Fin n) (Fin n) ℚ) (l : List (Fin n → ℤ)) (x : Fin n → ℤ) :
    Alg S (Fin n → ℤ) := do
  let V : Matrix (Fin l.length) (Fin n) ℚ := (rowsOf l).map (↑)
  let Γ ← step [808, 4, 5] (gramQ Q V)
  let z ← planeText Γ ((Γ⁻¹ * V * Q) *ᵥ toQ x)
  step [808, 4, 6] (x - z ᵥ* rowsOf l)

/-! ## The algorithms -/

/-- The SVP oracle: a quadratic form is answered by an integer vector. -/
@[expose, reducible] def formSig : Interface := ⟨Σ m, Matrix (Fin m) (Fin m) ℚ, fun q => Fin q.1 → ℤ⟩

instance : InterfaceCode formSig := ⟨enc, fun _ => inferInstanceAs (Enc (Fin _ → ℤ))⟩

section
variable (Q : Matrix (Fin n) (Fin n) ℚ)

/-- Lines 2 to 21 of Algorithm 4. The state: `b_(k-1), …, b_l` and `b_k, …, b_(j+1)`. In lines 9 to 13 the reduced
vector is zero, and it moves down by one place. The matrix `π` is that of `π_a`, and `π'` that of `π_(k-1)`. -/
@[expose] noncomputable def projectedRound (head : List (Fin n → ℤ)) (π : Matrix (Fin n) (Fin n) ℚ)
    (s : List (Fin n → ℤ) × List (Fin n → ℤ)) : Alg S ((List (Fin n → ℤ) × List (Fin n → ℤ)) ⊕ List (Fin n → ℤ)) := do
  let _ ← step [808, 4, 2] s
  match s.2 with
  | [] => pure (.inr (head ++ s.1.reverse))
  | b :: rest =>
    if ← step [808, 4, 4] (decide (s.1 = [] ∧ projSq Q π b = 0)) then pure (.inl ([], rest)) else
    let b ← sizeReduceText Q (head ++ s.1.reverse) b
    match s.1 with
    | [] => pure (.inl ([b], rest))
    | c :: kept =>
      if ← step [808, 4, 9] (decide (b = 0)) then pure (.inl (kept, b :: c :: rest)) else
      let π' ← step [808, 4, 14] (projMat Q (listSpan ℤ (head ++ kept.reverse)))
      if ← step [808, 4, 15] (decide (4 * projSq Q π' b < 3 * projSq Q π' c)) then
        pure (.inl (kept, b :: c :: rest)) else
      pure (.inl (b :: c :: kept, rest))

/-- [GN08, Algorithm 4], ProjectedLLL: a basis of the lattice that `head` and `family` generate, which begins with
`head`. -/
@[expose] noncomputable def projectedLLL (head family : List (Fin n → ℤ)) : Alg S (List (Fin n → ℤ)) := do
  let π ← step [808, 4, 1] (projMat Q (listSpan ℤ head))
  .loop (projectedRound Q head π) ([], family)

/-- Lines 2 to 6 of Algorithm 2, for the block of the rows `a, …, e - 1`. -/
@[expose] noncomputable def svpReduce (e a : ℕ) (s : LLL.Data n ℚ) : Alg formSig (LLL.Data n ℚ) := do
  let _ ← step [808, 2, 1] s
  let P ← step [808, 2, 2] (innerMu s a (e - a) * diagonal (innerSq s a (e - a)) * (innerMu s a (e - a))ᵀ)
  let α : Fin (e - a) → ℤ ← ask (S := formSig) ⟨_, P⟩
  if ← step [808, 2, 3] (decide (quadZ P α < (List.ofFn s.B).getD a 1)) then
    let b := List.ofFn s.b.row
    let front ← projectedLLL Q (b.take a) ((shift n (e - a) a *ᵥ α) ᵥ* s.b :: (b.take e).drop a)
    step [808, 2, 5] (gso Q (of fun i => (front ++ b.drop e).getD i 0))
  else pure s

/-- [GN08, Algorithm 2]: HKZ reduction of the block of the rows `i, …, e - 1`. -/
@[expose] noncomputable def hkzReduce (i e : ℕ) (s : LLL.Data n ℚ) : Alg formSig (LLL.Data n ℚ) :=
  forEach (List.range' i (e - 1 - i)) s (svpReduce Q e)

end

/-- Lines 10 to 14 of Algorithm 3, for the places `q` and `r = q + p`. The state: `v` and `M`. -/
@[expose] def merge (p : Fin k × Fin k) (s : (Fin k → ℤ) × Matrix (Fin k) (Fin k) ℤ) :
    Alg S ((Fin k → ℤ) × Matrix (Fin k) (Fin k) ℤ) := do
  let x := s.1 p.1
  let y := s.1 p.2
  if ← step [808, 3, 10] (decide (x = 0 ∧ y = 0)) then pure s else
  let (u, w, d) ← step [808, 3, 11] (x.gcdA y, x.gcdB y, (x.gcd y : ℤ))
  let M ← step [808, 3, 12] ((s.2.updateRow p.1 (u • s.2 p.1 + w • s.2 p.2)).updateRow p.2
    ((y / d) • s.2 p.1 - (x / d) • s.2 p.2))
  let v ← step [808, 3, 13] (Function.update (Function.update s.1 p.1 d) p.2 0)
  pure (v, M)

/-- Lines 8 and 9 of Algorithm 3: the pairs `(q, q + p)` for `p = 1, 2, 4, … < k` and the multiples `q` of `2 p`. -/
@[expose] def mergeOrder (k : ℕ) : List (Fin k × Fin k) := (List.range (Nat.clog 2 k)).flatMap fun t =>
  (List.finRange k ×ˢ List.finRange k).filter fun p => 2 ^ (t + 1) ∣ p.1.val ∧ p.2.val = p.1 + 2 ^ t

/-- Line 2 of Algorithm 3: `μ' = ∑ N^i` with `N = 1 - μ^s`; `μ^s` is the reversed transpose. -/
@[expose] def dualMu (μ : Matrix (Fin k) (Fin k) ℚ) : Matrix (Fin k) (Fin k) ℚ :=
  ∑ i ∈ Finset.range k, (1 - μᵀ.submatrix Fin.rev Fin.rev) ^ i

/-- Line 3 of Algorithm 3: `D'²`. -/
@[expose] def dualSq (D : Fin k → ℚ) (i : Fin k) : ℚ := (D i.rev)⁻¹

/-- [GN08, Algorithm 3]: DSVP reduction of the block of the rows `a, …, a + k - 1`; the GSO is that of `s`. -/
@[expose] noncomputable def dsvpReduce (s : LLL.Data n ℚ) (k a : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) :
    Alg formSig (Matrix (Fin n) (Fin n) ℤ) := do
  let _ ← step [808, 1, 13] B
  let μ ← step [808, 3, 2] (dualMu (innerMu s a k))
  let D ← step [808, 3, 3] (dualSq (innerSq s a k))
  let P ← step [808, 3, 4] (μ * diagonal D * μᵀ)
  let α : Fin k → ℤ ← ask (S := formSig) ⟨_, P⟩
  let minimum ← step [808, 3, 5] (quadZ P α)
  if ← step [808, 3, 6] (decide ((List.ofFn D).headD 1 ≤ (4 / 3) ^ 2 * minimum)) then pure B else
  let merged ← forEach (mergeOrder k) (α, 1) merge
  step [808, 3, 17] (emb n a (merged.2.submatrix Fin.rev Fin.rev) * B)

variable (k) (G : Matrix (Fin n) (Fin n) ℤ)

/-- The multiples of `k` below `n`: the places where the primal blocks begin. -/
@[expose] def starts (k n : ℕ) : List ℕ := (List.range n).filter (k ∣ ·)

/-- Lines 3 to 10 of Algorithm 1, one round; in line 5 the GSO is the one that the LLL algorithm has kept. -/
@[expose] noncomputable def primalRound (B : Matrix (Fin n) (Fin n) ℤ) :
    Alg formSig (Matrix (Fin n) (Fin n) ℤ ⊕ LLL.Data n ℚ) := do
  let _ ← step [808, 1, 3] B
  let P ← step [808, 1, 4] (B * G * Bᵀ)
  let r ← LLL.run (P.map (Int.cast : ℤ → ℚ))
  let s₁ ← step [808, 1, 5] { r with b := r.b * B }
  let s₂ ← forEach (starts k n) s₁ fun c => hkzReduce (G.map (↑)) c (min (c + k) n)
  pure (if s₂.b = B then .inr s₂ else .inl s₂.b)

/-- Lines 1 to 15 of Algorithm 1, one round. -/
@[expose] noncomputable def slideRound (B : Matrix (Fin n) (Fin n) ℤ) :
    Alg formSig (Matrix (Fin n) (Fin n) ℤ ⊕ Matrix (Fin n) (Fin n) ℤ) := do
  let _ ← step [808, 1, 1] B
  let s ← .loop (primalRound k G) B
  let B₂ ← forEach (starts k n).tail s.b fun c => dsvpReduce s k (c + 1 - k)
  pure (if B₂ = B then .inr B else .inl B₂)

/-- [GN08, Algorithm 1]: slide reduction with the block size `k`; the Gram matrix of the input is formed once. -/
@[expose] noncomputable def slideReduce : Alg formSig (Matrix (Fin n) (Fin n) ℤ) := do
  let G ← step [808, 1, 0] G
  .loop (slideRound k G) 1

end QL.Slide
