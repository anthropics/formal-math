/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.One.Group
public import QLStatement.Base.Tie.Text.Basic

/-! TRUSTED. Paper 1, Section 7: the algorithms that call the circuits of Part 1. A lattice is `ℤ^m` with the Gram
matrix `G` of `b`; an element of `Λ♯` is given by its products with the basis, a full-rank set by the matrix of these
rows. -/

public section

/-- Every complete execution makes the calls `l`, in this order, and no other. -/
@[expose] def QL.Alg.CallsAre {S : QL.Interface} {α : Type} (t : QL.Alg S α) (l : List S.Query) : Prop :=
  ∀ l' a, t.Shown ⟨fun q seen _ => seen = [q], fun _ seen _ => seen = []⟩ l' (some a) → l' = l

namespace QL

open Matrix Alg

namespace Sampler

/-- The input of Proposition 7.3. -/
structure Draw where
  /-- the rank -/
  m : ℕ
  /-- the Gram matrix of `b` -/
  G : Matrix (Fin m) (Fin m) ℤ
  /-- the Gram matrix of `⟨·,·⟩` -/
  H : Matrix (Fin m) (Fin m) ℚ
  /-- the full-rank set in `Λ♯` -/
  X : Matrix (Fin m) (Fin m) ℤ
  /-- the numbers `⟨c, e_i⟩` -/
  c : Fin m → ℚ
  /-- `s²` -/
  sSq : ℚ
  ε : ℚ

instance : Enc Draw := ⟨fun q => enc (UnaryNumber.mk q.m, q.G, q.H, q.X, q.c, q.sSq, q.ε)⟩

/-- A call executes the circuit of Proposition 7.3 and measures; it is answered by the integers `⟨y, e_i⟩`. -/
@[expose, reducible] def drawSig : Interface := ⟨Draw, fun q => Fin q.m → ℤ⟩

/-! ## Selection of short independent samples (Propositions 7.4 and 30.1) -/

section
variable (place : List ℕ) {m : ℕ} (G X : Matrix (Fin m) (Fin m) ℤ) (H : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ) (n : ℕ)

/-- The call in Proposition 7.4: the inner product `H`, the width `s`, the center `0`, the error bound `1/8`. -/
@[expose] def formDraw : Draw := ⟨m, G, H, X, 0, sSq, 1 / 8⟩

open Classical in
/-- Proposition 7.4, Step 1: `y` is selected if `‖y‖² ≤ 2 m s²` and `y` is linearly independent of the samples `l`
selected before: the two tests, and the samples selected so far. `I` is the Gram matrix of the dual basis. The lines are
those of the proposition with the number `place`. -/
@[expose] noncomputable def consider (I : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ) (l : List (Fin m → ℤ)) (y : Fin m → ℤ) :
    Alg drawSig (List (Fin m → ℤ)) := do
  let short ← Alg.step (place ++ [2]) (decide (quad I (ratV y) ≤ 2 * m * sSq))
  let selected ← Alg.step (place ++ [3]) (decide (short ∧ ratV y ∉ Submodule.span ℚ {v | v ∈ l.map ratV}))
  Alg.step (place ++ [4]) (if selected then l ++ [y] else l)

/-- Proposition 7.4, Step 1: the Gram matrix of the dual basis is computed, and `m` blocks of `n` samples are taken;
`none` is "failure". -/
@[expose] noncomputable def gather : Alg drawSig (Option (Matrix (Fin m) (Fin m) ℤ)) := do
  let I ← Alg.step (place ++ [6]) H⁻¹
  let l ← forEach (List.range (m * n)) [] fun _ l => do
    let y ← ask (S := drawSig) (formDraw G X H sSq)
    consider place I sSq l y
  Alg.step (place ++ [5]) (if l.length = m then some (.of fun i => l.getD i 0) else none)

end

/-! ## Propositions 7.4 and 7.5, Theorem 1.4 (a) and (c) -/

/-- Proposition 7.4, Step 1: `s²`, the least integer with `s² ≥ (100/157) (√m + √17)²`. -/
@[expose] noncomputable def widthSq (m : ℕ) : ℕ := ⌈100 / 157 * (√m + √17) ^ 2⌉₊

/-- Proposition 7.4, Step 1: the length `3 ⌈lg(m/ε)⌉` of a block. -/
@[expose] def blockLen (m : ℕ) (ε : ℚ) : ℕ := 3 * Nat.clog 2 ⌈m / ε⌉₊

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The largest squared norm of a row of `X` for the Gram matrix `I`. -/
@[expose] def normBy (I : Matrix ι ι ℚ) (X : Matrix ι ι ℤ) : ℚ :=
  (Finset.univ.image fun i => quad I (ratV (X i))).fold max 0 id

/-- The square `ℓ²` of the norm of the family of the rows of `X` in `Λ♯`. -/
@[expose] noncomputable def normSq (G X : Matrix ι ι ℤ) : ℚ := normBy (ratM G)⁻¹ X

end

/-- Proposition 7.5, Step 1: the integer by which a round multiplies the form: the least `a` with `a ≥ ℓ²/(12 m)²` or,
if `even`, the number `2 a` for the least `a` with `2 a ≥ ℓ²/(12 m)²` (proof of Proposition 38.2 (b)). -/
@[expose] def factorOf (even : Bool) (m : ℕ) (lSq : ℚ) : ℕ :=
  if even then 2 * ⌈lSq / (12 * m) ^ 2 / 2⌉₊ else ⌈lSq / (12 * m) ^ 2⌉₊

variable (even : Bool) {m : ℕ} (G X : Matrix (Fin m) (Fin m) ℤ) (ε : ℚ)

/-- The algorithm of Proposition 7.4. -/
@[expose] noncomputable def shape : Alg drawSig (Option (Matrix (Fin m) (Fin m) ℤ)) := do
  let s ← Alg.step [7, 4, 0] (widthSq m)
  let n ← Alg.step [7, 4, 1] (UnaryNumber.mk (blockLen m ε))
  gather [7, 4] G X (ratM G) s n.n

/-- One round in the proof of Proposition 7.5, with the error probability `ε`: from `X_i` and `ℓ_i²` to `X_(i+1)` and
`ℓ_(i+1)²`, or to the end. As `X/a` has the products `X` with respect to `a b`, neither the division nor the
multiplication by `a` changes the matrix. `I` is the Gram matrix of the dual basis. -/
@[expose] noncomputable def roundBy (I : Matrix (Fin m) (Fin m) ℚ) (ε : ℚ) (x : Matrix (Fin m) (Fin m) ℤ × ℚ) :
    Alg drawSig (Matrix (Fin m) (Fin m) ℤ × ℚ ⊕ Option (Matrix (Fin m) (Fin m) ℤ)) := do
  let a ← Alg.step [7, 5, 4] (factorOf even m x.2)
  let o ← shape ((a : ℤ) • G) x.1 ε
  o.elim (.pure (.inr none)) fun X => do
    let lSq ← Alg.step [7, 5, 5] (normBy I X)
    return if lSq ≤ (12 * m) ^ 2 then .inr (some X) else .inl (X, lSq)

/-- Proof of Proposition 7.5: the dual basis with its Gram matrix, and the rounds from it on, with the factor of
Proposition 7.5 or the even one of Proposition 38.2 (b). A round has the error probability `ε/k` for the bound
`k = ⌈2 lg ℓ₀⌉` (`rounds_eq_ceil`) of Step 2 for the number of rounds; the loop does not count them. -/
@[expose] noncomputable def dualBy : Alg drawSig (Option (Matrix (Fin m) (Fin m) ℤ)) := do
  let X₀ ← Alg.step [7, 5, 0] (1 : Matrix (Fin m) (Fin m) ℤ)
  let I ← Alg.step [7, 5, 1] (ratM G)⁻¹
  let lSq ← Alg.step [7, 5, 2] (normBy I X₀)
  if lSq ≤ (12 * m) ^ 2 then return some X₀
  let k ← Alg.step [7, 5, 3] (Nat.clog 2 ⌈lSq⌉₊)
  loop (roundBy even G I (ε / k)) (X₀, lSq)

/-- Proof of Theorem 1.4 (a): the same with `ε = 1/2`, until the output is not "failure". -/
@[expose] noncomputable def prepareBy : Alg drawSig (Matrix (Fin m) (Fin m) ℤ) := retry (dualBy even G (1 / 2))

/-- The algorithm of Proposition 7.5. -/
noncomputable abbrev dual : Alg drawSig (Option (Matrix (Fin m) (Fin m) ℤ)) := dualBy false G ε

/-- The algorithm of Theorem 1.4 (a); `𝒜₀` of Corollary 1.5. -/
noncomputable abbrev prepare : Alg drawSig (Matrix (Fin m) (Fin m) ℤ) := prepareBy false G

/-- The algorithm of Theorem 1.4 (c); `𝒜₁` of Corollary 1.5: Proposition 7.3 is applied to `⟨y, y'⟩ = b(y, Σ y')`,
`s = 1` and the center with `⟨Σ⁻¹ c, e_i⟩ = b(c, e_i)`. -/
@[expose] def gauss (Sg : Matrix (Fin m) (Fin m) ℚ) (c : Fin m → ℚ) (ε : ℚ) : Alg drawSig (Fin m → ℤ) := do
  let H ← Alg.step [1, 4, 3, 1] (ratM G * Sg)
  let u ← Alg.step [1, 4, 3, 2] (ratM G *ᵥ c)
  ask (S := drawSig) ⟨m, G, H, X, u, 1, ε⟩

/-- `𝒜₁` for a sampling instance `(b, S, c, ε)` (Lemma 9.6 (c)): its input is `b`, `Σ = b⁻¹ S`, `c' = b⁻¹ c` and `ε`. -/
@[expose] noncomputable def gaussFor (S : Matrix (Fin m) (Fin m) ℚ) (c : Fin m → ℚ) (ε : ℚ) :
    Alg drawSig (Fin m → ℤ) := do
  let inverse ← Alg.step [9, 6, 3, 0] (ratM G)⁻¹
  let Sg ← Alg.step [9, 6, 3, 1] (inverse * S)
  let c' ← Alg.step [9, 6, 3, 2] (inverse *ᵥ c)
  gauss G X Sg c' ε

end Sampler

/-! ## Theorem 1.1 -/

namespace Sieve

open Sampler

/-- The input of Corollary 5.3. -/
structure UnitsQuery : Type where
  /-- the rank -/
  r : ℕ
  /-- the Gram matrix -/
  G : Matrix (Fin r) (Fin r) ℤ
  /-- the full-rank set in `J♯` -/
  W : Matrix (Fin r) (Fin r) ℤ
  /-- the bound for the squares of the norms -/
  R : ℚ
  /-- the error probability -/
  ε : ℚ

instance : Enc UnitsQuery := ⟨fun q => enc (UnaryNumber.mk q.r, q.G, q.W, q.R, q.ε)⟩

/-- A call executes the circuit of Corollary 5.3. -/
@[expose, reducible] def unitsSig : Interface := ⟨UnitsQuery, fun q => List (Submodule ℤ (Fin q.r → ℤ))⟩

variable {m : ℕ}

/-- The call in Theorem 1.4 (d): `J = Λ`, `R = 144 m²`. -/
@[expose] def summandsQuery (G X : Matrix (Fin m) (Fin m) ℤ) (ε : ℚ) : UnitsQuery := ⟨m, G, X, 144 * m ^ 2, ε⟩

/-- Proof of Theorem 1.1: if the list consists of `m` summands of rank one: the matrix whose columns are the coordinates
of generators. -/
@[expose] noncomputable def generators (l : List (Submodule ℤ (Fin m → ℤ))) : Option (Matrix (Fin m) (Fin m) ℤ) :=
  if l.length = m ∧ ∀ P ∈ l, Module.finrank ℤ P = 1 then some (.of fun i j => hnfBasis 1 (l.getD j ⊥) 0 i) else none

/-- Proof of Theorem 1.1: one execution of the algorithm of Theorem 1.4 (d) with `ε = 1/2`, and the generators of the
summands. -/
@[expose]
noncomputable def lines (G X : Matrix (Fin m) (Fin m) ℤ) : Alg unitsSig (Option (Matrix (Fin m) (Fin m) ℤ)) := do
  let l ← ask (S := unitsSig) (summandsQuery G X (1 / 2))
  Alg.step [1, 1, 0] (generators (m := m) l)

/-- The algorithm of Theorem 1.1: that of Theorem 1.4 (a), then that of (d) with `ε = 1/2` until `m` summands of rank
one are returned. -/
@[expose]
noncomputable def frame (G : Matrix (Fin m) (Fin m) ℤ) : Alg (drawSig ⊞ unitsSig) (Matrix (Fin m) (Fin m) ℤ) := do
  let X ← (prepare G).inl
  (retry (lines G X)).inr

end Sieve

end QL
