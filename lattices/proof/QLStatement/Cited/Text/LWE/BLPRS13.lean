/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Real
public import QLStatement.Base.Tasks.Linear
public import QLStatement.Base.Tie.Text.Loops
public import PaperDetails.Common.Strings

/-! TRUSTED; no machine here. Brakerski, Langlois, Peikert, Regev and Stehlé, «Classical hardness of learning with
errors» [BLPRS13]: the maps of Corollary 3.2 and of Lemmas 4.3, 4.7, 4.8, 4.9 as programs over real numbers, and the
texts that make the uniform choices and write the programs down. Elements of `q⁻¹ℤ` and `𝕋_q` are held times `q`.
A line `[2013, 4, n, j]` belongs to the statement `4.n`. -/

public section

namespace QL.BLPRS

open Matrix Common

variable {I J A : Type} {k m n q t : ℕ}

/-! ## Layers over named registers -/

/-- A cell over registers that are indexed by `I`: a linear form, a constant and an operation. -/
abbrev Cell (I : Type) : Type := (I → ℚ) × ℚ × ROp

/-- The linear form `∑ l, c l · x (e l)`. -/
@[expose] def form [Fintype A] [DecidableEq I] (e : A → I) (c : A → ℚ) : I → ℚ :=
  fun i => ∑ l, if e l = i then c l else 0

/-- The cells that keep the registers and add new ones. -/
@[expose] def more [DecidableEq I] (c : J → Cell I) : I ⊕ J → Cell I := Sum.elim (fun i => (Pi.single i 1, 0, .keep)) c

section
variable [Enumeration I] [Enumeration J]

/-- A program of one layer. -/
@[expose] def lay (c : J → Cell I) : RProg := [layer (.of fun j => (c j).1) (fun j => (c j).2.1) fun j => (c j).2.2]

end

/-- The program that takes integer parts. -/
@[expose] def floorProg (I : Type) [Enumeration I] [DecidableEq I] : RProg :=
  lay fun i : I => (Pi.single i 1, 0, .floor)

/-- The registers of `m` samples. -/
abbrev Slot (m n : ℕ) : Type := Fin m × Fin (n + 1)

/-- The cells of samples: `b i` for the second component, which stands first, `a i j` for the others. -/
@[expose] def cells (b : Fin m → Cell I) (a : Fin m → Fin n → Cell I) : Slot m n → Cell I := fun p =>
  (Fin.cons (b p.1) (a p.1) : Fin (n + 1) → Cell I) p.2

/-- The program that reduces the registers of `m` samples modulo `1` and `q`. -/
@[expose] def reduceProg (m n q : ℕ) : RProg :=
  lay (more (Sum.elim (fun p : Slot m n => (Pi.single p 1, 0, .floor))
    fun p : Slot m n => (Pi.single p (1 / q), 0, .floor))) ++
  lay (I := Slot m n ⊕ Slot m n ⊕ Slot m n) (cells (n := n)
    (fun i => (Pi.single (.inl (i, 0)) 1 + Pi.single (.inr (.inl (i, 0))) (-1), 0, .keep))
    fun i j => (Pi.single (.inr (.inl (i, j.succ))) 1 + Pi.single (.inr (.inr (i, j.succ))) (-(q : ℚ)), 0, .keep))

/-! ## Corollary 3.2 -/

/-- The map of Corollary 3.2, for `r² = ρ` and `B² = B₂`. -/
@[expose] def switchProg (m n q q' : ℕ) (ρ B₂ : ℚ) : RProg :=
  reduceProg m n q ++ lay (I := Slot m n) (cells (m := m) (n := n)
    (fun i => (Pi.single (i, 0) 1, 0, .gauss (ρ * B₂)))
    fun i j => (Pi.single (i, j.succ) (q' / q), 0, .disc (q' ^ 2 * ρ)))

/-! ## Lemma 4.3 -/

/-- The greatest common divisor of the coordinates is coprime to `q`. -/
@[expose] def Primitive (a : Fin k → ZMod q) : Prop := (content fun j => (a j).val).Coprime q

instance : DecidablePred (Primitive (k := k) (q := q)) := fun _ => inferInstanceAs (Decidable (Nat.Coprime _ _))

/-- The matrix `(a | I)`; its Hermite form is `((r, 0, …, 0) | R)` for a unimodular `R` with `R a = (r, 0, …, 0)`. -/
@[expose] def bordered (a : Fin k → ℤ) : Matrix (Fin k) (Fin (k + 1)) ℤ := of fun i => Fin.cons (a i) (Pi.single i 1)

/-- The matrix `R⁻¹ diag(r, 1, …, 1)`: its leftmost column is `a`, the others are those of `R⁻¹`. -/
@[expose] noncomputable def completeZ (a : Fin (k + 1) → ℤ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  (hnfTransform (bordered a)).updateCol 0 a

/-- The matrix `U` of Lemma 4.3, modulo `q`. -/
@[expose] noncomputable def complete (a : Fin (k + 1) → ZMod q) : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q) :=
  (completeZ fun j => (a j).val).map (↑)

/-- The random choices of the reduction of Lemma 4.3. -/
structure FirstCoins (k n q : ℕ) where
  /-- the vector `a'` of the first sample -/
  vec : Fin (k + 1) → ZMod q
  /-- `s₀` -/
  secret : ZMod q
  /-- the `d` of each sample -/
  fresh : Fin n → ZMod q

/-- The map of Lemma 4.3, for the matrix `U`. -/
@[expose]
def firstProg (h : n ≤ m) (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (c : FirstCoins k n q) : RProg :=
  reduceProg m k q ++ lay (I := Slot m k) (cells (m := n) (n := k + 1)
    (fun i => (if i.1 = 0 then 0 else Pi.single (i.castLE h, 0) 1,
      if i.1 = 0 then c.secret.val / q else (c.secret * c.fresh i).val / q, .keep))
    fun i j => (
      if i.1 = 0 then 0 else form (fun l : Fin k => (i.castLE h, l.succ)) fun l => (U j l.succ).val,
      if i.1 = 0 then (c.vec j).val else (U j 0 * c.fresh i).val, .keep))

/-! ## Claim 4.6 and Lemma 4.7 -/

/-- The upper bidiagonal matrix with `1` on the diagonal and `k - 1` times `-1` above it. -/
@[expose] def bidiagonal (n k : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  of fun i j => if i = j then 1 else if i.1 + 1 = j.1 ∧ j.1 < k then -1 else 0

/-- The coordinates that are `1`, then the others. -/
@[expose] def onesFirst (z : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter z ++ (List.finRange n).filter (!z ·)

/-- The number of coordinates that are `1`. -/
@[expose] def weight (z : Fin n → Bool) : ℕ := ((List.finRange n).filter z).length

/-- The registers of the tuples of extended LWE. -/
abbrev ExtSlot (k n t : ℕ) : Type := Fin n × Fin k ⊕ Fin t × Fin n ⊕ Fin t

/-- The registers after `g` and `g'` have been drawn. -/
abbrev HintSlot (k n : ℕ) : Type := Slot n k ⊕ Fin n ⊕ Fin n

section
variable [NeZero n]

/-- `U'`, as `U` with zero in place of the leftmost column. -/
@[expose] def dropCol {R : Type} [Zero R] (U : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R := U.updateCol 0 0

/-- The place of a coordinate after the permutation that puts the ones first. -/
@[expose] def place (z : Fin n → Bool) (i : Fin n) : Fin n := .ofNat n ((onesFirst z).idxOf i)

/-- The matrix of Claim 4.6, with the permutation of the coordinates undone. -/
@[expose] def binU (z : Fin n → Bool) : Matrix (Fin n) (Fin n) ℤ := (bidiagonal n (weight z)).submatrix (place z) id

/-- `V = |U'|` -/
@[expose] def binV (U : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ := (dropCol U).map (|·|)

end

section
variable (k q) (z : Fin n → Bool) (U V : Matrix (Fin n) (Fin n) ℤ) (α₂ : ℚ)

/-- `4 - 2 (number of nonzero entries in a row of U')`. As `4 I - U' U'ᵀ = V Vᵀ + diag(binD)` (paper 4, proof of
Corollary 8.3; `diagonal_binD`), the vector `f = V g + g'` has the law that Lemma 4.7 asks for. -/
@[expose] def binD (i : Fin n) : ℤ := 4 - 2 * ∑ j, V i j

/-- The squared widths of the entries of `g` and `g'`. -/
@[expose] def hintWidth : Fin n ⊕ Fin n → ℚ := Sum.elim (fun _ => α₂) fun i => α₂ * binD V i

/-- `q (U b + f)`, `f = V g + g'` -/
@[expose] def hintCenter (j : Fin n) : HintSlot k n → ℚ :=
  form (fun l => .inl (l, 0)) (fun l => q * U j l) + form (fun l => .inr (.inl l)) (fun l => q * V j l) +
    Pi.single (.inr (.inr j)) q

/-- The linear forms of the output. -/
@[expose] def hintRow : ExtSlot k n 1 → HintSlot k n ⊕ Fin n → ℚ :=
  Sum.elim (fun p => form (fun l => .inl (.inl (l, p.2.succ))) fun l => U p.1 l) (Sum.elim
    (fun p => Pi.single (.inr p.2) 1) fun _ => form (fun j => .inr j) (fun j => (z j).toNat) +
      form (fun p : Fin n × Fin n => .inl (.inl (p.2, 0))) fun p => -(q * (z p.1).toNat * U p.1 p.2))

/-- The map of Lemma 4.7, for the matrices `U` and `V = |U'|`, and `ξ = 2`, `r = α`, `α² = α₂`. -/
@[expose] def hintProg : RProg :=
  reduceProg n k q ++ (lay (more (I := Slot n k) fun l => (0, 0, .gauss (hintWidth V α₂ l))) ++
    (lay (more fun j : Fin n => (hintCenter k q U V j, 0, .disc (q ^ 2 * α₂))) ++
      lay fun a => (hintRow k q z U a, 0, .keep)))

end

/-! ## Lemma 4.8 -/

/-- The uniform choices of the reduction of Lemma 4.8. -/
structure SpreadCoins (k n q t : ℕ) where
  /-- `i*` -/
  place : Fin t
  /-- the `s_i` -/
  secrets : Fin t → Fin k → ZMod q
  /-- the `u_i` -/
  masks : Fin t → Fin n → ZMod q

/-- The linear forms of the map of Lemma 4.8. -/
@[expose] def spreadRow (z : Fin n → ℤ) (c : SpreadCoins k n q t) : ExtSlot k n t → ExtSlot k n 1 ⊕ Fin t × Fin n → ℚ :=
  Sum.elim (fun p => Pi.single (.inl (.inl p)) 1) (Sum.elim
    (fun (i, j) =>
      if i < c.place then form (fun l => .inl (.inl (j, l))) (fun l => (c.secrets i l).val) + Pi.single (.inr (i, j)) 1
      else if i = c.place then Pi.single (.inl (.inr (.inl (0, j)))) 1 else 0)
    fun i => if i = c.place then Pi.single (.inl (.inr (.inr 0))) 1 else form (fun j => .inr (i, j)) fun j => z j)

/-- Its constants. -/
@[expose] def spreadConst (c : SpreadCoins k n q t) : ExtSlot k n t → ℚ :=
  Sum.elim 0 (Sum.elim (fun (i, j) => if c.place < i then (c.masks i j).val else 0) 0)

/-- The map of Lemma 4.8, for `χ = D_(q⁻¹ℤ^n,β)`, `β² = β₂`. -/
@[expose] def spreadProg (z : Fin n → ℤ) (c : SpreadCoins k n q t) (β₂ : ℚ) : RProg :=
  floorProg (ExtSlot k n 1) ++ (lay (more (I := ExtSlot k n 1) fun p : Fin t × Fin n =>
    (0, 0, if p.1 = c.place then .keep else .disc (q ^ 2 * β₂))) ++
    lay fun a => (spreadRow z c a, spreadConst c a, .keep))

/-! ## Lemma 4.9 and the trivial reduction -/

/-- The transformation of `𝓑₁`, for `γ² = γ₂`. -/
@[expose] def toBinProg (k m q : ℕ) (z : Fin n → ℤ) (γ₂ : ℚ) : RProg :=
  floorProg (ExtSlot k n m) ++ lay (I := ExtSlot k n m) (cells (m := m) (n := n)
    (fun i => (form (fun j => .inr (.inl (i, j))) (fun j => z j / q) + Pi.single (.inr (.inr i)) (-1 / q : ℚ), 0,
      .gauss γ₂))
    fun i j => (Pi.single (.inr (.inl (i, j))) 1, 0, .keep))

/-- The transformation of `𝓑₂`, for `β² = β₂`. -/
@[expose] def widenProg (m : ℕ) (C : Fin n → Fin k → ZMod q) (β₂ : ℚ) : RProg :=
  reduceProg m k q ++ lay (I := Slot m k) (cells (m := m) (n := n) (fun i => (Pi.single (i, 0) 1, 0, .keep))
    fun i j => (form (fun l : Fin k => (i, l.succ)) fun l => (C j l).val, 0, .disc (q ^ 2 * β₂)))

/-- The transformation of `𝓑₃`. -/
@[expose] def toUnifProg (k n m : ℕ) : RProg :=
  floorProg (ExtSlot k n m) ++ lay (I := ExtSlot k n m) (cells (m := m) (n := n) (fun _ => (0, 0, .unif))
    fun i j => (Pi.single (.inr (.inl (i, j))) 1, 0, .keep))

/-- The trivial reduction, with noise of width `w`, `w² = w₂`. -/
@[expose] def padProg (k : ℕ) (s₀ : ZMod q) (a₀ : Fin m → ZMod q) (w₂ : ℚ) : RProg :=
  reduceProg m k q ++ lay (I := Slot m k) (cells (m := m) (n := k + 1)
    (fun i => (Pi.single (i, 0) 1, (a₀ i * s₀).val / q, .gauss w₂))
    fun i j => (if j = 0 then 0 else Pi.single (i, j) 1, if j = 0 then (a₀ i).val else 0, .keep))

/-! ## The texts -/

/-- Uniform residues at the places with `p`, and zero at the others. -/
@[expose] noncomputable def drawWhere {I : Type} [Enumeration I] (p : I → Prop) [DecidablePred p] (q : ℕ) :
    Alg RAsk (I → ZMod q) := do
  let r ← drawMod {i // p i} q
  pure fun i => if h : p i then r ⟨i, h⟩ else 0

/-- A uniform element of `{0, 1}^n`. -/
@[expose] noncomputable def drawBits (n : ℕ) : Alg RAsk (Fin n → Bool) := do
  let z ← drawMod (Fin n) 2
  pure fun j => decide (z j = 1)

section
variable (k q)

/-- Lemma 4.3: `a'`, abort unless it is `Primitive`, then `U`, `s₀` and a `d` for each of the remaining samples. -/
@[expose] noncomputable def firstText (h : n ≤ m) : Alg RAsk (Option RProg) := do
  let a ← drawMod (Fin (k + 1)) q
  if ← .step [2013, 4, 3, 0] (decide (Primitive a)) then
    let U ← .step [2013, 4, 3, 1] (complete a)
    let s₀ ← drawMod Unit q
    let d ← drawWhere (fun i : Fin n => i.1 ≠ 0) q
    .step [2013, 4, 3, 2] (some (firstProg h U ⟨a, s₀ (), d⟩))
  else pure none

/-- Lemma 4.8: `i*`, the `s_i` for `i < i*` and the `u_i` for `i > i*`. -/
@[expose] noncomputable def spreadText (t : ℕ) [NeZero t] (z : Fin n → ℤ) (β₂ : ℚ) : Alg RAsk RProg := do
  let i ← drawMod Unit t
  let place : Fin t := .ofNat t (i ()).val
  let s ← drawWhere (fun p : Fin t × Fin k => p.1 < place) q
  let u ← drawWhere (fun p : Fin t × Fin n => place < p.1) q
  .step [2013, 4, 8, 1] (spreadProg z ⟨place, s.curry, u.curry⟩ β₂)

/-- The trivial reduction to one more dimension. -/
@[expose] noncomputable def padText (m : ℕ) (w₂ : ℚ) : Alg RAsk RProg := do
  let s₀ ← drawMod Unit q
  let a₀ ← drawMod (Fin m) q
  .step [2013, 4, 1, 1] (padProg k (s₀ ()) a₀ w₂)

/-- Lemma 4.9, the algorithm `𝓑₂`: the matrix `C`. -/
@[expose] noncomputable def widenText (m n : ℕ) (β₂ : ℚ) : Alg RAsk RProg := do
  let C ← drawMod (Fin n × Fin k) q
  .step [2013, 4, 9, 2] (widenProg m C.curry β₂)

/-- Lemmas 4.3, 4.7 and 4.8 in turn, for an algorithm that chooses `z` by `choose` and applies the map `last z`. -/
@[expose] noncomputable def extText [NeZero m] [NeZero n] (h : n ≤ m) (α₂ : ℚ) (choose : Alg RAsk (Fin n → Bool))
    (last : (Fin n → Bool) → RProg) : Alg RAsk (Option RProg) :=
  (firstText k q h).andThen fun first => do
    let z ← choose
    let U ← .step [2013, 4, 6, 1] (binU z)
    let V ← .step [2013, 4, 7, 0] (binV U)
    let hint ← .step [2013, 4, 7, 1] (hintProg (k + 1) q z U V α₂)
    let spread ← spreadText (k + 1) q m (binVec z) (5 * α₂)
    let final ← .step [2013, 4, 9, 1] (last z)
    pure (some (first ++ hint ++ spread ++ final))

end

/-- What the `i`-th reduction of Theorem 4.1 is told; `α₂ = α²`. -/
structure Par where
  /-- the number of the reduction -/
  i : Fin 3
  /-- the dimension of the given samples -/
  k : ℕ
  /-- the number of samples -/
  m : ℕ
  /-- the dimension of the binary secret -/
  n : ℕ
  /-- the modulus -/
  q : ℕ
  /-- the square of the noise rate -/
  α₂ : ℚ
  [q_ne : NeZero q]
  [n_ne : NeZero n]
  le : n ≤ m

namespace Par

attribute [instance] q_ne n_ne

variable (p : Par)

instance : NeZero p.m := .of_pos ((NeZero.pos p.n).trans_le p.le)

/-- The reduction writes down its map, or aborts: `𝓑₁` and `𝓑₃` of Lemma 4.9 after Lemmas 4.3, 4.7, 4.8, and `𝓑₂` after
the trivial reduction. -/
@[expose] noncomputable def text : Alg RAsk (Option RProg) :=
  if p.i = 0 then extText p.k p.q p.le p.α₂ (drawBits p.n) fun z =>
    toBinProg (p.k + 1) p.m p.q (binVec z) (p.n * (5 * p.α₂))
  else if p.i = 1 then do
    let pad ← padText p.k p.q p.m ((5 * p.n - 1) * p.α₂)
    let widen ← widenText (p.k + 1) p.q p.m p.n (5 * p.α₂)
    pure (some (pad ++ widen))
  else extText p.k p.q p.le p.α₂ (pure fun _ => false) fun _ => toUnifProg (p.k + 1) p.n p.m

end Par

end QL.BLPRS
