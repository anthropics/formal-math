/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.One.Circuits
public import QLStatement.Base.Routines.Rounding

/-! TRUSTED; no machine here. The list decoders of Section 27 of paper 1, over any circuit in the place of that of
Theorem 5.2 (Section 38 puts another one there); Construction 28.3; the circuits of Theorem 26.1. -/

public section

/-! ## Lists in a row of places; the sorting network in Step 2 of the proof of Proposition 27.1

A place holds a list of one entry, or the empty list (Convention A.9). The paper names no network; this is Pratt's. -/

namespace QL.Network

open Staged

/-- The pairs of the places `i` and `i + h`, for `i < t`. -/
@[expose] def pass (h t : ℕ) : List (ℕ × ℕ) := (List.range t).map fun i => (i, i + h)

/-- The passes on `n` places for the increments `2^p 3^q` with `p, q ≤ lg n`, in decreasing lexicographic order of
`(q, p)`. -/
@[expose] def pratt (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (Nat.log 2 n + 1)).reverse.flatMap fun q => (List.range (Nat.log 2 n + 1)).reverse.flatMap fun p =>
    pass (2 ^ p * 3 ^ q) (n - 2 ^ p * 3 ^ q)

variable {α : Type}

/-- A list of at most `n` entries in `n` places; the empty places come first. -/
@[expose] def inRow (n : ℕ) (l : List α) (k : ℕ) : List α :=
  (List.replicate (n - l.length) [] ++ (l.take n).map ([·])).getD k []

/-- Lists of at most `w` entries, each in `w` places. -/
@[expose]
def places {c : ℕ} (w : ℕ) (x : Fin c → List α) (k : ℕ) : List α := inRow w ((List.ofFn x).getD (k / w) []) (k % w)

variable [Enc α]

/-- Places are compared by the bit strings that represent their entries; empty places come first. -/
@[expose] def cellKey (l : List α) : List Bool := l.flatMap bitsOf

/-- One comparison: the contents of the places `p.1` and `p.2` are exchanged if they are not in order. -/
@[expose] def exchange (x : ℕ → List α) (p : ℕ × ℕ) : ℕ → List α :=
  if cellKey (x p.1) ≤ cellKey (x p.2) then x else x ∘ Equiv.swap p.1 p.2

/-- The place `p.1` is emptied if the place `p.2` has the same content. -/
@[expose] def clear (x : ℕ → List α) (p : ℕ × ℕ) : ℕ → List α :=
  if cellKey (x p.1) = cellKey (x p.2) then Function.update x p.1 [] else x

/-- Classical operations so far, and the contents of the places after them. -/
structure Work (T α : Type) : Type 1 where
  circuit : Staged T T
  row : T → ℕ → List α

variable {T : Type}

/-- The operation `f` on the pairs of places `N`, one after the other; after each of them the two places are held. -/
@[expose] def sweep (f : (ℕ → List α) → ℕ × ℕ → ℕ → List α) (N : List (ℕ × ℕ)) (D : Work T α) : Work T α :=
  N.foldl (init := D) fun D p =>
    let x t := f (D.row t) p
    ⟨(D.circuit ⨾ holds fun t => enc (x t p.1)) ⨾ holds fun t => enc (x t p.2), x⟩

/-- The operation `f k` on the place `k`, for `k < n`; then this place is held. -/
@[expose] def visit {β : Type} (f : ℕ → List β → List α) (n : ℕ) (D : Work T β) : Work T α :=
  ⟨(List.range n).foldl (fun C k => C ⨾ holds fun t => enc (f k (D.row t k))) D.circuit,
    fun t k => if k < n then f k (D.row t k) else []⟩

/-- The entries in `n` places are sorted by the network; of neighbors with the same entry the first is emptied; the
network moves the empty places to the front. -/
@[expose] def sorting (n : ℕ) (D : Work T α) : Work T α :=
  sweep exchange (pratt n) (sweep clear (pass 1 (n - 1)) (sweep exchange (pratt n) D))

/-- The operations `work` on the places that `R` fills. The output is the list of the entries of the first `n` places;
once it is copied, the operations are undone. The output stays, also in its places, and so do the places of `R`. -/
@[expose]
noncomputable def listing {β : Type} [Enc β] (n : ℕ) (R : Trial (ℕ → List β)) (work : Work R.T β → Work R.T α) :
    Trial (List α) :=
  let D := work ⟨.map id, R.out⟩
  let out t := (List.range n).flatMap (D.row t)
  let stays t := (out t, fun k : Fin n => inRow n (out t) k, fun k : Fin n => R.out t k)
  ⟨R.T, R.circuit ⨾ D.circuit ⨾ D.circuit.adj, out, fun t => Trial.both (enc (stays t)).bitAt (R.kept t)⟩

end QL.Network

namespace QL.Ball

open Matrix Decoder

variable {m : ℕ} (G W : Matrix (Fin m) (Fin m) ℤ) (t : Fin m → ℚ)

/-- The members `z` of the list with `b(z, z) ≤ ϱ²`, where `test` consists of `b` and `ϱ²`. -/
@[expose] def passing (test : Matrix (Fin m) (Fin m) ℚ × ℚ) (l : List (Fin m → ℚ)) : List (Fin m → ℚ) :=
  l.filter fun z => quad test.1 z ≤ test.2

/-- The same from `G` and `ϱ`. -/
@[expose] def retain (ϱ : ℚ) : List (Fin m → ℚ) → List (Fin m → ℚ) := passing (ratM G, ϱ ^ 2)

/-! ## Proposition 27.1 -/

/-- The number `q` of Proposition 27.1: the least positive integer with `q² τ² ≥ 4 m R₁²`. -/
@[expose] def listDen (m : ℕ) (τ Rsq : ℚ) : ℕ := sqrtUp (4 * m * Rsq / τ ^ 2)

/-- The number `R` of Proposition 27.1. -/
@[expose] def listBound (τ Rsq : ℚ) : ℚ := max (1 / τ) (Rsq + 1 / (4 * τ))

/-- The number of places for the summands of one lattice `J_j`. -/
@[expose] def listWidth (m : ℕ) (ε τ Rsq : ℚ) : ℕ := Decoder.runs (ε / listDen m τ Rsq) * (m + 1)

/-- Proposition 27.1: for every `j < q`, `units K` carries out `K = ⌈½ lg (q/ε)⌉` executions of a circuit that returns
at most `m + 1` summands each time, and the points `z` with `b(z, z) ≤ (1 - τ)²` are retained while `x_j` is held; then
they are sorted. The data of this test are formed once. -/
@[expose] noncomputable def listTrial
    (units : ℕ → (J χ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) → Trial (List (Submodule ℤ (Fin (m + 1) → ℤ))))
    (ε τ Rsq : ℚ) : Trial (List (Fin m → ℚ)) :=
  let q := listDen m τ Rsq
  let w := listWidth m ε τ Rsq
  .knowing (ratM G, (1 - τ) ^ 2) fun test => choosing q G τ W t fun H =>
    let lists := Trial.each q fun j => H.latticeTrial G W j fun x J χ =>
      (units (Decoder.runs (ε / q)) J χ).bind (H.candTrial x (passing test))
    Network.listing (q * w) (lists.map (Network.places w)) (Network.sorting (q * w))

/-! ## Corollary 27.2 and Theorem 26.1(a) -/

/-- Step 1: the `2 m + 1` vectors `w_0, -w_0, w_1, -w_1, …, 0`. -/
@[expose] def signed (w : Fin m → Fin m → ℚ) (j : ℕ) : Fin m → ℚ :=
  if h : j / 2 < m then (-1) ^ j • w ⟨j / 2, h⟩ else 0

/-- Steps 1 and 2 of Corollary 27.2, where `dec t'` is the list decoder up to distance `1 - 1/(10 m)` for the target
`t'`, whose output has `n` places: the form `b` over `ℚ`; the Gram-Schmidt vectors with the squares of their norms; the
numbers `D_i` and `k_i`; the vectors `w_i`; the shifts `w`; the executions for the targets `t + w`; the points
`z = z' - w`; those with `b(z, z) ≤ 1`; the sorted list. -/
@[expose]
noncomputable def oneTrial (n : ℕ) (dec : (Fin m → ℚ) → Trial (List (Fin m → ℚ))) : Trial (List (Fin m → ℚ)) :=
  .knowing (ratM G) fun A => .knowing (gsCoef A, gsSq A) fun e =>
  .knowing (fun i => 8 * ⌈4 * m * e.2 i⌉₊) fun D =>
  .knowing (fun i => sqrtUp (D i ^ 2 / (4 * m * e.2 i))) fun k =>
  .knowing (fun i => (k i / D i : ℚ) • e.1 i) fun w =>
  .knowing (fun j : Fin (2 * m + 1) => signed w j) fun w =>
    let lists := Trial.each (2 * m + 1) fun j => .knowing (t + w j) dec
    let places := (2 * m + 1) * n
    Network.listing places (lists.map (Network.places n)) fun D =>
      let points := Network.visit (fun k => List.map (· - w (.ofNat _ (k / n)))) places D
      Network.sorting places (Network.visit (fun _ => passing (A, 1)) places points)

/-- The number of places of the lists for the targets `t + w`. -/
@[expose] def oneWidth (m : ℕ) (ε Rsq : ℚ) : ℕ :=
  listDen m (1 / (10 * m)) Rsq * listWidth m (ε / (2 * m + 1)) (1 / (10 * m)) Rsq

/-- The bound `β'` in Step 2 of Corollary 27.2 (`oneBits_spec`). -/
@[expose] def oneBits (m β : ℕ) : ℕ := 18 * ((m + 1) * (β + 2))

/-- The bound in the place of `β` when Corollary 27.2 is applied with `R₁² = (12 m)²` (`closeBits_spec`). -/
@[expose] def closeBits (β : ℕ) : ℕ := 4 * β + 24

/-- The points `t - z`. -/
@[expose] def toPoints (l : List (Fin m → ℚ)) : List (Fin m → ℤ) := l.map fun z i => (t i - z i).num

/-! ## Construction 28.3 -/

/-- Construction 28.3: the element of least norm of a list if there is exactly one, and `none` otherwise. -/
@[expose] def nearest (H : Matrix (Fin m) (Fin m) ℚ) (l : List (Fin m → ℚ)) : Option (Fin m → ℚ) :=
  l.find? fun z => ∀ z' ∈ l, z' ≠ z → quad H z < quad H z'

/-- The circuit `𝒞`: the circuit `𝒞₀`, then the choice of the element of least norm. -/
@[expose] noncomputable def nearestTrial (H : Matrix (Fin m) (Fin m) ℚ) (C₀ : Trial (List (Fin m → ℚ))) :
    Trial (Option (Fin m → ℚ)) :=
  C₀.compute (nearest H)

/-- The data of Proposition 28.4. -/
structure Wide where
  /-- the rank -/
  m : ℕ
  /-- the Gram matrix of `b` -/
  G : Matrix (Fin m) (Fin m) ℤ
  /-- the Gram matrix of `⟨·,·⟩` -/
  H : Matrix (Fin m) (Fin m) ℚ
  /-- the numbers `⟨c, e_i⟩` -/
  c : Fin m → ℚ
  /-- `s²` -/
  sSq : ℚ
  ϱ : ℚ
  ε : ℚ
  /-- the number `β₁` -/
  bits : ℕ
  /-- the register of `z` holds coordinates of absolute value less than `2 ^ room / 2` -/
  room : ℕ

/-- The data of Construction B.1 for `s² ⟨·,·⟩`, `s⁻² c`, `ε` and `β₁`. -/
@[expose, reducible] def Wide.step (q : Wide) : Regev.Step :=
  ⟨⟨q.m, q.ε, q.bits, Regev.Step.errBits q.bits q.room⟩, q.sSq • q.H, q.c⟩

/-- The circuit `𝒞` over `𝒞₀`, on the cosets of `Λ` in `L`. -/
@[expose] noncomputable def Wide.decoding (q : Wide) (C₀ : (Fin q.m → ℚ) → Trial (List (Fin q.m → ℚ))) :
    Regev.Words q.m q.step.log → Trial (Option (Regev.Words q.m q.step.errWidth)) :=
  q.step.onCosets fun t => nearestTrial q.H (C₀ t)

/-- The registers of Construction B.1 in the proofs of Theorems 26.1 (b) and 38.3 (c), for inputs of at most `β`
bits. -/
@[expose, reducible] def wideSize (m β : ℕ) (ε : ℚ) : Regev.Size := ⟨m, ε, β, Regev.Step.errBits β (m * β + 2)⟩

/-- The input of the circuit in these proofs: the Gram matrix of `b`, the set `(χ_i)`, the Gram matrix of `⟨·,·⟩` and
the products of the center with the basis. -/
structure WideInput (m : ℕ) where
  (G X : Matrix (Fin m) (Fin m) ℤ)
  H : Matrix (Fin m) (Fin m) ℚ
  u : Fin m → ℚ

instance : Enc (WideInput m) := ⟨fun y => enc (y.G, y.X, y.H, y.u)⟩

/-- The input for `Σ` and `c`: `⟨x, x'⟩ = b(x, Σ x')`, and `⟨Σ⁻¹ c, e_i⟩ = b(c, e_i)`. -/
@[expose] def WideInput.of (G X : Matrix (Fin m) (Fin m) ℤ) (Sg : Matrix (Fin m) (Fin m) ℚ) (c : Fin m → ℚ) :
    WideInput m :=
  ⟨G, X, ratM G * Sg, ratM G *ᵥ c⟩

/-- The operator `Σ` for which `y` is the input. -/
@[expose] noncomputable def WideInput.Sg (y : WideInput m) : Matrix (Fin m) (Fin m) ℚ := (ratM y.G)⁻¹ * y.H

/-- The point `c` for which `y` is the input. -/
@[expose] noncomputable def WideInput.c (y : WideInput m) : Fin m → ℚ := (ratM y.G)⁻¹ *ᵥ y.u

/-- The data of Proposition 28.4, with `s = 1` and `β₁ = β`. -/
@[expose, reducible] def WideInput.draw (y : WideInput m) (ϱ ε : ℚ) (β : ℕ) : Wide :=
  ⟨m, y.G, y.H, y.u, 1, ϱ, ε, β, m * β + 2⟩

/-- The inputs with the property `ok` that have at most `β` bits together with the numbers `p`. -/
abbrev WideInputs {α : Type} [Enc α] (ok : WideInput m → Prop) (β : ℕ) (p : α) : Type :=
  {y // ok y ∧ leafCount (y, p) ≤ β}

/-! ## The circuits over that of Theorem 5.2 -/

variable [Means] [Elimination] (β : ℕ) (ε τ Rsq : ℚ)

/-- The circuit of Proposition 27.1. -/
@[expose] noncomputable def listDecoderTrial : Trial (List (Fin m → ℚ)) :=
  listTrial G W t (fun K J χ => executions K (Sieve.unitsTrial (instBits m β) (listBound τ Rsq) J χ)) ε τ Rsq

/-- The circuit of Corollary 27.2. -/
@[expose] noncomputable def oneDecoderTrial : Trial (List (Fin m → ℚ)) :=
  oneTrial G t (oneWidth m ε Rsq) fun t' => listDecoderTrial G W t' (oneBits m β) (ε / (2 * m + 1)) (1 / (10 * m)) Rsq

/-- The circuit of Theorem 26.1(a). -/
@[expose] noncomputable def closeTrial : Trial (List (Fin m → ℤ)) :=
  (oneDecoderTrial G W t (closeBits β) ε ((12 * m) ^ 2)).compute (toPoints t)

/-- The circuit `𝒞` in the proof of Theorem 26.1(b); `𝒞₀` is that of Corollary 27.2 for `R₁ = 12 m` and `ε²/2⁸`. -/
@[expose] noncomputable def narrowDecoding (y : WideInput m) : (wideSize m β ε).OnCosets :=
  (y.draw 1 ε β).decoding fun t =>
    oneDecoderTrial y.G y.X t (closeBits ((wideSize m β ε).decBits β)) (ε ^ 2 / 2 ^ 8) ((12 * m) ^ 2)

end QL.Ball
