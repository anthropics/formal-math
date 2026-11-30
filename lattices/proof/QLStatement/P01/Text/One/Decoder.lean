/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Reduce
public import QLStatement.Base.Tie.Circuit.Gates
public import QLStatement.P01.Text.One.Group

/-! TRUSTED; no machine here. Paper 1, Proposition 6.3 and Proposition 27.1: the classical lines of the decoders.
`Λ = ℤ^m` with the Gram matrix `G`; points of `Λ_ℚ` are given by coordinates, the rows of `W` are the products of the
`χ_i` with the basis. Proposition 6.3 is the case `q = ⌈48 m^(3/2)⌉`, `τ = 1/2`. -/

public section

namespace QL.Decoder

open Matrix

variable {m : ℕ}

/-- The matrix with the first row `(n, p)`, the first column `(n, p')` and the block `G`. -/
@[expose] def border {R : Type} (n : R) (p p' : Fin m → R) (G : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  .of (vecCons (vecCons n p) fun i => vecCons (p' i) (G i))

/-- `q = ⌈48 m^(3/2)⌉`, the least integer whose square is at least `48² m³`. -/
@[expose] def den (m : ℕ) : ℕ := (48 ^ 2 * m ^ 3 - 1).sqrt + 1

/-- The point of `t + Λ` whose coordinates lie in `[0, 1)`. -/
@[expose] def reduced (t : Fin m → ℚ) : Fin m → ℚ := fun i => Int.fract (t i)

/-! ## Step 1, and Step 2 for one lattice -/

/-- The coefficients `n_i` of `q t' = ∑ n_i χ_i`, by the nearest plane algorithm for the family `(χ_i)` and the
coordinates of `q t` with respect to it; the vectors of all rounds are held, and the last controls `next`. `I` is the
inverse of `G`. -/
@[expose] noncomputable def planeTrial (q : ℕ) (G W : Matrix (Fin m) (Fin m) ℤ) (I : Matrix (Fin m) (Fin m) ℚ)
    (t : Fin m → ℚ) {Y : Type} (next : (Fin m → ℤ) → Trial Y) : Trial Y :=
  .knowing (of (gsMu (ratM W * I * (ratM W)ᵀ)), (q : ℚ) • (ratM G *ᵥ t) ᵥ* (ratM W)⁻¹) fun data =>
    .knowing ((LLL.below m m).scanl (planeRound data.1 data.2) 0) fun rounds => next (rounds.getLastD 0)

/-- The values of Step 1 that all lattices `J_j` share. -/
structure Held (m : ℕ) where
  /-- the denominator -/
  q : ℕ
  /-- `ϑ_j ∈ [τ, 1 + τ)` -/
  τ : ℚ
  /-- the target, with coordinates in `[0, 1)` -/
  t : Fin m → ℚ
  /-- a basis of `Λ'`, by rows -/
  B : Matrix (Fin m) (Fin m) ℤ
  /-- a representative of a generator of `Λ/Λ'` -/
  v : Fin m → ℤ
  /-- the point of `(1/q) ⊕ ℤ χ_i` near `t` -/
  t' : Fin m → ℚ
  /-- the products of the basis of `Λ'` with itself, … -/
  withBasis : Matrix (Fin m) (Fin m) ℤ
  /-- … with the `χ_i`, … -/
  withDual : Matrix (Fin m) (Fin m) ℤ
  /-- … with `q t'` … -/
  withPoint : Fin m → ℤ
  /-- … and with `v` -/
  withShift : Fin m → ℤ

namespace Held

variable (H : Held m) (G W : Matrix (Fin m) (Fin m) ℤ) (j : ℕ) (x : Fin m → ℚ)

/-- The point `x_j = t' - j v`. -/
@[expose] def point : Fin m → ℚ := H.t' - ratV ((j : ℤ) • H.v)

/-- The integer `b(x, x) + ϑ` for `x = x_j`. -/
@[expose] def corner : ℤ := ⌈quad (ratM G) x + H.τ⌉

/-- The Gram matrix of `J_j`, with the integer `n = b(x_j, x_j) + ϑ_j` and the products of `x_j` with the basis of
`Λ'`. -/
@[expose] def gram (n : ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  let edge k := H.withPoint k / H.q - j * H.withShift k
  border n edge edge H.withBasis

/-- The products of `χ₀` and the `χ'_i` with the basis of `J_j`, for `x = x_j`. -/
@[expose] def dual : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  border 1 0 (fun i => round (ratV (W i) ⬝ᵥ x)) H.withDual

/-- Step 2: `z = x' + t - t'` for the vector `x' + e₀` of `J_j` with the coordinates `u`, `u 0 = 1`, and `x = x_j`. -/
@[expose] def cand (u : Fin (m + 1) → ℤ) : Fin m → ℚ := (x + ratV (vecTail u ᵥ* H.B)) + H.t - H.t'

/-- The generator `x + e₀`, `x ∈ x_j + Λ'`, of a summand of rank one, if there is one: in the basis of `J_j` its first
coordinate is `1`. -/
@[expose]
noncomputable def _root_.QL.Decoder.generator (P : Submodule ℤ (Fin (m + 1) → ℤ)) : Option (Fin (m + 1) → ℤ) :=
  if Module.finrank ℤ P = 1 ∧ hnfBasis 1 P 0 0 = 1 then some (hnfBasis 1 P 0) else none

/-- `K` executions of the circuit `R`. The output is the list of all members of the lists that are returned. -/
@[expose] noncomputable def _root_.QL.Decoder.executions {α : Type} [Enc α] (K : ℕ) (R : Trial (List α)) :
    Trial (List α) :=
  ((Trial.each K fun _ => R).map fun L => (List.ofFn L).flatten).keeping

/-- One `j`: the point `x_j`; the integer `b(x_j, x_j) + ϑ_j`; the lattice `J_j` with its full-rank set; the
`executions` of a circuit for this lattice, which `units x_j` carries out. -/
@[expose] noncomputable def latticeTrial {Y : Type}
    (units : (Fin m → ℚ) → (J χ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) → Trial Y) : Trial Y :=
  .knowing (H.point j) fun x => .knowing (H.corner G x) fun n =>
    .knowing (H.gram j n, H.dual W x) fun J => units x J.1 J.2

/-- Step 2 for `x = x_j` and the summands `L` of `J_j` that are returned: the generators; the points `z`; those that
`select` passes on. -/
@[expose] noncomputable def candTrial (select : List (Fin m → ℚ) → List (Fin m → ℚ))
    (L : List (Submodule ℤ (Fin (m + 1) → ℤ))) : Trial (List (Fin m → ℚ)) :=
  .knowing (L.filterMap generator) fun u => .knowing (u.map (H.cand x)) fun z => .returning (select z)

end Held

variable (q : ℕ) (G : Matrix (Fin m) (Fin m) ℤ)

/-- The vectors `(q, 0)` and `(p_i, e_i)`, `p_i = b(q t', e_i)`, span the lattice of the `(b(q t', y) + q k, y)`. The
first row of its Hermite normal form is `(g, v)`, and the others are `(0, y)` for a basis of `Λ'`. -/
@[expose] noncomputable def kernelForm (p : Fin m → ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := hnf (border (q) 0 p 1)

/-- Step 1 up to the lattices: the reduced target and `G⁻¹`, the point `q t'`, a basis of `Λ'` and the vector `v`, and
then `t'` and the products of this basis with itself, the `χ_i`, `q t'` and `v`, which all `J_j` share, are computed and
control the circuit `next`. -/
@[expose] noncomputable def choosing (τ : ℚ) (W : Matrix (Fin m) (Fin m) ℤ) (t : Fin m → ℚ) {Y : Type}
    (next : Held m → Trial Y) : Trial Y :=
  .knowing (reduced t, (ratM G)⁻¹) fun d => planeTrial q G W d.2 d.1 fun n => .knowing (n ᵥ* W) fun p =>
    .knowing (kernelForm q p) fun T =>
      let B := T.submatrix Fin.succ Fin.succ
      let v := vecTail (T 0)
      .knowing ((q : ℚ)⁻¹ • d.2 *ᵥ ratV p, B * G * Bᵀ, W * Bᵀ, B *ᵥ p, B *ᵥ G *ᵥ v) fun s =>
        next ⟨q, τ, d.1, B, v, s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2⟩

/-! ## Step 2 -/

/-- Steps 1 and 2 of Proposition 6.3: the choices; the lattices `J_j`, `j < q`, one after the other, each with its
points `z`; `finish` makes the output from these. -/
@[expose] noncomputable def foundTrial (τ : ℚ) (W : Matrix (Fin m) (Fin m) ℤ) (t : Fin m → ℚ)
    (units : (J χ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) → Trial (List (Submodule ℤ (Fin (m + 1) → ℤ))))
    {Y : Type} (finish : Trial (Fin q → List (Fin m → ℚ)) → Trial Y) : Trial Y :=
  choosing q G τ W t fun H =>
    finish (.each q fun j => H.latticeTrial G W j fun x J χ => (units J χ).bind (H.candTrial x id))

/-- The number `⌈lg(1/ε)/2⌉` of executions for each `j`. -/
@[expose] def runs (ε : ℚ) : ℕ := Nat.clog 4 ⌈ε⁻¹⌉₊

/-- The integer `β' ≥ m + 1` of Step 1, which bounds the bit lengths of the lattices `J_j` with their full-rank sets
and of `145 m²` (`instBits_spec`); in Proposition 27.1, those of its lattices and of `R` (`instBits_list`). -/
@[expose] def instBits (m β : ℕ) : ℕ := 2 ^ 10 * ((m + 2) ^ 2 * (β + 2))

/-- The first `z` of the list with `‖z‖ < 1/2`. -/
@[expose] def firstError (l : List (Fin m → ℚ)) : Option (Fin m → ℚ) := l.find? fun z => quad (ratM G) z < 1 / 4

end QL.Decoder
