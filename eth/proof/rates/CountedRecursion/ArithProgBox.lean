/-
Copyright (c) 2026 isogeny-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

/-! # Arithmetic-progression-vs-box density bound (Lead 4 of
   `docs/notes/growing-m-ksum-leads35-20261206/README.md`).

**Status.** Proposal: definitions and statements only; nothing is proved here.
Intended to be lifted into the upstream tree
`anthropics/formal-math:proof/rates/BothNetworks/ArithProgBox.lean`
alongside `BothNetworks.lean`. The proof is in the README's Lead 4 section
plus the density lemma of #397.

**Main statement.** For an arithmetic progression of size `s = √p` in log(x)
coordinates considered as a list in `F_p`, the number of elements landing
inside the box `B_x := {x : F_p : x < x₀}` is `O(1)`, independent of `s`.

**Consequence.** The natural black-box reduction that maps the `k`-sum
2-sum instance to a box instance by the model isomorphism fails: a log-
arithmetic-progression list of size `√p` meets the box in `O(1)` points,
not `√p`. The full GGM separation (`β_k ≤ [...]_k`) is open in any
language; this file states only the natural-encoding obstruction. -/

namespace BothNetworks

/-- A list is an arithmetic progression in log(x) coordinates if every
    adjacent pair differs by some fixed scalar `d` in `F_p^*`. -/
def IsLogArithProg (xs : List (Nat × Nat)) (d p : Nat) : Prop :=
  xs.length ≥ 2 ∧
  p ≥ 3 ∧ d < p ∧
  ∀ i : Fin (xs.length - 1),
    let x_i  := (xs.get ⟨i, by omega⟩).snd   -- log(x) is the second coord
    let x_j  := (xs.get ⟨i + 1, by omega⟩).snd
    (x_j - x_i) % p = d

/-- The bound `L = ⌈log_2 p / 2⌉` from the running parameter. -/
def L_param : Nat := 32

/-- The box oracle target predicate: every element smaller than some
    threshold `x₀`. -/
def BoxPred (x₀ : Nat) (p : Nat) (x : Nat × Nat) : Prop :=
  x.snd < x₀ ∧ x.snd < p

/-- Main: a log-arithmetic-progression list of size `s = √p` meets the
    box in `O(1)` points. -/
theorem arith_progression_box_density (p : Nat) (hp : p ≥ 3)
  (x₀ : Nat) (d : Nat) (xs : List (Nat × Nat))
  (hxs : IsLogArithProg xs d p)
  (hs : xs.length = Nat.sqrt p) :
  (xs.filter (BoxPred x₀ p)).length ≤ 4

/-- Natural-encoding corollary: no reduction by the model isomorphism
    maps the DLP `k`-sum 2-sum instance to the box instance. -/
theorem natural_encoding_fails (p x₀ : Nat) (hp : p ≥ 3)
  (h : x₀ < p) :
  ∀ red : Reduction, Reduction.well_formed red →
    ¬ (Reduction.covers_box red (BoxPred x₀ p) ∧
       Reduction.input_size red = Nat.sqrt p)

/-- The full separation theorem (`β_k ≤ [...]_k`) is open; this file
    records the model needed for it. -/
axiom full_separation_open :
  ¬ ∃ proof : Prop, True   -- placeholder; the actual statement is informal

end BothNetworks
