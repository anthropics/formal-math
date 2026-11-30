/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.One.Regev
public import QLStatement.P01.Text.Two.Dense
public import QLStatement.Base.Tie.Circuit.Swaps

/-! TRUSTED; no machine here. The circuit of Theorem B (d) of paper 1. The lattice of the theorem is `M`, given by
`x.q`; the quantum step is applied to `Λ = M*` in the dual basis and to `S = ς² b`. -/

public section

namespace QL.DgsQuery

open Common Regev

/-- A bound for the bits of the data of Construction B.1, for queries of at most `β` bits. -/
@[expose, irreducible] def gramBits (r β : ℕ) : ℕ := (2 ^ 5 * r ^ 2 + 1) * β

/-- The registers of Construction B.1 for such queries; the register of `z` holds all `z` with `‖z‖ ≤ λ₀/2`. -/
@[expose, reducible] def size (r β : ℕ) (ε : ℚ) : Size := ⟨r, ε, gramBits r β, Step.errBits (gramBits r β) (3 * β)⟩

/-- `out` reads the output of the decoder off the bits of the output register. -/
@[expose] def Reads {r w : ℕ} (out : List Bool → Option (Words r w)) : Prop :=
  (∀ l y, true :: bitsOf y <+: l → out l = some y) ∧ ∀ l, l.headD false = false → out l = none

/-- The data but for the ring degree, the rank and `ε`. -/
abbrev Data (r : ℕ) : Type := Given r × (Fin r → ℚ) × ℚ

/-- The query with these data. -/
@[expose, reducible]
def of (n : ℕ) (ε : ℚ) {r : ℕ} (d : Data r) : DgsQuery := ⟨n, r, d.1, d.2.1, ε, d.2.2⟩

/-- The inputs for the parameters `n`, `r`, `β` and `ε`: the queries with the property `ok` of at most `β` bits. -/
abbrev Inputs (ok : DgsQuery → Prop) (n r β : ℕ) (ε : ℚ) : Type :=
  {d : Data r // ok (of n ε d) ∧ leafCount (of n ε d) ≤ β}

/-- The further input of the decoder: the ring degree, the lattice `Λ`, the number `ε` and the number `λ₀²`. -/
abbrev Further (r : ℕ) : Type := ℕ × Given r × ℚ × ℚ

variable (x : DgsQuery) (β : ℕ)

/-- The data of Construction B.1: the Gram matrix of `S = ς² b` in the basis `(e_i)` of `Λ = M*`, and the numbers
`S(ς⁻² c, e_i) = b(c, e_i)`, which are the coordinates of `c`. -/
@[expose, reducible] noncomputable def step : Step := ⟨size x.r β x.ε, x.sq • x.q.dual.G, x.c⟩

/-- The input of the decoder in `κ` words: the further input `d`, the number `β` and the coset `t`. -/
@[expose] def input (κ : ℕ) {r : ℕ} (d : Further r) {α : Type} [Enc α] (t : α) : BitVec (64 * κ) :=
  word (64 * κ) (bitsOf (d, UnaryNumber.mk β, t))

variable [lam0Task.Method]

/-- The further input for the query `x`, with `Λ = M*` and the number `λ₀²` of Step 1. -/
@[expose] noncomputable def further : Further x.r := (x.n, x.q.dual, x.ε, x.lam)

/-- The decoder; its output `z ∈ L = 2⁻ˡ Λ` is held as `2ˡ z`, where `2ˡ` is the modulus of Construction B.1. -/
@[expose] noncomputable def scaled (t : Words x.r (x.step β).log) :
    Alg trySig (Option (Words x.r (x.step β).errWidth)) :=
  (x.decoder t).bind fun o => .pure (o.map (x.step β).scale)

variable [Means] (κ : ℕ) (𝒞 : QuantumCircuit)

/-- The circuit of Construction B.1 for `𝒞` and the further input of the decoder: operation 3 applies `𝒞°` and
its inverse gate by gate, as `QuantumCircuit.staged` says. The registers stay. -/
@[expose] noncomputable def trial (out : List Bool → Option (Words x.r (x.step β).errWidth)) : Trial (Fin x.r → ℤ) :=
  let R := (x.step β).trial (fun (d : Further x.r) t => 𝒞.staged fun i => (input β κ d t).getLsbD i) 𝒞.clear
    (fun _ w => out (.ofFn w.1)) x.further
  (R.leaving fun p : (x.step β).Regs × 𝒞.Work => (enc p).bitAt).keeping

/-- This circuit on the input `x`. The parameters are the ring degree, the rank, the bit length `β` of `x`, and `ε`. -/
@[expose] def onInput (ok : DgsQuery → Prop) (out : List Bool → Option (Words x.r (x.step (leafCount x)).errWidth)) :
    Set (InputTrial (Fin x.r → ℤ)) :=
  let β := leafCount x
  {F | ∃ h : ok x, F = .of (x.n, UnaryNumber.mk x.r, UnaryNumber.mk β, x.ε)
    (fun d : Inputs ok x.n x.r β x.ε => (of x.n x.ε d.1).trial β κ 𝒞 out) ⟨(x.q, x.c, x.sq), h, le_rfl⟩}

end QL.DgsQuery
