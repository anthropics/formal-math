/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.One.Loop
public import QLStatement.Base.Routines.Regev

/-! TRUSTED; no machine here. Paper 1, Construction B.1 and Proposition 7.3: the circuits. The lattice `Λ` is given by
the Gram matrix of a basis `(e_i)`, a point `z` of `L = Λ/M` by the coordinates of `M z`, a point `y` of `Λ*` by the
integers `⟨y, e_i⟩` (`StepInput.Lattice`). -/

public section

namespace QL

open Matrix Staged Ket

namespace Sampler

open Regev

/-- A bound for the bits of `s² ⟨·,·⟩`, the `⟨c, e_i⟩` and `ε`, if the data of Proposition 7.3 have at most `β` bits. -/
@[expose, irreducible] def gramBits (m β : ℕ) : ℕ := (4 * m ^ 2 + 1) * β

/-- The registers of Construction B.1 for such data; the words for an output of `𝒞` hold all `z` with `b(z, z) ≤ 1`. -/
@[expose, reducible] def drawSize (m β : ℕ) (ε : ℚ) : Size :=
  ⟨m, ε, gramBits m β, Step.errBits (gramBits m β) (m * β + 2)⟩

/-- The parameter `β` of the decoder. -/
abbrev decBits (m β : ℕ) (ε : ℚ) : ℕ := (drawSize m β ε).decBits β + leafCount (ε ^ 2 / 2 ^ 4)

namespace Draw

variable (q : Draw) (β : ℕ)

/-- The Gram matrix of `s² ⟨·,·⟩`. -/
@[expose] def gram : Matrix (Fin q.m) (Fin q.m) ℚ := q.sSq • q.H

/-- The data of Construction B.1 for `s² ⟨·,·⟩`, `s⁻² c` and `ε`; the numbers for `s⁻² c` are the `⟨c, e_i⟩`
(Lemma 7.1 (b)). -/
@[expose, reducible] def step : Step := ⟨drawSize q.m β q.ε, q.gram, q.c⟩

/-- A bound that the integers in the register of `y` meet: `|y_i| ≤ 2^w` for the number `w` of bits of a coordinate. -/
@[expose] def Fits (y : Fin q.m → ℤ) : Prop := ∀ i, |y i| ≤ 2 ^ (q.step β).outWidth

/-- The data but for the rank and `ε`. -/
abbrev Data (m : ℕ) : Type :=
  Matrix (Fin m) (Fin m) ℤ × Matrix (Fin m) (Fin m) ℚ × Matrix (Fin m) (Fin m) ℤ × (Fin m → ℚ) × ℚ

@[expose, inherit_doc Data, reducible] def data : Data q.m := (q.G, q.H, q.X, q.c, q.sSq)

@[expose, inherit_doc Data, reducible] def of {m : ℕ} (ε : ℚ) (d : Data m) : Draw :=
  ⟨m, d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2, ε⟩

/-- The inputs for the parameters `m`, `β` and `ε`: the data with the property `ok` of at most `β` bits in total. -/
abbrev Inputs (ok : Draw → Prop) (m β : ℕ) (ε : ℚ) : Type := {d : Data m // ok (of ε d) ∧ leafCount (of ε d) ≤ β}

end Draw

/-- The circuits of Proposition 7.3 with the decoders `R` on the input `q`. The parameters are the rank, the bit length
`β` of `q`, further numbers `e`, and `ε`. -/
@[expose] def samplersOn [Means] {E : Type} [Enc E] (e : E) (ok : Draw → Prop)
    (R : ∀ (q : Draw) β, (q.step β).OnCosets) (q : Draw) : Set (InputTrial (Fin q.m → ℤ)) :=
  let β := leafCount q
  let draw (d : Draw.Inputs ok q.m β q.ε) := Draw.of q.ε d.1
  {F | ∃ h : ok q, F ∈ samplers (UnaryNumber.mk q.m, UnaryNumber.mk β, e, q.ε) (drawSize q.m β q.ε)
    (fun d => (draw d).gram)
    (fun d => (draw d).c) (fun d => (d.1.1, d.1.2.2.1)) (fun d => R (draw d) β) ⟨q.data, h, le_rfl⟩}

end Sampler

end QL
