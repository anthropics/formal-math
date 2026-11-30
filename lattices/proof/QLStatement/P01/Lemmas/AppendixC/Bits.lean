/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Realized
public import QLStatement.P01.Three.Data
public import QLStatement.Base.Number.Forms

/-! TRUSTED; no machine here. Appendix C of paper 1: the bit length and other notions of Definition C.2 and
Lemma C.3. -/

public section

namespace QL

open NumberField Module Matrix Real

/-- Definition C.2: the number of binary digits of the numerators and denominators of all the rational numbers by which
an object is encoded, at least one for each. -/
class HasBits (α : Type) where
  /-- the number of digits -/
  bits : α → ℕ

export HasBits (bits)

/-- Definition C.2, the bit length: the number of digits, and `1` if there are none. -/
@[expose] def bitLength {α : Type} [HasBits α] (x : α) : ℕ := max 1 (bits x)

section Instances
variable {α β ι κ κ' : Type}

instance : HasBits ℚ := ⟨fun q => max 1 q.num.natAbs.size + q.den.size⟩
instance : HasBits ℤ := ⟨fun z => bits (z : ℚ)⟩
instance : HasBits ℕ := ⟨fun n => bits (n : ℚ)⟩
instance [HasBits α] [HasBits β] : HasBits (α × β) := ⟨fun p => bits p.1 + bits p.2⟩
instance [HasBits α] : HasBits (List α) := ⟨fun l => (l.map bits).sum⟩
instance {β : ι → Type} [Fintype ι] [∀ i, HasBits (β i)] : HasBits (∀ i, β i) := ⟨fun f => ∑ i, bits (f i)⟩
instance [Fintype ι] [Fintype κ] [HasBits α] : HasBits (Matrix ι κ α) := inferInstanceAs (HasBits (ι → κ → α))

/-- Definition C.2, first item: an element of `E` is given by its coordinates. -/
noncomputable instance {k : ℕ} : HasBits (EN k) := ⟨fun x => bits (coord x)⟩

/-- Definition C.2, first item: a fractional ideal is given by `d` and the HNF basis of `d 𝔞`. -/
noncomputable instance {k : ℕ} : HasBits (FractionalIdealOf (EN k)) := ⟨fun 𝔞 => bits (idealDen 𝔞, idealHNF 𝔞)⟩

/-- Definition C.2, second item: a lattice is given by its ideals and its Gram matrix. -/
noncomputable instance {k : ℕ} [Fintype ι] : HasBits (LatData (EN k) ι) := ⟨fun U => bits (U.ideal, U.T)⟩

/-- A linear map with values in matrices is given by its matrix: the images of the unit vectors. -/
instance {R : Type} [CommRing R] [HasBits R] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype κ'] :
    HasBits ((ι → R) →ₗ[R] Matrix κ κ' R) := ⟨fun f => bits fun j => f (Pi.single j 1)⟩

/-- A module lattice is given by its Gram matrix and the matrix of `ζ`, as in Lemma C.1. -/
instance {r : ℕ} : HasBits (Given r) := ⟨fun q => bits (q.G, q.Z)⟩

end Instances

/-- Definition C.2: `|x|`, the largest absolute value of the images of the entries at the places. -/
@[expose] noncomputable def placeAbs {k : ℕ} {ι : Type} [Fintype ι] (x : ι → EN k) : ℝ :=
  ‖fun p : Place (EN k) × ι => p.1 (x p.2)‖

section
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] [DecidableEq ι]

/-- Definition C.2: the saturated submodule `W` that is given by a basis `l` of `W_E`, or by generators. -/
@[expose] noncomputable def LatData.given (U : LatData E ι) (l : List (ι → E)) : U.lat.Saturated :=
  U.lat.saturatedCut (.span E {y | y ∈ l})

/-- Lemma C.3 (a): the component of `x` that is orthogonal to `S` for `G` (`orthPart_spec`). -/
@[expose] noncomputable def orthPart (S : Submodule E (ι → E)) (G : Matrix ι ι E) (x : ι → E) : ι → E :=
  x - (projOf S * (projOf S * G * projOf S + (1 - projOf S))⁻¹ * projOf S * G) *ᵥ x

end

end QL
