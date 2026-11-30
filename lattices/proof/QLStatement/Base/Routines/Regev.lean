/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Inputs
public import QLStatement.Base.Registers.Residues
public import QLStatement.Base.Routines.Klein
public import QLStatement.Base.Math.Modulo
public import QLStatement.Base.Tie.Circuit.Purified
public import PaperDetails.Common.ResidueVectors
public import PaperDetails.Common.Fourier

/-! TRUSTED; no machine here. The circuits of P01 Construction B.1. The lattice `Λ` is given by the Gram matrix of a
basis `(e_i)`, a point `z` of `L = Λ/M` by the coordinates of `M z`, a point `y` of `Λ*` by the integers `⟨y, e_i⟩`. -/

public section

namespace QL

open Matrix Staged Ket

namespace Regev

/-- `lg M`, for the least power of two `M` with `M² ≥ 49 β² 2^β` (Construction B.1). -/
@[expose, irreducible] def logMod (β : ℕ) : ℕ := Nat.clog 4 (49 * β ^ 2 * 2 ^ β)

/-- The numbers on which the registers of Construction B.1 depend. -/
structure Size where
  m : ℕ
  ε : ℚ
  /-- the number `β` -/
  bits : ℕ
  /-- the bits of a word that holds a coordinate of an output of `𝒞` -/
  errWidth : ℕ

namespace Size

variable (s : Size)

/-- `lg M` -/
abbrev log : ℕ := logMod s.bits

/-- `M` -/
abbrev modulus : ℕ := 2 ^ s.log

/-- The bits of a coordinate of `y`. -/
@[expose, irreducible] def outWidth : ℕ := s.bits + s.log + 3

/-- The bound `K` in the circuit of Lemma A.11 for `L`, the width `1/2` and `a² = β + 1`. -/
@[expose, irreducible] def prepBits : ℕ := kleinBits (3 * s.bits + 4 * s.log + 24)

/-- The bits of a coordinate in the first register. -/
@[expose, irreducible] def width : ℕ := max s.errWidth (kleinReg s.m (s.bits + 1) (s.ε / 2 ^ 5) s.prepBits) + 1

/-- The error of a phase shift, with the error in its angle, is at most `16 / 2^acc`. -/
@[expose, irreducible] def acc : ℕ := s.bits + s.log.size + 8

/-- A bound for the bits of the input of a decoder: `β` bits and the representative of a coset of `Λ` in `L`. -/
@[expose] def decBits (β : ℕ) : ℕ := β + 2 ^ 4 * (s.m + 1) * (s.m + s.log + 2)

/-- The representative with coordinates in `[0, 1)` of a coset of `Λ` in `L`. -/
@[expose] def target (t : Words s.m s.log) : Fin s.m → ℚ := fun i => (t i).val / 2 ^ s.log

/-- The point `z` of `L` is held as `M z`. -/
@[expose] def scale (z : Fin s.m → ℚ) : Words s.m s.errWidth := residueOf _ fun i => (2 ^ s.log * z i).num

/-- An output of `𝒞`, written as a content of the first register. -/
@[expose] def widen (x : Words s.m s.errWidth) : Words s.m s.width := residueOf _ x.val

/-- The circuits `𝒞`, one for each content of the register of the coset. -/
abbrev OnCosets : Type 1 := Words s.m s.log → Trial (Option (Words s.m s.errWidth))

/-- The circuit `𝒞` on a coset: `D` on its representative. At its end nothing is left on the qubits but what is kept and
what the coset and the input determine. -/
@[expose] def onCosets (D : (Fin s.m → ℚ) → Trial (Option (Fin s.m → ℚ))) (t : Words s.m s.log) :
    Trial (Option (Words s.m s.errWidth)) :=
  let R := ((D (s.target t)).map (Option.map s.scale)).shown enc
  { R with circuit := R.circuit ⨾ only R.kept ⊤ }

variable [Means]

/-- The ancillas of the superposition. -/
abbrev Anc : Type := KleinAnc s.m (s.bits + 1) (s.ε / 2 ^ 5) s.prepBits

/-- The registers of `z` and of the coset with their ancillas, and the register of `y`. -/
abbrev Regs : Type := Short (Words s.m s.width) s.Anc (Words s.m s.log) Spare × Words s.m s.outWidth

variable {s} in
/-- The subtraction in operation 3; `out` reads the output register of `𝒞`. -/
@[expose]
def subtract {W : Type} (out : Words s.m s.log → W → Option (Words s.m s.errWidth)) (r : s.Regs) (w : W) : s.Regs :=
  (r.1.minus (((out r.1.second w).map s.widen).getD 0), r.2)

variable {s} in
/-- The bits that may stay at the end: those of `y`, those of the registers, and the bits `left w` of the qubits of
`𝒞°`, whose content is `w`. -/
@[expose] def staying {W : Type} (left : W → List Bool × ℕ → Bool) (t : s.Regs × W) : List Bool × ℕ → Bool :=
  Trial.both (enc t.1.2.val).bitAt (Trial.both (enc t.1).bitAt (left t.2))

end Size

/-- The data of Construction B.1. -/
structure Step extends Size where
  /-- the Gram matrix of the basis `(e_i)` -/
  gram : Matrix (Fin m) (Fin m) ℚ
  /-- the numbers `⟨c, e_i⟩` -/
  c : Fin m → ℚ

namespace Step

/-- The bits of a coordinate of `M z` for points `z` with coordinates of absolute value less than `2 ^ room / 2`. -/
@[expose, irreducible] def errBits (β room : ℕ) : ℕ := logMod β + room

variable (s : Step)

/-- The Gram matrix of the basis `(e_i/M)` of `L`. -/
@[expose] def fine : Matrix (Fin s.m) (Fin s.m) ℚ := ((2 ^ s.log) ^ 2 : ℚ)⁻¹ • s.gram

/-- The number `⟨c, z⟩`. -/
@[expose] def angle (z : Words s.m s.width) : ℚ := (∑ i, s.c i * z.val i) / 2 ^ s.log

variable [Means]

/-- Operation 5: `y` is computed from `j`, and `j` is erased. -/
@[expose] def unfold (r : s.Regs) : s.Regs :=
  let y := r.2 + residueOf _ (rep _ s.c r.1.second)
  (((r.1.1.1, r.1.second - residueOf _ y.val), r.1.2), y)

/-- Operation 1, the superposition and the phase `exp(2πi ⟨c, z⟩)`; operation 2, the coset of `z`. -/
@[expose] noncomputable def prepare : Staged s.Regs s.Regs :=
  onFst fun _ =>
    (onFst fun _ => onFst fun _ => superposition (s.bits + 1) (s.ε / 2 ^ 5) s.prepBits s.width s.fine (1 / 4)) ⨾
    tidy (onSnd fun x => ByBits.phaseShift s.acc (s.angle x.1.1)) ⨾
    onFst fun _ => tidy (writes (fun x => (x.1, x.2 + residueOf _ (Words.val x.1.1))) (·.2))

/-- Operation 4, the Fourier transform on the register of the coset; operation 5. -/
@[expose] noncomputable def finish : Staged s.Regs s.Regs :=
  clean enc ⨾ (onFst fun _ => through (fun r => (r.1.1, r.1.2, r.2)) <| onSnd fun _ =>
    ByBits.fourierTransform s.acc s.log (Fin s.m)) ⨾ tidy (writes s.unfold id)

variable {W : Type} (V : Words s.m s.log → Staged W W)
  (out : Words s.m s.log → W → Option (Words s.m s.errWidth))

/-- Construction B.1: the unitary circuit. `V t` is `𝒞°` on the coset `t`, `W` are its qubits outside the input
register, and `out` reads its output register. Operation 3 is `𝒞°`, the subtraction, and the inverse of `𝒞°`. -/
@[expose] noncomputable def circuit : Staged (s.Regs × W) (s.Regs × W) :=
  (onFst fun _ => s.prepare) ⨾
  (onSnd fun r => V r.1.second) ⨾ (onFst fun _ => clean enc) ⨾
  writes (fun p => (Size.subtract out p.1 p.2, p.2)) (·.1.1.first) ⨾ (onFst fun _ => clean enc) ⨾
  (onSnd fun r => V r.1.second).adj ⨾
  onFst fun _ => s.finish

end Step

/-- The circuit on fresh qubits; those of `𝒞°` start in the state `z`. -/
@[expose] noncomputable def regev [Means] (s : Step) {W : Type} (V : Words s.m s.log → Staged W W) (z : W)
    (out : Words s.m s.log → W → Option (Words s.m s.errWidth)) : Staged Unit (s.Regs × W) :=
  map (fun _ => (0, z)) ⨾ s.circuit V out

/-- The same, preceded by gates that write the input (the Gram matrix, the numbers `⟨c, e_i⟩` and the further input `x`
of `𝒞`) into fresh qubits and followed by the same gates. -/
@[expose] noncomputable def regevOn [Means] (s : Step) {W X : Type} [Enc X] (V : Words s.m s.log → Staged W W) (z : W)
    (out : Words s.m s.log → W → Option (Words s.m s.errWidth)) (x : X) : Staged Unit (s.Regs × W) :=
  given (s.gram, s.c, x) fun d => regev ⟨s.toSize, d.1, d.2.1⟩ V z out

/-- The same for a circuit `V x` that reads the further input `x`; at the end the register of `y` is measured. -/
@[expose]
noncomputable def Step.trial [Means] (s : Step) {W X : Type} [Enc X] (V : X → Words s.m s.log → Staged W W) (z : W)
    (out : Words s.m s.log → W → Option (Words s.m s.errWidth)) (x : X) : Trial (Fin s.m → ℤ) :=
  .born (T := s.Regs × W) (given (s.gram, s.c, x) fun d => regev ⟨s.toSize, d.1, d.2.1⟩ (V d.2.2) z out)
    fun p => p.1.2.val

/-- These circuits for the parameters `p`, on the input `x`: the data for the input `d` are `gram d` and `c d`, and `𝒞°`
is a unitary form of the decoder `R d`, one for all `d` (`PurifiesOn`); `v d`, the input of the decoder, is held. `left`
reads the last content of the qubits of `𝒞°`, which the print leaves free, and not the input. -/
@[expose] def samplers [Means] {P X A : Type} [Enc P] [Enc X] [Enc A] (p : P) (s : Size)
    (gram : X → Matrix (Fin s.m) (Fin s.m) ℚ) (c : X → Fin s.m → ℚ) (v : X → A) (R : X → s.OnCosets) (x : X) :
    Set (InputTrial (Fin s.m → ℤ)) :=
  {F | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (V : X → _ → Staged W W) (z : W) (out : X → _ → W → _)
    (left : W → _), PurifiesOn V z out R ∧ F = .of p (fun d =>
      (Step.trial ⟨s, gram d, c d⟩ (fun _ => V d) z (out d) (v d)).leaving (Size.staying left)) x}

end Regev

end QL
