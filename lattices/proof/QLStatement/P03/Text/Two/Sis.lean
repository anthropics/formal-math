/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Scripts
public import PaperDetails.P03.DualAttack

/-! TRUSTED; no machine here. Paper 3, proof of Corollary 18.10 (a): the distinguisher. -/

public section

namespace QL.P03

open QL.Common Matrix

section
variable {I J O : Type} [Enc I] [Zero I] [Enc J] [Enc O] (len : ℕ) (ask : I → J) (good : I → O → Bool)
  (out : I → Option O → (Fin len → Bool) → Bool)

/-- The `b` input bits begin with `y`. The input `ask y` of the given circuit is computed and held; the circuit is run
once and measured; it is held whether the output passes the test `good y`, and only then the output is used; `len`
Hadamard gates give fair bits; the answer is computed and held. -/
@[expose] noncomputable def onceCircuit (b : ℕ) ⦃a o : ℕ⦄ (𝓢 : Socket a o) (x : Fin b → Bool) :
    Caller 𝓢.W (0 + (1 + (0 + 0))) (Fin 1 → Bool) :=
  let y : I := (reading (true :: .ofFn x)).getD 0
  ((Caller.of (.pure fun i : Fin a => (bitsOf (ask y)).getD i false)).shown enc).bind fun q =>
    ((𝓢.run q).shown fun z => enc (List.ofFn z)).bind fun z =>
      let v : Option O := if (bitsOf (ask y)).length ≤ a then reading (.ofFn z) else none
      ((Caller.of (.pure (v.any (good y)))).shown enc).bind fun passed =>
        ((Caller.of (.coins len)).map fun c (_ : Fin 1) => out y (if passed then v else none) c).shown enc

/-- The unitary circuit that belongs to it, with an input register that holds every input. -/
@[expose] def runOnce : Construction :=
  fun _ _ 𝓢 _ _ 𝓢' => ∃ b, (∀ y : I, (bitsOf y).length ≤ b) ∧ purification (onceCircuit len ask good out b) 𝓢 𝓢'

end

variable {k m q p : ℕ}

open _root_.Classical in
/-- P03 Corollary 18.10 (a): the given circuit, a measurement, a Hadamard gate, classical gates. -/
@[expose] def sisTest (k m q p : ℕ) (α : ℚ) : Construction :=
  runOnce 1 (fun y : Samples (ZMod q) (ZMod (2 ^ p)) m k => y.1ᵀ) (fun y z => IsDualShort α y.1 z)
    fun y o c => sisVerdict y.2 o (c 0)

end QL.P03
