/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Scripts
public import QLStatement.Base.Tie.Party.Unfold
public import QLStatement.P03.Objects
public import QLStatement.Base.Routines.Amplitude
public import QLStatement.P03.Text.One.Estimation

/-! TRUSTED; no machine here. Paper 3, proof of Proposition 11.4, the step «Quantum estimation». -/

public section

namespace QL

open Matrix Staged Alg

namespace P03

variable {n p len a o : ℕ}

/-- The register for `ω`, the register for the grid point, and the flag qubit. -/
abbrev Own (len a : ℕ) : Type := (Bits len × (Fin a → Bool)) × Bool

/-- These qubits and the output qubits of `𝒟`. -/
abbrev Vis (len a o : ℕ) : Type := Own len a × (Fin o → Bool)

/-- The state `|0⟩` of these qubits. -/
@[expose] def visZero (len a o : ℕ) : Vis len a o := (((0, fun _ => false), false), fun _ => false)

variable (F : (Fin len → Bool) → Shot (Grid p n)) (R : (Fin len → Bool) → List BinaryTree)

/-- The grid point `g` is added to its register. -/
@[expose] def addPoint (g : Grid p n) (y : Fin (n * p) → Bool) : Fin (n * p) → Bool := fun k => y k ^^ vecBits p g k

/-- The flag qubit is flipped if the sign for the answer in the output qubit is `1`. -/
@[expose] def setFlag (x : Vis len (n * p) o) : Vis len (n * p) o :=
  ((x.1.1, x.1.2 ^^ (F x.1.1.1.toBools).sign ((List.ofFn x.2).headD false)), x.2)

variable (𝓢 : Socket a o)

/-- The circuit `𝒜`: Hadamard gates on the register for `ω`; the grid point, by a reversible circuit whose ancillas hold
the records `R ω` and the value `F ω` of the computation; `𝒟°`, after which qubits hold its output; the flag. -/
@[expose]
noncomputable def shotCircuit : Staged (Vis len (n * p) o × (Fin 1 → 𝓢.W)) (Vis len (n * p) o × (Fin 1 → 𝓢.W)) :=
  beside (onFst fun _ => onFst fun _ => (onFst fun _ => step (.of fun y x => ∏ i, Ket.had (y i) (x i))) ⨾
    tidy (onSnd fun ω => given (R ω.toBools, F ω.toBools) fun v => writes (addPoint v.2.1) id)) ⨾
    guided (fun u => 𝓢.call (fun k => (List.ofFn u.1.2).getD k false) ⨾ holdsBits (·.1)) ⨾
    beside (tidy (writes (setFlag F) (·.1.2)))

open Classical in
/-- The circuit of Fact A.3 for `𝒜`, with `T = 2^l` and phase shifts within `2^(-q)`. -/
@[expose] noncomputable def shotRun [P02.Turns] (q l : ℕ) : Caller 𝓢.W 1 (ZMod (2 ^ l)) :=
  AE.circuit (shotCircuit F R 𝓢) (visZero ..) 𝓢.zero (·.1.2) (AE.fourier q l)

variable [Reals]

/-- A call `(e, ε₀, ε₀')` asks for one run of the circuit of Fact A.3 for `𝒜`; the answer is its outcome. -/
@[expose, reducible] def aeSig (n : ℕ) : Interface := ⟨Est n × ℚ × ℚ, fun q => ZMod (2 ^ lgT q.2.1)⟩

/-- `l` runs, and the estimate from the median. -/
@[expose] noncomputable def meanAE (q : (meanSig n).Query) : Alg (aeSig n) ℚ := do
  let y ← tab fun _ : Fin (reps q.2.2) => ask (S := aeSig n) q
  .step [11, 4, 3] (readMean y)

variable [P02.Turns] (p)

/-- The circuit that answers the call `q`. -/
@[expose] noncomputable def aeRun (q : (aeSig n).Query) : Caller 𝓢.W 1 ((aeSig n).Answer q) :=
  shotRun (q.1.finite p).run (fun ω => (((q.1.finiteText (S := Cryptography.silent) p ω).unfold ⊤).upTo []).1) 𝓢
    (phaseBits q.2.1 q.2.2) (lgT q.2.1)

/-- The quantum estimate of a mean. -/
@[expose] def meanP (q : (meanSig n).Query) : Printed ℚ := .calling (meanAE q) fun q => .once fun _ _ 𝓢 => aeRun p 𝓢 q

end P03

end QL
