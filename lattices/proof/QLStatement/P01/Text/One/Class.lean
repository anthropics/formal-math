/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Reduce
public import QLStatement.Base.Tie.Circuit.Gates

/-! TRUSTED; no machine here. Paper 1: what the circuits of Proposition 3.8 and Theorem 34.3, which prepare class
states, have in common. -/

public section

namespace QL.Pair

open Staged

variable {r ν w : ℕ} {Λ A W : Type}

/-- Size reduction in the proof of Lemma A.1, as `sizeRedText` carries it out, from the Gram-Schmidt coefficients `μ`:
row `k` is the last state of the loop for the vector `k`, and the earlier states of the loop are parts of it. -/
@[expose] noncomputable def reducingRows (μ : Matrix (Fin r) (Fin r) ℚ) : Matrix (Fin r) (Fin r) ℤ :=
  .of fun k => (sizeRedRow μ k).val

/-- The registers of `y_1, …, y_ν`: the coordinates in the basis of the sampler, `(v_i)` in Proposition 3.8 and `(e_i)`
in Theorem 34.3, and its further qubits `A`. -/
abbrev Samples (ν r w : ℕ) (A : Type) : Type := Fin ν → (Fin r → ZMod (2 ^ w)) × A

/-- The integers that these registers hold. -/
@[expose] def Samples.coords (s : Samples ν r w A) : Fin ν → Fin r → ℤ := fun j i => ((s j).1 i).valMinAbs

variable [Enc Λ] [Enc A] [Enc W] (sampler : Staged Unit ((Fin r → ZMod (2 ^ w)) × A))

/-- `F'` of the first register, which is computed with intermediate results in `W`, is subtracted from the registers of
`Y`. -/
@[expose] noncomputable def subtracting (F' : Λ → W × (Fin ν → Fin r → ℤ)) :
    Staged (Λ × Samples ν r w A) (Λ × Samples ν r w A) :=
  (onSnd fun l => given (F' l) fun y =>
    writes (fun s j => ((s j).1 - fun i => (y.2 j i : ZMod (2 ^ w)), (s j).2)) id) ⨾ clean enc

/-- The sampler on `ν` sets of fresh qubits; `compute` writes `F(Y)` into fresh qubits; `F'(F(Y))` is subtracted. -/
@[expose] noncomputable def classStagesBy (compute : Staged (Samples ν r w A) (Λ × Samples ν r w A))
    (F' : Λ → W × (Fin ν → Fin r → ℤ)) : Staged Unit (Λ × Samples ν r w A) :=
  map (fun _ _ => ()) ⨾ each ν (fun _ => sampler) ⨾ compute ⨾ subtracting F'

/-- A string `(𝖼, 𝗀, T)`: encodings of classes, the Gram data, a matrix in Hermite normal form. The register holds a
string or `⋆ = none`. -/
abbrev Str (r ν : ℕ) : Type := (Fin r → Fin r → ℤ) × Matrix (Fin r) (Fin r) ℚ ×
  List (Finset (Matrix (Fin r) (Fin r) ℚ)) × Matrix (Fin r) (Fin ν) ℤ

end QL.Pair
