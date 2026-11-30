/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tasks.Zeros
public import QLStatement.Base.Number.Conjugations
public import PaperDetails.Common.Alg.Basic

/-! TRUSTED; no machine here. The algorithm of Lemma 29.8(b) of paper 1; for `η = 1/(8k)` it returns the family `ω` of
Definition 29.9. -/

public section

namespace QL.NumberFields

open NumberField Module Matrix Polynomial Roots

variable {K : Type} [Field K] [NumberField K] [Based K]

local notation "n" => finrank ℚ K

/-! ## The objects in the proof of Lemma 29.8(b) -/

/-- The characteristic polynomial of the multiplication by `x`. -/
noncomputable abbrev charPoly (x : K) : ℚ[X] := (Algebra.leftMulMatrix (basisQ K) x).charpoly

variable (K) in
/-- `∑ t^i o_i`, with `i` counted from `0`. -/
@[expose] noncomputable def candidate (t : ℕ) : K := element (given (K := K)).o fun i => (t : ℚ) ^ (i : ℕ)

variable (K) in
open Classical in
/-- The least `t ≤ n³` whose polynomial `f` is squarefree. -/
@[expose] noncomputable def separating : ℕ :=
  ((List.range (n ^ 3 + 1)).find? fun t => Squarefree (charPoly (candidate K t))).getD 0

/-- The coefficients of `f`, which are integers for `γ ∈ 𝓞_K`. -/
@[expose] noncomputable def charCoeffs (γ : K) (i : Fin (n + 1)) : ℤ := ((charPoly γ).coeff i).num

/-- The columns are the coordinates of `1, x, …, x^(n-1)`. -/
@[expose] noncomputable def powerMat (x : K) : Matrix (Fin n) (Fin n) ℚ := of fun i j => coordQ (x ^ (j : ℕ)) i

/-- The coefficients of `P_c`, where `c(γ) = P_c(γ)`. -/
@[expose] noncomputable def conjPoly (γ : K) (c : Conjugation K) : Fin n → ℚ := (powerMat γ)⁻¹ *ᵥ coordQ (c.1 γ)

/-- A bound of the sums of the absolute values of the coefficients of `f` and of each `P_c`. -/
@[expose] noncomputable def coeffBound (f : Fin (n + 1) → ℤ) (P : Conjugation K → Fin n → ℚ) : ℚ :=
  1 + ∑ i, |(f i : ℚ)| + ∑ c, ∑ j, |P c j|

/-- The number `q` of bits to which the `z_σ` are approximated, if `d = n`, `|z_σ| ≤ 2^B` and `A` is `coeffBound`. -/
@[expose] def precision (d B : ℕ) (A η : ℚ) : ℕ :=
  ⌈8 * d ^ 2 * lip d B A ^ 2 * 2 ^ (d * B) * (2 ^ (d ^ 3 * (B + 1))) ^ 2 / η⌉₊.size

/-- The test for `σ ∈ S_c` on an approximation `w` of `z_σ`: `P_c(w)` is within half of `2^(-d²(B+1))` of `w̄`. -/
@[expose] def inSet {d : ℕ} (B : ℕ) (P : Fin d → ℚ) (w : QI) : Bool :=
  (value P w - star w).sq ≤ ((2 ^ (d ^ 2 * (B + 1)) : ℚ)⁻¹ / 2) ^ 2

/-! ## The algorithm -/

variable (K) [Enumeration (Conjugation K)] [∀ d, (task d).Method]

/-- The algorithm of Lemma 29.8 (b); the number `B` is the size of `γ`. -/
@[expose] noncomputable def approxText {S : Interface} (η : ℚ) : Alg S (Conjugation K → K) :=
  if conjugationCount K = 1 then .step [29, 8, 0] fun _ => 1 else do
    let t ← .step [29, 8, 1, 0] (separating K)
    let γ ← .step [29, 8, 1, 1] (candidate K t)
    let f ← .step [29, 8, 2] (charCoeffs γ)
    let P ← .step [29, 8, 3] (conjPoly γ)
    let z ← .step [29, 8, 4] ((task n).run (f, precision n (enc γ).size (coeffBound f P) η))
    let Z ← .step [29, 8, 5] fun c => z.filter (inSet (enc γ).size (P c))
    let E ← .step [29, 8, 6] fun c => lagrangeApprox f (Z c)
    let ω' ← .step [29, 8, 7] fun c => ∑ j, (E c j : K) * γ ^ (j : ℕ)
    .step [29, 8, 8] fun c => (1 / 2 : ℚ) • (ω' c + c.1 (ω' c))

end QL.NumberFields
