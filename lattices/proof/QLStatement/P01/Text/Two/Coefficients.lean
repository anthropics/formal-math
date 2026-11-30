/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Two.Keys

/-! TRUSTED; no machine here. The algorithms of the programs that witness the statements of `PaperDefs/P01/Cases`. Two
runs are NOT in the paper; they raise the probability of success from `1/2` to `3/4`. The algorithms of `Text/Two/Keys`
here read and write rows of coefficients instead of the formats of FIPS 203 and FIPS 204. -/

public section

namespace QL.Minimal

variable {S : Interface}

/-- Two runs of `t`; the empty string says «failure». -/
@[expose] def twice (t : Alg S (List Bool)) : Alg S (List Bool) :=
  t.bind fun l => t.bind fun l' => .pure (if l = [] then l' else l)

/-- `t`, without the first row of its output: `n = 2^a` numbers of `κ` words. -/
@[expose] def withoutFirstRow (t : ℕ → ℕ → List Bool → Alg S (List Bool)) (a κ : ℕ) (x : List Bool) :
    Alg S (List Bool) :=
  (t a κ x).bind fun l => .pure (l.drop (64 * κ * 2 ^ a))

namespace MLKEMLike

open MLWE Matrix
open KEM (CoefLe decompress listPick polys)

/-- The numbers `γ₀` and `η` of Theorem C for the keys of rank `k`; the paper prints no values. -/
@[expose] def keyRadius : (k : ℕ) → ℚ × ℚ
  | 2 => (291 / 200, 1 / 64)
  | 3 => (137 / 100, 1 / 10)
  | _ => (1271 / 1000, 1 / 256)

/-- The numbers `ω²`, `γ₀`, `η` of Theorem C for the ciphertexts of rank `k`, and the bound for the rounding errors. -/
@[expose] def messageParameters : (k : ℕ) → ℚ × ℚ × ℚ × ℕ
  | 2 => (193 / 150, 171 / 125, 1 / 80, 2)
  | 3 => (193 / 100, 1241 / 1000, 1 / 128, 2)
  | _ => (1387 / 1000, 117 / 100, 1 / 200, 1)

section

variable {n q k : ℕ} [NeZero n]

/-- The vector over `R_q` that the first part `u` of a ciphertext determines. -/
@[expose] noncomputable def received (q d : ℕ) (u : Fin k → Fin n → ℤ) : Fin k → NegacyclicMod n q :=
  polys fun i j => decompress q d (u i j).toNat

/-- The message, from the second part `v` of a ciphertext, `t` and `y`. -/
@[expose] noncomputable def messageFrom (dv : ℕ) (t : Fin k → NegacyclicMod n q) (v : Fin n → ℤ)
    (y : Fin k → Negacyclic ℤ n) :
    Fin n → Bool :=
  fun j => KEM.compress 1 (decompress q dv (v j).toNat - (t ⬝ᵥ Negacyclic.reduceVector q y).coefficients j) = 1

end

variable [radiusTask.Method]

/-- Key recovery on the bits of the input `(q, A, t)`: the algorithm of Theorem C (a), then the first small member
`(s, e)` of the list, written as a row of ones, the rows of `s` and the rows of `e`. -/
@[expose] noncomputable def keyText (k η₁ : ℕ) (γ₀ η : ℚ) (a κ : ℕ) : List Bool → Alg filtSig (List Bool) :=
  onInstance a κ k k fun q A t => listPick (2 ≤ q) A t 1 γ₀ η
    (fun x => CoefLe η₁ (KEM.rows x.1) ∧ CoefLe η₁ (KEM.rows x.2)) fun x => keyBits κ (MLWE.rowsOf x)

/-- Message recovery on the bits `x` of the input `(q, A, t, d, u, v)`: the algorithm of Theorem C (a) on `Aᵀ` and the
decompressed `u`, then the message for the first small member of the list; `B` bounds the error after rounding. -/
@[expose] noncomputable def messageText (k η₁ B dv : ℕ) (ωsq γ₀ η : ℚ) (a κ : ℕ) (x : List Bool) :
    Alg filtSig (List Bool) :=
  let n := 2 ^ a
  let q := (matAt κ x 0 1 1 0 0).toNat
  let d := (matAt κ x (1 + k * k * n + k * n) 1 1 0 0).toNat
  listPick (2 ≤ q ∧ d ≤ n) (matOfRows q (matAt κ x 1 (k * k) n))ᵀ
    (received q d (matAt κ x (1 + k * k * n + k * n + 1) k n)) ωsq γ₀ η
    (fun p => CoefLe η₁ (KEM.rows p.1) ∧ CoefLe B (KEM.rows p.2))
    fun p => List.ofFn (messageFrom dv (Negacyclic.reduceVector q (Negacyclic.ofRows (matAt κ x (1 + k * k * n) k n)))
      (matAt κ x (1 + k * k * n + k * n + 1 + k * n) 1 n 0) p.1)

end MLKEMLike

namespace MLDSALike

open MLWE
open KEM (CoefLe listPick)

/-- The number `ω²` of Theorem C for the keys with coefficients in `[-η₁, η₁]`; the paper prints no values. -/
@[expose] def widthRatioSq : (η₁ : ℕ) → ℚ
  | 4 => 8430561 / 10
  | _ => 5620369 / 2

/-- Key recovery on the bits of the input `(q, A, t₁)`, for `k` rows and `l` columns: the algorithm of Theorem C (a) on
`(A, 2^13 t₁)`, then the first member `(s, e)` of the list within the bounds of the family, written as a row of ones,
the rows of `s` and the rows of `e`. -/
@[expose] noncomputable def keyText [radiusTask.Method] (k l η₁ : ℕ) (ωsq γ₀ η : ℚ) (a κ : ℕ) :
    List Bool → Alg filtSig (List Bool) :=
  onInstance a κ l k fun q A t₁ => listPick (2 ≤ q) A (fun i => (2 ^ 13 : ℕ) * t₁ i) ωsq γ₀ η
    (fun x => CoefLe η₁ (KEM.rows x.1) ∧ CoefLe (η₁ + 2 ^ 12) (KEM.rows x.2)) fun x => keyBits κ (MLWE.rowsOf x)

end MLDSALike

end QL.Minimal
