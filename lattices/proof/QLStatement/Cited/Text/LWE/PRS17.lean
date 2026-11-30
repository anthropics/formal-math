/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.LWE.OHCP
public import QLStatement.Cited.Text.LWE.Reg09
public import QLStatement.Cited.Text.Lattice.LM09

/-! TRUSTED; no machine here. The classical algorithms of [PRS17], Section 5, as texts (lines `[2017, s, n, j]`). -/

public section

namespace QL.PRS17

open Common hiding query
open Cryptography Process Matrix Real Reg09 OHCP

variable {n m q p κ : ℕ}

/-- A distinguisher: it is given `m` samples with `p` binary digits. -/
abbrev distSig (n m q p : ℕ) : Interface := functionInterface (Samples (ZMod q) (ZMod (2 ^ p)) m n) Bool

/-- An oracle for samples of the widths `r_i = exp (i Δ) r`. -/
abbrev wideSig (n κ : ℕ) : Interface := functionInterface (Fin (imax n κ + 1)) (Coef n)

/-- The distinguisher and the samples. -/
abbrev bddSig (n m q p κ : ℕ) : Interface := distSig n m q p ⊞ wideSig n κ

/-- Lists of samples of the widths `r_i`. -/
abbrev Lists (n κ : ℕ) : Type := Fin (imax n κ + 1) → List (Coef n)

/-- What the decoder is given: `r²` and the samples. -/
abbrev Supply (n κ : ℕ) : Type := ℚ × Lists n κ

/-- `d'²` for `d' = (1 - 1/(2 n)) d`, `d = α q/(√2 r)` and `r² = w`. -/
@[expose] def radiusSq (n q : ℕ) (α w : ℚ) : ℚ := (1 - 1 / (2 * n)) ^ 2 * ((α * q) ^ 2 / (2 * w))

/-- The number of samples of each width. -/
@[expose] def pool (n m κ : ℕ) : ℕ := LM09.shiftCount n n ^ 2 * (calls n κ * m) + 1

/-- Lemma 2.12: Babai's algorithm for the lattice with the basis `D`; `F` is the result of `LM09.prepare D`. -/
@[expose] noncomputable def babaiOn (D : RatMatrix n n) (F : LM09.Frame n n) (y : RatVector n) : Alg silent (Coef n) :=
  (LM09.planeOn F y).bind fun v => .step [2017, 2, 12] (latCoef D v)

section
variable (m q p κ) [NeZero q]

/-- Lemma 5.3, for `m` samples and `w = (r d/q)²`; `B`, `D` are the bases of `L`, `L*`. A uniform point of `L*/qL*` is
added to the target `x`, so that the secret is uniform. -/
@[expose] noncomputable def toLWEText (B D : RatMatrix n n) (w : ℚ) (x : RatVector n) :
    Text (gaussSig n) (Samples (ZMod q) (ZMod (2 ^ p)) m n) := do
  let u ← .sample [2017, 5, 3, 1] (uniformLaw (Secret n q))
  let y ← step [2017, 5, 3, 2] (x + point D fun i => (u i).val)
  let l ← times m ((put (S := gaussSig n) ()).bind fun a => .sample [2017, 5, 3, 3] (toSample B q p w y a))
  pure (pack m l)

/-- The oracle `𝒪` on the input `y = (z, i)`, which stands for `(z, i Δ)`; here `(r d/q)² = α²/2`. -/
@[expose]
noncomputable def oracleText (α : ℚ) (B D : RatMatrix n n) (x : RatVector n) (y : RatVector n × ℕ) :
    Text (bddSig n m q p κ) Bool := do
  let A ← (toLWEText m q p B D (α ^ 2 / 2) (x - y.1)).answered fun _ =>
    put (S := bddSig n m q p κ) (.inr (Fin.ofNat _ y.2))
  put (S := bddSig n m q p κ) (.inl A)

variable [∀ t : ℚ, HasApp (exp t)]

/-- The decoder for the distance `d'`, `s = d'²`: unless Babai's algorithm finds a point within `d'`, the approximation
`z` to the center is found, and Babai's algorithm is run on `x - z`. -/
@[expose] noncomputable def bddNearText (α : ℚ) (B D : RatMatrix n n) (F : LM09.Frame n n) (s : ℚ) (x : RatVector n) :
    Text (bddSig n m q p κ) (Coef n) := do
  let c ← ((babaiOn D F x).unfold ⊤).inside
  let near ← step [2017, 5, 4, 3] (decide (P02.normSq (x - point D c) ≤ s))
  if near then ret c else
    ((findText n κ s).answered (oracleText m q p κ α B D x)).bind fun z => ((babaiOn D F (x - z)).unfold ⊤).inside

/-- Lemma 5.4, for `r² = w`: the basis of `L*` is reduced once; Corollary 2 of [LM09], in two rounds, calls the decoder
for `d'`. -/
@[expose] noncomputable def bddText (α : ℚ) (B : RatMatrix n n) (w : ℚ) (x : RatVector n) :
    Text (bddSig n m q p κ) (Coef n) := do
  let D ← step [2017, 5, 4, 1] (dualB B)
  let F ← ((LM09.prepare D).unfold ⊤).inside
  let s ← step [2017, 5, 4, 2] (radiusSq n q α w)
  let v ← ((LM09.roundsOn D F 2 x).unfold ⊤).answered (S := LM09.pointSig n) fun y =>
    (bddNearText m q p κ α B D F s y).bind fun c => step [2017, 5, 4, 4] (some (point D c))
  step [2017, 5, 4, 5] (latCoef D (v.getD 0))

/-- The decoder with given samples. -/
@[expose]
noncomputable def decoderText (α : ℚ) (B : RatMatrix n n) (ξ : Supply n κ) (y : RatVector n) :
    Text (distSig n m q p) (Coef n) :=
  (bddText m q p κ α B ξ.1 y).fed ξ.2

end

/-- Samples of all the widths `√(g i) √w` are drawn by `t`. -/
@[expose] noncomputable def fillText {S : Interface} (m : ℕ) (g : Fin (imax n κ + 1) → ℚ) (w : ℚ)
    (t : ℚ → Text S (Coef n)) :
    Text S (Lists n κ) :=
  pi fun i => (step [2017, 5, 1, 3] (g i * w)).bind fun v => times (pool n m κ) (t v)

/-- Theorem 5.1, for `r_0² = w`. The table `g` holds the squares of the rounded numbers `exp (i Δ)`, the table `r` the
squares of the widths `r_0, …, r_(3n)`. -/
@[expose] noncomputable def dgsText [∀ t : ℚ, HasApp (exp t)] (m q κ : ℕ) (α : ℚ) (B : RatMatrix n n) (w : ℚ) :
    Text (stepSig n (Supply n κ)) (Coef n) := do
  let g ← step [2017, 5, 1, 0] fun i : Fin (imax n κ + 1) => growth n κ i ^ 2
  let r ← step [2017, 5, 1, 1] fun i : Fin (3 * n + 1) => width n q α w i
  let ξ ← bootText B (fillText m g (r (.last _)))
  let ξ ← iter (fun j ξ => fillText m g (r (.ofNat _ (3 * n - 1 - j))) fun v =>
    put (S := stepSig n (Supply n κ)) ⟨B, v, κ, r (.ofNat _ (3 * n - j)), ξ⟩) ξ (3 * n)
  step [2017, 5, 1, 2] ((ξ 0).headD 0)

end QL.PRS17
