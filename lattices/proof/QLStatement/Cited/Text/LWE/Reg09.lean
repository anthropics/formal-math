/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Lists
public import QLStatement.Base.Tie.Party.Unfold
public import PaperDefs.Common.Probability
public import QLStatement.Base.Math.Approx

/-! TRUSTED; no machine here. The classical algorithms of [Reg09], Section 3 as texts.
Points of a lattice are held by their coefficient vectors, widths by their squares, numbers modulo 1 by binary
digits. A line `[2009, s, n, j]` belongs to the proof of the statement `s.n` of [Reg09]; the lines `[82, 0]`,
`[86, 0]` read off the results of the algorithms of [LLL82] and [Bab86]. The modulus, `p` in the source, is `q`. -/

public section

namespace QL

namespace Cryptography.Process

variable {S : Interface} {α J V V' : Type}

/-- The queries `j` for samples are answered by the unused members of the list `ξ j`. -/
@[expose] def fed [DecidableEq J] [Zero V] (t : Text (S ⊞ functionInterface J V) α) (ξ : J → List V) : Text S α :=
  (t.served (S := S ⊞ functionInterface J V) (fun
    | .inl q, ξ => (put q).bind fun a => ret (a, ξ)
    | .inr j, ξ => ret ((ξ j).headD 0, Function.update ξ j (ξ j).tail)) ξ).bind fun r => ret r.1

/-- Every sample that `t` asks for is made by `f` from a fresh sample, in the line `line`. -/
@[expose]
def transformed [Enc V] (line : List ℕ) (t : Text (S ⊞ functionInterface Unit V) α) (f : V' → PMF V) :
    Text (S ⊞ functionInterface Unit V') α :=
  t.answered (S := S ⊞ functionInterface Unit V) fun
    | .inl y => put (S := S ⊞ functionInterface Unit V') (.inl y)
    | .inr _ => (put (S := S ⊞ functionInterface Unit V') (.inr ())).bind fun x => .sample line (f x)

end Cryptography.Process

namespace Reg09

open Common Cryptography Process Matrix Real

variable {S : Interface} {n m q p P : ℕ}

/-! ## Lattices and samples -/

/-- Coefficient vectors. -/
abbrev Coef (n : ℕ) : Type := Fin n → ℤ

/-- The lattice point with the coefficient vector `a`. -/
@[expose] def point (B : RatMatrix n n) (a : Coef n) : RatVector n := B *ᵥ fun i => (a i : ℚ)

/-- The dual basis `(Lᵀ)⁻¹`. -/
@[expose] noncomputable def dualB (B : RatMatrix n n) : RatMatrix n n := B⁻¹ᵀ

/-- The coefficient vector of the point that Babai's algorithm computes. -/
@[expose] noncomputable def nearest (B : RatMatrix n n) (x : RatVector n) : Coef n := latCoef B (babai (lllOf B) x)

/-- The LLL algorithm, for a lattice of rank `n` in dimension `d`. -/
@[expose] noncomputable def basisText {d : ℕ} (B : RatMatrix d n) : Alg S (RatMatrix d n) :=
  (lllText (colGram B)).bind fun U => .step [82, 0] (B * Uᵀ.map (↑))

/-- Babai's nearest plane algorithm; the basis is reduced first. -/
@[expose] noncomputable def babaiText (B : RatMatrix n n) (y : RatVector n) : Alg S (Coef n) :=
  (basisText B).bind fun C => (planeText (colGram C) (coords C y)).bind fun z => .step [86, 0] (latCoef B (C *ᵥ ratV z))

/-- An oracle for samples from a lattice. -/
abbrev gaussSig (n : ℕ) : Interface := functionInterface Unit (Coef n)

/-- Secrets. -/
abbrev Secret (n q : ℕ) : Type := Fin n → ZMod q

/-- A sample whose second component is given with `P` binary digits. -/
abbrev Sample (n q P : ℕ) : Type := (Fin n → ZMod q) × ZMod (2 ^ P)

/-- An oracle for samples. -/
abbrev sampleSig (n q P : ℕ) : Interface := functionInterface Unit (Sample n q P)

/-- A solver: it is given `m` samples with `p` binary digits. -/
abbrev lweSig (n m q p : ℕ) : Interface := functionInterface (Samples (ZMod q) (ZMod (2 ^ p)) m n) (Option (Secret n q))

/-- `m` samples as the input of a solver or a distinguisher. -/
@[expose] def pack {R T : Type} [Zero R] [Zero T] (m : ℕ) (l : List ((Fin n → R) × T)) : Samples R T m n :=
  (.of fun i => (l.getD i 0).1, fun i => (l.getD i 0).2)

/-- The list of the samples. -/
@[expose] def rows {R T : Type} (z : Samples R T m n) : List ((Fin n → R) × T) := List.ofFn fun i => (z.1 i, z.2 i)

/-- A procedure that approximates `cos (2 π x)`. -/
class Cosines where
  /-- the approximations -/
  approx : ∀ x : ℚ, HasApp (cos (2 * π * x))

/-- `cos (2 π x)` to `k` binary places. -/
@[expose] noncomputable def cosTurn [c : Cosines] (x : ℚ) (k : ℕ) : ℚ := app _ (h := c.approx x) k

/-! ## Lemma 3.2 -/

/-- A sample from `ν_r`, `r = √w`, rounded down to the grid `N⁻¹ ℤⁿ`. -/
@[expose] noncomputable def onGrid (n N : ℕ) (w : ℚ) : PMF (RatVector n) :=
  (PMF.pi fun _ => floorLaw (N * √w) 0).map fun z i => z i / N

/-- The sampling procedure of Lemma 3.2, for `r² = w`, the reduced basis `C` and the grid `N⁻¹ ℤⁿ` (footnote 3). -/
@[expose] noncomputable def bootDraw (B C : RatMatrix n n) (N : ℕ) (w : ℚ) : Text S (Coef n) := do
  let y ← .sample [2009, 3, 2, 2] (onGrid n N w)
  step [2009, 3, 2, 3] (latCoef B (y - modCell C y))

/-- Lemma 3.2: the basis is reduced once, and a grid that contains the lattice is chosen; then `t` runs, which is given
the sampling procedure. -/
@[expose] noncomputable def bootText {α : Type} (B : RatMatrix n n) (t : (ℚ → Text S (Coef n)) → Text S α) :
    Text S α := do
  let C ← ((basisText B).unfold ⊤).inside
  let N ← step [2009, 3, 2, 1] C.den
  t (bootDraw B C N)

/-! ## Lemmas 3.4 to 3.7 and 3.11 -/

section
variable [Cosines]

/-- `y = x - ⟨a, s'⟩/q` -/
@[expose] def remainder (s' : Secret n q) (x : Sample n q P) : ℚ := x.2.val / 2 ^ P - (x.1 ⬝ᵥ s').val / q

/-- Lemma 3.6, with `k` samples (printed: `n`); every cosine is computed within `2^-10`. -/
@[expose] noncomputable def verifyText (k : ℕ) (s' : Secret n q) : Text (sampleSig n q P) Bool := do
  let l ← times k (put ())
  let y ← step [2009, 3, 6, 1] (l.map (remainder s'))
  let z ← step [2009, 3, 6, 2] ((y.map (cosTurn · 10)).sum / y.length)
  step [2009, 3, 6, 3] (1 / 50 < z)

/-- Noise from `Ψ_(√γ)` is added to the second component; `p` binary digits are kept. -/
@[expose] noncomputable def addNoise (p : ℕ) (γ : ℚ) (x : Sample n q P) : PMF (Sample n q p) :=
  (floorLaw (2 ^ p * √γ) (x.2.val * 2 ^ p / 2 ^ P : ℚ)).map fun b : ℤ => (x.1, (b : ZMod (2 ^ p)))

/-- The set `Z` consists of the multiples of `α²/grid m` between `0` and `α²`; `m + 12` stands for `n^c`. -/
@[expose] def grid (m : ℕ) : ℕ := (m + 12) ^ 2

/-- The number of binary digits with which the samples are to be given. -/
@[expose] def digits (m p : ℕ) (α : ℚ) : ℕ := p + 2 * (m + 12).size + α.den.size + 10

/-- `W` is called on the samples `l`, and its answer is verified; `line` is the step that keeps or drops the answer. -/
@[expose] noncomputable def checkedText (line : List ℕ) (k : ℕ) (l : List (Sample n q p)) :
    Text (lweSig n m q p ⊞ sampleSig n q P) (Option (Secret n q)) := do
  match ← put (S := lweSig n m q p ⊞ sampleSig n q P) (.inl (pack m l)) with
  | none => pure none
  | some s' =>
    let b ← (verifyText k s').answered fun u => put (S := lweSig n m q p ⊞ sampleSig n q P) (.inr u)
    step line (if b then some s' else none)

/-- One attempt of `W'`, with the noise `γ`. -/
@[expose]
noncomputable def attemptText (k : ℕ) (γ : ℚ) : Text (lweSig n m q p ⊞ sampleSig n q P) (Option (Secret n q)) := do
  let l ← times m ((put (S := lweSig n m q p ⊞ sampleSig n q P) (.inr ())).bind fun x =>
    .sample [2009, 3, 7, 2] (addNoise p γ x))
  checkedText [2009, 3, 7, 3] k l

/-- The number of calls to `W`. -/
@[expose] def rateCalls (m κ : ℕ) : ℕ := (grid m + 1) * κ

/-- Lemma 3.7: `κ` attempts (printed: `n`) for each `γ ∈ Z`, until one succeeds. -/
@[expose]
noncomputable def anyRateText (k κ : ℕ) (α : ℚ) : Text (lweSig n m q p ⊞ sampleSig n q P) (Option (Secret n q)) :=
  iter (fun t o => match o with
    | some s => ret (some s)
    | none => (step [2009, 3, 7, 1] ((t / κ : ℕ) * α ^ 2 / grid m)).bind (attemptText k)) none (rateCalls m κ)

end

/-- The sample `(L⁻¹ v mod q, ⟨x, v⟩/q + e mod 1)` of (12), for `v` with the coefficient vector `a` and `e` of width
`√w`. -/
@[expose] noncomputable def toSample (B : RatMatrix n n) (q P : ℕ) (w : ℚ) (x : RatVector n) (a : Coef n) :
    PMF (Sample n q P) :=
  (floorLaw (2 ^ P * √w) (2 ^ P * (x ⬝ᵥ point B a) / q : ℚ)).map fun b => (fun i => (a i : ZMod q), (b : ZMod (2 ^ P)))

/-- Lemma 3.11: the solver `t` is given the samples (12). -/
@[expose]
noncomputable def viaLWEText (t : Text (S ⊞ sampleSig n q P) (Option (Secret n q))) (B : RatMatrix n n) (α : ℚ)
    (x : RatVector n) :
    Text (S ⊞ gaussSig n) (Secret n q) :=
  (t.transformed [2009, 3, 11, 1] (toSample B q P (α ^ 2 / 2) x)).bind fun o => step [2009, 3, 11, 2] (o.getD 0)

/-- Lemma 3.5. The state holds `x_i` and the vectors `a_j mod q`, `j < i`, the last one first. -/
@[expose]
noncomputable def fromModText (D : RatMatrix n n) (q : ℕ) (x : RatVector n) :
    Text (functionInterface (RatVector n) (Secret n q)) (Coef n) := do
  let s ← iter (fun _ (s : RatVector n × List (Coef n)) =>
    (put (S := functionInterface (RatVector n) (Secret n q)) s.1).bind fun a =>
    let a' : Coef n := fun i => (a i).val
    step [2009, 3, 5, 1] ((q : ℚ)⁻¹ • (s.1 - point D a'), a' :: s.2)) (x, []) n
  let c ← ((babaiText D s.1).unfold ⊤).inside
  s.2.foldlM (fun a a' => step [2009, 3, 5, 2] ((q : ℤ) • a + a')) c

variable [Cosines] in
/-- Lemma 3.4, with the samples `ξ` from `D_(L,r)`; Lemma 3.5 is applied to `L*`. -/
@[expose] noncomputable def decoderText (m q p k κ : ℕ) (α : ℚ) (B : RatMatrix n n) (ξ : List (Coef n))
    (x : RatVector n) :
    Text (lweSig n m q p) (Coef n) :=
  (step [2009, 3, 4, 1] (dualB B)).bind fun D =>
    ((fromModText D q x).answered (viaLWEText (anyRateText (P := digits m p α) k κ α) B α)).fed fun _ => ξ

/-- The number `n^c` of samples from `D_(L,r)` in Lemmas 3.3 and 3.4. -/
@[expose] def supply (n m k κ : ℕ) : ℕ := n * (rateCalls m κ * (m + k)) + 1

/-- `r_i²`, for `r² = w`. -/
@[expose] def width (n q : ℕ) (α w : ℚ) (i : ℕ) : ℚ := w * ((α * q) ^ 2 / n) ^ i

/-! ## Theorem 3.1 -/

/-- A sample from `D_(L,√w)` is wanted, within `2^-k` and the error that the decoder causes; the decoder is given
`ξ`. -/
structure Query (n : ℕ) (Ξ : Type) : Type where
  B : RatMatrix n n
  w : ℚ
  k : ℕ
  ξ : Ξ

/-- The interface of the quantum step. -/
abbrev stepSig (n : ℕ) (Ξ : Type) : Interface := functionInterface (Query n Ξ) (Coef n)

/-- Theorem 3.1, for `r² = w`: samples of the widths `r_(3n), …, r_0`; the iterative step (Lemma 3.3) is called `n^c`
times with the same samples. -/
@[expose]
noncomputable def dgsText (m q k κ : ℕ) (α : ℚ) (B : RatMatrix n n) (w : ℚ) :
    Text (stepSig n (List (Coef n))) (Coef n) := do
  let r ← step [2009, 3, 1, 0] (width n q α w (3 * n))
  let ξ ← bootText B fun draw => times (supply n m k κ) (draw r)
  let ξ ← iter (fun j ξ => (step [2009, 3, 1, 1] (width n q α w (3 * n - 1 - j))).bind fun r =>
    times (supply n m k κ) (put (S := stepSig n (List (Coef n))) ⟨B, r, κ, ξ⟩)) ξ (3 * n)
  step [2009, 3, 1, 2] (ξ.headD 0)

/-! ## Lemma 3.17 -/

/-- An oracle for `DGS` on a fixed lattice: the query is the square of the width, the answer a coefficient vector. -/
abbrev dgsSig (n : ℕ) : Interface := functionInterface ℚ (Coef n)

/-- The shortest among `S` and the members of `l` that consist of `n` vectors. -/
@[expose] def shortestSet (S : List (RatVector n)) (l : List (List (RatVector n))) : List (RatVector n) :=
  l.foldl (fun T U => if U.length = n ∧ P02.maxNormSq U < P02.maxNormSq T then U else T) S

/-- Lemma 3.17; `longest` is the square of the length `λ̃_n`. -/
@[expose] noncomputable def givpText (B : RatMatrix n n) : Text (dgsSig n) (Fin n → RatVector n) := do
  let C ← ((basisText B).unfold ⊤).inside
  let S ← step [2009, 3, 17, 1] (P02.cols C)
  let longest ← step [2009, 3, 17, 5] (P02.maxNormSq S)
  let U ← (List.range (2 * n + 1)).mapM fun i => do
    let w ← step [2009, 3, 17, 2] (longest / 4 ^ i)
    let Si ← times (n ^ 2) (put (S := dgsSig n) w)
    step [2009, 3, 17, 3] (pickBasis (Si.map (point B)))
  let T ← step [2009, 3, 17, 4] (shortestSet S U)
  pure fun i => T.getD i 0

/-- The coefficient vector, if `v` is a point of the lattice. -/
@[expose] noncomputable def coefOf (B : RatMatrix n n) (v : RatVector n) : Coef n :=
  if point B (latCoef B v) = v then latCoef B v else 0

/-- Lemma 3.17 for an oracle that answers by vectors; an answer outside the lattice is read as `0`. -/
@[expose] noncomputable def givpVecText (B : RatMatrix n n) :
    Text (functionInterface ℚ (RatVector n)) (Fin n → RatVector n) :=
  (givpText B).answered (S := dgsSig n) fun w : ℚ =>
    (put (S := functionInterface ℚ (RatVector n)) w).bind fun v : RatVector n => ret (coefOf B v)

end Reg09

end QL
