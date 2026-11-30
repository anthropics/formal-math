/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Probability
public import QLStatement.Base.Math.Laws
public import QLStatement.Base.Routines.Basic
public import QLStatement.Base.Routines.Lists
public import QLStatement.Base.Routines.Rounding
public import PaperDetails.Common.Strings
public import QLStatement.Base.Math.Approx

/-! TRUSTED; no machine here. Sampling with random bits: uniform and Bernoulli variables, the samplers of P02 Lemma A.2
(marks `[1002, 101, 2, ·]`), of [GPV08, Sections 4.1 and 4.2] (marks `[200801, 4, ·, ·]`) and of [BLPRS13, Section 5]
(marks `[2013, 5, ·, ·]`), and a uniform integer point of a ball (marks `[900, ·]`). The marks `[200801, 4, 2, j]`
with `j = 3, 4, 5, 6` record what the draws read: the Gram-Schmidt data, the Gram matrix, the coefficients of `c`, the
dual basis (for texts that draw with many centers). A basis is given by its Gram matrix `G`, the vector `c` by its
coefficients `t`, the width `s` by `sq = s²`, and the vector `c + ∑ z_i b_i` by `z`. -/

public section

namespace QL

open Real Matrix

/-! ## The pass of Klein and of Gentry, Peikert and Vaikuntanathan -/

namespace Klein

variable {S : Interface} {K α : Type} [Field K] {k : ℕ}

/-- `s_i² = s² / ‖b̃_i‖²` -/
@[expose] def sqAt (G : Matrix (Fin k) (Fin k) K) (sq : K) (i : Fin k) : K := sq / gsSq G i

/-- The draws of `z_k, …, z_1`, the integer `z_i` (alone, or with its center) by `D i z`. -/
@[expose] def pass [Zero α] [Enc α] (D : Fin k → (Fin k → α) → Alg S α) : Alg S (Fin k → α) :=
  .forEach (List.finRange k).reverse 0 fun i z => (D i z).bind fun x => .step [200801, 4, 2, 1] (Function.update z i x)

/-- The numbers `s_i²` and the Gram-Schmidt coefficients `μ_ji`, which do not depend on the draws. -/
abbrev Ortho (k : ℕ) : Type := (Fin k → ℚ) × Matrix (Fin k) (Fin k) ℚ

/-- These numbers for the Gram matrix `G` and `sq = s²`. -/
@[expose] def ortho (G : Matrix (Fin k) (Fin k) ℚ) (sq : ℚ) : Ortho k := (sqAt G sq, of (gsMu G))

/-- `ĉ_i = -⟨c + ∑_(j > i) z_j b_j, b̃_i⟩ / ‖b̃_i‖²`, from the coefficients `μ_ji`; for those of
`G` it is `gsCenter G (t + z) i - t i`. -/
@[expose] def Ortho.ctr (g : Ortho k) (t : Fin k → ℚ) (z : Fin k → ℤ) (i : Fin k) : ℚ :=
  -∑ j, g.2 j i * (t j + z j) - t i

/-- The number `ĉ_i` is computed, and `z_i` is drawn by `D s_i² ĉ_i`. -/
@[expose]
def drawAt (D : ℚ → ℚ → Alg S α) (g : Ortho k) (t : Fin k → ℚ) (i : Fin k) (z : Fin k → ℤ) : Alg S α :=
  (Alg.step [200801, 4, 2, 0] (g.1 i, g.ctr t z i)).bind fun x => D x.1 x.2

/-- The pairs `(z_i, ĉ_i)`: a pass that is followed by a rejection step keeps the centers. -/
abbrev WithCenters (k : ℕ) : Type := Fin k → ℤ × ℚ

/-- The integers `z_i`. -/
abbrev WithCenters.ints (w : WithCenters k) : Fin k → ℤ := fun i => (w i).1

/-- The centers `ĉ_i`. -/
abbrev WithCenters.ctrs (w : WithCenters k) : Fin k → ℚ := fun i => (w i).2

/-- The pass with the sampler `D s² c` for `D_(ℤ, s, c)`. -/
@[expose]
def passAt (D : ℚ → ℚ → Alg S ℤ) (G : Matrix (Fin k) (Fin k) ℚ) (t : Fin k → ℚ) (sq : ℚ) : Alg S (Fin k → ℤ) :=
  (Alg.step [200801, 4, 2, 3] (ortho G sq)).bind fun g => pass (drawAt D g t)

end Klein

namespace Draw

open Klein P02

/-! ## Uniform and Bernoulli variables (P02 Fact A.1 (a)) -/

/-- `n` fair bits. -/
@[expose] def flips (n : ℕ) : Alg coinSig (Fin n → Bool) := .ask (S := coinSig) n

/-- The number with the given binary digits, the lowest first. -/
@[expose] def num {n : ℕ} (ω : Fin n → Bool) : ℕ := natOfBits (List.ofFn ω)

/-- A uniform element of `{0, …, 2^p - 1}`; divided by `2^p` it is a `p`-bit uniform variable. -/
@[expose] def bits (p : ℕ) : Alg coinSig ℕ := (flips p).bind fun ω => .pure (num ω)

/-- The residue modulo `a` of a uniform element of `{0, …, 2^(⌈lg a⌉ + p) - 1}`. -/
@[expose] def unif (a p : ℕ) : Alg coinSig ℕ := (bits (Nat.clog 2 a + p)).bind fun x => .pure (x % a)

/-- A residue modulo `q`. -/
@[expose] def unifMod (q p : ℕ) : Alg coinSig (ZMod q) := (unif q p).bind fun x => .pure x

/-- The number `θ'` is computed; the output is the indicator of the event that a `p`-bit uniform variable is less than
`θ'`. -/
@[expose] def bern (θ' : ℚ) (p : ℕ) : Alg coinSig Bool :=
  (Alg.step [1002, 101, 2, 0] θ').bind fun θ => (bits p).bind fun x : ℕ => .pure (decide ((x : ℚ) / 2 ^ p < θ))

/-! ## Discrete Gaussians (P02 Lemma A.2 (a)) -/

/-- `ρ_s(x - c)`. For `sq > 0` the absolute value changes nothing; it keeps the number at most `1` for every `sq`. -/
noncomputable abbrev weight (sq c : ℚ) (x : ℤ) : ℝ := exp (-π * ((x - c) ^ 2 / |sq| : ℚ))

/-- The series `S(t)` without the terms with `x^(j²) < e^(-π h²)`. For `s ≥ 0.7` all terms with `j ≥ 2h` are among them
(proof of `abs_thetaCut_sub_le`). -/
noncomputable abbrev cut (q t : ℚ) (h : ℕ) : ℝ := 1 + 2 * ∑ j ∈ Finset.range (2 * h),
  if q * (j + 1) ^ 2 ≤ h ^ 2 then exp (-π * (q * (j + 1) ^ 2 : ℚ)) * cos (2 * π * ((j + 1) * t : ℚ)) else 0

/-- The probability `∏ S_i(ĉ_i) / S_i(0)` of acceptance, without the omitted terms; `q i = s_i²` and `c i = ĉ_i`. -/
noncomputable abbrev accept {k : ℕ} (q c : Fin k → ℚ) (h : ℕ) : ℝ := ∏ i, cut (q i) (c i) h / cut (q i) 0 h

/-- Procedures that approximate the probabilities of acceptance. -/
class Reals where
  weight (sq c x) : HasApp (weight sq c x)
  accept {k} (q c h) : HasApp (accept (k := k) q c h)

attribute [instance_reducible, local instance] Reals.weight Reals.accept

/-- The least member of the set `I` of the integers within `h ⌈s⌉` of `c`, for `s² = sq`. -/
@[expose] def low (sq c : ℚ) (h : ℕ) : ℤ := ⌈c - h * sqrtUp sq⌉

/-- The number of members of `I`. -/
@[expose] def width (sq c : ℚ) (h : ℕ) : ℕ := (⌊c + h * sqrtUp sq⌋ - low sq c h + 1).toNat

/-- The number `h = ⌈2 √(p + lg k)⌉` (`hOf_eq`). For `p ≥ 1`. The constant `C` of the proof of Lemma A.2 has its own
value at each place: `2`, `100`, `5`. -/
@[expose] def hOf (k p : ℕ) : ℕ := sqrtUp (4 * p + Nat.clog 2 (k ^ 4) : ℕ)

/-- The number `⌊100 h (p + lg k)⌋` of repetitions (`repsOf_eq`). -/
@[expose] def repsOf (k p : ℕ) : ℕ := 100 * hOf k p * p + Nat.log 2 (k ^ (100 * hOf k p))

/-- A number of binary places that is at least `5 (p + lg k)`. -/
@[expose] def placesOf (k p : ℕ) : ℕ := 5 * (p + k.size)

/-- The Gram matrix of `B`, the coefficients of `c` and the numbers `s_i²` and `μ_ji` are computed before the draws.
The draws `rest` read the last two records. -/
@[expose] noncomputable def prepared {S : Interface} {α : Type} {m : ℕ} (B : List (QVec m)) (sq : ℚ) (c : QVec m)
    (rest : (Fin B.length → ℚ) → Ortho B.length → Alg S α) : Alg S α := do
  let G ← .step [200801, 4, 2, 4] (gramL B)
  let t ← .step [200801, 4, 2, 5] (G⁻¹ *ᵥ (rowsOf B *ᵥ c))
  rest t (← .step [200801, 4, 2, 3] (ortho G sq))

section
variable [Reals]

/-- One repetition: draw `x` with `lo ≤ x < lo + w` and accept it with probability `ρ_s(x - c)`, computed to `j` binary
places. -/
@[expose] noncomputable def intTry (sq c : ℚ) (lo : ℤ) (w j : ℕ) : Alg coinSig (Option ℤ) :=
  ((unif w j).bind fun u : ℕ => .step [200801, 4, 1, 1] (lo + u)).bind fun x =>
    (bern (app (weight sq c x) j) j).bind fun b => .step [200801, 4, 1, 2] (if b then some x else none)

/-- Rejection sampling of `D_(ℤ, s, c)` from an interval: the first accepted integer among `r` repetitions, or `d`. -/
@[expose] noncomputable def intFrom (sq c : ℚ) (lo : ℤ) (w j r : ℕ) (d : ℤ) : Alg coinSig ℤ :=
  (Alg.tries r (intTry sq c lo w j)).bind fun o => .step [200801, 4, 1, 3] (o.getD d)

/-- The draw of `z_i`: an integer with probabilities close to `ρ_s(z - c)`, for the number `h`, at most `r`
repetitions, and acceptance probabilities computed to `j` binary places. -/
@[expose] noncomputable def integer (sq c : ℚ) (h r j : ℕ) : Alg coinSig ℤ :=
  (Alg.step [200801, 4, 1, 0] (c, low sq c h, width sq c h)).bind fun x => intFrom sq c x.2.1 x.2.2 j r (round c)

variable {k m : ℕ} (G : Matrix (Fin k) (Fin k) ℚ) (t : Fin k → ℚ) (sq : ℚ) (p : ℕ)

/-- The draws of `z_k, …, z_1`. -/
@[expose]
noncomputable def drawAll : Alg coinSig (Fin k → ℤ) := passAt (integer · · (hOf k p) (repsOf k p) (placesOf k p)) G t sq

/-- The draw of `z_i`, which is kept with its center. -/
@[expose] noncomputable def drawKept (g : Ortho k) (i : Fin k) (w : WithCenters k) : Alg coinSig (ℤ × ℚ) :=
  drawAt (fun q c => (integer q c (hOf k p) (repsOf k p) (placesOf k p)).bind fun x => .pure (x, c)) g t i w.ints

/-- An iteration of the rejection sampling. -/
@[expose] noncomputable def iteration (g : Ortho k) : Alg coinSig (Option (Fin k → ℤ)) :=
  (pass (drawKept t p g)).bind fun w : WithCenters k =>
    (bern (app (accept g.1 w.ctrs (hOf k p)) (placesOf k p)) (placesOf k p)).bind fun b =>
      .step [1002, 101, 2, 1] (if b then some w.ints else none)

/-- `5 (p + 3)` iterations are performed; the output is the first accepted vector, or `c`. -/
@[expose] noncomputable def kleinFrom (g : Ortho k) : Alg coinSig (Fin k → ℤ) :=
  (Alg.collect (5 * (p + 3)) fun _ => iteration t p g).bind fun l => .pure ((l.findSome? id).getD 0)

/-- The numbers `s_i²` and `μ_ji` are computed, and the iterations are performed. -/
@[expose] noncomputable def kleinZ : Alg coinSig (Fin k → ℤ) :=
  (Alg.step [200801, 4, 2, 3] (ortho G sq)).bind (kleinFrom t p)

/-- The iterations for the basis `B` and the vector `c` with the coefficients `t`, and the vector that is put out. -/
@[expose] noncomputable def kleinOn (B : List (QVec m)) (t : Fin B.length → ℚ) (p : ℕ) (g : Ortho B.length)
    (c : QVec m) : Alg coinSig (QVec m) :=
  (kleinFrom t p g).bind fun z => .step [1002, 101, 2, 2] (c + (fun i => (z i : ℚ)) ᵥ* rowsOf B)

/-- The algorithm of Lemma A.2 (a), for the basis `B`, the vector `c` and the number `s²`. -/
@[expose] noncomputable def klein (B : List (QVec m)) (sq : ℚ) (c : QVec m) (p : ℕ) : Alg coinSig (QVec m) :=
  prepared B sq c (kleinOn B · p · c)

/-- Exact draws: a uniform element of `{0, …, a - 1}`, or a sample from `D_(Λ + c, s)` for `(B, s², c)`. -/
@[expose, reducible]
def drawSig (m : ℕ) : Interface := (⟨ℕ, fun _ => ℕ⟩ : Interface) ⊞ ⟨List (QVec m) × ℚ × QVec m, fun _ => QVec m⟩

/-- The discrete Gaussian `D_(Λ + c, s)` on the rational points, for the lattice `Λ` with the basis `B`. -/
@[expose] noncomputable def exact (B : List (QVec m)) (s : ℝ) (c : QVec m) : PMF (QVec m) :=
  (gaussianLaw fun z : Fin B.length → ℤ => ‖toSpace (c + (fun i => (z i : ℚ)) ᵥ* rowsOf B)‖ ^ 2 / s ^ 2).map
    fun z => c + (fun i => (z i : ℚ)) ᵥ* rowsOf B

/-- The exact distributions. -/
@[expose] noncomputable def exactLaw : ∀ q : (drawSig m).Query, PMF ((drawSig m).Answer q)
  | .inl a => uniformBelow a
  | .inr q => exact q.1 √q.2.1 q.2.2

/-- The algorithms with random bits. -/
@[expose] noncomputable def sampler (p : ℕ) : ∀ q : (drawSig m).Query, Alg coinSig ((drawSig m).Answer q)
  | .inl a => unif a p
  | .inr q => klein q.1 q.2.1 q.2.2 p

/-- The calls of a text with exact draws and further oracles, with random bits in place of the draws. -/
@[expose]
noncomputable def withCoins {S : Interface} (p : ℕ) :
    ∀ q : (drawSig m ⊞ S).Query, Alg (coinSig ⊞ S) ((drawSig m ⊞ S).Answer q)
  | .inl q => (sampler p q).inl
  | .inr q => .ask (S := coinSig ⊞ S) (.inr q)

end

/-! ## Inversion of a distribution function -/

/-- The place of `v` among the thresholds `A 1, …, A (N - 1)`: a bisection, in which `v` is compared with thresholds
that are computed. -/
@[expose] def locate {S : Interface} (A : ℤ → ℚ) (N : ℤ) (v : ℚ) : Alg S ℤ :=
  .bisection [1002, 101, 2, 4] (fun i => (Alg.step [1002, 101, 2, 5] (A i)).bind fun a => .pure (decide (a ≤ v))) 0 N

/-- The place of a `j`-bit uniform variable. -/
@[expose] def invert (A : ℕ → ℚ) (N j : ℕ) : Alg coinSig ℕ :=
  (bits j).bind fun u : ℕ => (locate (A ·.toNat) N (u / 2 ^ j)).bind fun i => .pure i.toNat

/-! ## The continuous Gaussian (P02 Lemma A.2 (b)) -/

/-- The endpoint number `i`, `0 ≤ i ≤ 2 p 2^p`, of the intervals of length `2^(-p)` between `-p` and `p`. -/
@[expose] def endpoint (p : ℕ) (i : ℤ) : ℚ := i / 2 ^ p - p

section
variable [∀ x : ℚ, HasApp (cdf x)]

/-- The midpoint of the interval number `i` (zero if there is no interval). -/
@[expose] def middle (p : ℕ) (i : ℤ) : ℚ := if p = 0 then 0 else endpoint p i + 1 / 2 ^ (p + 1)

/-- The algorithm of Lemma A.2 (b) after the random bits `ω` have been read. -/
@[expose] noncomputable def contFrom {S : Interface} (p : ℕ) (ω : Fin (5 * p) → Bool) : Alg S ℚ := do
  let v : ℚ ← .step [1002, 101, 2, 3] (num ω / 2 ^ (5 * p))
  let i ← locate (fun i => app (cdf (endpoint p i)) (5 * p)) (2 * p * 2 ^ p) v
  .step [1002, 101, 2, 6] (middle p i)

/-- Its output. -/
@[expose] noncomputable def contOf (p : ℕ) (ω : Fin (5 * p) → Bool) : ℚ :=
  (contFrom p ω).val

/-- The algorithm of Lemma A.2 (b). -/
@[expose] noncomputable def cont (p : ℕ) : Alg coinSig ℚ := (flips (5 * p)).bind (contFrom p)

end

/-! ## A uniform integer point of a ball, over any way `draw a` to draw a number below `a` -/

/-- The integers `x` with `x² ≤ υ`. -/
@[expose] def window (υ : ℕ) : List ℤ := (List.range (2 * υ.sqrt + 1)).map fun i : ℕ => (i : ℤ) - υ.sqrt

/-- The numbers `#{v ∈ ℤ^(l + 1) : |v|² ≤ υ}` for `υ ≤ U`, from the numbers for `ℤ^l`. -/
@[expose] def nextBallRow (U : ℕ) (row : List ℕ) : List ℕ :=
  (List.range (U + 1)).map fun υ => ((window υ).map fun x => row.getD (υ - x.natAbs ^ 2) 0).sum

/-- The member of a list of weighted elements on which the number `r` falls. -/
@[expose] def pick {α : Type} (d : α) : List (α × ℕ) → ℕ → α
  | [], _ => d
  | x :: xs, r => if r < x.2 then x.1 else pick d xs (r - x.2)

/-- The coordinate on which the number `r` falls, if there are `count υ'` ways to go on in a ball of squared radius
`υ'`. -/
@[expose] def coordAt (count : ℕ → ℕ) (υ r : ℕ) : ℤ := pick 0 ((window υ).map fun x => (x, count (υ - x.natAbs ^ 2))) r

/-- The entry of a table for `l` and `υ`. -/
@[expose] def tableEntry (T : List (List ℕ)) (l υ : ℕ) : ℕ := (T.getD l []).getD υ 0

variable {S : Interface} (draw : ℕ → Alg S ℕ)

/-- The table of the numbers `#{v ∈ ℤ^l : |v|² ≤ υ}` for `l ≤ m` and `υ ≤ U`, by recursion on `l`. -/
@[expose] def ballTable (m U : ℕ) : Alg S (List (List ℕ)) := do
  let first ← .step [900, 1] (List.replicate (U + 1) 1)
  Alg.forEach (List.range m) [first] fun l T => do
    let row ← .step [900, 2] (nextBallRow U (T.getD l []))
    pure (T ++ [row])

/-- One coordinate is drawn, `l` being left after it; the state is what is left of the squared radius, and the
coordinates so far. -/
@[expose] def ballStep (T : List (List ℕ)) (l : ℕ) (s : ℕ × List ℤ) : Alg S (ℕ × List ℤ) := do
  let r ← draw (tableEntry T (l + 1) s.1)
  let x ← .step [900, 3] (coordAt (tableEntry T l) s.1 r)
  pure (s.1 - x.natAbs ^ 2, s.2 ++ [x])

/-- A point `v ∈ ℤ^m` with `|v|² ≤ υ`, drawn coordinate by coordinate by means of the table `T`. -/
@[expose] def ballFrom (T : List (List ℕ)) (m υ : ℕ) : Alg S (Fin m → ℤ) := do
  let s ← Alg.forEach (List.range m).reverse (υ, []) (ballStep draw T)
  pure fun i => s.2.getD i 0

end Draw

/-! ## The sampler of [BLPRS13, Section 5] -/

namespace BLPRS

open Draw Klein P02

section
variable {S : Interface} {α : Type} {k : ℕ} (N : Option ℕ)

/-- Repeat `t` until it outputs something; for `N = some m`, the loop is stopped after `m` rounds with the output
`d`. -/
@[expose] def rounds (t : Alg S (Option α)) (d : α) : Alg S α :=
  N.elim t.retry fun m => (Alg.tries m t).bind fun o => .pure (o.getD d)

/-- The one-dimensional sampler, from an iteration `T`; `none` says that the loop was stopped. -/
@[expose] def integer (T : Alg S (Option ℤ)) : Alg S (Option ℤ) := rounds N (T.bind fun o => .pure (o.map some)) none

variable [Zero α] [Enc α] (I : Fin k → (Fin k → α) → Alg S (Option α)) (C : (Fin k → α) → Alg S Bool)

/-- SampleD: the coefficients `z_k, …, z_1` are drawn in turn, `z_i` (alone, or with its center) by `I i z`. -/
@[expose] def sampleD : Alg S (Option (Fin k → α)) :=
  .forEach (List.finRange k).reverse (some 0) fun i o => o.elim (.pure none) fun z =>
    (I i z).bind fun x => .step [2013, 5, 2, 1] (x.map (Function.update z i))

/-- A round of the outer loop; `C z` is the coin (5.1), and the output is `c` if an inner loop was stopped. -/
@[expose] def round : Alg S (Option (Fin k → α)) :=
  (sampleD I).bind fun o => o.elim (.pure (some 0)) fun z =>
    (C z).bind fun b => .step [2013, 5, 2, 3] (if b then some z else none)

/-- The outer loop. -/
@[expose] def sampler : Alg S (Fin k → α) := rounds N (round I C) 0

end

/-- `∫_a^∞ ρ_r(t) dt` -/
@[expose] noncomputable def tail (r a : ℝ) : ℝ := ∫ t in .Ici a, gaussianWeight r t

/-- The sum of the numbers `ρ_r(c)`, `ρ_r(c - 1)`, `Z₀`, `Z₁` from the place `i` on; for `i = 0` it is `Z`. -/
noncomputable abbrev rest (r c : ℝ) (i : ℕ) : ℝ :=
  (if i ≤ 0 then gaussianWeight r c else 0) + (if i ≤ 1 then gaussianWeight r (c - 1) else 0) +
    (if i ≤ 2 then tail r c else 0) +
    if i ≤ 3 then tail r (1 - c) else 0

/-- `ρ_r(y) / ρ_r(t)` -/
@[expose] noncomputable def ratio (r t y : ℝ) : ℝ := gaussianWeight r y / gaussianWeight r t

/-- The probability (5.1), for `q i = s_i²` and `c i = ĉ_i`. -/
@[expose] noncomputable def keepAt {k : ℕ} (q c : Fin k → ℚ) : ℝ := ∏ i, intMass √(q i) (c i) / intMass √(q i) 0

/-- Procedures that approximate the probabilities and distribution functions. -/
class Reals where
  before (sq c : ℚ) (i) : HasApp (1 - rest √sq c i / rest √sq c 0)
  lower (sq a t : ℚ) : HasApp (1 - tail √sq t / tail √sq a)
  ratio (sq t y : ℚ) : HasApp (ratio √sq t y)
  keep {k} (q c) : HasApp (keepAt (k := k) q c)

attribute [instance_reducible, local instance] Reals.before Reals.lower Reals.ratio Reals.keep

/-- The number of points of the grid on which continuous samples are held. -/
@[expose] def knots (sq : ℚ) (L : ℕ) : ℕ := (L + 22) * sqrtUp sq * 2 ^ L

variable [Reals] (sq a x : ℚ) (L : ℕ)

/-- The distribution function of the restriction of `D_r` to `[a, ∞)`, at the points of the grid `a + 2^(-L) ℕ`. -/
@[expose] noncomputable def lower (i : ℕ) : ℚ :=
  app (1 - tail √sq (a + i / 2 ^ L : ℚ) / tail √sq a) ((knots sq L).size + L)

/-- A sample from the restriction of `D_r` to `[a, ∞)`, rounded down to the grid. -/
@[expose] noncomputable def half : Alg coinSig ℚ :=
  (invert (lower sq a L) (knots sq L) ((knots sq L).size + L)).bind fun i => .step [2013, 5, 1, 2] (a + i / 2 ^ L)

/-- The probability `ρ_r(y) / ρ_r(t)`. -/
@[expose] noncomputable def odds (t y : ℚ) : ℚ := app (ratio √sq t y) L

/-- The third case for `a = c`, and the mirror image of the fourth case for `a = 1 - c`: `y = a + k` is the smallest
element of `ℤ + a` that is larger than the sample `t`, and it is put out with probability `ρ_r(y) / ρ_r(t)`. -/
@[expose] noncomputable def beyond : Alg coinSig (Option ℕ) :=
  (half sq a L).bind fun t => (bern (odds sq L t (a + (⌊t - a⌋₊ + 1 : ℕ))) L).bind fun b =>
    .step [2013, 5, 1, 3] (if b then some (⌊t - a⌋₊ + 1) else none)

/-- The probability of the cases before the case `i`. -/
@[expose] noncomputable def before (i : ℕ) : ℚ := app (1 - rest √sq (⌈x⌉ - x : ℚ) i / rest √sq (⌈x⌉ - x : ℚ) 0) L

/-- An iteration of Section 5.1 for `D_(ℤ + c, r)`, `c = ⌈x⌉ - x`, `r² = sq`, with `L` binary places; the point `v - x`
of `ℤ + c` is held as the integer `v`, and `A` lists the probabilities `before`. -/
@[expose] noncomputable def trial (A : List ℚ) : Alg coinSig (Option ℤ) :=
  ((invert (A.getD · 0) 4 L).bind (.step [2013, 5, 1, 1])).bind fun i =>
    if i = 0 then .pure (some ⌈x⌉)
    else if i = 1 then .pure (some (⌈x⌉ - 1))
    else if i = 2 then (beyond sq (⌈x⌉ - x) L).bind fun o => .pure (o.map fun k : ℕ => ⌈x⌉ + k)
    else (beyond sq (1 - (⌈x⌉ - x)) L).bind fun o => .pure (o.map fun k : ℕ => ⌈x⌉ - 1 - k)

/-- Section 5.1: the probabilities of the cases are computed, and the iteration is repeated, at most `n` times. -/
@[expose] noncomputable def onLine (n : ℕ) : Alg coinSig (Option ℤ) :=
  (Alg.step [2013, 5, 1, 0] ((List.range 4).map (before sq x L))).bind fun A => integer (some n) (trial sq x L A)

/-- The draw of `z_i`, which is kept with its center. -/
@[expose] noncomputable def drawCentered {k : ℕ} (t : Fin k → ℚ) (n L : ℕ) (g : Ortho k) (i : Fin k)
    (w : WithCenters k) :
    Alg coinSig (Option (ℤ × ℚ)) :=
  drawAt (fun q c => (onLine q c L n).bind fun o => .pure (o.map (·, c))) g t i w.ints

/-- The loops of the sampler in coordinates; each is stopped after `n` rounds. -/
@[expose] noncomputable def sampleFrom {k : ℕ} (t : Fin k → ℚ) (n L : ℕ) (g : Ortho k) : Alg coinSig (Fin k → ℤ) :=
  (sampler (some n) (drawCentered t n L g) fun w : WithCenters k => bern (app (keepAt g.1 w.ctrs) L) L).bind
    fun w : WithCenters k => .pure w.ints

/-- The sampler in coordinates. -/
@[expose] noncomputable def sampleZ {k : ℕ} (G : Matrix (Fin k) (Fin k) ℚ) (t : Fin k → ℚ) (sq : ℚ) (n L : ℕ) :
    Alg coinSig (Fin k → ℤ) :=
  (Alg.step [200801, 4, 2, 3] (ortho G sq)).bind (sampleFrom t n L)

end BLPRS

end QL
