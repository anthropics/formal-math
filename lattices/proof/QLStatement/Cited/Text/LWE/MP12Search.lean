/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.LWE.PRS17

/-! TRUSTED; no machine here. [MP12]: the reduction in the proof of Theorem 3.1 for the modulus
`q = 2^e`. Numbers modulo 1 are held by binary digits: `P` in the given samples, `p` in those for
the oracle. The distribution `A^j` of the proof is the level `a = e - j`. The lines `[2012, ..]` carry the year, which
keeps them apart from those of [Reg09, Theorem 3.1]. -/

public section

namespace QL.MP12

open Common Cryptography Process Matrix Reg09
open PRS17 (distSig)

variable {S : Interface} {n m q p P : ℕ}

/-! ## Theorem 3.1 -/

/-- `z/q` modulo 1, with `p` binary digits; `q` divides `2^p`. -/
@[expose] def frac (p : ℕ) (z : ZMod q) : ZMod (2 ^ p) := (z.val * (2 ^ p / q) : ℕ)

/-- The «shift», which maps `A_s` to `A_(s+t)`. -/
@[expose] def shift (t : Secret n q) (x : Sample n q p) : Sample n q p := (x.1, x.2 + frac p (x.1 ⬝ᵥ t))

/-- The element `c` of `2^(a+1) ℤ_q` for which `c/q` is nearest to `b / 2^P`. -/
@[expose] def nearestMultiple (q a : ℕ) (b : ZMod (2 ^ P)) : ZMod q :=
  (2 ^ (a + 1) * ((b.val * q + 2 ^ (P + a)) / 2 ^ (P + a + 1)) : ℕ)

/-- The probability that `t` accepts is estimated from `32 N² κ` runs. -/
@[expose] def measure (N κ : ℕ) (t : Text S Bool) : Text S ℚ :=
  (t.estimate (32 * N ^ 2 * κ)).bind (step [2012, 3, 1, 3])

/-- Do two estimates differ by more than `1/(2 N)`? -/
@[expose] def apart (N : ℕ) (x y : ℚ) : Bool := 1 / (2 * N) < |x - y|

/-- The oracle is called on `m` samples, grouped into a matrix and a vector, whose secret is shifted by `t`. -/
@[expose] def shifted (t : Secret n q) : Text (distSig n m q p ⊞ sampleSig n q p) Bool := do
  let l ← times m (put (S := distSig n m q p ⊞ sampleSig n q p) (.inr ()))
  let x ← step [2012, 3, 1, 2] (pack m (l.map (shift t)))
  put (S := distSig n m q p ⊞ sampleSig n q p) (.inl x)

/-- The secret from its residue `v` modulo `2^(a + 1)` and `M` of the given samples: shift, rounding to the exact
values, and the linear system modulo `q` («Gaussian elimination»). -/
@[expose] noncomputable def rest (M a : ℕ) (v : Secret n q) : Text (S ⊞ sampleSig n q P) (Secret n q) := do
  let l ← times M (put (S := S ⊞ sampleSig n q P) (.inr ()))
  let x ← step [2012, 3, 1, 12] (pack M (l.map (shift (-v))))
  let c ← step [2012, 3, 1, 13] fun j => nearestMultiple q a (x.2 j)
  step [2012, 3, 1, 14] (v + solveMod x.1 c)

/-- A bound for the number of samples from which the level and the residue of the secret are found. -/
@[expose] def lowSamples (n m e N κ : ℕ) : ℕ :=
  (e + 1) * (32 * N ^ 2 * κ * m) + n * ((e + 1) * (2 * (8 * N * κ * (64 * (8 * N) ^ 2 * κ * m))))

/-- The number of samples that the solver is given. -/
@[expose] def solverSamples (n m e N κ : ℕ) : ℕ := lowSamples n m e N κ + (n + κ)

variable [NeZero q]

/-- `r c/q` is added, for a uniform `r ∈ ℤ_q`. -/
@[expose] noncomputable def spread (c : ZMod q) (x : ZMod (2 ^ p)) : PMF (ZMod (2 ^ p)) :=
  (uniformLaw (ZMod q)).map fun r => x + frac p (r * c)

/-- The same for the second component of a sample; for `c = 2^a` it gives the level `a` (line
`[2012, 3, 1, 6]`, wherever samples are brought to a level). -/
@[expose] noncomputable def blur (c : ZMod q) (x : Sample n q p) : PMF (Sample n q p) := (spread c x.2).map (x.1, ·)

/-- The shift of `s_i` by `-v`, and the transformation (3.1); `c` is `q/2^(j+k)` at the digit `k`. -/
@[expose] noncomputable def twist (i : Fin n) (c v : ZMod q) (x : Sample n q p) : PMF (Sample n q p) :=
  (uniformLaw (ZMod q)).map fun r => (x.1 - Pi.single i (r * c), (shift (-Pi.single i v) x).2)

/-- The oracle is called on samples of the level `a`, for a random secret. -/
@[expose] noncomputable def onLevel (a : ℕ) : Text (distSig n m q p ⊞ sampleSig n q p) Bool :=
  (sample [2012, 3, 1, 4] (uniformLaw _)).bind fun t => (shifted t).transformed [2012, 3, 1, 6] (blur (2 ^ a))

/-- The behavior of the oracle is measured at each level; the highest level below a change: the minimal `j`. -/
@[expose] noncomputable def findLevel (e N κ : ℕ) : Text (distSig n m q p ⊞ sampleSig n q p) ℕ := do
  let x ← (List.range (e + 1)).mapM fun a => measure N κ (onLevel a)
  step [2012, 3, 1, 5] (((List.range e).reverse.find? fun a => apart N (x.getD (a + 1) 0) (x.getD a 0)).getD 0)

/-- Random self-reduction: the oracle is called on shifted samples, brought to the level `a` or as they are. -/
@[expose] noncomputable def trial (a N κ : ℕ) : Text (distSig n m q p ⊞ sampleSig n q p) Bool := do
  let t ← sample [2012, 3, 1, 7] (uniformLaw _)
  let x ← measure N κ ((shifted t).transformed [2012, 3, 1, 6] (blur (2 ^ a)))
  let y ← measure N κ (shifted t)
  step [2012, 3, 1, 8] (apart N x y)

/-- Amplification ([Reg09, Lemma 4.1]): the test that tells the level `a + 1` from the level `a`, for every secret. -/
@[expose] noncomputable def test (a N κ : ℕ) : Text (distSig n m q p ⊞ sampleSig n q p) Bool :=
  iter (fun _ b => if b then ret true else trial a N κ) false (N * κ)

/-- The binary digit `k` of `s_i`, after the lower ones `v`: the test `t` is made for each of the shifts `0`, `1`, and
the digit is the first shift that it accepts. -/
@[expose] noncomputable def nextBit (t : Text (S ⊞ sampleSig n q p) Bool) (a : ℕ) (i : Fin n) (k : ℕ) (v : ZMod q) :
    Text (S ⊞ sampleSig n q p) (ZMod q) := do
  let l ← (List.range 2).mapM fun d : ℕ => t.transformed [2012, 3, 1, 9] (twist i (2 ^ (a - k)) (v + d * 2 ^ k))
  step [2012, 3, 1, 10] (v + l.idxOf true * 2 ^ k)

/-- The secret modulo `2^(a + 1)`: `s_i mod 2, …, s_i mod 2^(a + 1)` are found one after the other, from samples that
are brought to the level `a + 1`. -/
@[expose] noncomputable def low (a N κ : ℕ) : Text (distSig n m q p ⊞ sampleSig n q p) (Secret n q) :=
  transformed [2012, 3, 1, 6] (((List.finRange n).mapM fun i => iter (nextBit (test a N κ) a i) 0 (a + 1)).bind fun l =>
    step [2012, 3, 1, 11] fun i : Fin n => l.getD i 0) (blur (2 ^ (a + 1)))

/-- The level and the residue of the secret, from samples of `A_(s,α')`. -/
@[expose] noncomputable def residue (e N κ : ℕ) : Text (distSig n m q p ⊞ sampleSig n q p) (ℕ × Secret n q) :=
  (findLevel e N κ).bind fun a => (low a (8 * N) κ).bind fun v => ret (a, v)

/-- The reduction of Theorem 3.1, for `γ = α'² - α²`: adding a sample from `D_√γ` turns `A_(s,α)` into `A_(s,α')`. -/
@[expose] noncomputable def search (γ : ℚ) (e N κ : ℕ) : Text (distSig n m q p ⊞ sampleSig n q P) (Secret n q) :=
  ((residue e N κ).transformed [2012, 3, 1, 1] (addNoise p γ)).bind fun r => rest (n + κ) r.1 r.2

/-- The solver on the samples `x`; `(e + 1) / N` is a lower bound for the advantage of the oracle. -/
@[expose] noncomputable def solver {e : ℕ} (γ : ℚ) (N κ : ℕ)
    (x : Samples (ZMod (2 ^ e)) (ZMod (2 ^ P)) (solverSamples n m e N κ) n) :
    Text (distSig n m (2 ^ e) p) (Option (Secret n (2 ^ e))) :=
  ((search γ e N κ).fed fun _ => rows x).bind fun s => ret (some s)

end QL.MP12
