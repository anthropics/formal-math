/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.LWE.Reg09
public import QLStatement.P02.Text.Three.Algorithms
public import PaperDetails.Common.Residues

/-! TRUSTED; no machine here. Stehlé, Steinfeld, Tanaka and Xagawa, «Efficient public key encryption based on ideal
lattices» (Asiacrypt 2009) [SSTX09], Section 4: the algorithms in the proof of Theorem 4.1, as paper 2, Section 18.3,
quotes it: `q` is prime and the bound is `√m / (2α)`. Everything is divided by `q`: the lattice is `L(G)/q`, the dual of
`G^⊥`, and the errors have the width `α`. The solver reads `⌊N b + c⌋` for the numbers `b ∈ ℝ/ℤ` of the samples.
The marks `[285, 4, j, ..]` belong to Lemma 4.j; for `j = 3`, to Regev's algorithm and to the computation of its
input. -/

public section

namespace QL.SSTX09

open Common P02 Matrix Alg
open Reg09 (Secret)

variable {n m q : ℕ}

/-- Calls of the solver. -/
abbrev SolverSig (n m q N : ℕ) : Interface := Ask (Samples (ZMod q) (ZMod N) m n) fun _ => Secret n q

/-- A bound for the size of secrets. -/
@[expose] def secretBd (n q : ℕ) : ℕ := n * (2 * n + 3 * leafCount q + 3) + 1

/-- `M⁻¹ ⌊M t⌋` -/
@[expose] def roundDown {d : ℕ} (M : ℕ) (t : QVec d) : QVec d := fun i => ⌊M * t i⌋ / M

/-- The number `B` in the proof of Lemma 4.2: the solver looks at no more than `B` digits of a number. -/
@[expose] def digits (q N : ℕ) : ℕ := (q * N).size

/-- The grid `2^(-B) ℤ^m` in the proof of Lemma 4.2, divided by `q`, consists of the multiples of `1/M`. -/
@[expose] def mesh (q N : ℕ) : ℕ := q * 2 ^ digits q N

/-- The square of `R = 16 · 2^(2 m B + 2 m) m^(3 m) max(s^m, 1/s^m) max ‖b_i^*‖` (proof of Lemma 4.2), for `s = α q`
and the Gram–Schmidt vectors `b_i^*` of the basis of `L(G)` that is `q` times the basis `D` of `L(G)/q`. -/
@[expose] noncomputable def modulusSq (D : List (QVec m)) (q N : ℕ) (α2 : ℚ) : ℚ :=
  (16 * 2 ^ (2 * m * digits q N + 2 * m) * m ^ (3 * m)) ^ 2 * max ((α2 * q ^ 2) ^ m) (1 / (α2 * q ^ 2) ^ m) *
    (q ^ 2 * gsMaxSq D)

/-- `lg R`. Here `R` is rounded up to a power of two. -/
@[expose] noncomputable def lgR (D : List (QVec m)) (q N : ℕ) (α2 : ℚ) : ℕ := Nat.clog 4 ⌈modulusSq D q N α2⌉₊

section
variable (c : ℚ) (G : Matrix (Fin m) (Fin n) (ZMod q))

/-- The instance `(G, t mod 1)`, as the solver reads it. -/
@[expose] def sample (N : ℕ) (t : QVec m) : Samples (ZMod q) (ZMod N) m n := (G, fun i => (⌊N * t i + c⌋ : ℤ))

/-- `x mod 1`, in `[-1/2, 1/2)^m`. -/
@[expose] def centered (x : QVec m) : QVec m := fun i => x i - round (x i)

/-- The algorithm `𝒜'` of Lemma 4.1; `s` is uniform up to `2^(-p)` in each coordinate. -/
@[expose] def closest (N p : ℕ) (t : QVec m) : Alg (SolverSig n m q N) (QVec m) := do
  let s ← (tab fun _ => Draw.unifMod q p).coined
  let s ← Alg.step [285, 4, 1, 1] s
  let t' ← Alg.step [285, 4, 1, 2] (t + fracVec (G *ᵥ s))
  let s' ← query (sample c G N t')
  let e' ← Alg.step [285, 4, 1, 3] (centered (t' - fracVec (G *ᵥ s'.getD 0)))
  Alg.step [285, 4, 1, 4] (t - e')

/-- The algorithm `ℬ` on a coset in `(L/R)/L`, where `D` is a basis of `L`, `B` its dual basis and `R = 2^l`: the target
is rounded (Lemma 4.2), `𝒜'` is run, and the error is returned. -/
@[expose] noncomputable def decode (B D : List (QVec m)) (N p l : ℕ) (x : Coset B.length l) :
    Alg (SolverSig n m q N) (Coefficients B.length) := do
  let t ← Alg.step [285, 4, 2, 1] ((of fun i (j : Fin B.length) => D.getD j 0 i) *ᵥ fun j => ((x j).val : ℚ) / 2 ^ l)
  let t₀ ← Alg.step [285, 4, 2, 2] (roundDown (mesh q N) t)
  let b ← closest c G N p t₀
  Alg.step [285, 4, 2, 3] (gridCoef B l (t - b))

end

/-- Step 4 of Regev's algorithm: the vector is recovered from its coset modulo `R G^⊥` by Babai's algorithm. -/
@[expose]
noncomputable def recover (B : RatMatrix m m) (l : ℕ) (y : Coefficients (cols B).length) :
    Alg noInterface (Option (Fin m → ℤ)) := do
  let x ← Alg.step [285, 4, 3, 3] (xptQ (cols B) y)
  let RB ← Alg.step [285, 4, 3, 3, 1] ((2 ^ l : ℚ) • B)
  let z ← Reg09.babaiText RB x
  Alg.step [285, 4, 3, 4] (some fun j => ((x - Reg09.point RB z) j).num)

variable [Means] [Prep.Series] [Turns] [Alphabet] (N : ℕ) (c α2 : ℚ) (A : Matrix (Fin n) (Fin m) (ZMod q))

/-- Regev's algorithm (Section 4.2) for the basis `B` of `G^⊥`, `G = Aᵀ`, its dual basis `D` and `R = 2^l`. Up to the
measurement, it is the circuit of Algorithm 19.5 of paper 2 without shift; its oracle is the unitary implementation
`ℬ_Q` of `ℬ`, which is written down, applied and undone. -/
@[expose] def regev (B : RatMatrix m m) (D : List (QVec m)) (l : ℕ) : Printed (Option (Fin m → ℤ)) :=
  ((stepsP (cols B) (m + 8) l α2 0).afterWriting [285, 4, 3, 2, 1]
    (decoding fun x => .asking (fun _ => secretBd n q) (decode c Aᵀ (cols B) D N (2 * n) l x))).within
      fun t => t.bind fun y => (recover B l y).compute

/-- The algorithm of Theorem 4.1 for `α² = α2`; the given circuit is the solver. The bases of `G^⊥` and of `L(G)/q` and
the number `lg R` are recorded and handed to Regev's algorithm. -/
@[expose] def solve : Printed (Option (Fin m → ℤ)) :=
  let S : Interface := ⟨RatMatrix m m × List (QVec m) × UnaryNumber, fun _ => Option (Fin m → ℤ)⟩
  .calling (S := S) (do
    let B ← Alg.step [285, 4, 3, 1] (kernelBasis A)
    let D ← Alg.step [285, 4, 3, 1, 1] (dualL (cols B))
    let l ← Alg.step [285, 4, 3, 2] (UnaryNumber.mk (lgR D q N α2))
    ask (S := S) (B, D, l)) fun y => regev N c α2 A y.1 y.2.1 y.2.2.n

end QL.SSTX09
