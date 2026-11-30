/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.Chunks
public import QLStatement.Base.Routines.Draw
public import QLStatement.Base.Tie.Run.Trace

/-! TRUSTED; no machine here. [MP13] Section 3: the algorithms of Lemmas 3.1, 3.5, 3.6, 3.7 and Theorem 3.8.

Gaussian parameters are held as squares. `B` is a basis of the lattice `Λ`, and `e` is the square of the upper bound `η`
for the smoothing parameter. The output `none` means failure. The lines `[201369, 3, k, _]` belong to the result 3.`k`
of [MP13], the lines `[200801, 4, 2, _]` to the sampler in Section 4.2 of [GPV08]. -/

public section

namespace QL.MP13

open P02 Matrix
open Alg (mapA forEachUntil loop)

/-- The numbers that the reduction is given: `b2 = ⌊β²⌋`, `bi = ⌊β_∞⌋`, the divisor `d` of `q` (Lemma 3.6), the number
`c` of sub-phases (Lemma 3.7) and the number `T` of blocks (Lemma 3.1). -/
structure Par : Type where
  (n m q b2 bi d c T : ℕ)

/-- A sample `(y, s²)`. -/
abbrev Sample (n : ℕ) : Type := QVec n × ℚ

/-! ## Computations -/

section
variable {α : Type} {n : ℕ}

/-- All entries, if none is missing. -/
@[expose]
def allSome (l : List (Option α)) : Option (List α) := if l.all (·.isSome) then some (l.filterMap id) else none

/-- `n` linearly independent members of the list, if it has that many. -/
@[expose] noncomputable def independent (l : List (QVec n)) : Option (List (QVec n)) :=
  if (pickBasis l).length = n then some (pickBasis l) else none

/-- The sum of the first samples, until the parameter reaches `R`. -/
@[expose] def sumUpTo (R : ℚ) (l : List (Sample n)) : Sample n :=
  l.foldl (fun a x => if a.2 < R then (a.1 + x.1, a.2 + x.2) else a) (0, 0)

/-- The sum of an appropriate subset: a sample whose parameter has reached `R` alone, else the first samples. -/
@[expose] def subsetSum (R : ℚ) (l : List (Sample n)) : Sample n := (l.find? (R ≤ ·.2)).getD (sumUpTo R l)

/-- `(g/d) z` for `d = gcd(z)` and `g = gcd(d, q)`. -/
@[expose] def normal {m : ℕ} (q : ℕ) (z : Fin m → ℤ) : Fin m → ℤ := fun j => z j / content z * (content z).gcd q

/-- The largest squared length. -/
@[expose] def longest (v : Fin n → QVec n) : ℚ := Finset.univ.fold max 0 fun i => P02.normSq (v i)

/-- The square of `ω_n = √n / 2`. -/
@[expose] def omegaSq (n : ℕ) : ℚ := n / 4

/-- The square of the unit of length in Theorem 3.8: for an LLL-reduced basis `B`, `η(Λ)` lies between `1` and `2^n`
units. -/
@[expose] noncomputable def unitSq (B : QMat n) : ℚ := n * gsMaxSq (cols B) / 4 ^ n

end

namespace Par

variable (P : Par)

/-- The number of columns after amplification. -/
abbrev M : ℕ := P.T * P.m

/-- Instances of SIS with `k` columns. -/
abbrev Mat (k : ℕ) : Type := Matrix (Fin P.n) (Fin k) (ZMod P.q)

/-- `z ∈ S` is a valid collision for `A` with `gcd(z) = d`. -/
@[expose] def Collides {k : ℕ} (A : P.Mat k) (z : Fin k → ℤ) : Prop :=
  (∑ j, z j ^ 2 ≤ P.b2 ∧ ∀ j, |z j| ≤ P.bi) ∧ z ≠ 0 ∧ A *ᵥ (fun j => (z j : ZMod P.q)) = 0 ∧ content z = P.d

instance {k} (A : P.Mat k) (z) : Decidable (P.Collides A z) := by unfold Collides; infer_instance

/-- The block `A_i` of `A`. -/
@[expose] def block (A : P.Mat P.M) (i : Fin P.T) : P.Mat P.m := of fun r j => A r (finProdFinEquiv (i, j))

/-- `(0, …, 0, z, 0, …, 0)` with `z` in the block `i`. -/
@[expose] def pad (i : Fin P.T) (z : Fin P.m → ℤ) : Fin P.M → ℤ := fun k => if k.divNat = i then z k.modNat else 0

/-- The instance whose entries `r` lists. -/
@[expose] def matrix (r : List ℕ) : P.Mat P.m := of fun i j => (r.getD (i * P.m + j) 0 : ℕ)

/-- `A + q' A'`, where `q' = q/d`, the columns of `A` are the coordinates of the samples modulo `q'`, and `r` lists the
entries of `A'`. -/
@[expose] noncomputable def lift (B : QMat P.n) (l : List (Sample P.n)) (r : List ℕ) : P.Mat P.M := of fun i j =>
  ((latCoef B (l.getD j (0, 0)).1 i % (P.q / P.d : ℕ) + (P.q / P.d : ℕ) * (r.getD (i * P.M + j) 0 : ℕ) : ℤ) : ZMod P.q)

/-- `y = ∑ z_i y_i / q` and `s² = ∑ z_i² s_i² / q²`. -/
@[expose] def result (l : List (Sample P.n)) (z : Fin P.M → ℤ) : Sample P.n :=
  ((P.q : ℚ)⁻¹ • ∑ j : Fin P.M, (z j : ℚ) • (l.getD j (0, 0)).1,
    (∑ j : Fin P.M, (z j : ℚ) ^ 2 * (l.getD j (0, 0)).2) / P.q ^ 2)

/-- The square of `√2 β_∞ η`. -/
@[expose] def lo (e : ℚ) : ℚ := 2 * P.bi ^ 2 * e

/-- The square of `√2 q β_∞ η`. -/
@[expose] def hi (e : ℚ) : ℚ := 2 * P.q ^ 2 * P.bi ^ 2 * e

/-- The square of `s_i = max {‖B̃_i‖ ω_n, √2 β_∞ η}`. -/
@[expose] def width (e : ℚ) (S : List (QVec P.n)) : ℚ := max (gsMaxSq S * omegaSq P.n) (P.lo e)

/-- The square of `R η` in Theorem 3.8, `R = max {√2 q, √2 β β_∞}`. -/
@[expose] def top (e : ℚ) : ℚ := max (2 * P.q ^ 2 : ℚ) (2 * P.b2 * P.bi ^ 2) * e

/-- The bound for the squared lengths in Theorem 3.8, at most the square of `(γ/2) η`. -/
@[expose] def len (e : ℚ) : ℚ := 40 * P.b2 * P.n * P.top e / P.q ^ 2

/-- The end of a phase: the basis `B_(i+1)` from `n` linearly independent vectors, or failure if
`‖B̃_(i+1)‖ ≤ ‖B̃_i‖/2` does not hold. The test is not printed: the proof has the inequality with overwhelming
probability, and the test bounds the number of phases in every run. -/
@[expose] noncomputable def next (B : QMat P.n) (S : List (QVec P.n)) :
    Option (List (QVec P.n)) → List (QVec P.n) ⊕ Option (Sample P.n)
  | none => .inr none
  | some U => if gsMaxSq (basisFrom (cols B) U) ≤ gsMaxSq S / 4 then .inl (basisFrom (cols B) U) else .inr none

/-- The number in the bound for the time of the program. -/
@[expose] def u : ℕ := (P.n + P.m + P.T + 2) ^ (P.c + 1)

/-- A bound for the number of draws in every run. -/
@[expose] def draws : ℕ := P.u ^ 57

/-- The precision of the draws. -/
@[expose] def prec : ℕ := P.n + 8 + P.draws.size

/-- A bound for the size of the members of `S`. -/
@[expose] def bd : ℕ := 3 * (P.m * P.m) + 1 + P.m * (2 * P.bi.size + 5)

/-- Uniform draws, the sampler of [GPV08, Theorem 4.1], and the oracle for SIS. -/
abbrev Sg : Interface := Draw.drawSig P.n ⊞ Common.askSig (P.Mat P.m) fun _ => Fin P.m → ℤ

end Par

/-! ## Procedures -/

variable (P : Par) (B : QMat P.n)

/-- A uniform element of `{0, …, a - 1}`. -/
@[expose] def uniform (a : ℕ) : Alg P.Sg ℕ := .ask (S := P.Sg) (.inl (.inl a))

/-- The sampling algorithm, on the basis `S` and the parameter `√s`. -/
@[expose] def gauss (S : List (QVec P.n)) (s : ℚ) : Alg P.Sg (QVec P.n) := .ask (S := P.Sg) (.inl (.inr (S, s, 0)))

/-- The oracle, with `(g/d) z` in place of its answer `z` (Lemma 3.6, «without loss of generality»). -/
@[expose] def collide (A : P.Mat P.m) : Alg P.Sg (Option (Fin P.m → ℤ)) := do
  let z : Option (Fin P.m → ℤ) ← .ask (S := P.Sg) (.inr A)
  .step [201369, 3, 6, 2] (z.map (normal P.q))

/-- Lemma 3.1, for collisions with `gcd(z) = d`: the blocks in turn, until a valid collision is returned. -/
@[expose] def amplify (A : P.Mat P.M) : Alg P.Sg (Option (Fin P.M → ℤ)) := do
  let r ← forEachUntil (List.finRange P.T) () fun i _ => do
    let z ← collide P (P.block A i)
    .step [201369, 3, 1, 1] ((z.filter (P.Collides (P.block A i) ·)).elim (.inl ()) fun z => .inr (P.pad i z))
  pure r.getRight?

/-- Lemma 3.6, on `M` samples. -/
@[expose] noncomputable def combine (l : List (Sample P.n)) : Alg P.Sg (Option (Sample P.n)) := do
  let r ← mapA (List.range (P.n * P.M)) fun _ => uniform P P.d
  let A ← .step [201369, 3, 6, 1] (P.lift B l r)
  let z ← amplify P A
  .step [201369, 3, 6, 3] (z.map (P.result l))

/-- Lemma 3.5, on `2 n²` samples; `R` stands for the square of `R η`. -/
@[expose] noncomputable def narrow (R : ℚ) (l : List (Sample P.n)) : Alg P.Sg (Option (Sample P.n)) := do
  let small ← .step [201369, 3, 5, 1] (l.filter (·.2 ≤ R / (P.n * omegaSq P.n)))
  if P.n ^ 2 ≤ small.length then
    let found ← .step [201369, 3, 5, 2] (independent (small.map (·.1)))
    found.elim (pure none) fun U => do
      let S ← .step [201369, 3, 5, 3] (basisFrom (cols B) U)
      let y ← gauss P S R
      .step [201369, 3, 5, 4] (some (y, R))
  else .step [201369, 3, 5, 5] (some (subsetSum R (l.filter (R / (P.n * omegaSq P.n) < ·.2))))

/-- The procedure `f` on `k` samples that `t` produces. -/
@[expose]
def via {α : Type} (t : Alg P.Sg (Option (Sample P.n))) (k : ℕ) (f : List (Sample P.n) → Alg P.Sg (Option α)) :
    Alg P.Sg (Option α) := do
  let r ← mapA (List.range k) fun _ => t
  (allSome r).elim (pure none) f

/-- Lemma 3.7, a sub-phase: the new samples, or (on the right) the end of the main procedure. -/
@[expose]
noncomputable def subphase (e : ℚ) (l : List (Sample P.n)) : Alg P.Sg (List (Sample P.n) ⊕ Option (Sample P.n)) := do
  let r ← mapA (l.chunks (l.length / P.M) P.M) (combine P B)
  .step [201369, 3, 7, 4]
    ((allSome r).elim (.inr none) fun l' => (l'.find? (·.2 ≤ P.hi e)).elim (.inl l') fun x => .inr (some x))

/-- Lemma 3.7, the phase with the basis `S = B_i`. -/
@[expose] noncomputable def phase (e : ℚ) (S : List (QVec P.n)) : Alg P.Sg (List (QVec P.n) ⊕ Option (Sample P.n)) := do
  let s ← .step [201369, 3, 7, 2] (P.width e S)
  if gsMaxSq S * omegaSq P.n ≤ P.hi e then
    let y ← gauss P S s
    .step [201369, 3, 7, 3] (.inr (some (y, s)))
  else
    let ys ← mapA (List.range (P.n ^ 2 * P.M ^ P.c)) fun _ => gauss P S s
    let r ← forEachUntil (List.range P.c) (ys.map (·, s)) fun _ => subphase P B e
    r.elim (fun l => do
      let found ← .step [201369, 3, 7, 5] (independent (l.map (·.1)))
      .step [201369, 3, 7, 6] (P.next B S found)) fun x => pure (.inr x)

/-- Lemma 3.7, the main procedure. -/
@[expose] noncomputable def phases (e : ℚ) : Alg P.Sg (Option (Sample P.n)) := loop (phase P B e) (cols B)

/-- Lemma 3.5, then Lemma 3.6, on the samples that `t` produces. -/
@[expose]
noncomputable def narrowCombine (t : Alg P.Sg (Option (Sample P.n))) (R : ℚ) : Alg P.Sg (Option (Sample P.n)) :=
  via P (via P t (2 * P.n ^ 2) (narrow P B R)) P.M (combine P B)

/-- Lemma 3.7, for a basis with `‖B̃‖ ≤ 2^n η` («without loss of generality»: `reduce` is applied first). -/
@[expose] noncomputable def short (e : ℚ) : Alg P.Sg (Option (Sample P.n)) := narrowCombine P B (phases P B e) (P.hi e)

/-- Theorem 3.8: the procedure for a hypothesized upper bound. -/
@[expose] noncomputable def find (e : ℚ) : Alg P.Sg (Option (List (QVec P.n))) := do
  let r ← mapA (List.range (3 * P.n ^ 2)) fun _ => narrowCombine P B (short P B e) (P.top e)
  .step [201369, 3, 8, 2] (independent (((r.filterMap id).map (·.1)).filter (P02.normSq · ≤ P.len e)))

/-- Theorem 3.8, for an LLL-reduced basis: the upper bounds `η_i = 2^i` units, `i = 1, …, n`. -/
@[expose] noncomputable def guesses : Alg P.Sg (Option (Fin P.n → QVec P.n)) := do
  let unit ← .step [201369, 3, 8, 0] (unitSq B)
  let r ← mapA (List.range' 1 P.n) fun i => do
    let e ← .step [201369, 3, 8, 1] (4 ^ i * unit)
    find P B e
  .step [201369, 3, 8, 3] ((r.findSome? id).map toFn)

/-- The LLL algorithm, which the proofs of Lemma 3.7 and Theorem 3.8 apply first. -/
@[expose] noncomputable def reduce {S : Interface} {n : ℕ} (B : QMat n) : Alg S (QMat n) := do
  let U ← lllText (gramL (cols B))
  .step [201369, 3, 7, 1] (ofCols (P02.combine (cols B) U))

/-- NOT PRINTED. The proof of Lemma 3.6 fixes a divisor `d` that depends on the oracle. The candidates for it: the
values `gcd(z)` of the valid collisions `z` that the oracle returns on `T` uniform instances. -/
@[expose] def divisors : Alg P.Sg (List ℕ) := do
  let r ← mapA (List.range P.T) fun _ => do
    let entries ← mapA (List.range (P.n * P.m)) fun _ => uniform P P.q
    let A ← .step [201369, 3, 6, 4] (P.matrix entries)
    let z ← collide P A
    .step [201369, 3, 6, 5] ((z.filter fun z => Par.Collides { P with d := content z } A z).map content)
  .step [201369, 3, 6, 6] (r.filterMap id).dedup

/-- The sampling algorithm of [GPV08, Theorem 4.1]: SampleD over SampleZ, with random bits. -/
@[expose] noncomputable def sampleD [Draw.Reals] {n : ℕ} (S : List (QVec n)) (s : ℚ) (c : QVec n) (p : ℕ) :
    Alg coinSig (QVec n) :=
  let k := S.length
  Draw.prepared S s c fun t g => do
    let z ← Klein.pass (Klein.drawAt (Draw.integer · · (Draw.hOf k p) (Draw.repsOf k p) (Draw.placesOf k p)) g t)
    .step [200801, 4, 2, 2] (c + (fun i => (z i : ℚ)) ᵥ* rowsOf S)

/-- The draws with random bits. -/
@[expose]
noncomputable def draw [Draw.Reals] {n : ℕ} (p : ℕ) :
    ∀ q : (Draw.drawSig n).Query, Alg coinSig ((Draw.drawSig n).Answer q)
  | .inl a => Draw.unif a p
  | .inr q => sampleD q.1 q.2.1 q.2.2 p

/-- The calls of the procedures: draws with random bits, and queries. -/
@[expose] noncomputable def withBits [Draw.Reals] :
    ∀ q : P.Sg.Query, Alg (Common.Ask (P.Mat P.m) fun _ => Fin P.m → ℤ) (P.Sg.Answer q)
  | .inl q => (draw P.prec q).inl
  | .inr A => Common.query A

/-- After the LLL algorithm, the rest of the reduction is run for each candidate for the divisor of Lemma 3.6, and the
output with the shortest longest vector is kept (not printed). -/
@[expose] noncomputable def everyDivisor [Draw.Reals] :
    Alg (Common.Ask (P.Mat P.m) fun _ => Fin P.m → ℤ) (Option (Fin P.n → QVec P.n)) := do
  let B' ← reduce B
  let D ← (divisors P).subst (withBits P)
  let r ← mapA D fun d => (guesses { P with d := d } B').subst (withBits { P with d := d })
  .step [201369, 3, 8, 4] ((r.filterMap id).argmin longest)

end QL.MP13
