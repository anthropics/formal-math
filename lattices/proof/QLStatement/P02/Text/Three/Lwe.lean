/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Inside
public import QLStatement.Base.Routines.Prime
public import QLStatement.P02.PartThree
public import QLStatement.P02.Text.Three.Algorithms

/-! TRUSTED. Paper 2, Part 3: the algorithms of Theorems C and 18.1, Corollary 18.2, Propositions 22.2 and 23.1 and of
the remark after Problem 23.2, and the clause which says that programs follow one of them. -/

public section

namespace QL.P02

open Alg Common End Matrix Real Submodule

variable {n r k m q p : ℕ} {γ : Type}

/-! ## The numbers -/

/-- The error bound `ε₁ = 2^(-n) / (c n^k)`. -/
@[expose] def failure (c k n : ℕ) : ℚ := 2⁻¹ ^ n / (c * n ^ k)

/-- `ε₁ = 4^(-n) / (9 n⁴)` -/
@[expose] def gapFailure (n : ℕ) : ℚ := 4⁻¹ ^ n / (9 * n ^ 4)

/-- The numbers and the comparison that the proofs leave open. -/
class Picks : Type where
  /-- `ε̃` -/
  eps : Lwe → ℕ → ℚ
  /-- `ϱ`, for `ε̃` and `d` -/
  rho : ℚ → ℚ → ℚ
  /-- `d`, for `ε̃` and `s` -/
  scale : ℚ → ℚ → ℚ
  /-- the number of further samples in Lemma 20.3, for `δ` -/
  count : ℚ → ℕ
  /-- the comparison in Lemma 20.3 -/
  test {k N q p' : ℕ} (α : ℚ) : Query k N q p' → (Fin k → ZMod q) → Bool
  /-- `α` in the proof of Corollary 18.2, for `m` and `γ'` -/
  alpha : ℕ → ℚ → ℚ

/-- The windows; `c` is the constant in the definition of `ε`. Those for `ϱ` and `d` are needed for small `ε̃` only. -/
structure Picks.Allowed [Picks] (c : ℕ) : Prop where
  eps (I : Lwe) (n) : I.Numbers n → (Picks.eps I n : ℝ) ∈ Set.Icc (I.eps c n) (1.5 * I.eps c n)
  rho (ε d : ℚ) : 0 < ε → ε ≤ 1 / 12 → 0 < d →
    (Picks.rho ε d : ℝ) ∈ Set.Icc (2 * (integerSmoothing ε * d)) (3 * (integerSmoothing ε * d))
  scale (ε s : ℚ) : 0 < ε → ε ≤ 1 / 12 → 0 < s → integerSmoothing ε * Picks.scale ε s ∈ Set.Icc (s : ℝ) (2 * s)
  count (δ : ℚ) : 0 < δ → δ ≤ 1 → (Picks.count δ : ℝ) ∈ Set.Icc (solverC * log (2 / δ)) (2 * (solverC * log (2 / δ)))
  test {k N q p' : ℕ} [NeZero q] (α : ℚ) : ChangeCos α (Picks.test (k := k) (N := N) (q := q) (p' := p') α)
  alpha (m : ℕ) (γ : ℚ) : 50 ≤ m → 1 ≤ γ → Picks.alpha m γ * (1.5 * γ * √m) ∈ Set.Icc (0.99 : ℝ) 1

/-- `⌊√(12.25 γ² m³)⌋` -/
@[expose] def primeBase (m : ℕ) (γ : ℚ) : ℕ := Nat.sqrt ⌊12.25 * γ ^ 2 * m ^ 3⌋₊

/-- `⌈3.5 γ m^(3/2)⌉` -/
@[expose] def primeLow (m : ℕ) (γ : ℚ) : ℕ :=
  if 12.25 * γ ^ 2 * m ^ 3 ≤ primeBase m γ ^ 2 then primeBase m γ else primeBase m γ + 1

/-- `⌊7 γ m^(3/2)⌋` -/
@[expose] def primeHigh (m : ℕ) (γ : ℚ) : ℕ := primeBase m (2 * γ)

/-- The search for the prime `q`: almost uniform integers of the interval are tested by [AKS04]. -/
@[expose] noncomputable def pickPrime (n m : ℕ) (γ : ℚ) : Alg coinSig (Option ℕ) :=
  tries (4 * n * m) (AKS.primeTry [18, 2, 1] (Draw.unif (primeHigh m γ + 1 - primeLow m γ) m) (primeLow m γ))

/-! ## The algorithms that call the subroutine Sub -/

/-- Theorem C: the algorithm of Corollary 4.6. -/
@[expose] noncomputable def scalesOn (B : RatMatrix n n) : Alg (subSig n) (Option (Fin n → QVec n)) :=
  (scales (τ := .upward) (cols B)).bind fun v => .pure (some (toFn v))

/-- Theorem 18.1: the basis that DilateReduce returns, and linearly independent vectors of the list. -/
@[expose] noncomputable def sides (B : RatMatrix n n) (d : ℚ) :
    Alg (subSig n) (Option (List (QVec n) × List (QVec n))) :=
  (cut (τ := .upward) (cols B) d).bind fun o => .step [18, 1, 1] (o.map fun y => (y.2.1, pickBasis y.2.2))

/-- Proposition 23.1 (a). -/
@[expose] noncomputable def oneCut (B : RatMatrix n n) (d : ℚ) : Alg (subSig n) (Option (List (QVec n))) :=
  (cut (τ := .upward) (cols B) d).bind fun o => .pure (o.map (·.2.1))

/-- Proposition 23.1 (b): the numbers `d/2` with the bases of the lattices `L^(d)`. -/
@[expose] noncomputable def allCuts (B : List (QVec n)) : Alg (subSig n) (List (ℚ × List (QVec n))) :=
  (compute (lllList B)).bind fun B => mapA (scaleList B) fun d => (cut (τ := .upward) B d).bind fun o =>
    .step [23, 1, 2] (d / 2, o.elim [] (·.2.1))

variable [Picks]

/-- The input of the algorithm of Proposition 22.2 in a call. -/
abbrev Par.call (P : Par) (x : List (QVec n) × ℚ) : Job n := P.job x.1 (Picks.rho P.ε x.2)

/-- The numbers for a distinguisher. -/
abbrev End.Lwe.forTest (I : Lwe) (n : ℕ) (ε₁ : ℚ) : Par := ⟨I.k, I.m, I.q, I.p, I.α, I.δ, Picks.eps I n, ε₁⟩

/-- The numbers for the distinguisher that Lemma 20.3 obtains from a solver. -/
abbrev End.Lwe.forSolver (I : Lwe) (n : ℕ) (ε₁ : ℚ) : Par := ⟨I.k, I.m + Picks.count I.δ, I.q,
  digitsOf (10 ^ 6) (I.m + Picks.count I.δ) I.α I.p, I.α, 0.8 * I.δ, Picks.eps I n, ε₁⟩

/-- The numbers of the distinguisher of Lemma 23.3. -/
abbrev gapInput (n m q : ℕ) [NeZero q] (γ : ℚ) : Lwe :=
  ⟨false, n, m, q, Nat.clog 2 ⌈200 * m / Picks.alpha m γ⌉₊, Picks.alpha m γ, 1 / 4⟩

variable [Rounding]

/-- Coins are coins, and a run of the test is a query; the quantum step is not called. -/
@[expose] def viaAsk :
    ∀ x : (finSig n k m q p r).Query, Alg (Ask (Query k m q p) fun _ => Bool) ((finSig n k m q p r).Answer x)
  | .inl (.inl j) => Common.toss j
  | .inl (.inr y) => (query y).bind fun o => .pure (o == some true)
  | .inr _ => .stuck

/-- Proposition 23.1: the calls are answered by the changed subroutine. -/
@[expose] noncomputable def Par.classical [Minimal] (P : Par) (t : Alg (subSig n) γ) :
    Alg (Ask (Query P.k P.m P.q P.p) fun _ => Bool) γ :=
  t.subst fun x => (P.call x).classical.subst viaAsk

variable [Means] [Prep.Series] [Turns] [Draw.Reals] [Minimal]

/-- The calls are answered by the algorithm of Proposition 22.2; the given circuit is the test. -/
@[expose] def Par.subP (P : Par) (t : Alg (subSig n) γ) : Printed γ := fun a _ 𝓢 =>
  Printed.calling t (fun x => (P.call x).shortP (runTest a)) 𝓢

/-- The same for a distinguisher or a solver; the distinguisher of Lemma 20.3 is written down first. -/
@[expose] def End.Lwe.subP (I : Lwe) (ε₁ : ℚ) (t : Alg (subSig n) γ) : Printed γ :=
  if I.solver then ((I.forSolver n ε₁).subP t).afterChain [20, 3, 0] 1
    (testOf fun a (y : Query I.k (I.m + Picks.count I.δ) I.q (I.forSolver n ε₁).p) =>
      runSolver a I.p (Picks.test I.α) y)
  else (I.forTest n ε₁).subP t

/-- Corollary 18.2: a prime is chosen, the distinguisher of Lemma 23.3 is written down, and Theorem C is applied to
it. -/
@[expose] def gapP (m : ℕ) (γ : ℚ) (B : RatMatrix n n) : Printed (Option (Fin n → QVec n)) :=
  let S : Interface := ⟨ℕ, fun _ => Option (Fin n → QVec n)⟩
  .calling (S := coinSig ⊞ S) ((pickPrime n m γ).inl.bind (·.elim (.pure none) fun q => (ask (S := S) q).inr))
    (Sum.rec .toss fun q _ _ 𝓢 s => ∃ _ : NeZero q,
      (((gapInput n m q γ).forTest n (gapFailure n)).subP (scalesOn B)).afterChain [23, 3, 0] 1 (testOf
        fun a (y : Query n m q (gapInput n m q γ).p) => runTest a (gapBasis γ y, 0.98 / γ)) 𝓢 s)

/-- Proposition 22.2. -/
@[expose]
def shortOn (I : Lwe) (B : RatMatrix n r) (ε ε₁ ϱ : ℚ) : Printed (Option ((Fin r → QVec n) ⊕ QVec n)) := fun a _ 𝓢 =>
  ((Par.job ⟨I.k, I.m, I.q, I.p, I.α, I.δ, ε, ε₁⟩ (cols B) ϱ).shortP (runTest a)).within
    (fun t => t.bind fun o => .pure (o.map (Sum.map (fun U i => U.getD i 0) id))) 𝓢

/-- The procedure of Corollary 19.7 for the rank `r` in place of `n` and `i`, with `108 r` runs: enough for `C = 54`,
`ε = 2^(-r-1)` and `r ≥ 16`. -/
@[expose] noncomputable def shortFrom (B : List (QVec n)) (s : ℚ) : Alg (onceSig B.length) (List (QVec n)) :=
  keepShort ((ask (S := onceSig B.length) ()).bind fun y => .pure (xptQ B y)) (2 * B.length / s ^ 2) B.length
    (108 * B.length)

/-- The remark after Problem 23.2: the decoder that runs the given circuit is written down, and the procedure of
Corollary 19.7 is applied to it. -/
@[expose] def fromP (B : RatMatrix n r) (s : ℚ) (l : ℕ) : Printed (Option (Fin r → QVec n)) := fun a _ 𝓢 =>
  let X := cols B
  ((Printed.calling (shortFrom X s) fun _ => qsampleP X X.length l (s ^ 2) (2 / s ^ 2)).afterChain [23, 2, 0] 1
    (decoderOf 1 fun c : Coset X.length l => (runCircuit a reading c).bind fun y => .pure (y.getD 0))).within
    (fun t => t.bind fun U => .pure (some fun j => U.getD j 0)) 𝓢

end QL.P02

/-! ## The clause -/

namespace QL.P02.End

open Common

variable (G : Type) [Gates G] [Gates.Matrices G] [Enc G]

/-- The circuits for the rotations and phase shifts over the fixed set of gates and over the gates of the machine. -/
class TurnsOver : Type where
  (gates machine : Turns)

variable {G} in
/-- The programs of the three forms follow the algorithm `A`. The templates over `G` carry it out exactly; the first
program, which does not read `C`, does so for every circuit with as many input and output qubits. On the machine the
gates of `C` are replaced by words within `ε`. The number `u` only bounds the time; it is not told. -/
@[expose]
def _root_.QL.Common.QProg.Obeys [T : TurnsOver] {α β : Type} [Enc α] [Enc β] (P : QProg) (ε : ℝ)
    (C : QuantumCircuit G) (u : ℕ) (x : α) (A : Turns → Printed (Option β)) : Prop :=
  P.Untold ∧ (∀ D : QuantumCircuit G, D.WellFormed → D.inputQubits = C.inputQubits → D.outputQubits = C.outputQubits →
      P.calls.alg.Follows D u (x, unary C.inputQubits, unary C.outputQubits) (A T.gates) G) ∧
    P.given.FollowsOver ε C u (x, C) (A T.machine) ∧
    P.device.OnCopies (a := C.inputQubits) (o := C.outputQubits) C.otherQubits (C.gates.map .gate) u (x, C)
      (·.Follows · (A T.gates))

end QL.P02.End
