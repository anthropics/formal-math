/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Untold
public import QLStatement.P02.Text.Two
public import QLStatement.Base.Tie.Run.NonAdaptive

/-! TRUSTED. Paper 2, Part 2: random bits (Appendix A.3), the algorithms of Proposition 16.1, Corollaries 16.4, 16.6,
Theorems 17.2 and B; non-adaptive queries. -/

public section

namespace QL.P02.Rand

open Matrix End Alg Common

variable {n : ℕ}

/-! ## Random bits -/

/-- A uniform bit. -/
@[expose] def coin : Alg coinSig Bool := (Draw.flips 1).bind fun ω => .pure (ω 0)

/-- Uniform bits until the first `0`: the number `l` of bits equal to `1`; aborted if `l > k`. -/
@[expose] def ones (k : ℕ) : Alg coinSig (Option ℕ) :=
  loop (fun l => (Alg.step [101, 3, 1] l).bind fun l => if k < l then .pure (.inr none) else
    coin.bind fun b => .pure (if b then .inl (l + 1) else .inr (some l))) 0

/-- The probability of acceptance `2^(2l) d^(-j)`. -/
@[expose] def accept (j l d : ℕ) : ℚ := 2 ^ (2 * l) / d ^ j

/-- One iteration of the rejection sampling of `d` with probability proportional to `d^(-j)`. -/
@[expose] def zetaTry (j p : ℕ) : Alg coinSig (Option ℕ) :=
  (ones (2 * p)).andThen fun l => (Draw.bits l).bind fun x => (Alg.step [101, 3, 2] (2 ^ l + x)).bind fun d =>
    (Draw.bern (accept j l d) (2 * p)).bind fun keep => .step [101, 3, 3] (if keep then some d else none)

/-- P02 Appendix A.3, second item: at most `2p` iterations; `1` if none accepts. -/
@[expose] def zeta (j p : ℕ) : Alg coinSig ℕ := (tries (2 * p) (zetaTry j p)).bind fun o => .pure (o.getD 1)

/-- `d_2, …, d_n` -/
@[expose] def zetas (n p : ℕ) : Alg coinSig (Fin n → ℕ) :=
  tab fun i : Fin n => if i.1 = 0 then .pure 1 else zeta (i + 1) p

/-- A matrix in Hermite normal form with a given diagonal. -/
@[expose] def drawHnf (p : ℕ) (d : Fin n → ℕ) : Alg coinSig (IMat n) :=
  (tab fun x : Fin n × Fin n => if x.1 < x.2 then Draw.unif (d x.1) p else .pure (if x.1 = x.2 then d x.1 else 0)).bind
    fun f => .pure (of fun i j => f (i, j))

variable [Draw.Reals] [Logs]

/-- Independent columns from discrete Gaussians: `n` samples, each by the algorithm of Lemma A.2 (a). What depends only
on the basis and the width is computed once: the Gram matrix, the dual basis `D`, the numbers `s_i²` and `μ_ji`.
The marks are those of Base/Routines/Draw; `[200801, 4, 2, 6]` is `D`. -/
@[expose] noncomputable def drawCols (p : ℕ) (B : QMat n) (sq : ℚ) (C : QMat n) : Alg coinSig (QMat n) := do
  let G ← .step [200801, 4, 2, 4] (gramL (cols B))
  let D ← .step [200801, 4, 2, 6] ((rowsOf (cols B))ᵀ * G⁻¹)ᵀ
  let g ← .step [200801, 4, 2, 3] (Klein.ortho G sq)
  let f ← tab fun j : Fin n => (Alg.step [200801, 4, 2, 5] (D *ᵥ -C.col j)).bind fun t =>
    (Draw.kleinOn (cols B) t p g (-C.col j)).bind fun y => .pure (y + C.col j)
  .pure (of fun i j => f j i)

/-- A rational number within `2^(-p)` of `ω(τ)`, for `τ > 0`. -/
@[expose] noncomputable def tentQ (τ : ℚ) (p : ℕ) : ℚ := app _ (h := Logs.omega τ) p

/-- P02 Appendix A.3, first item: the samplers with random bits. -/
@[expose] noncomputable def coinDraws (S : Interface) (n p : ℕ) : Draws (Alg (coinSig ⊞ S)) n where
  step := .step
  reduce B := (reduceText B).inl
  orth G L := (orthText G L).inl
  bit := coin.inl
  bits k := (Draw.bits k).inl
  cols B sq C := (drawCols p B sq C).inl
  zetas := (zetas n p).inl
  unif a := (Draw.unif a p).inl
  bern θ := (Draw.bern θ p).inl
  bernW τ := (Draw.bern (tentQ τ (p + 1)) (p + 1)).inl
  hnf d := (drawHnf p d).inl

/-! ## Proposition 16.1 -/

/-- Runs of Algorithm 16.2 on `(B, σ)`; the answer is `w̄` if `ψ = 1`. -/
@[expose, reducible] def runSig (n : ℕ) : Interface := ⟨QMat n × ℚ, fun _ => Option (QVec n)⟩

/-- A number `σ₀ ∈ [1, 2] · 150 √n max ‖b_i‖`. -/
@[expose] def sigmaTop (B : List (QVec n)) : ℚ := 150 * 2 ^ Int.clog 4 (n * maxNormSq B)

open Classical in
/-- The vector of a run is appended if its norm is at most `ρ` and it is not in the span of the list. -/
@[expose] noncomputable def extend (ρ : ℚ) (l : List (QVec n)) (o : Option (QVec n)) : List (QVec n) :=
  l ++ (o.filter fun u => normSq u ≤ ρ ^ 2 ∧ u ∉ listSpan ℚ l).toList

/-- The list that is returned. -/
@[expose] def pick (B : List (QVec n)) (ls : List (List (QVec n))) : List (QVec n) :=
  ((ls.filter (·.length = n)).argmin maxNormSq).getD B

/-- The number `⌈C n / δ⌉` of runs, with `C = 400`. -/
@[expose] def runs (n : ℕ) (δ : ℚ) : ℕ := ⌈400 * n / δ⌉₊

/-- `J` runs on `(B, σ)`, and the list that is formed from their outputs. -/
@[expose] noncomputable def phase (J : ℕ) (g : ℚ) (B : QMat n) (σ : ℚ) : Alg (runSig n) (List (QVec n)) :=
  forEach (List.replicate J ()) [] fun _ l => do
    let w ← .ask (S := runSig n) (B, σ)
    .step [16, 1, 3] (extend (2 * g * σ) l w)

/-- P02 Proposition 16.1: the algorithm in the proof, for a reduced basis `B`, with `J` runs for each `j`. -/
@[expose] noncomputable def sivpRuns (J : ℕ) (g : ℚ) (B : QMat n) : Alg (runSig n) (List (QVec n)) := do
  let σ₀ ← .step [16, 1, 1] (sigmaTop (cols B))
  let lists ← collect (n + 1) fun j => do
    let σ ← .step [16, 1, 2] (σ₀ / 2 ^ j)
    phase J g B σ
  .step [16, 1, 4] (pick (cols B) lists)

/-- One run of Algorithm 16.2 with random bits, for `p = 2n` in Appendix A.3; the output is `w̄` if `ψ = 1`. -/
@[expose] noncomputable def runPm {S : Interface} (ask : IMat n → Alg (coinSig ⊞ S) (Option (QVec n × Bool))) (g : ℚ)
    (q : QMat n × ℚ) :
    Alg (coinSig ⊞ S) (Option (QVec n)) := (probePm (coinDraws S n (2 * n)) ask g q.1 q.2).bind fun r => .pure r.2

/-- The algorithm of Proposition 16.1, with random bits. -/
@[expose] noncomputable def sivp {S : Interface} (ask : IMat n → Alg (coinSig ⊞ S) (Option (QVec n × Bool))) (g δ : ℚ)
    (B : QMat n) : Alg (coinSig ⊞ S) (List (QVec n)) := do
  let B' ← (reduceText B).inl
  (sivpRuns (runs n δ) g B').subst (S := runSig n) (runPm ask g)

/-! ## Theorem 17.2 -/

/-- The number `p = O(n)` of Appendix A.3 for Algorithm 17.3. -/
@[expose] def precision (n : ℕ) : ℕ := 4 * n

/-- A number `P ∈ [1, 2] · 16 √n g_*`. -/
@[expose] def parP (n : ℕ) (g' : ℚ) : ℚ := 16 * (n.sqrt + 1 : ℕ) * g'

/-- A number `η̂ ∈ [1, 2] · η_ε(ℤ)` for `ε = (δ/n)^C`, `C = 2^18`. -/
@[expose] def parEta (n : ℕ) (δ : ℚ) : ℚ := (2 ^ 17 * Nat.clog 2 ⌈n / δ⌉₊).sqrt

variable [Reals]

/-- P02 Theorem 17.2, the algorithm: trials if `1 ≤ g g_* ≤ 2^n`, else an LLL-reduced basis. -/
@[expose] noncomputable
    def pairs {S : Interface} (ask : IMat n → Alg (coinSig ⊞ S) (Option (QVec n × (Fin n → QVec n))))
    (g g' δ : ℚ) (B : QMat n) : Alg (coinSig ⊞ S) (List (QVec n)) := do
  let outside ← .step [17, 2, 1] (decide (g * g' < 1 ∨ 2 ^ n < g * g'))
  if outside then (reduceText B).inl.bind fun B' => .pure (cols B') else do
    let P ← .step [17, 2, 2] (parP n g')
    let η ← .step [17, 2, 3] (parEta n δ)
    (fromTrials (2 * g) P (6 / 100 * δ) (2 * (800 * n ^ 2)) η (cols B)).subst (S := trialSig n) fun q =>
      pairTrialQ (coinDraws S n (precision n)) ask g g' P η (precision n) q.1 q.2

/-! ## The reductions; the mark `[12, i, ·]` belongs to the algorithm of part `i` of Theorem B -/

/-- Coins and an oracle on matrices with answers in `β`. -/
abbrev AskM (n : ℕ) (β : Type) : Interface := Ask (QMat n) fun _ => β

/-- The query `H`. -/
@[expose] def direct {β : Type} (H : IMat n) : Alg (AskM n β) (Option β) := query (ratM H)

/-- The output as a family of `n` vectors. -/
@[expose] def finish {S : Interface} (t : Alg S (List (QVec n))) : Alg S (Option (Fin n → QVec n)) :=
  t.bind fun v => .pure (some (toFn v))

/-- The first vector. -/
@[expose] def first (v : Fin n → QVec n) : QVec n := (List.ofFn v).headD 0

/-- A number between `11 √n γ` and `12 √n γ`, if `n ≥ 121`. -/
@[expose] def parG (n : ℕ) (γ : ℚ) : ℚ := 11 * (n.sqrt + 1 : ℕ) * γ

/-- P02 Proposition 16.1, with the given oracle. -/
@[expose] noncomputable def sivpText (g δ : ℚ) (B : QMat n) : Alg (AskM n (QVec n × Bool)) (Option (Fin n → QVec n)) :=
  finish (sivp direct g δ B)

/-- P02 Corollary 16.4: the oracle in the proof. -/
@[expose] def selfAsk (H : IMat n) : Alg (AskM n (Fin n → QVec n)) (Option (QVec n × Bool)) :=
  (direct H).bind fun a => .step [16, 4, 2] (a.map fun v => (first v, false))

/-- P02 Corollary 16.4: the algorithm. -/
@[expose] noncomputable def selfText (γ δ : ℚ) (B : QMat n) : Alg (AskM n (Fin n → QVec n)) (Option (Fin n → QVec n)) :=
  (Alg.step [16, 4, 1] (parG n γ)).bind fun g => finish (sivp selfAsk g (δ / 2) B)

/-- P02 Corollary 16.6: the oracle in the proof. -/
@[expose] def haarAsk (H : IMat n) : Alg (AskM n (QVec n × Bool)) (Option (QVec n × Bool)) :=
  (query ((dilation n : ℚ)⁻¹ • ratM H)).bind fun a =>
    .step [16, 6, 1] (a.map fun u => (if u.2 then (dilation n : ℚ)⁻¹ • u.1 else (dilation n : ℚ) • u.1, u.2))

/-- P02 Corollary 16.6: the algorithm. -/
@[expose] noncomputable def haarText (g δ : ℚ) (B : QMat n) : Alg (AskM n (QVec n × Bool)) (Option (Fin n → QVec n)) :=
  finish (sivp haarAsk g (δ / 2) B)

/-- P02 Theorem 17.2, with the given oracle. -/
@[expose] noncomputable def pairsText (g g' δ : ℚ) (B : QMat n) :
    Alg (AskM n (QVec n × (Fin n → QVec n))) (Option (Fin n → QVec n)) :=
  finish (pairs direct g g' δ B)

/-- P02 Theorem B (b): the oracle in the proof (Section 17.2). -/
@[expose] noncomputable def sameAsk (H : IMat n) : Alg (AskM n (Fin n → QVec n)) (Option (QVec n × (Fin n → QVec n))) :=
  (direct H).bind fun a => (query (ratM H)⁻¹ᵀ).bind fun a' =>
    .step [12, 2, 2] (a.bind fun v => a'.map fun w => (first v, w))

/-- P02 Theorem B (b): the algorithm. -/
@[expose] noncomputable def sameText (γ : ℚ) (B : QMat n) : Alg (AskM n (Fin n → QVec n)) (Option (Fin n → QVec n)) :=
  (Alg.step [12, 2, 1] (parG n γ)).bind fun g => finish (pairs sameAsk g g (2 / 5) B)

/-- An oracle for `HSVP_g`, regarded as an oracle for `HSVP^±_g`: so the proof of Theorem B (c) runs the algorithm of
part (a). -/
@[expose] def primalAsk (H : IMat n) : Alg (AskM n (QVec n)) (Option (QVec n × Bool)) :=
  (direct H).bind fun a => .step [12, 1, 1] (a.map (·, false))

/-- Theorem B (a) with an oracle for `HSVP_g`. -/
@[expose] noncomputable def primalText (g δ : ℚ) (B : QMat n) : Alg (AskM n (QVec n)) (Option (Fin n → QVec n)) :=
  finish (sivp primalAsk g δ B)

/-- P02 Theorem B (c): the oracle in the proof (Section 17.2). -/
@[expose]
noncomputable def hsvpAsk (g δ : ℚ) (H : IMat n) : Alg (AskM n (QVec n)) (Option (QVec n × (Fin n → QVec n))) :=
  (direct H).bind fun a => (sivp primalAsk g δ (ratM H)⁻¹ᵀ).bind fun v => .step [12, 3, 2] (a.map (·, toFn v))

/-- Theorem B (c); `g_* = C n g` with `C = 600 · 11`. -/
@[expose] noncomputable def hsvpText (g δ : ℚ) (B : QMat n) : Alg (AskM n (QVec n)) (Option (Fin n → QVec n)) :=
  (Alg.step [12, 3, 1] (6600 * n * g)).bind fun g' => finish (pairs (hsvpAsk g δ) g g' (δ / 2) B)

/-- The size up to which answers are read: a bound for the solutions in the lattice and in its dual (Section 1.1). -/
@[expose] noncomputable def ansBd (k : ℕ) (B : QMat n) : ℕ := solBd k B + solBd k B⁻¹ᵀ + 4

/-- Given `a` and a basis, `P` runs in time polynomial in their length and in `u`, which it does not use, for every
oracle (Appendix A.3); in the dimensions for which the algorithms are printed, it executes `t`. -/
@[expose] def Follows {α β γ : Type} [Enc α] [Enc β] [Enc γ] (P : PolyOracleProgram) (u : ℕ) (a : α) (k : ℕ)
    (t : QMat n → Alg (AskM n β) (Option γ)) : Prop :=
  P.Untold ∧ ∀ B, Common.HasIndependentColumns B → P.Halts u (a, B) ∧ (nZero ≤ n → P.Executes u (a, B) (ansBd k) (t B))

end QL.P02.Rand
