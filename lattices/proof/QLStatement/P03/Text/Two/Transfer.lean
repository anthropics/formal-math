/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Elimination
public import QLStatement.Base.Tie.Run.Trace
public import QLStatement.P02.Text.One
public import QLStatement.P03.Transference

/-! TRUSTED. Paper 3, Section 15, Proposition 16.4 and Appendix B.1: approximate square roots, lattices that are not of
full rank, the algorithm Descent, overlattices. In the marks, Appendix B counts as Section 23. -/

public section

namespace QL.P03

open P02 Matrix
open QL.Common (Ask query)

variable {n r : ℕ} {S : Interface}

/-! ## Lemma B.1 and Remark 15.3 -/

/-- The proof of P03 Lemma B.1. -/
@[expose] def cholText (G : QMat r) (j : ℕ) : Alg S (QMat r) := do
  let (M₀, Δ) ← .ldl [23, 1, 1] G
  .step [23, 1, 2] (diagonal (fun i => sqrtBelow j (Δ i)) * M₀)

/-- The vector with the same coefficients in the basis `B` as `v` has in the basis `M`. -/
@[expose]
noncomputable def back (B : List (QVec n)) (M : QMat B.length) (v : QVec B.length) : QVec n := (M⁻¹ *ᵥ v) ᵥ* rowsOf B

/-- The vector with the coefficients in the dual basis of `B` that `y` has in the dual basis of `M`. -/
@[expose] noncomputable def backDual (B : List (QVec n)) (M : QMat B.length) (y : QVec B.length) : QVec n :=
  Common.dualOf (rowsOf B)ᵀ *ᵥ (Mᵀ *ᵥ y)

/-- What an algorithm as in Definition 15.2 returns for a lattice in `ℚ^n`. -/
abbrev TransOut (n : ℕ) : Type := List (QVec n) ⊕ QVec n

/-- An output of one of the two kinds for the lattice with the basis `B`, with norm bounds `b`, `b'`. -/
@[expose] def IsOut (B : List (QVec n)) (b b' : ℝ) : TransOut n → Prop :=
  Sum.elim (fun v => IsFull (latL B) (fam v) ∧ ∀ x ∈ v, ‖toSpace x‖ ≤ b) fun y =>
    toSpace y ∈ Euclid.dual (latL B) ∧ y ≠ 0 ∧ ‖toSpace y‖ ≤ b'

/-- The procedure of Remark 15.3, with `2^(-j)` for `2^(-7)`. -/
@[expose]
noncomputable def transVia (j : ℕ) (B : List (QVec n)) (T : ℚ) : Alg (Ask TransQ TransA) (Option (TransOut n)) := do
  let M ← cholText (gramL B) j
  let o ← query (O := TransA) ⟨B.length, M, T⟩
  .step [15, 3, 1] (o.map (Sum.map (fun v => List.ofFn fun i => back B M (v i)) (backDual B M)))

/-! ## Algorithm 15.4 -/

/-- An output other than `⊥`: vectors, or a round `i`, a basis and a dual vector. -/
abbrev DescOut (n : ℕ) : Type := List (QVec n) ⊕ ℕ × List (QVec n) × QVec n

/-- The state of the loop: `a - a₀`, the basis `B`, and the vectors of the last output of `R`. -/
abbrev DescState (n : ℕ) : Type := ℕ × List (QVec n) × List (QVec n)

namespace DescState

variable (s : DescState n)

/-- `a - a₀` -/
abbrev round : ℕ := s.1
/-- The basis `B`. -/
abbrev basis : List (QVec n) := s.2.1
/-- The vectors of the last output of `R`. -/
abbrev last : List (QVec n) := s.2.2

/-- The end of step 1 (ii): the next state, or the output. -/
@[expose] noncomputable def next (Θ : List (QVec n)) (o : Option (TransOut n)) : DescState n ⊕ Option (DescOut n) :=
  o.elim (.inr none) (Sum.elim (fun v => .inl (s.round - 1, basisFrom Θ v, v)) fun y =>
    .inr (some (.inr (s.round, s.basis, y))))

end DescState

section
variable (R : List (QVec n) → ℚ → Alg S (Option (TransOut n))) (g g' : ℝ) (j : ℕ)
  (P : List (QVec n) → ℕ → Alg S (Option (List (QVec n)))) (T : ℕ → ℚ) (Θ : List (QVec n))

open Classical in
/-- Step 1 (ii): up to `j` runs of `R`, until an output is of one of the two kinds. -/
@[expose] noncomputable def level (B' : List (QVec n)) (T : ℚ) : Alg S (Option (TransOut n)) :=
  .tries j do
    let o ← R B' T
    .step [15, 4, 1, 2, 2] (o.filter fun a => IsOut Θ (g * T) (g' / T) a)

/-- A round of step 1; `T i` is the number `2^t` of the round with `a = a₀ + i`. -/
@[expose] noncomputable def descentStep (s : DescState n) : Alg S (DescState n ⊕ Option (DescOut n)) := do
  let o ← P s.basis s.round
  o.casesOn (pure (.inr none)) fun B' => do
    let t ← .step [15, 4, 1, 2, 1] (T s.round)
    let r ← level R g g' j Θ B' t
    .step [15, 4, 1, 2, 3] (s.next Θ r)

/-- A round if `a > a₀`, and step 2 otherwise. -/
@[expose] noncomputable def descentRound (s : DescState n) : Alg S (DescState n ⊕ Option (DescOut n)) := do
  let _ ← .step [15, 4, 1] s
  if s.round = 0 then .step [15, 4, 2] (.inr (some (.inl s.last))) else descentStep R g g' j P T Θ s

/-- P03 Algorithm 15.4, on `(B, a₀ + K, a₀)`; new bases are computed from the basis `Θ` of `X`. -/
@[expose] noncomputable def descent (B : List (QVec n)) (K : ℕ) : Alg S (Option (DescOut n)) :=
  .loop (descentRound R g g' j P T Θ) (K, B, [])

end

/-- The trivial procedure. -/
@[expose] def trivialP (B : List (QVec n)) (_ : ℕ) : Alg S (Option (List (QVec n))) := pure (some B)

/-! ## Proposition 16.4 -/

/-- The number `2^(a₀) = 2 g g' d`. -/
@[expose] def spanFloor (g g' d : ℚ) : ℚ := 2 * g * g' * d

/-- The number `2^t = 2^(a₀ + i - 1)/(1.007 g)` of round `i`. -/
@[expose] def spanLevel (g' d : ℚ) (i : ℕ) : ℚ := g' * d * 2 ^ i / 1.007

/-- The least `a - a₀ ≥ 1` with `a ≥ lg ‖B̃‖`, for `x = 2^(a₀)`. -/
@[expose]
noncomputable def roundsAbove (x : ℚ) (B : List (QVec n)) :
    ℕ := max 1 ⌈Real.logb 2 (Euclid.maxGramSchmidtNorm (fam B) / x)⌉₊

/-- The subroutine Sub, on an admissible pair `q = (B, d)`; the call counts as a step. -/
@[expose]
noncomputable def subByTrans (g g' : ℚ) (q : List (QVec n) × ℚ) : Alg (Ask TransQ TransA) (Option (TransOut n)) := do
  .tick
  let floor ← .step [16, 4, 1] (spanFloor g g' q.2)
  let rounds ← .step [16, 4, 2] (roundsAbove floor q.1)
  let o ← descent (transVia 7) (2 ^ (0.01 : ℝ) * g) g' (7 * n + 4) trivialP (spanLevel g' q.2) q.1 q.1 rounds
  .step [16, 4, 3] (o.map (Sum.map id fun (_, _, y) => y))

/-- The algorithm of Proposition 16.4. -/
@[expose]
noncomputable def spansByTrans (g g' : ℚ) (B : QMat n) : Alg (Ask TransQ TransA) (Option (Fin n → QVec n)) := do
  let v ← (scales (τ := .upward) (cols B)).subst (subByTrans g g')
  pure (some fun i => v.getD i 0)

/-- A bound for the size of an output of one of the two kinds. -/
@[expose] def transBd (g g' : ℚ) (q : TransQ) : ℕ := (leafCount (g, g', q) + 2) ^ 6

/-! ## Lemma 15.5 and Proposition 15.6; `k` stands for `k' = min k n`, and `q = 2^l` -/

variable {k q : ℕ}

/-- A group `G ≅ 𝒢^(d)`, `d = r l + s`, by generators: `z_r, …, z_1` (the last first), `z_(r+1)`, and `s`. -/
abbrev Gens (k q : ℕ) : Type := List (Fin k → ZMod q) × (Fin k → ZMod q) × ℕ

/-- The whole group `𝒢`. -/
@[expose] def Gens.whole (k q : ℕ) : Gens k q := ((List.finRange k).map fun i => Pi.single i 1, 0, 0)

/-- The step of the proof of Lemma 15.5: the element `g` and the subgroup `G'`. -/
@[expose] def chainStep (l μ : ℕ) (G : Gens k q) : (Fin k → ZMod q) × Gens k q :=
  if μ ≤ G.2.2 then (G.2.1, G.1, 2 ^ μ • G.2.1, G.2.2 - μ)
  else (G.1.headD 0, G.1.tail, 2 ^ (l - (l + G.2.2 - μ)) • G.1.headD 0 + G.2.1, l + G.2.2 - μ)

/-- The proof of P03 Lemma 15.5: the descending induction from `𝒢` and `μ_n`. -/
@[expose] def chainText (k q l : ℕ) (μ : List ℕ) : Alg S (List (Fin k → ZMod q)) := do
  let found ← .forEach μ.reverse ([], Gens.whole k q) fun m found => do
    let next ← .step [15, 5, 1] (chainStep l m found.2)
    pure (next.1 :: found.1, next.2)
  pure found.1

/-- The integers `⌈max {p_i - t, 0}⌉`, for `T = 2^t`. -/
@[expose] noncomputable def exps₀ (B : List (QVec n)) (T : ℚ) : List ℕ :=
  List.ofFn fun i => ⌈max (profile (fam B) i - Real.logb 2 T) 0⌉₊

/-- The members of `μ` are increased, the first first and not above `l`, by `x` in all. -/
@[expose] def raise (l : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | x, m :: μ => (m + min x (l - m)) :: raise l (x - min x (l - m)) μ

/-- Integers `c_j ∈ [0, q)` with `x = ∑ c_j g_j`, found by linear algebra modulo `q`. -/
@[expose] noncomputable def coeffs {N : ℕ} (g : Fin N → Fin k → ZMod q) (x : Fin k → ZMod q) (j : Fin N) : ℤ :=
  intSolve (M := Fin k → ℤ) (Fin.append (fun j i => (g j i).cast) fun i : Fin k => Pi.single i q) (fun i => (x i).cast)
    (.castAdd k j) % q

/-- The integers `c_ij` with `2^(μ_i) g_i = ∑_(j<i) c_ij g_j`, and `0` for `j ≥ i`. -/
@[expose] noncomputable def chainCoef (N : ℕ) (μ : List ℕ) (g : List (Fin k → ZMod q)) (i j : Fin N) : ℤ :=
  if j < i then coeffs (fun j : Fin N => if j < i then g.getD j 0 else 0) (2 ^ μ.getD i 0 • g.getD i 0) j else 0

/-- The vector `u_i` with `b_i = 2^(μ_i) u_i - ∑ c_ij u_j`. -/
@[expose] def divided (B : List (QVec n)) (μ : List ℕ) (c : Fin B.length → Fin B.length → ℤ) (u : List (QVec n))
    (i : Fin B.length) : QVec n := (2 ^ μ.getD i 0 : ℚ)⁻¹ • (B[i] + ∑ j, (c i j : ℚ) • u.getD j 0)

/-- An overlattice: the basis `B_Y = (u_1, …, u_n)` and the values `g_i` of `𝖺` at its members. -/
abbrev OverData (n k q : ℕ) : Type := List (QVec n) × List (Fin k → ZMod q)

/-- The value `𝖺(z) = ψ(x)` for `z = ∑ x_i u_i`. -/
@[expose] noncomputable def OverData.lab (o : OverData n k q) (z : QVec n) : Fin k → ZMod q :=
  ∑ j, (coords o.1 z j).num • o.2.getD j 0

/-- The proof of P03 Proposition 15.6, for `T = 2^t`. -/
@[expose] noncomputable def overText (k q l : ℕ) (B : List (QVec n)) (T : ℚ) : Alg S (OverData n k q) := do
  let μ ← .step [15, 6, 1] (exps₀ B T)
  let μ ← .step [15, 6, 2] (raise l (k * l - μ.sum) μ)
  let g ← chainText k q l μ
  let c ← .step [15, 6, 3] (chainCoef B.length μ g)
  let u ← .forEach (List.finRange B.length) [] fun i u => do
    let next ← .step [15, 6, 4] (divided B μ c u i)
    pure (u ++ [next])
  pure (u, g)

end QL.P03
