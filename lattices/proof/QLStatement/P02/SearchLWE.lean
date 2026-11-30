/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import QLStatement.Base.Tie.Run.Untold
public import QLStatement.Cited.Text.LWE.MM11
public import QLStatement.P02.Text.Sis.SSTX09
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import QLStatement.Base.Model.Unreadable
public import PaperDefs.Common.Lattices

/-! TRUSTED. Two cited results on search LWE: [MM11] (from decision LWE) and [SSTX09] (to SIS). They are cited in paper
2, Section 18.3, and in paper 3, Remark 12.3. -/

public section

/-! ## [MM11]

Micciancio and Mol, «Pseudorandom knapsacks and the sample complexity of LWE search-to-decision reductions» (Crypto
2011). -/

namespace QL.MM11

open Common

/-- Nothing is assumed; `q` is prime, and `n, m, q, δ` satisfy `Params`.
[MM11] Proposition 4.10 (ii), with explicit bounds: for any law `χ` of the errors,
a test with advantage `δ` on `m` samples yields the secret of `m` samples with probability `δ⁵ / (10⁵ (m + 1) q¹²)`, in
time polynomial in `n`, `m`, `q` and `1/δ` (their sum is not told); the program executes the reductions of the text.
The bound exceeds the probability `q^(-n)` of a guess only if `q^(n - 12) > 10⁵ (m + 1) / δ⁵` (from `n = 40` for
`q = 2`, `δ = 1/2`, `m = 2 n`). -/
@[expose] def Proposition410 (P : PolyOracleProgram) : Prop :=
  P.Untold ∧ ∃ (_ : SFT) (_ : ∀ (q : ℕ) [Fact q.Prime], Kernels q), ∀ (n m q : ℕ) [Fact q.Prime] (δ : ℚ),
    Params n m q δ → (∀ x : Samples (ZMod q) (ZMod q) m n,
      P.Executes (n + m + q + ⌈1 / δ⌉₊) ((n, m, q, δ), x) (fun _ => 2) (invert δ x)) ∧
    ∀ (χ : PMF (ZMod q)) (𝒪 : RandomFunction (Samples (ZMod q) (ZMod q) m n) fun _ => Bool),
      δ ≤ |𝒪.signedAdvantage (lweSamples (uniformLaw _) (iid χ m)) (uniformLaw _)| →
      ∃ W : RandomFunction (Samples (ZMod q) (ZMod q) m n) fun _ => Fin n → ZMod q,
        (∀ x, P.Runs (n + m + q + ⌈1 / δ⌉₊) ((n, m, q, δ), x) 𝒪.spec ⊤ ⊤ (· = W x)) ∧
        successProb m q δ ≤ W.finds (uniformLaw _) (lweSamplesAt (iid χ m))

end QL.MM11

/-! ## [SSTX09]

Stehlé, Steinfeld, Tanaka and Xagawa, «Efficient public key encryption based on ideal lattices» (Asiacrypt 2009). -/

namespace QL.SSTX09

open Common Real

/-- Given the numbers, a circuit `V` without quantum advice that finds the secret of samples of law `ν s` with
probability `ε`, and a uniform matrix, `P` solves `SIS_(n,m,q,β)` for `β = √m / (2α)` with probability at least
`ε³/16 - C 2^(-n)`, in polynomial time. `P` is not told `ε`; it follows the algorithm in the proof, and writes
circuits over the gates of the machine. -/
@[expose] def Solves [Means] [P02.Prep.Angles] (P : PolyQuantumProgram) (C : ℕ) {n m q N : ℕ} [NeZero q] (c α2 : ℚ)
    (ν : Reg09.Secret n q → PMF (Samples (ZMod q) (ZMod N) m n)) : Prop :=
  ∀ V : QuantumCircuit, V.WellFormed → ∃ S : RandomFunction (Matrix (Fin n) (Fin m) (ZMod q)) fun _ => Fin m → ℤ,
    let _ := Alphabet.of Crypto.Gate
    (∀ A, let x := ((n, m, q, N, c, α2), V, A); P.Returns 0 x (· = S A) ∧ P.Follows V 0 x (solve N c α2 A)) ∧
    V.solver.finds (uniformLaw _) ν ^ 3 / 16 - C * 2⁻¹ ^ n ≤
      S.success (SIS n m q (√m / (2 * √α2))) (uniformLaw _)

/-- Nothing is assumed; `n ≥ 1`, `m ≥ 2 n lg q`, `0 < α < 1/(16 √m)`, and `α²` is rational.
[SSTX09] Theorem 4.1 (LWE and SIS), as its proof gives it and paper 2, Section 18.3, quotes it:
`q` is prime, and the bound is `√m / (2α)`. The printed probability is `ε³/16 - O(ε⁵)` for `ε = 2^(-o(n))`; then
`C 2^(-n) ≤ ε⁵` for large `n`, so that the bound here implies it. The solver reads `⌊N b + c⌋` for the
numbers `b ∈ ℝ/ℤ` of the samples: `p` binary digits, or the nearest multiple of `1/q`. -/
@[expose] def Theorem41 (P : PolyQuantumProgram) (C : ℕ) : Prop := ∃ (_ : Means) (_ : P02.Prep.Angles),
  ∀ (n m q : ℕ) [NeZero q] (α2 : ℚ), 1 ≤ n → q.Prime → 2 * n * logb 2 q ≤ m → 0 < α2 → √α2 < 1 / (16 * √m) →
    (∀ p, Solves (n := n) P C 0 α2 (lweTorusAt m q p √α2)) ∧
    Solves (n := n) P C (1 / 2) α2 (lweSamplesAt (errors q m (floorLaw (√α2 * q) (1 / 2))))

end QL.SSTX09
