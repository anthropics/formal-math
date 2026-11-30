/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Text.Two.LevelsQuantum
public import QLStatement.P03.Text.Two.Sivp

/-! TRUSTED. Paper 3: the quantum algorithms in the proofs of Proposition 16.5, Theorem B and Corollary 18.9. The marks
that begin with 18, 0 belong to the proof of Theorem B in Section 18. -/

public section

namespace QL.P03

open P02 QL.Common Real

variable {n : ℕ}

/-- The value `v` is computed and recorded, and the algorithm `P` is run with it. -/
@[expose] def stored {δ γ : Type} [Enc δ] (line : List ℕ) (v : δ) (P : δ → Printed γ) : Printed γ :=
  .calling ((Alg.step line v).bind (.ask (S := ⟨δ, fun _ => γ⟩))) P

/-! ## Lemma 3.3 and Proposition 16.5 -/

/-- The parameters of LWE and, as part of the description of the given circuit, the number `p` of binary digits that it
reads and whether it is a solver. -/
structure LweArgs : Type where
  (k m q p : ℕ)
  (α δ : ℚ)
  solver : Bool

instance encLweArgs : Enc LweArgs := ⟨fun a => enc (a.k, a.m, a.q, a.p, a.α, a.δ, a.solver)⟩

section
variable [TestMeans] (a : LweArgs)

/-- The number `m' - m` of further samples, «computed from a rational approximation of `ln (2/δ)`». -/
@[expose] noncomputable def LweArgs.extra : ℕ := ⌈solverC * (app _ (h := TestMeans.lg a.δ) 4 + 2⁻¹ ^ 4)⌉₊

/-- The parameters of the distinguisher of Lemma 3.3. -/
@[expose] noncomputable def LweArgs.tester : LweArgs :=
  ⟨a.k, a.m + a.extra, a.q, digitsOf (10 ^ 6) (a.m + a.extra) a.α a.p, a.α, 4 / 5 * a.δ, false⟩

/-- The distinguisher of Lemma 3.3. -/
@[expose] def LweArgs.testerOf : Construction := fun _ _ 𝓢 _ _ 𝓣 =>
  (a.extra : ℝ) ∈ Set.Icc (solverC * log (2 / a.δ)) (2 * (solverC * log (2 / a.δ))) ∧
    testOf (fun b (y : Query a.k (a.m + a.extra) a.q a.tester.p) => runSolver b a.p (TestMeans.test a.α) y) 𝓢 𝓣

/-- «By Lemma 3.3 we may assume that a distinguisher is given»: it is written down, and `T a'` is the algorithm for a
distinguisher. -/
@[expose] def LweArgs.byTester [Alphabet] {γ : Type} (T : LweArgs → Printed γ) : Printed γ :=
  if a.solver then stored [3, 3, 1] a.tester fun a' => (T a').afterWriting [3, 3, 2] a.testerOf else T a

end

/-- The numbers for Theorem 16.3. -/
abbrev LweArgs.lv (a : LweArgs) (n : ℕ) : Lv := ⟨a.m, n, a.α, a.δ⟩

/-- Proposition 16.5 for `q = 2^(ℓ_q)`, with the constant `C` in the factors of Theorem 16.3. -/
@[expose] def LweArgs.minima [LevelMeans] [Circuits] (a : LweArgs) (C n : ℕ) (B : QMat n) :
    Printed (Option (Fin n → QVec n)) :=
  a.byTester fun a => (a.lv n).spans C (fun x => (a.lv n).forPowers a.k a.p a.q x (Nat.log 2 a.q)) B

/-! ## Theorem B -/

/-- In the ranks below `C`, SIVP is solved exactly; otherwise `P` is run. -/
@[expose] def exactBelow [SivpMethods] (C : ℕ) (B : RatMatrix n n) (P : Printed (Option (Fin n → RatVector n))) :
    Printed (Option (Fin n → RatVector n)) :=
  if n < C then .alone (.step [18, 0, 1] (some ((SIVP n 1).run B))) else P

/-- The step `i` of Theorem 18.6 is applied to the algorithm `R` with the factors `g`, `g'` and the bound
`⌊A⌋ = a`. -/
@[expose]
def sivpByLevels [SivpMethods] (i : ℕ) (g g' : ℚ) (a : ℕ) (R : ∀ x, Printed (Option (TransA x))) (B : RatMatrix n n) :
    Printed (Option (Fin n → RatVector n)) :=
  stored [18, 0, 2] (g, g', a) fun y => .via (transBd y.1 y.2.1) (sivpText ⟨n, y.1, y.2.1, some y.2.2⟩ i n B) R

/-- Theorem B for a solver or a distinguisher; `R P k p q` is the algorithm of Section 16, `C` the constant
in its factors, and `fl a` is `⌊A⌋`. -/
@[expose] def sivpFromLwe [SivpMethods] [Lv.Apx] [TestMeans] [Alphabet] (C₀ C i : ℕ)
    (R : Lv → ℕ → ℕ → ℕ → ∀ x, Printed (Option (TransA x))) (fl : LweArgs → ℕ) (a : LweArgs) (B : RatMatrix n n) :
    Printed (Option (Fin n → RatVector n)) :=
  exactBelow C₀ B <| a.byTester fun a => let P : Lv := ⟨a.m, n, a.α, a.δ⟩
    sivpByLevels i (P.factor C) (P.factor' C) (fl a) (R P a.k a.p a.q) B

section
variable [SivpMethods] [LevelMeans] [Circuits] (C₀ C i : ℕ) (a : LweArgs) (n : ℕ) (B : RatMatrix n n)

/-- P03 Theorem B, with `i` steps of the induction in Theorem 18.6. -/
@[expose] def thmB : Printed (Option (Fin n → RatVector n)) :=
  sivpFromLwe C₀ C i (fun P k p q x => P.forPowers k p q x (Nat.log 2 q)) (fun a => a.k * Nat.log 2 a.q - n) a B

/-- Theorem B for all moduli (Remark 18.7); `A = k lg (q/n)`. -/
@[expose] def thmB' : Printed (Option (Fin n → RatVector n)) :=
  sivpFromLwe C₀ C i Lv.forModuli (fun a => Nat.log 2 (a.q ^ a.k / n ^ a.k)) a B

end

/-! ## Corollary 18.9

`T Θ (2^t)` is the algorithm of Proposition 16.1 with `j = 1`. -/

/-- `2^t` for the largest integer `t` with `2^(-t) ≥ √(n γ)/nd(X)`. -/
@[expose] noncomputable def svpLevel (γ : ℚ) (Θ : RatMatrix n n) : ℚ :=
  2 ^ (-Int.clog 2 (√(n * γ) / Euclid.normalizedDet (latticeOf Θ)))

/-- The factor `C √(n γ)`, rounded up. -/
@[expose] noncomputable def svpFactor (C n : ℕ) (γ : ℚ) : ℕ := C * ⌈√(n * γ)⌉₊

/-- The output, together with the bit that specifies `X^*` or `X`. -/

@[expose]
def withBit : (Fin 1 → RatVector n) ⊕ RatVector n → RatVector n × Bool :=
  Sum.elim (fun v => (v 0, false)) (·, true)

variable (γ : ℚ) (T : RatMatrix n n → ℚ → Printed (Option ((Fin 1 → RatVector n) ⊕ RatVector n)))

/-- The algorithm for `HSVP^±`. -/
@[expose] def hsvpBySolver (Θ : RatMatrix n n) : Printed (Option (RatVector n × Bool)) :=
  stored [18, 9, 2] (svpLevel γ Θ) fun x => (T Θ x).within fun t => t.bind fun o => .step [18, 9, 3] (o.map withBit)

/-- P03 Corollary 18.9: Corollary 4.4 is applied to it. -/
@[expose] def sivpBySolver [Draw.Reals] [Rand.Logs] (C : ℕ) (B : RatMatrix n n) :
    Printed (Option (Fin n → RatVector n)) :=
  stored [18, 9, 1] (svpFactor C n γ : ℚ) fun g => .via (haarBd g) (Rand.haarText g (1 / 2) B) (hsvpBySolver γ T)

end QL.P03
