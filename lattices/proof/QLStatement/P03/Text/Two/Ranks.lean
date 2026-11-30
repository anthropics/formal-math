/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Text.Two.Count
public import QLStatement.P03.Text.Two.Invert

/-! TRUSTED. Paper 3, Section 20: the algorithms of Lemma 20.3, Proposition 20.4 and Theorem 20.1. -/

public section

namespace QL.P03

open QL.Common Alg Matrix Real Invert

/-! ## Numbers -/

/-- The lower bound for `N'` in Lemma 20.3. -/
@[expose] noncomputable def roundRank (ξ : ℝ) (c N : ℕ) (f x : ℝ) : ℝ :=
  ξ / 2 * (2 - 1 / x) * (1 - c * logb 2 N / f) * N - c * √N

/-- `ℓ_α` -/
@[expose] noncomputable def lgInv (α : ℝ) : ℝ := logb 2 (1 / α)

/-- `N_* = 2 k ℓ_q/ℓ_α` -/
@[expose] noncomputable def rankStar (k q : ℕ) (α : ℝ) : ℝ := 2 * k * logb 2 q / lgInv α

/-- `ϑ = ℓ_α²/(4 k ℓ_q)` -/
@[expose] noncomputable def slope (k q : ℕ) (α : ℝ) : ℝ := lgInv α ^ 2 / (4 * k * logb 2 q)

/-- `c₂ = lg (C √(N ln (4 N)))` with the constant of Theorem C. -/
@[expose] noncomputable def lgNoise (N : ℕ) : ℝ := logb 2 (2 ^ 8 * √(N * log (4 * N : ℕ)))

/-- `Q'`, the number `Q` of Theorem B for the rank `2 N` and a `1/2`-solver that takes `N` samples. -/
@[expose] noncomputable def roundQ (C N : ℕ) : ℝ := C * √(((2 * N) ^ 5 : ℕ) * (log (4 * N ^ 2 : ℕ) * log (2 * N : ℕ)))

/-- A bound for the size of the bases of `Λ^⊥(A)` in rank `N` with entries between `0` and `q`. -/
@[expose] def askedSize (N q : ℕ) : ℕ := (N + q.size) ^ 4

/-! ## Solvers and their unitary implementations -/

/-- Algorithms for SIVP in rank `r`. -/
abbrev SivpText (r : ℕ) : Type 1 := RatMatrix r r → Printed (Option (Family r))

/-- Algorithms for LWE. -/
abbrev LweText (k m q p : ℕ) : Type 1 := Samples (ZMod q) (ZMod (2 ^ p)) m k → Printed (Option (Fin k → ZMod q))

/-- Classical algorithms for LWE that run a solver for SIVP in rank `m`. -/
abbrev LweBySivp (k m q p : ℕ) : Type 1 :=
  Samples (ZMod q) (ZMod (2 ^ p)) m k → Alg (Ask (RatMatrix m m) fun _ => Family m) (Option (Fin k → ZMod q))

/-- An algorithm for SIVP in rank `r`, and its unitary implementations `box b` for the bases of size at most `b`. -/
structure SivpAlg (r : ℕ) : Type 1 where
  text : SivpText r
  box : ℕ → Construction

namespace SivpAlg

variable {r : ℕ}

/-- A deterministic algorithm, which makes no call. -/
@[expose] def alone (t : RatMatrix r r → Alg noInterface (Option (Family r))) : SivpAlg r where
  text L := .alone (t L)
  box b := implementation (fun L => .alone (t L)) fun L => HasIndependentColumns L ∧ bitSize L ≤ b

/-- The algorithm is applied to a circuit that is built from the given one and written down in the line `line`. -/
@[expose] def afterWriting [Alphabet] (A : SivpAlg r) (line : List ℕ) (B : Construction)
    (ok : Template Alphabet.G → Prop := ⊤) : SivpAlg r where
  text L := (A.text L).afterWriting line B ok
  box b := fun _ _ 𝓢 _ _ 𝓤 => ∃ (a' o' : ℕ) (𝓢' : Socket a' o'), B 𝓢 𝓢' ∧ A.box b 𝓢' 𝓤

/-- The algorithm `A`, whose numbers satisfy the condition `c`. -/
@[expose] def provided (c : Prop) (A : SivpAlg r) : SivpAlg r where
  text L := fun _ _ 𝓢 s => c ∧ A.text L 𝓢 s
  box b := fun _ _ 𝓢 _ _ 𝓤 => c ∧ A.box b 𝓢 𝓤

/-- The value `v` is computed and recorded, and the algorithm `A v` is run. -/
@[expose] def stored {δ : Type} [Enc δ] (line : List ℕ) (v : δ) (A : δ → SivpAlg r) : SivpAlg r where
  text L := P03.stored line v fun v => (A v).text L
  box := (A v).box

end SivpAlg

/-- The algorithm of Theorem B as it is carried out in Lemma 18.8, with its implementations. -/
@[expose] def thmBAlg [SivpMethods] [LevelMeans] [Circuits] (C₀ C i : ℕ) (a : LweArgs) (r : ℕ) : SivpAlg r :=
  ⟨a.carried C₀ C i r, a.counted C₀ C i r⟩

/-- The unitary implementation of `P` «so that it contains three copies» of the given circuit. -/
@[expose]
def threeCopies {k m q p : ℕ} (P : LweText k m q p) : Construction := implementation P ⊤ (· = [false, false, false])

variable [Methods]

/-- Lemma 19.3: the given circuit is run three times. -/
@[expose] def threeRuns (k m q p : ℕ) : LweText k m q p := fun x => .asking (solBd p) (Invert.solve query x)

/-- `d` further coordinates for `N` vectors and for the secret, from a distribution close to the uniform one. -/
@[expose] def further (N d q : ℕ) : Alg coinSig (Matrix (Fin N) (Fin d) (ZMod q) × (Fin d → ZMod q)) := do
  let A ← tab fun _ : Fin N => tab fun _ : Fin d => Draw.unifMod q (N + d + 5)
  let s ← tab fun _ : Fin d => Draw.unifMod q (N + d + 5)
  .step [20, 1, 31] (of A, s)

/-- Proof of Theorem 20.1 (c): the vectors `aᵢ` and the secret are extended by `d` nearly uniform coordinates. -/
@[expose]
noncomputable def solvePadded {S : Interface} {N k q p : ℕ} (d : ℕ)
    (c : RatMatrix N N → Alg (coinSig ⊞ S) (Option (Family N))) (x : Samples (ZMod q) (ZMod (2 ^ p)) N k) :
    Alg (coinSig ⊞ S) (Option (Fin k → ZMod q)) := do
  let r ← (further N d q).inl
  let y ← .step [20, 1, 32] (beside x.1 r.1, fracVec x.2 + fracVec (r.1 *ᵥ r.2))
  let s ← solver c y.1 y.2
  .step [20, 1, 33] (s.map (· ∘ Fin.castAdd d))

/-! ## Lemma 20.3

`T a` is the algorithm of Theorem B for the parameters `a`, and `C` is the constant of that theorem; `pick` gives the
integers «from `N` and the given rational approximations of `f` and `x`». -/

section
variable [Alphabet] (T : LweArgs → ∀ r, SivpAlg r) (C : ℕ) (pick : ℕ → ℚ → ℚ → ℕ × ℕ × ℕ × ℕ)

/-- The integers `ℓ_α'`, `ℓ_q'`, `k'`, and the number `p` of binary digits that are read; the bases that the solver of
Lemma 19.3 submits have size at most `N⁸`. -/
structure RoundChoice (N : ℕ) (f x : ℝ) (ℓα ℓq k p : ℕ) : Prop where
  rate : 2 * x * f ≤ ℓα ∧ ℓα ≤ 2 * x * f + 2
  modulus : ℓα + logb 2 (roundQ C N) ≤ ℓq ∧ ℓq ≤ ℓα + logb 2 (roundQ C N) + 2
  dim : (ℓα - f - lgNoise N) * N / ℓq - 2 ≤ k ∧ k ≤ (ℓα - f - lgNoise N) * N / ℓq
  digits : logb 2 (2 ^ 8 * N * 2 ^ ℓα) ≤ p ∧ p ≤ 7 * N
  asked : askedSize N (2 ^ ℓq) ≤ N ^ 8

/-- P03 Lemma 20.3: Theorem B is applied to the unitary implementation of the solver of Lemma 19.3. In rank `1` the
basis is returned. -/
@[expose] noncomputable def roundText (N : ℕ) (f x : ℝ) (f₀ x₀ : ℚ) (r : ℕ) : SivpAlg r :=
  if r = 1 then .alone fun L => some <$> .step [20, 3, 0] L.col else
    .stored [20, 3, 1] (pick N f₀ x₀) fun (ℓα, ℓq, k, p) => .provided (RoundChoice C N f x ℓα ℓq k p) <|
      (T ⟨k, N, 2 ^ ℓq, p, 2⁻¹ ^ ℓα, 1 / 2, true⟩ r).afterWriting [20, 3, 2]
        (threeCopies (threeRuns k N (2 ^ ℓq) p)) (Universal.OnFixed ·.steps)

/-! ## Proposition 20.4 -/

section
variable (c : ℕ) (x : ℚ) (next : ℕ × ℚ → ℕ × ℚ) (n : ℕ)

/-- After an application that has led to `s`, the lemma is applied once more, which leads to `s'`. -/
abbrev Again (s s' : ℕ × ℚ) : Prop := if 1 < x then s.1 < n else n ≤ s'.1

/-- The pairs `(N_j, f_j)` to which the lemma is applied after an application that has led to `s`, at most `J`. -/
@[expose] def laterPairs : ℕ → ℕ × ℚ → List (ℕ × ℚ)
  | 0, _ => []
  | J + 1, s => let s' := next s; if Again x n s s' then s :: laterPairs J s' else []

/-- The unitary implementation of the applications to `s` and to the pairs in the list except the last one; each
application calls the implementation of the preceding algorithm. -/
@[expose] def earlierRounds : ℕ × ℚ → List (ℕ × ℚ) → Construction
  | _, [] => fun a o 𝓢 a' o' 𝓤 => (⟨a', o', 𝓤⟩ : Σ a o, Socket a o) = ⟨a, o, 𝓢⟩
  | s, s' :: l => fun _ _ 𝓢 _ _ 𝓤 => ∃ (a' o' : ℕ) (𝓢' : Socket a' o'),
    (roundText T C pick s.1 s.2 x s.2 x s'.1).box (s'.1 ^ c) 𝓢 𝓢' ∧ earlierRounds s' l 𝓢' 𝓤

/-- Lemma 20.3 is applied to `s` and then to the pairs in the list. The implementation of all applications but the last
one is written down. -/
@[expose] noncomputable def roundsText (s : ℕ × ℚ) (l : List (ℕ × ℚ)) (r : ℕ) : SivpAlg r :=
  let t := l.getLastD s; let last := roundText T C pick t.1 t.2 x t.2 x r
  if l = [] then last else last.afterWriting [20, 4, 4] (earlierRounds T C pick c x s l)

end

end

/-- The exponent `c`, the numbers `ε₁` and `ξ`, the summand `L = C₁ lg N`, and the pair `next x s` after an application
to `s`. -/
structure MoveChoice (K ε : ℝ) (c N : ℕ) (ε₁ : ℚ) (ξ : ℝ) (L : ℕ) (next : ℚ → ℕ × ℚ → ℕ × ℚ) : Prop where
  exponent : 8 ≤ c
  eps : (ε₁ : ℝ) ∈ Set.Icc (1 / 2 * (ε / (40 * log (4 * K)))) (ε / (40 * log (4 * K)))
  xi : 2 - ξ ≤ ε₁ ^ 2
  add : 2 * c * logb 2 N ≤ L ∧ L ≤ 4 * c * logb 2 N
  rank : ∀ (x : ℚ) s, roundRank ξ c s.1 s.2 x - 2 ≤ (next x s).1 ∧ (next x s).1 ≤ max 0 (roundRank ξ c s.1 s.2 x)
  factor : ∀ x s, (next x s).2 = x * s.2 + L

/-- The integers in the proof of Theorem 20.1, as functions of the given parameters. -/
structure RankRules : Type where
  /-- `f₀` in part (a) -/
  f₀ : LweArgs → ℕ
  /-- the integer that is given to Proposition 20.4 in part (b), for `k`, `q`, `α`, `n` -/
  g : ℕ → ℕ → ℚ → ℕ → ℕ
  /-- the number of further coordinates in part (c), for `k'`, `q'`, `α'` -/
  d : LweArgs → ℕ → ℕ → ℚ → ℕ

/-- What does not depend on the input: the algorithms of Theorem B for `ξ_i`; the numbers `c`, `ε₁`, `ξ = ξ_i` and a
bound `J` for the number of applications in Proposition 20.4; `ξ = ξ_(i₀)` and the exponent `c₀` in part (a) of
Theorem 20.1; the rules for the integers of Lemma 20.3, and for `L` and `next` as functions of `N`. -/
structure Setup : Type 1 extends RankRules where
  thmB [Circuits] : ℕ → LweArgs → ∀ r, SivpAlg r
  (c i J i₀ c₀ : ℕ)
  ε₁ : ℚ
  pick : ℕ → ℚ → ℚ → ℕ × ℕ × ℕ × ℕ
  L : ℕ → ℕ
  next : ℕ → ℚ → ℕ × ℚ → ℕ × ℚ

variable [Circuits] (B : Setup) (C : ℕ)

/-- The choice of `x`, and the pair `(N₁, f₁)`. -/
@[expose] def Setup.start (N n g : ℕ) : ℚ × ℕ × ℚ :=
  let s := B.next N (1 - B.ε₁) (N, g)
  if n ≤ N ∧ n ≤ s.1 then (1 - B.ε₁, s) else (1 + B.ε₁, B.next N (1 + B.ε₁) (N, g))

/-- P03 Proposition 20.4; `g` is the given integer. -/
@[expose]
noncomputable def moveText (K ε : ℝ) (N n g r : ℕ) : SivpAlg r := .stored [20, 4, 1] (N, n, g) fun (N, n, g) =>
  if N ≤ 2 * g then
    .alone fun L => (lllText (colGram L)).bind fun U => some <$> .step [20, 4, 0] (L * Uᵀ.map ((↑) : ℤ → ℚ)).col
  else .provided (MoveChoice K (ε / 2) B.c N B.ε₁ (xi B.i) (B.L N) (B.next N)) <|
    .stored [20, 4, 2] (B.start N n g) fun (x, s) => .stored [20, 4, 3] (laterPairs x (B.next N x) n B.J s) fun l =>
      .provided (l.length < B.J) (roundsText (B.thmB B.i) C B.pick B.c x (N, g) l r)

/-! ## Theorem 20.1 -/

variable (K ε : ℝ) (a : LweArgs)

/-- Part (a): Proposition 20.4 is applied to the algorithm of Theorem B in rank `N₀`. -/
@[expose] noncomputable def toRank (n : ℕ) : SivpAlg n :=
  .stored [20, 1, 10] (⌊(1 - ε / 8) * rankStar a.k a.q a.α⌋₊, B.f₀ a) fun (N₀, f₀) =>
    .provided (8 ≤ B.c₀ ∧ 2 - xi B.i₀ ≤ ε / 16 ∧ lgInv a.α / 2 ≤ f₀ ∧ f₀ ≤ (1 + ε / 16) * (lgInv a.α / 2)) <|
      (moveText B C (2 * K) (ε / 2) N₀ n f₀ n).afterWriting [20, 1, 11] ((B.thmB B.i₀ a N₀).box (N₀ ^ B.c₀))

section
variable {k m q : ℕ} (p : ℕ) (R : LweBySivp k m q p → SivpAlg m → Prop)

omit [Methods] in
/-- For a pair with `R`, the classical algorithm `t` runs the unitary implementation of `P`, which is written down. -/
@[expose] def viaSivp : LweText k m q p := fun x _ _ 𝓢 s =>
  ∃ t P, R t P ∧ ((Printed.asking (solBd p) (t x)).afterWriting [20, 1, 40] (P.box (askedSize m q))) 𝓢 s

omit [Methods] in
/-- The same as a circuit. -/
@[expose] def viaSivpCircuit : Construction := fun _ _ 𝓢 _ _ 𝓤 => ∃ (t P : _) (a' o' : ℕ) (𝓢' : Socket a' o'), R t P ∧
  P.box (askedSize m q) 𝓢 𝓢' ∧ threeCopies (fun x => .asking (solBd p) (t x)) 𝓢' 𝓤

end

/-- Part (b): Lemma 19.3 is applied to the algorithm of Proposition 20.4 in rank `N = ⌈N_*⌉`, which is given `g`. -/
@[expose] def FromRank (n N p g : ℕ) (t : LweBySivp a.k N a.q p) (P : SivpAlg N) : Prop :=
  (1 - ε) * slope a.k a.q a.α * n ≤ g ∧ g ≤ (1 - ε) * slope a.k a.q a.α * n + 2 ∧
  t = Invert.solve query ∧ P = moveText B C (2 * K) (ε / 2) n N g N

/-- The algorithm of part (b); it computes and records `g`. -/
@[expose] def fromRank (n N p : ℕ) : LweText a.k N a.q p := fun x =>
  stored [20, 1, 20] (B.g a.k a.q a.α n) fun g => viaSivp p (FromRank B C K ε a n N p g) x

/-- Part (c): the dimension is increased by `d`, and Lemma 19.3 is applied to the algorithm of part (a), «with `ε/3` and
`5 K`», in rank `m'`. -/
@[expose] def Padded (k' q' : ℕ) (α' : ℚ) (m' p d : ℕ) (t : LweBySivp k' m' q' p) (P : SivpAlg m') : Prop :=
  (1 + ε) * slope a.k a.q a.α ≤ slope (k' + d) q' α' ∧
    slope (k' + d) q' α' ≤ 5 / 2 * ((1 + ε) * slope a.k a.q a.α) ∧ m' = ⌈rankStar (k' + d) q' α'⌉₊ ∧
    t = solvePadded d query ∧ P = toRank B C (5 * K) (ε / 3) a m'

/-- The algorithm of part (c); it computes and records `d`. -/
@[expose] def lweToLwe (k' q' : ℕ) (α' : ℚ) (m' p : ℕ) : LweText k' m' q' p := fun x =>
  stored [20, 1, 30] (B.d a k' q' α') fun d => viaSivp p (Padded B C K ε a k' q' α' m' p d) x

end QL.P03
