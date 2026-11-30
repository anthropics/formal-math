/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Data.Solvers
public import QLStatement.P03.PartTwo

/-! TRUSTED. Paper 3, Sections 20 and 21: moving between ranks, solvers as circuits, and what better reductions would
give. -/

public section

namespace QL.P03

open QL.Common Real

variable {G : Type} [Gates G] [Gates.Matrices G] [Enc G]

/-! ## Section 20, and the solvers for LWE of Sections 19.2 and 20 as circuits -/

/-- P03 Definition 20.2: the algorithm solves `SIVP[n, f]`. -/
@[expose]
def Both.SolvesUpTo [Form] {β : Type} [Enc β] (A : Both) (u : ℕ) (a : β) (V : QuantumCircuit G) (Q : ℝ) (n : ℕ)
    (f : ℝ) :
    Prop := ∀ n', 1 ≤ n' → n' ≤ n → A.Solves u a V Q (SIVP n' (2 ^ f)) (1 - 2⁻¹ ^ n')

/-- In every rank `n' ≤ n` the program follows the printed algorithm. -/
@[expose] def Both.FollowsInRanks [Form] {β : Type} [Enc β] (A : Both) (u : ℕ) (a : β) (V : QuantumCircuit G) (n : ℕ)
    (T : ∀ r, SivpAlg r) : Prop :=
  ∀ n', 1 ≤ n' → n' ≤ n → ∀ L, HasIndependentColumns L → A.Follows u (a, L) V ((T n').text L)

/-- The algorithm is a `1/2`-solver for `LWE_(k,m,q,α)`, for every number `p ≥ lg (C m/α)` of binary digits; it
follows the printed algorithm `T p`. -/
@[expose] def Both.SolvesLWE [Form] {β : Type} [Enc β] (A : Both) (C u : ℕ) (a : β) (V : QuantumCircuit G) (Q : ℝ)
    (k m q : ℕ) (α : ℝ) (T : ∀ p, LweText k m q p) : Prop :=
  ∀ (p : ℕ) [NeZero q], logb 2 (C * m / α) ≤ p → (∀ x, A.Follows u (a, x) V (T p x)) ∧
    ∃ W : RandomFunction (Samples (ZMod q) (ZMod (2 ^ p)) m k) fun _ => Fin k → ZMod q,
      (∀ x, A.Returns u (a, x) V Q (W x)) ∧ 1 / 2 ≤ W.finds (uniformLaw _) (lweTorusAt m q p α)

/-- The hypotheses of Lemma 20.3; `f₀` and `x₀` are the given rational numbers. -/
structure RoundRange (c N : ℕ) (f x : ℝ) (f₀ x₀ : ℚ) : Prop where
  rank : c ≤ N
  factor : c * logb 2 N ≤ f ∧ f ≤ N
  ratio : 0.6 ≤ x ∧ x ≤ 2
  given : |f₀ - f| ≤ 1 / N ^ 2 ∧ |x₀ - x| ≤ 1 / N ^ 2

variable (G) in
/-- `Φ` holds in all forms; `Ψ`, which speaks of classical programs that write circuits over `G`, holds for the
rotations and phase shifts of the templates. -/
@[expose] def InForms (Φ : ∀ [Form] [Circuits], Prop) (Ψ : ∀ [Circuits], Prop) : Prop :=
  ∀ φ : Form, WithCircuits (Form.gates G) (Φ ∧ (φ = .templates → Ψ))

section
variable (G) [Invert.Methods] [Form] [Circuits]

/-- P03 Lemma 20.3; nothing is assumed; for `ξ ∈ [1, 2)` of the level `i`. -/
@[expose] def Round [T : Common] (i : ℕ) (ξ : ℝ) (A : Both) : Prop := let c := T.c i
  ∀ (N : ℕ) (f x : ℝ) (f₀ x₀ : ℚ) (V : QuantumCircuit G), RoundRange c N f x f₀ x₀ →
    SolvesUpTo V (SIVP N (2 ^ f)) (N ^ c) →
    ∃ N' : ℕ, roundRank ξ c N f x ≤ N' ∧ A.SolvesUpTo N (N, f₀, x₀) V (N ^ c) N' (x * f + c * logb 2 N) ∧
      A.FollowsInRanks N (N, f₀, x₀) V N' (roundText (T.thmB i) T.C T.pick N f x f₀ x₀)

/-- P03 Proposition 20.4; nothing is assumed; for `K ≥ 1`, `ε ∈ (0, 1)` and the constant `C`. The algorithm is made for
`B`, `C'`, `K'`, `ε'` (see `Chosen`). -/
@[expose] def Move (B : Setup) (C' : ℕ) (K' ε' K ε : ℝ) (C : ℕ) (A : Both) : Prop :=
  ∀ (N n f₀ : ℕ) (f : ℝ) (V : QuantumCircuit G), C ≤ N → C * logb 2 N ≤ f → N / K ≤ n → n ≤ K * N → f ≤ f₀ →
    f₀ ≤ f + 2 → SolvesUpTo V (SIVP N (2 ^ f)) (N ^ C) → A.SolvesUpTo N (N, n, f₀) V (N ^ C) n ((1 + ε) * (n / N) * f) ∧
      A.FollowsInRanks N (N, n, f₀) V n (moveText B C' K' ε' N n f₀)

end

/-- The hypotheses of Theorem 20.1. -/
structure LweArgs.InRanks (a : LweArgs) (K : ℝ) (C n : ℕ) : Prop where
  valid : a.Valid
  dim : 2 ≤ a.k
  samples : a.m ≤ (a.k : ℝ) ^ K
  power : ∃ l, a.q = 2 ^ l
  success : (a.k : ℝ) ^ (-K) ≤ a.δ
  noise : C * logb 2 a.k ≤ lgInv a.α
  le_modulus : lgInv a.α + C * logb 2 a.k ≤ logb 2 a.q
  modulus_le : logb 2 a.q ≤ (a.k : ℝ) ^ K
  le_rank : rankStar a.k a.q a.α / K ≤ n
  rank_le : n ≤ K * rankStar a.k a.q a.α

/-- The further hypotheses of Theorem 20.1 (c), on the parameters `k', q', α'`. -/
structure LweArgs.Target (a : LweArgs) (K ε : ℝ) (k' q' : ℕ) (α' : ℚ) : Prop where
  dim : 1 ≤ k'
  modulus : 2 ≤ q'
  rate : 0 < α' ∧ α' < 1
  lg : lgInv α' ≤ logb 2 q' ∧ logb 2 q' ≤ (a.k : ℝ) ^ K
  ratio : lgInv a.α / K ≤ lgInv α' ∧ lgInv α' ≤ K * lgInv a.α
  slope : (1 + ε) * slope a.k a.q a.α ≤ slope k' q' α'

variable (G) in
/-- P03 Theorem 20.1; nothing is assumed; for `K ≥ 1`, `ε ∈ (0, 1)` and the constant `C`. `C₀` is the absolute constant
in the number of digits. The algorithms of (a) and (b) are made for `B`, `C'`, `K'`, `ε'`, that of (c) for `B₃`, `C'`,
`K₃`, `ε₃` (see `Chosen`). -/
structure Ranks [Invert.Methods] [Form] [Circuits] (B : Setup) (C' : ℕ) (K' ε' : ℝ) (B₃ : Setup) (K₃ ε₃ : ℝ) (C₀ : ℕ)
    (K ε : ℝ) (C : ℕ) (A₁ A₂ A₃ : Both) : Prop where
  /-- P03 Theorem 20.1 (a) -/
  red : ∀ (a : LweArgs) n (V : QuantumCircuit G), a.InRanks K C n → a.Broken V →
    A₁.Solves a.k (a, n) V (a.k ^ C) (SIVP n (2 ^ ((1 + ε) * slope a.k a.q a.α * n))) (1 - 2⁻¹ ^ n) ∧
      ∀ L, HasIndependentColumns L → A₁.Follows a.k ((a, n), L) V ((toRank B C' K' ε' a n).text L)
  /-- P03 Theorem 20.1 (b) -/
  att : ∀ (a : LweArgs) n (V : QuantumCircuit G), a.InRanks K C n →
    SolvesUpTo V (SIVP n (2 ^ ((1 - ε) * slope a.k a.q a.α * n))) (a.k ^ C) →
    A₂.SolvesLWE C₀ a.k (a.k, a.m, a.q, a.α, a.δ, n) V (a.k ^ C) a.k ⌈rankStar a.k a.q a.α⌉₊ a.q a.α
      (fromRank B C' K' ε' a n _)
  /-- P03 Theorem 20.1 (c). -/
  lwe : ∀ (a : LweArgs) n (k' q' : ℕ) (α' : ℚ), a.InRanks K C n →
    a.Target K ε k' q' α' → ∃ m' : ℕ, m' ≤ 5 * K * rankStar a.k a.q a.α ∧ ∀ V : QuantumCircuit G, a.Broken V →
      A₃.SolvesLWE C₀ a.k (a, n, k', q', α') V (a.k ^ C) k' m' q' α' (lweToLwe B₃ C' K₃ ε₃ a k' q' α' m')

/-- The range of the equivalence in Section 14.1. -/
@[expose]
def InEquivalence (K : ℝ) (C k m q : ℕ) (α : ℚ) (n : ℕ) : Prop := 1 ≤ k ∧ 0 < α ∧ α < 1 ∧ (∃ l : ℕ, q = 2 ^ l) ∧
  C * logb 2 k ≤ lgInv α ∧ lgInv α + C * logb 2 k ≤ logb 2 q ∧ logb 2 q ≤ (k : ℝ) ^ K ∧
  rankStar k q α ≤ m ∧ m ≤ (k : ℝ) ^ (K + 1) ∧ rankStar k q α / K ≤ n ∧ n ≤ K * rankStar k q α

variable (G) in
/-- P03 Section 14; nothing is assumed; for `K ≥ 1`, `ε ∈ (0, 1)` and the constant `C`: LWE with `m` samples,
`N_* ≤ m ≤ k^(K+1)`, is equivalent to approximate SIVP in all ranks between `N_*/K` and `K N_*`. The success probability
or advantage has a rational lower bound `δ ≥ k^(-K-1)`, as it has if it is at least `k^(-K)`. The first algorithm is not
given `δ` and uses `k^(-⌈K'⌉)` in its place. The second one drops the samples beyond `⌈N_*⌉`. Also abstract, Overview,
«Further results». -/
@[expose] def RanksEquivalent [Invert.Methods] [Common] (C₀ : ℕ) (K ε : ℝ) (C : ℕ) (A₁ A₂ : Both) : Prop :=
  Chosen (K + 1) ε fun B C' K' ε' => ∀ _ : Form, WithCircuits (Form.gates G) <|
  (∀ (a : LweArgs) n (V : QuantumCircuit G),
    InEquivalence K C a.k a.m a.q a.α n → (a.k : ℝ) ^ (-(K + 1)) ≤ a.δ → a.δ ≤ 1 → a.Broken V →
    let given := ((a.k, a.m, a.q, a.p, a.α, a.solver), n)
    A₁.Solves a.k given V (a.k ^ C) (SIVP n (2 ^ ((1 + ε) * slope a.k a.q a.α * n))) (1 - 2⁻¹ ^ n) ∧
      ∀ L, HasIndependentColumns L → A₁.Follows a.k (given, L) V
        (stored [14, 1, 0] (1 / a.k ^ ⌈K'⌉₊ : ℚ) fun δ => (toRank B C' K' ε' { a with δ } n).text L)) ∧
  ∀ k m q α n (V : QuantumCircuit G), InEquivalence K C k m q α n →
    SolvesUpTo V (SIVP n (2 ^ ((1 - ε) * slope k q α * n))) (k ^ C) →
    A₂.SolvesLWE C₀ k (k, q, α, n) V (k ^ C) k m q α fun p x =>
      stored [14, 1, 1] ⌈rankStar k q α⌉₊ fun N _ _ 𝓢 s => ∃ h : N ≤ m,
        fromRank B C' K' ε' ⟨k, m, q, p, α, 1, true⟩ n N p (x.1.submatrix (.castLE h) id, x.2 ∘ .castLE h) 𝓢 s

/-! ### The solvers as circuits

Classical programs construct them from the parameters and the given circuit. -/

/-- Two deterministic classical programs and an exponent. -/
structure Makers : Type 1 where
  G : Crypto.Prog Empty Empty
  G' : Crypto.Prog Empty Empty
  e : ℕ

/-- In polynomial time, `G` computes from `x` and `V` a circuit `U` without advice that is a `1/2`-solver for
`LWE_(k,m,q,α)` and reads `p` binary digits. `G'` computes without `V`, from `x` and the numbers of input and output
qubits of `V`, a template `S` with at most `Q` calls, which is a circuit of the construction `B`; `U` is `S` written out
with copies of `V`. The size of `U` is linear in that of `V`, and `S` satisfies `ok`. -/
@[expose]
def Makers.Build {β : Type} [Enc β] (M : Makers) (x : β) (V : QuantumCircuit G) (B : Construction) (Q : ℝ) (k m q p : ℕ)
    (α : ℝ) (ok : Template G → Prop := ⊤) : Prop :=
  PolyTime M.G M.e ∧ PolyTime M.G' M.e ∧ ∃ (_ : NeZero q) (U : QuantumCircuit G) (S : Template G),
    let y := (x, unary V.inputQubits, unary V.outputQubits)
    Maps M.G M.e (x, V) U ∧ Maps M.G' M.e y S ∧ U.WellFormed ∧ U.Unitary ∧
    1 / 2 ≤ U.solver.finds (uniformLaw _) (lweTorusAt (k := k) m q p α) ∧
    S.calls ≤ Q ∧ (∃ Z, Copied S V U Z) ∧ S.Implements V U.law ∧
      S.Builds V B U.inputQubits U.outputQubits ∧ ok S ∧
    S.size ≤ (bitSize y + 2) ^ M.e ∧ U.size ≤ (bitSize y + 2) ^ M.e * (1 + V.gates.length)

section
variable (G)

/-- From a circuit that solves `SIVP_γ` in rank `N` on the instances of size at most `(N + ⌊lg q⌋ + 1)⁴`, among them the
bases of `Λ^⊥(A)` with entries between `0` and `q`, a `1/2`-solver for `LWE_(k,N,q,α)` is built that contains three
copies of it, on a fixed register. -/
@[expose] def Makers.BuildThree [Invert.Methods] (M : Makers) (N k q p : ℕ) (α γ : ℝ) : Prop :=
  ∀ V : QuantumCircuit G, SolvesUpTo V (SIVP N γ) (askedSize N q) →
    M.Build (unary N, k, q, unary p) V (threeCopies (threeRuns k N q p)) 3 k N q p α (Universal.OnFixed ·.steps)

/-- P03 Section 19.2: the solver of Lemma 19.3 is a circuit; nothing is assumed. -/
@[expose] def ThreeCopies [Invert.Methods] (C : ℝ) (M : Makers) : Prop := InRange C (M.BuildThree G)

/-- P03 Section 19.2: the solver of Corollary 19.4 is a circuit; nothing is assumed. -/
@[expose]
def ThreeCopiesAtRank [Invert.Methods] (C₁ C₂ C₃ C : ℝ) (M : Makers) : Prop := AtRank C₁ C₂ C₃ C (M.BuildThree G)

/-- P03 Definition 3.1 for the solvers of Theorem 20.1 (b) and (c): they are circuits. Nothing is assumed; range and
constants as in `Ranks`. The programs are also given `k` and the number `p` of digits in unary. -/
structure RanksCircuits [Invert.Methods] [Circuits] (B : Setup) (C' : ℕ) (K' ε' : ℝ) (B₃ : Setup) (K₃ ε₃ : ℝ) (C₀ : ℕ)
    (K ε : ℝ) (C : ℕ) (M₂ M₃ : Makers) : Prop where
  att : ∀ (a : LweArgs) n (V : QuantumCircuit G), a.InRanks K C n →
    SolvesUpTo V (SIVP n (2 ^ ((1 - ε) * slope a.k a.q a.α * n))) (a.k ^ C) →
    let N := ⌈rankStar a.k a.q a.α⌉₊
    ∀ p : ℕ, logb 2 (C₀ * N / a.α) ≤ p → M₂.Build (unary a.k, unary p, a.k, a.m, a.q, a.α, a.δ, n) V
      (viaSivpCircuit p (FromRank B C' K' ε' a n N p (B.g a.k a.q a.α n))) (a.k ^ C) a.k N a.q p a.α
  lwe : ∀ (a : LweArgs) n (k' q' : ℕ) (α' : ℚ), a.InRanks K C n → a.Target K ε k' q' α' →
    ∃ m' : ℕ, m' ≤ 5 * K * rankStar a.k a.q a.α ∧ ∀ V : QuantumCircuit G,
      a.Broken V → ∀ p : ℕ, logb 2 (C₀ * m' / α') ≤ p → M₃.Build (unary a.k, unary p, a, n, k', q', α') V
        (viaSivpCircuit p (Padded B₃ C' K₃ ε₃ a k' q' α' m' p (B₃.d a k' q' α'))) (a.k ^ C) k' m' q' p α'

/-- Theorem 20.1 with the solvers as circuits, for the same numbers; nothing is assumed. -/
@[expose] def RanksAndCircuits [Invert.Methods] [Common] (C₀ : ℕ) (K ε : ℝ) (C : ℕ) (A₁ A₂ A₃ : Both) (M₂ M₃ : Makers) :
    Prop := Chosen K ε fun B C' K' ε' => Chosen K ε fun B₃ _ K₃ ε₃ =>
  InForms G (Ranks G B C' K' ε' B₃ K₃ ε₃ C₀ K ε C A₁ A₂ A₃) (RanksCircuits G B C' K' ε' B₃ K₃ ε₃ C₀ K ε C M₂ M₃)

end

/-! ## Section 21

The statements are made for a notion `R` of reduction: Definition 21.1 (`QuasiLinearReduction`), and reductions that use
the given solver only through calls (`BlackBox`). All circuits and templates are over one set of gates `G`. -/

/-- A notion of reduction from the problems `P i` to the problems `P' i`, for the parameters `i` in `dom`. -/
abbrev Notion : Type 1 := ∀ {ι : Type} [Enc ι] {I I' : ι → Type} {O : ∀ i, I i → Type} {O' : ∀ i, I' i → Type}
  [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)],
  (dom : ι → Prop) → (P : ∀ i, Search (I i) (O i)) → (P' : ∀ i, Search (I' i) (O' i)) → Prop

section
variable {ι : Type} [Enc ι] {I I' : ι → Type} {O : ∀ i, I i → Type} {O' : ∀ i, I' i → Type} [∀ i, Enc (I i)]
  [∀ i x, Enc (O i x)] [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)] (dom : ι → Prop) (P : ∀ i, Search (I i) (O i))
  (P' : ∀ i, Search (I' i) (O' i))

variable (G) in
/-- P03 Definition 21.1, for the parameters `ι` in `dom`, with `φ(b) = (b + 2)^d`. -/
@[expose] def QuasiLinearReduction : Prop := ∃ M d, NearLinearReduction G dom P P' M d

variable (G) in
/-- A quantum reduction: given `ι`, an instance and the numbers of input and output qubits of the solver `V`, which it
calls coherently on instances of polynomial size, it makes polynomially many steps on every run. -/
@[expose] def CoherentBy (R : PolyOracleProgram) (d : ℕ) :
    Prop := ∀ i x (V : QuantumCircuit G), dom i → (P i).IsInstance x →
  SolvesUpTo V (P' i) ((bitSize (i, x) + 2) ^ d) → let y := ((i, x), unary V.inputQubits, unary V.outputQubits)
    ∃ Q, R.Coherent 0 y V Q ((bitSize y + 2) ^ d) (fun μ => 2 / 3 ≤ (P i).wins x μ) G

variable (G) in
@[expose, inherit_doc CoherentBy]
def CoherentReduction : Prop := ∃ R d, CoherentBy G dom P P' R d

/-- A classical polynomial-time reduction with an oracle. -/
@[expose] def OracleReduction : Prop := ∃ R : PolyOracleProgram, ∀ i, dom i → R.Reduces 0 i (P i) (P' i) (2 / 3)

variable (G) in
/-- The reduction uses the solver only through calls. In the coherent case this asks nothing if no circuit solves `P'`;
it stands among hypotheses only. -/
@[expose] def BlackBox : Prop := CoherentReduction G dom P P' ∨ OracleReduction dom P P'

/-- The solutions of the instances of `P'` have polynomial size. -/
@[expose] def ShortBy (d : ℕ) : Prop :=
  ∀ i x q y, dom i → (P i).IsInstance x → (P' i).IsInstance q → (P' i).IsSolution q y →
    bitSize y < (bitSize (i, x) + bitSize q + 2) ^ d

end

/-- The quantum program `P`, which is given an instance in rank `n` and nothing else, solves `A` in time `n^(C ⌈lg n⌉)`
times the `C`-th power of the length of the input. -/
@[expose]
def QuasiSolves (P : Crypto.Prog Empty Empty) (C : ℕ) {n : ℕ} {β : Type} [Enc β]
    (A : Search (RatMatrix n n) fun _ => β) :
    Prop := ∀ B,
      A.IsInstance B → QuantumTime P B (n ^ (C * Nat.clog 2 n) * (bitSize B + 2) ^ C : ℕ) (A.IsSolution B) (2 / 3)

/-- The conclusion of Theorem 21.2. -/
@[expose] def QuasiPolynomial : Prop := ∃ (a : ℝ) (C : ℕ) (P₁ P₂ : Crypto.Prog Empty Empty), ∀ n : ℕ, 1 ≤ n →
  QuasiSolves P₁ C (SIVP n (n ^ a)) ∧ QuasiSolves P₂ C (SVP n (n ^ a))

/-- The parameters `(n', f', n)` at which Proposition 20.4 is compared with Theorem 21.2. -/
@[expose] def InMove (K : ℝ) (C : ℕ) (i : ℕ × ℕ × ℕ) : Prop :=
  C ≤ i.1 ∧ C * logb 2 i.1 ≤ i.2.1 ∧ i.2.1 ≤ (i.1 + 1) / 2 ∧ i.1 / K ≤ i.2.2 ∧ i.2.2 ≤ K * i.1

/-- `GapSVP_γ` as in Section 1.2: every pair `(B, d)` with `d > 0` is an instance; if `d < λ₁ ≤ γ d`, both answers are
correct. -/
@[expose]
def GapSVPAll (n : ℕ) (γ : ℝ) : Search (RatMatrix n n × ℚ) fun _ => Bool :=
  ⟨fun x => HasIndependentColumns x.1 ∧ 0 < x.2, (GapSVP n γ).IsSolution⟩

variable (R R' : Notion)

/-- The hypothesis of Theorem 21.2. -/
@[expose] def Improves (ε c : ℝ) : Prop := ∃ (n₀ : ℕ) (n f : ℕ × ℕ → ℕ),
  FP (fun i : Subtype (InStep c n₀) => i.1) (fun i => (n i, f i)) ∧
  (∀ i, InStep c n₀ i → i.1 / c ≤ n i ∧ n i ≤ c * i.1 ∧ f i ≤ (1 - ε) * (n i / i.1) * i.2 + c * logb 2 i.1) ∧
  R (InStep c n₀) (fun i => SIVP (n i) (2 ^ f i)) fun i => SIVP i.1 (2 ^ i.2)

/-- Assumes nothing but the reduction in the hypothesis. P03 Theorem 21.2. -/
@[expose] def Better : Prop := ∀ ε c : ℝ, 0 < ε → ε < 1 → 1 ≤ c → Improves R ε c → QuasiPolynomial

/-- The conclusion of Corollary 21.3. -/
@[expose] def Improvable : Prop := (∃ ε c : ℝ, 0 < ε ∧ ε < 1 ∧ 1 ≤ c ∧ Improves R ε c) ∧ QuasiPolynomial

/-- Assumes nothing but the reduction in the hypothesis. P03 Corollary 21.3, items (a), (b); `r` is the rank of the
instances of the given solver. The given reduction is of the kind `R`, the one that is obtained of the kind `R'`. -/
@[expose] def BetterFrom : Prop :=
  ∀ (K c θ : ℝ) (n₀ : ℕ) (r : ℕ × ℕ → ℕ),
    1 ≤ K → 1 ≤ c → 0 ≤ θ → (∀ i, InBetter K c n₀ i → 1 ≤ r i ∧ r i ≤ K * i.1 + c) →
    (θ * K < 2 ∧ R (InBetter K c n₀) (fun i => SVP i.1 (i.1 ^ c * (2 ^ i.2) ^ θ)) (fun i => SIVP (r i) (2 ^ i.2)) ∨
      θ * K < 2 ∧ R (InBetter K c n₀) (fun i => SVP i.1 (i.1 ^ c * (2 ^ i.2) ^ θ))
        (fun i => GapSVPAll (r i) (2 ^ i.2)) ∨
      2 * θ * K < 1 ∧ R (InBetter K c n₀) (fun i => SIVP i.1 (i.1 ^ c * (2 ^ i.2) ^ θ)) fun i => SVP (r i) (2 ^ i.2)) →
    Improvable R'

/-- Assumes nothing but the reduction in the hypothesis. P03 Corollary 21.3 for reductions whose given solver takes
instances of all ranks from `1` to `K n + c`. -/
@[expose] def BetterFromAll : Prop :=
  ∀ (K c θ : ℝ) (n₀ : ℕ), 1 ≤ K → 1 ≤ c → 0 ≤ θ → let ranks (i : ℕ × ℕ) (r : ℕ) := 1 ≤ r ∧ r ≤ K * i.1 + c
    (θ * K < 2 ∧ R (InBetter K c n₀) (fun i => SVP i.1 (i.1 ^ c * (2 ^ i.2) ^ θ))
      (fun i => .all (ranks i) (SIVP · (2 ^ i.2))) ∨
      θ * K < 2 ∧ R (InBetter K c n₀) (fun i => SVP i.1 (i.1 ^ c * (2 ^ i.2) ^ θ))
        (fun i => .all (ranks i) (GapSVPAll · (2 ^ i.2))) ∨
      2 * θ * K < 1 ∧ R (InBetter K c n₀) (fun i => SIVP i.1 (i.1 ^ c * (2 ^ i.2) ^ θ))
        fun i => .all (ranks i) (SVP · (2 ^ i.2))) →
    Improvable R'

/-- No assumption. P03 Section 21: the reductions on the boundary of the ranges of Theorem 21.2 and Corollary 21.3. -/
structure Boundary : Prop where
  /-- Theorem 4.7 has `θ₁ = 2` and `K = 1`. -/
  svp : ∃ (c : ℝ) (n₀ : ℕ), 1 ≤ c ∧
    R (InBetter 1 c n₀) (fun i => SVP i.1 (i.1 ^ c * (2 ^ i.2) ^ (2 : ℝ))) fun i => SIVP i.1 (2 ^ i.2)
  /-- Corollary 18.9 has `θ₂ = 1/2` and `K = 1`. -/
  sivp : ∃ (c : ℝ) (n₀ : ℕ), 1 ≤ c ∧
    R (InBetter 1 c n₀) (fun i => SIVP i.1 (i.1 ^ c * (2 ^ i.2) ^ (1 / 2 : ℝ))) fun i => SVP (i.1 + 1) (2 ^ i.2)
  /-- Proposition 20.4 has `1 + ε` in place of `1 - ε`. -/
  move : ∀ K ε : ℝ, 1 ≤ K → 0 < ε → ∃ C : ℕ, R (InMove K C)
    (fun i => SIVP i.2.2 (2 ^ ((1 + ε) * (i.2.2 / i.1) * i.2.1))) fun i => SIVP i.1 (2 ^ i.2.1)

/-- No assumption. P03, the second remark after Definition 21.1: such reductions can be composed. -/
@[expose]
def Composable : Prop := ∀ {ι : Type} [Enc ι] {I I' I'' : ι → Type} {O : ∀ i, I i → Type} {O' : ∀ i, I' i → Type}
  {O'' : ∀ i, I'' i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)]
    [∀ i, Enc (I'' i)]
  [∀ i x, Enc (O'' i x)] {dom : ι → Prop} {P : ∀ i, Search (I i) (O i)} {P' : ∀ i, Search (I' i) (O' i)}
  {P'' : ∀ i, Search (I'' i) (O'' i)}, R dom P P' → R dom P' P'' → R dom P P''

end QL.P03
