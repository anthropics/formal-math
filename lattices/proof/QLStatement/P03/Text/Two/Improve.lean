/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Text.Two.Better
public import QLStatement.P02.Text.Five

/-! TRUSTED. Paper 3, Section 21: the reductions that are obtained by composition, in the proof of Corollary 21.3 and on
the boundary of the ranges. -/

public section

namespace QL.P03

open QL.Common Alg Real

/-- «We may increase `c`, `θ₁` and `θ₂` slightly and assume that they are positive and rational. Let `K₁ ∈ [K, 1.1 K]`
be a rational number» -/
structure RoundedUp (K c θ : ℝ) (K₁ θ₁ : ℚ) (c₁ : ℕ) : Prop where
  one_le : 1 ≤ K
  le_K : K ≤ K₁
  K_le : K₁ ≤ 1.1 * K
  le_c : c ≤ c₁
  nonneg : 0 ≤ θ
  le_θ : θ ≤ θ₁
  pos : 0 < θ₁

/-- The smaller of the factors of Theorem 4.7 and of the LLL algorithm, as an exponent. -/
@[expose] def svpExp (n f : ℕ) : ℕ := min (2 * f + 30 * Nat.clog 2 n) ((n + 1) / 2)

variable (K₁ θ₁ : ℚ) (c₁ e : ℕ)

/-- `n = ⌊(n' - c)/K₁⌋` -/
@[expose] def rankAt (n' : ℕ) : ℕ := ⌊(n' - c₁) / K₁⌋₊

/-- The exponent of `n^c (2^g)^θ`, rounded up. -/
@[expose] def expAt (n' g : ℕ) : ℕ := c₁ * Nat.clog 2 n' + ⌈θ₁ * g⌉₊

/-- The parameter at which the given reduction is used in part (a): the factor is `2^(f' + e ⌈lg n'⌉)`. -/
@[expose] def parSvp (i : ℕ × ℕ) : ℕ × ℕ := (rankAt K₁ c₁ i.1 - 1 + 1, i.2 + e * Nat.clog 2 i.1)

/-- The same in part (b). -/
@[expose] def parSivp (i : ℕ × ℕ) : ℕ × ℕ := (rankAt K₁ c₁ i.1, svpExp i.1 i.2)

variable {G : Type} [Gates G] [Enc G] (room : ℕ → ℕ → ℕ) (p : ℕ × ℕ) (s : ℕ)
  (ranks sivp : QuantumCircuit G → QuantumCircuit G)

/-- Part (a): the solver for all ranks, the given reduction, Corollary 18.9. -/
@[expose] def fromSvp (V : QuantumCircuit G) :
    Alg (callSig ((ℕ × ℕ) × List Unit × QuantumCircuit G) G) (QuantumCircuit G) := do
  let p ← .step [21, 3, 1] p
  let V₁ ← .step [21, 3, 2] (ranks V)
  let V₂ ← rewrite room p (s + bitSize p) V₁
  .step [21, 3, 3] (sivp V₂)

/-- Part (b): the solver for all ranks, the given reduction. -/
@[expose] def fromSivp (V : QuantumCircuit G) :
    Alg (callSig ((ℕ × ℕ) × List Unit × QuantumCircuit G) G) (QuantumCircuit G) := do
  let p ← .step [21, 3, 8] p
  let V₁ ← .step [21, 3, 9] (ranks V)
  rewrite room p (s + bitSize p) V₁

/-! ## One solver for all ranks up to `n`, which determines the rank from its input -/

/-- An input of any rank; the rank is not written. -/
structure AnyRank (I : ℕ → Type) : Type where
  r : ℕ
  x : I r

instance {I : ℕ → Type} [∀ r, Enc (I r)] : Enc (AnyRank I) := ⟨fun z => enc z.x⟩

section
variable [Invert.Methods] {r : ℕ}

/-- The answer for `GapSVP` from a solution `w` of `SIVP` on the dual lattice: `1/b ≤ d` for `b = max ‖wᵢ‖`. -/
@[expose] def gapAnswer (d : ℚ) (w : Invert.Family r) : Bool := decide (1 ≤ d ^ 2 * Invert.maxSq w)

/-- `GapSVP` in rank `r ≤ n`. -/
@[expose] noncomputable def gapBelow (n : ℕ) (x : RatMatrix r r × ℚ) : Alg (SivpQuery n) (Option Bool) := do
  let D ← .step [21, 3, 4] (dualOf x.1)
  let o ← Invert.lower query D
  .step [21, 3, 5] (o.map (gapAnswer x.2))

/-- SVP in rank `r ≤ n`: the LLL algorithm, a shortest vector in small ranks, or Theorem 4.7. -/
@[expose] noncomputable def svpBelow [Draw.Reals] [P02.Rand.Logs] [P02.Reals] [exact : ∀ r : ℕ+, (SVP r 1).Method]
    (n f : ℕ) (hr : 0 < r) (B : RatMatrix r r) : Alg (SivpQuery n) (Option (RatVector r)) :=
  if (n + 1) / 2 ≤ 2 * f + 30 * Nat.clog 2 n then
    (lllText (colGram B)).bind fun U => some <$> .step [21, 3, 6] ((B * U.transpose.map ((↑) : ℤ → ℚ)).col ⟨0, hr⟩)
  else if r < 1000 then some <$> .step [21, 3, 7] ((exact ⟨r, hr⟩).out B : RatVector r)
  else (P02.Five.svpSivp (2 ^ f) B).via (solBd (ceilLog (2 ^ f : ℚ))) (Invert.lower query)

end

variable [Gates.Matrices G]

/-- How the solver `U` for inputs of size at most `b` is made from the solver `V` with the parameter `(n', f')`. -/
abbrev Making (G : Type) [Gates G] : Type := ℕ × ℕ → ℕ → QuantumCircuit G → QuantumCircuit G → Prop

section
variable {I Y : ℕ → Type} [∀ r, Enc (I r)] [∀ r, Enc (Y r)] (inst : ∀ r, I r → Prop)

/-- The algorithms `t` for the ranks from `1` to `n'`, as one algorithm. -/
@[expose]
def allRanks (t : ∀ (i : ℕ × ℕ) r, 0 < r → I r → Alg (SivpQuery i.1) (Option (Y r))) : Making G := fun i b V U =>
  ∃ s, MadeOf U V s i.2 (fun z : AnyRank I => .asking (solBd i.2)
    (if h : 1 ≤ z.r ∧ z.r ≤ i.1 then t i z.r h.1 z.x else .pure none)) (fun z => (1 ≤ z.r ∧ z.r ≤ i.1) ∧ inst z.r z.x) b

variable (Y) in
/-- The same for inputs on which the rank, one of `ranks i`, is written: it is dropped. The solutions are within
the factor `2^(g i)`. -/
@[expose]
def written (g : ℕ × ℕ → ℕ) (R : Making G) (ranks : ℕ × ℕ → ℕ → Prop) : Making G := fun i b V U => ∃ W s, R i s V W ∧
  (∀ z : Σ r, I r, ranks i z.1 ∧ inst z.1 z.2 → bitSize z ≤ b → bitSize (AnyRank.mk z.1 z.2) ≤ s) ∧
  MadeOf U W s (g i) (fun z : Σ r, I r => .asking (solBd (g i)) (query (O := fun z : AnyRank I => Y z.r) ⟨z.1, z.2⟩))
    (fun z => ranks i z.1 ∧ inst z.1 z.2) b

end

section
variable (G) [Invert.Methods]

/-- Lemma 19.2 (b) in all ranks. -/
@[expose]
def sivpRanks : Making G :=
  allRanks (I := fun r => RatMatrix r r) (fun _ => HasIndependentColumns) fun _ _ _ => Invert.lower query

/-- `GapSVP` in all ranks. -/
@[expose] def gapRanks : Making G :=
  allRanks (I := fun r => RatMatrix r r × ℚ) (fun _ x => HasIndependentColumns x.1 ∧ 0 < x.2) fun i _ _ => gapBelow i.1

/-- SVP in all ranks. -/
@[expose] def svpRanks [Draw.Reals] [P02.Rand.Logs] [P02.Reals] [∀ r : ℕ+, (SVP r 1).Method] : Making G :=
  allRanks (I := fun r => RatMatrix r r) (fun _ => HasIndependentColumns) fun i _ => svpBelow i.1 i.2

/-- `SIVP` for inputs on which the rank is written. -/
@[expose] def sivpWritten : (ℕ × ℕ → ℕ → Prop) → Making G :=
  written (I := fun r => RatMatrix r r) Invert.Family (fun _ => HasIndependentColumns) (·.2) (sivpRanks G)

/-- The same for `GapSVP`. -/
@[expose] def gapWritten : (ℕ × ℕ → ℕ → Prop) → Making G :=
  written (I := fun r => RatMatrix r r × ℚ) (fun _ => Bool) (fun _ x => HasIndependentColumns x.1 ∧ 0 < x.2)
    (fun _ => 0) (gapRanks G)

/-- The same for SVP. -/
@[expose] def svpWritten [Draw.Reals] [P02.Rand.Logs] [P02.Reals] [∀ r : ℕ+, (SVP r 1).Method] :
    (ℕ × ℕ → ℕ → Prop) → Making G :=
  written (I := fun r => RatMatrix r r) RatVector (fun _ => HasIndependentColumns) (·.1 + 1) (svpRanks G)

end

/-- `U` is made from a solver `V` for SVP within `γ` in rank `n + 1` by Corollary 18.9; `C` is the constant of
Proposition 16.1. -/
@[expose]
def SivpMade [Means] [P02.Prep.Angles] [Draw.Reals] [P02.Rand.Logs] (C n : ℕ) (γ : ℚ) (s b : ℕ)
    (V U : QuantumCircuit G) :
    Prop :=
  MadeOf U V s (ceilLog γ) (sivpBySolver γ (fun Θ T => Svp.printed γ T Θ 1) C) (HasIndependentColumns (d := n)) b

variable (G) (dom : ℕ × ℕ → Prop) (R : Making G) (M : Crypto.Prog Empty Empty) (d : ℕ)

/-- The reduction `S` executes part (a), calling the given reduction `M` with `φ(b) = (b + 2)^d`, wherever there are
instances of size `b`; `C` is the constant of Proposition 16.1. -/
@[expose]
def SvpRuns [Invert.Methods] [Means] [P02.Prep.Angles] [Draw.Reals] [P02.Rand.Logs] (C : ℕ)
    (S : Crypto.Prog Empty Empty) (d' : ℕ) : Prop :=
  ∃ room, ∃ (s : _ → ℕ → ℕ) (ranks sivp : _ → ℕ → QuantumCircuit G → QuantumCircuit G), ∀ i b V, dom i → bitSize i ≤ b →
    let p := parSvp K₁ c₁ e i
    let γ : ℚ := 2 ^ expAt θ₁ c₁ i.1 p.2
    p.1 - 1 ≤ b → ImplementsSolver V (SIVP i.1 (2 ^ i.2)) ((b + 2) ^ d') →
      Enacts S M (i, unary b, V) (fromSvp room p (s i b) (ranks i b) (sivp i b) V) ∧
      R i ((s i b + bitSize p + 2) ^ d) V (ranks i b V) ∧
      Returns M (p, unary (s i b + bitSize p), ranks i b V) fun V₂ : QuantumCircuit G =>
        SivpMade C (rankAt K₁ c₁ i.1 - 1) γ (s i b) b V₂ (sivp i b V₂)

/-- The same for part (b). -/
@[expose] def SivpRuns (S : Crypto.Prog Empty Empty) (d' : ℕ) : Prop :=
  ∃ room, ∃ ranks : _ → ℕ → QuantumCircuit G → QuantumCircuit G, ∀ i b V, dom i → bitSize i ≤ b →
    let p := parSivp K₁ c₁ i
    p.1 ≤ b → ImplementsSolver V (SIVP i.1 (2 ^ i.2)) ((b + 2) ^ d') →
      Enacts S M (i, unary b, V) (fromSivp room p b (ranks i b) V) ∧ R i ((b + bitSize p + 2) ^ d) V (ranks i b V)

/-- The constants and the programs in the hypothesis of Theorem 21.2; the reduction is a host `S` for a given one. -/
structure Improver : Type 1 where
  c : ℕ
  n₀ : ℕ
  M : Crypto.Prog Empty Empty
  C : ℕ
  S : Crypto.Prog Empty Empty → Crypto.Prog Empty Empty
  d : ℕ

/-- The hypothesis of Theorem 21.2 holds of `x` with the guest `M`, for `ε` and the rank `n`, and the reduction
satisfies `Runs`. -/
@[expose] def Improver.Meets (x : Improver) (M : Crypto.Prog Empty Empty) (ε : ℝ) (n : ℕ × ℕ → ℕ)
    (Runs : (ℕ × ℕ → Prop) → Crypto.Prog Empty Empty → ℕ → Prop) : Prop :=
  let d := x.d * (M.length.size + 1)
  0 < ε ∧ ε < 1 ∧ 1 ≤ x.c ∧ (∃ f, ImprovesWith G ε x.c x.n₀ n f x.M x.C (x.S M) d) ∧
    Plugged x.S ∧ Runs (InStep x.c x.n₀) (x.S M) d

section
variable (K c θ : ℝ) (n₀ : ℕ) {I' : ℕ × ℕ → Type} {O' : ∀ i, I' i → Type} [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)]
  (P' : ∀ i, Search (I' i) (O' i)) (x : Improver)

/-- Item (a), if `M` reduces to `P'`. -/
@[expose] def FromSvp [Invert.Methods] [Means] [P02.Prep.Angles] [Draw.Reals] [P02.Rand.Logs] (C : ℕ) : Prop :=
  θ₁ * K₁ < 2 → NearLinearReduction G (InBetter K c n₀) (fun i => SVP i.1 (i.1 ^ c * (2 ^ i.2) ^ θ)) P' M d →
  x.Meets G M (1 - θ₁ * K₁ / 2) (rankAt K₁ c₁ ·.1 - 1) (SvpRuns K₁ θ₁ c₁ e G · R M d C)

/-- Item (b), if `M` reduces to `P'`. -/
@[expose] def FromSivp : Prop := 2 * θ₁ * K₁ < 1 →
  NearLinearReduction G (InBetter K c n₀) (fun i => SIVP i.1 (i.1 ^ c * (2 ^ i.2) ^ θ)) P' M d →
  x.Meets G M (1 - 2 * θ₁ * K₁) (rankAt K₁ c₁ ·.1) (SivpRuns K₁ c₁ G · R M d)

end

/-- What is obtained if the given solver is for `SIVP`, `GapSVP` or SVP, in one rank or in all ranks. -/
structure Improvers : Type 1 where
  (sivp gap svp sivpAll gapAll svpAll : Improver)

/-- Theorem 4.7 -/
@[expose] def BySvpSivp [Draw.Reals] [P02.Rand.Logs] [P02.Reals] : Making G := fun i b V U =>
  ∃ s, MadeOf U V s (ceilLog (2 ^ i.2 : ℚ))
    (fun B => .asking (solBd (ceilLog (2 ^ i.2 : ℚ))) (P02.Five.svpSivp (2 ^ i.2) B))
    (HasIndependentColumns (d := i.1)) b

/-- Corollary 18.9 -/
@[expose] def BySivpSvp [Means] [P02.Prep.Angles] [Draw.Reals] [P02.Rand.Logs] (C : ℕ) : Making G := fun i b V U =>
  ∃ s, SivpMade C i.1 (2 ^ i.2) s b V U

end QL.P03
