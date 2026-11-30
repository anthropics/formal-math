/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import PaperDefs.P01.PartOne
public import PaperDetails.P01.Hiding
public import PaperDetails.P01.Subroutines
public import Mathlib.Data.Set.Card
public import Mathlib.Order.SymmDiff

/-! # Paper 1, Part 1: the steps toward Theorems 1.1 and 1.4

Theorem 4.11 (Algorithm 4.10, in `Lifting`) and the iterative step of Section 1.4 (a round in the proof of Proposition
7.5) give the law of the output of the printed algorithm. The other statements on algorithms say, as printed, that there
is an algorithm or a circuit. In Theorem 3.5 and Proposition 3.8, `2^κ` is the modulus. The definitions are in
`ClassState`, `Subroutines`, `Circuits`, `Lifting`, `Hiding`, `GateSets` and `Preparation`. -/

@[expose] public section

namespace QL.P01

open Crypto Matrix Real

/-! ## Isometries that act trivially on `J♯ / 2J` -/

/-- Proposition 2.1 (Minkowski's lemma): an isometry `h` of a lattice `L` with `(h - 1) L ⊆ 4 L` is the identity. -/
def Proposition_2_1 : Prop := ∀ r (S : Square r ℚ) (h : Square r), S.PosDef →
  (h.map (↑) : Square r ℚ)ᵀ * S * h.map (↑) = S → (∃ v, h - 1 = 4 • v) → h = 1

/-- Proposition 2.3, (a) to (d): the isometries `h` of `J` with `(h - 1) J♯ ⊆ 2J` are the `1 - 2p`; the `p` form a
finite Boolean algebra; the lattices `p J♯ = p J` are the unimodular summands. -/
def Proposition_2_3 : Prop := ∀ r (G : Square r), IsGramMatrix G →
  let image (p : Square r) := LinearMap.range p.mulVecLin
  -- (a)
  (∀ h, hᵀ * G * h = G → (∃ x : Square r, h - 1 = 4 • (x * G)) → h = 1) ∧
  -- (b)
  Set.BijOn (1 - 2 • ·) (projections G) {h | hᵀ * G * h = G ∧ ∃ x : Square r, h - 1 = 2 • (x * G)} ∧
  -- (c)
  ((∀ p ∈ projections G, ∀ p' ∈ projections G, p * p' = p' * p ∧ p * p' ∈ projections G ∧
      p - p * p' ∈ projections G ∧ p + p' - p * p' ∈ projections G ∧
      (1 - 2 • p) * (1 - 2 • p') = 1 - 2 • (p + p' - 2 • (p * p'))) ∧
    (projections G).Finite ∧ (∃ _ : BooleanAlgebra (projections G), (∀ p p' : projections G, p' ≤ p ↔ p.1 * p' = p') ∧
      (⊥ : projections G).1 = 0 ∧ ∀ p p' : projections G, (symmDiff p p').1 = p.1 + p' - 2 • (p.1 * p')) ∧
    (atoms G).ncard ≤ r ∧ ∀ p ∈ projections G, p = ∑ᶠ p' ∈ {p' ∈ atoms G | p * p' = p'}, p') ∧
  -- (d); first, `image p` is `p J♯`
  (∀ p ∈ projections G, ∀ v, v ∈ image p ↔ ∃ n, p.map (↑) *ᵥ dualVector G n = fun i => (v i : ℚ)) ∧
  Set.BijOn image (projections G) {L | G.toBilin'.IsSummand L ⊤ ∧ IsUnimodular G L} ∧
  (∀ p ∈ projections G, p ∈ atoms G ↔ G.toBilin'.IsIndecomposable (image p)) ∧
  ∀ u, u ⬝ᵥ G *ᵥ u = 1 → vecMulVec u u * G ∈ atoms G ∧ image (vecMulVec u u * G) = ℤ ∙ u

/-! ## The class state -/

open Classical in
/-- Theorem 3.5, with `κ = k + 1`: the basis states of distinct pairs are distinct, `Θ` is a unit vector, and it hides
`H`: for `Δ(x) |a, M, T⟩ = |(1 + 2X) a, M, T⟩` the inner product `⟨Θ, Δ(x) Θ⟩` is `1` if the class of `x` lies in `H`,
and `0` otherwise. As `Δ(x)` permutes the basis states `l`, this product is `∑ conj(Θ(Δ(x) l)) Θ(l)`. The other
clauses on `x` are from Lemma 2.5 (b) and (d): the maps `1 + 2X` are bijections of `J♯ / 2^κ J`, they correspond one to
one to the elements of `Γ`, and the product (2.1) is their composition, so that `Γ` is a group that acts faithfully;
`H` consists of the elements whose action an isometry `h` of `J` induces. -/
def Theorem_3_5 : Prop := ∀ r (G : Square r) (k ν : ℕ) (s sStar : ℝ), IsGramMatrix G → 1 ≤ k → r ≤ ν → 0 < s →
  0 < sStar →
  Submodule.span ℚ (dualVector G '' {n | √(form G (dualVector G n) (dualVector G n) : ℚ) ≤ sStar}) = ⊤ →
    let Θ := classState G (k + 1) ν s sStar
    let act := actionOnClasses G (k + 1)
    let classOf (x : Square r) : Sieve.Gamma G k := ⟨x.map (↑)⟩
    (basisPairs r ν).InjOn (basisState G (k + 1)) ∧ (Function.support Θ).Finite ∧ innerProduct Θ Θ = 1 ∧
      ∀ x : Square r, (act x : _ → _).Bijective ∧
        (innerProduct (fun l => Θ (act x ∘ l.1, l.2)) Θ = if classOf x ∈ hiddenSubgroup G k then 1 else 0) ∧
        (∀ y, act x = act y ↔ classOf x = classOf y) ∧ (∀ y, act (x + y + 2 • (x * G * y)) = act x ∘ₗ act y) ∧
        (classOf x ∈ hiddenSubgroup G k ↔ ∃ h : Square r, hᵀ * G * h = G ∧ ∀ n n',
          dualVector G n' = h.map (↑) *ᵥ dualVector G n → act x (Submodule.Quotient.mk n) = Submodule.Quotient.mk n')

/-- Proposition 3.8: over every set of gates as in Definition A.8, a program writes, from `r`, `β`, `R`, `d`, `κ` and
`ε`, a unitary circuit that reads `G` and `(χ_i)` and maps `|0⟩` to within `δ` of `Θ ⊗ |0⟩`. For unit vectors,
`1 - δ²/2 ≤ |⟨Θ, Ψ⟩|` says that the distance is at most `δ` up to a global phase (Convention A.9). The output
register holds the basis state `|a, M, T⟩`; all other qubits are in `|0⟩`. As `β` counts the bits of `ε`,
`ln(1/ε) ≤ β`. The integer parameters are given in unary. -/
def Proposition_3_8 : Prop := ∀ 𝒢 : GateSet, 𝒢.Elementary → ∃ (P : Prog Empty Empty) (C : ℕ),
  ∀ (r β : ℕ) (R : ℚ) (d κ : ℕ) (ε : ℚ),
    let ν := 4 * r * d
    let δ := √(3 * (ν + r + r * ν) * exp (-d)) + ε
    1 ≤ r → 2 ≤ R → 0 < ε → ε ≤ 1 / 2 → bitSize (R, ε) ≤ β → 9 + 4 * log r ≤ d → 2 * d * R ≤ 2 ^ κ →
    (∃ G X : Square r, IsSummandsInput G X β R) →
    DeterministicTime P (unary r, unary β, R, unary d, unary κ, ε)
      ((β + d + κ + 2) ^ C)
      fun 𝒞 : Common.QuantumCircuit 𝒢.Gate => 𝒞.WellFormed ∧ 𝒞.Unitary ∧
        ∀ G X : Square r, IsSummandsInput G X β R → bitSize (G, X) ≤ 𝒞.inputQubits ∧ ∃ code, WritesClasses G κ code ∧
          1 - δ ^ 2 / 2 ≤ ‖innerProduct (classState G κ ν √(d * R) √(d * R * (r + 2 * d) / 3)) fun l =>
            finalAmplitude 𝒞 (bitsOf (G, X)) (bitsOf (code ∘ l.1, l.2))‖

/-! ## Generators of `H`, and the unimodular summands -/

open Common Sieve F2 in
/-- Theorem 4.11, with `k = κ - 1`. `Prep` is any unitary operator `V` that keeps the qubits of `x` (`WellFormed`; so
`Prep |0⟩` is a unit vector), taken as one further gate. One circuit of size `N (Q + 2)^C`, which a program lists
without being given `V`, applies `Prep` at most `N` times and never its inverse, reads `G` modulo `2^k` and `x`, and its
output has the law of the output of Algorithm 4.10, for one method of computing the basis in Step 1. For every method,
this output generates `H` with probability at least `1 - 1/16 - N ε₁`. (A circuit of size `Q` in the place of `V` adds
at most `N Q` gates.) Sizes count the qubits too, and `Q` also bounds `r` and `k`. -/
def Theorem_4_11 : Prop := ∃ method : Elimination, ∀ 𝒢 : GateSet, 𝒢.Elementary → ∃ (P : Prog Empty Empty) (C : ℕ),
  ∀ (r k Q dataBits qubits ancillas : ℕ) (V : unitaryGroup (BitVec (dataBits + qubits + 0)) ℂ)
    (gates : List (Placed (dataBits + r * r * k + qubits + ancillas) 𝒢.Gate)),
  let D := givenWithGate V gates
  let N := copies r (k + 1)
  1 ≤ r → r ≤ Q → 1 ≤ k → k ≤ Q → D.prep.WellFormed → D.action.WellFormed → D.prep.size ≤ Q → D.action.size ≤ Q →
  (∃ G x Δ ε₁, PreparesHidingState D G x Δ ε₁) →
  ∃ 𝒞 : QuantumCircuit (𝒢.adjoin V).Gate,
    𝒞.WellFormed ∧ 𝒞.IsUniform P (UnaryNumber.mk r, UnaryNumber.mk Q, UnaryNumber.mk k, D) ((Q + 2) ^ C) ∧
    𝒞.size ≤ N * (Q + 2) ^ C ∧ 𝒞.gates.countP (·.gate.1 = 0) ≤ N ∧ 𝒞.gates.countP (·.gate.1 = 1) = 0 ∧
    ∀ G x Δ ε₁, PreparesHidingState D G x Δ ε₁ →
      let input := bitsOf ((G.map (↑) : Square r (ZMod (2 ^ k))), x)
      let law (step1 : Elimination) : PMF (Fin r → Gamma G k) := liftLaw Δ (D.state x) step1.basis (k - 1)
      input.length ≤ 𝒞.inputQubits ∧ (∀ S, circuitProbability 𝒞 input (bitsOf '' S) = (law method).prob S) ∧
        ∀ other, 1 - 1 / 16 - N * ε₁ ≤ (law other).prob {L | GenerateHidden L}

/-- Theorem 5.2: over every set of gates as in Definition A.8, a uniform circuit of size `N(r, R) poly(β)` always
returns a sorted list of pairwise orthogonal unimodular summands, and with probability at least `3/4` the list of all
indecomposable ones. The size counts qubits and operations; `poly(β)` is `(β + 2)^C`; `r` and `β` are given in unary;
an integer of the output has `(β + 2)^e` words. -/
def Theorem_5_2 : Prop := ∀ 𝒢 : GateSet, 𝒢.Elementary → ∃ (P : Prog Empty Empty) (C e : ℕ),
  ∀ (r β : ℕ) (R : ℚ), 1 ≤ r → r ≤ β → 2 ≤ R → bitSize R ≤ β → (∃ G X : Square r, IsSummandsInput G X β R) →
    let words := (β + 2) ^ e
    ∃ 𝒞 : Common.QuantumCircuit 𝒢.Gate,
      𝒞.WellFormed ∧ 𝒞.IsUniform P (UnaryNumber.mk r, UnaryNumber.mk β, R) ((β + 2) ^ C) ∧
      𝒞.size ≤ Sieve.parN r R * (β + 2) ^ C ∧ ∀ G X : Square r, IsSummandsInput G X β R →
        bitSize (G, X) ≤ 𝒞.inputQubits ∧
        circuitProbability 𝒞 (bitsOf (G, X)) (listString words '' {l | IsSummandList G words l}) = 1 ∧
        3 / 4 ≤ circuitProbability 𝒞 (bitsOf (G, X)) (listString words '' {l | IsSummandList G words l ∧
          ∀ L, L ∈ l.map rowSpan ↔ G.toBilin'.IsSummand L ⊤ ∧ IsUnimodular G L ∧ G.toBilin'.IsIndecomposable L})

/-! ## The decoder, Gaussian sampling and short dual vectors -/

/-- Proposition 6.3: over every set of gates as in Definition A.8, a uniform circuit of size `N(m + 1, 145 m²) poly(β)`
returns an element `z ∈ t + Λ` with `‖z‖ < 1/2`, or `none`. There is at most one such `z`; if there is one, it is
returned with probability at least `1 - ε`. The conventions are those of Theorem 5.2. -/
def Proposition_6_3 : Prop := ∀ 𝒢 : GateSet, 𝒢.Elementary → ∃ (P : Prog Empty Empty) (C : ℕ),
  ∀ (m β : ℕ) (ε : ℚ), 1 ≤ m → m ≤ β → 0 < ε → ε ≤ 1 / 2 → bitSize ε ≤ β →
    (∃ (G X : Square m) (t : Fin m → ℚ), IsTargetInput G X t β) →
    ∃ 𝒞 : Common.QuantumCircuit 𝒢.Gate,
      𝒞.WellFormed ∧ 𝒞.IsUniform P (UnaryNumber.mk m, UnaryNumber.mk β, ε) ((β + 2) ^ C) ∧
      𝒞.size ≤ Sieve.parN (m + 1) (145 * m ^ 2) * (β + 2) ^ C ∧
      ∀ (G X : Square m) (t : Fin m → ℚ), IsTargetInput G X t β → bitSize (G, X, t) ≤ 𝒞.inputQubits ∧
        circuitProbability 𝒞 (bitsOf (G, X, t)) (bitsOf '' {o : Option _ | ∀ z ∈ o, IsSmallError G t z}) = 1 ∧
        ∀ z, IsSmallError G t z → (∀ z', IsSmallError G t z' → z' = z) ∧
          1 - ε ≤ circuitProbability 𝒞 (bitsOf (G, X, t)) {bitsOf (some z)}

/-- Proposition 7.3: Gaussian samples for a second inner product, with the bound `N(m + 1, 145 m²) poly(β)`. -/
def Proposition_7_3 : Prop := SamplesWithWidth (E := Unit) (fun _ _ => True) fun m _ => Sieve.parN (m + 1) (145 * m ^ 2)

/-- Proposition 7.4. -/
def Proposition_7_4 : Prop := ∃ P C, HalvesDualSets P C

/-- Proposition 7.5: from the Gram matrix alone, `m` independent dual vectors of norm at most `12 m`, of at most
`2 (β + 2)^C` bits, or, with probability at most `ε`, `none` for «failure». -/
def Proposition_7_5 : Prop := ∃ P C, ∀ m ≥ 1, ∀ (G : Square m) (ε : ℚ), IsGramMatrix G → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
  CircuitQubitsAtMost P κ (G, ε) (decoderTime C m κ) ∧
    Returns P κ (G, ε) (decoderTime C m κ) (decoderTime C m κ) (OneSided (fun o : Option (Square m) => ∀ Y ∈ o,
      IsShortDualSet G Y ∧ bitSize Y ≤ 2 * (64 * κ + 2) ^ C) (· ≠ none) ε)

/-- Section 1.4, the analogue of Regev's iterative step: one round in the proof of Proposition 7.5, over any program
`P₀` as in Proposition 7.4. Let `lSq = ℓ²` be the largest squared norm of a row of `X`, `ℓ > 12 m`, and
`a = ⌈ℓ² / (12 m)²⌉`. The round applies `P₀` to the form `a b` and the set divided by `a`, and multiplies the output by
`a`; as `y / a` has the products `b(y, e_i)` for `a b`, neither step changes the integers that are written. A set of
norm at most `6 m` for `a b` becomes one of norm at most `ℓ/√2` for `b`. The program `P` has the law of the round, in
quasi-polynomial time `T(m, β)`; its output is `none` for «failure» with probability at most `ε`. -/
def Section_1_4_iterativeStep : Prop := ∀ P₀ C₀, HalvesDualSets P₀ C₀ → ∃ P C,
  ∀ m ≥ 1, ∀ (G X : Square m) (lSq ε : ℚ),
    IsGramMatrix G → IsLeast {R | IsDualSet G X R} lSq → (12 * m) ^ 2 < lSq → 0 < ε → ε ≤ 1 / 2 →
    let a : ℤ := ⌈lSq / (12 * m) ^ 2⌉
    IsGramMatrix (a • G) ∧ IsShortDualSet (a • G) X ∧
    (∀ Y, IsDualSet (a • G) Y ((6 * m) ^ 2) → IsDualSet G Y (lSq / 2)) ∧
    ∃ law : Set (Option (Square m)) → ℝ, HasOutputLaw P₀ (a • G, X, ε) law ∧
      OneSided (∀ Y ∈ ·, IsDualSet G Y (lSq / 2)) (· ≠ none) ε law ∧ ∀ κ,
        CircuitQubitsAtMost P κ (G, X, ε) (runningTime C m κ) ∧
          Returns P κ (G, X, ε) (runningTime C m κ) (runningTime C m κ) (· = law)

/-! ## Qubits -/

/-- Definition A.8: a qubit that is taken and a measurement cost a step each, so a bound for the steps of every
execution bounds the number of qubits. -/
def Statement_countedQubits : Prop :=
  ∀ (α β : Type) [Enc α] [Enc β] P κ (x : α) steps qubits (Φ : (Set β → ℝ) → Prop),
    Returns P κ x steps qubits Φ → CircuitQubitsAtMost P κ x steps

end QL.P01
