/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.Applications
public import PaperDetails.P01.Conjectures
public import PaperDetails.P01.LevelStates
public import PaperDetails.P01.Stabilizers
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Order.SymmDiff
public import PaperDetails.P01.FullRank

/-! # Paper 1, Part 5: the steps of the proofs, remarks and side sentences

The main theorems are in `PaperDefs/P01/PartFive`. Where the paper says that there is an algorithm or a circuit, so
does the statement. Corollary 36.5 is about the circuit of Construction 36.4, whose output is written out; Lemma A.1 and
the bases in Theorem 34.3 are about the function in the proof of Lemma A.1. Where Remark 42.2 and Section 31.4 speak of
«the algorithm of Theorem 31.1» (`Remark_42_2`, `Statement_leastScale`), the statement is for every program with the
property `Decomposes`.
Differences from the print: `docs/departures.md`. -/

@[expose] public section

namespace QL.P01

open Crypto Matrix Real
open Pair (Blocks spans)
open scoped Pointwise

/-! ## Section 31 and the abstract -/

/-- Abstract (module-LIP), with the output of Theorem 31.5: for modules of rank `u ≤ log m` as in Theorem 31.5, a
list of linear isometries in `m^(O(log m)) β^C` steps; with probability at least `1 - ε` it is not empty if there is
one. The list is that of the `φ_i`. -/
def Abstract_moduleIsometries_detailed : Prop := ∃ P, ∃ C d : ℕ, ∀ u ≥ 1, ∀ (a m : ℕ) (G G' Z Z' : Square m) (ε : ℚ),
  m = u * 2 ^ a → u ≤ logb 2 m → IsGramMatrix G → IsGramMatrix G' → Z ^ 2 ^ a = -1 → Z' ^ 2 ^ a = -1 →
  0 < ε → ε ≤ 1 / 2 → ∀ κ,
    Returns P κ (G, G', Z, Z', ε) ((m : ℝ) ^ (d * logb 2 m) * (64 * κ : ℕ) ^ C)
      (sharperTime C 1 m κ) <| OneSided (ε := ε)
      (fun l : List (Square m ℚ ⊕ Square m ℚ) => ∀ g ∈ l.filterMap Sum.getRight?, IsLinearIsometry G Z G' Z' g)
      fun l => (∃ g, IsLinearIsometry G Z G' Z' g) → l.filterMap Sum.getRight? ≠ []

/-- Abstract, and the text after Theorem 31.7: for Barnes-Wall lattices `X` of rank `4^j` in any scaling, some program
solves the problem of Theorem 31.7 (b), hence search LIP, within the bounds given there. Other scalings reduce to
that of (c): the number `a > 0` with `a^n det G = 2^(n/2)` is rational, and `a G` is an integer matrix with the
hypotheses of (c) and of (b). -/
def Abstract_barnesWall_detailed : Prop :=
  (∃ P C, ∀ n n' (G : Square n ℚ) (G' : Square n' ℚ) (ε : ℚ), IsScaledBarnesWall G →
    G'.PosDef → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
      Returns P κ (G, G', ε) (sharperTime C n n κ) (sharperTime C 1 n κ) <| AllOf (ε := ε)
        fun g => ∃ h : n = n', IsIsometry G ℤ^n (G'.submatrix (.cast h) (.cast h)) ℤ^n g) ∧
  ∀ n (G : Square n ℚ), IsScaledBarnesWall G → ∃ a > (0 : ℚ), a ^ n * G.det = 2 ^ (n / 2) ∧
    ∃ X : Square n, a • G = rational X ∧ IsScaledBarnesWall (rational X) ∧
      HasBinaryDiscriminant X ∧ IsGramMatrix X ∧ SpansMatrices (dualTwoStepGroup (rational X))

open Filter Asymptotics in
/-- Section 31.4, first half, for integral forms as in the paper of Ducas and van
Woerden. Their Conjectures 7.3 and 7.2, read as saying that quantum programs need time `2^(Θ(n))` at polynomial gap,
imply lower bounds `2^(cn)` with some `c > 0` for search LIP and, within a genus, for distinguishing LIP, family by
family. -/
def Abstract_conjecturesImplyBounds : Prop :=
  let IsLinear (f : ℕ → ℝ) := 0 ≤ f ∧ f =Θ[atTop] fun n => (n : ℝ)
  (∀ n Q, IsFamily n Q → (∃ f, IsLinear f ∧ SearchIsHard n Q f) → ∃ c > (0 : ℝ), SearchIsHard n Q (c * ·)) ∧
  ∀ n (Q : ∀ i, Fin 2 → Square (n i) ℚ), (∀ b, IsFamily n (Q · b)) →
    ((∀ i, SameInvariants (Q i 0) (Q i 1)) → ∃ f, IsLinear f ∧ DistinguishingIsHard n Q f) →
    (∀ i, SameGenus (Q i 0) (Q i 1)) → ∃ c > (0 : ℝ), DistinguishingIsHard n Q (c * ·)

/-- Section 31.4: the bound for search LIP fails for `ℤ^n` and for the Barnes-Wall lattices of rank `4^j`; their gaps
are of the order of `n^(1/2)` and `n^(1/4)`. -/
def Statement_searchBoundFails : Prop :=
  SearchBoundFails (fun _ Q => EquivalentOver ℤ ℚ Q 1) (1 / 2) ∧ SearchBoundFails (fun _ => IsScaledBarnesWall) (1 / 4)

/-- Section 31.4: for rational `S` and `g ≥ 2` the bound for distinguishing LIP fails for the pairs `scalePair S g`, by
one program for all sequences of pairs, `c` and `a`; they have the same arithmetic invariants; their gaps are
polynomial in the rank if this holds for `g` and the gap of `Λ`. -/
def Statement_distinguishingBoundFails : Prop :=
  (∃ P, ∀ (m : ℕ → ℕ) (S : ∀ i, Square (m i) ℚ) (g : ℕ → ℕ), StrictMono m → (∀ i, (S i).PosDef) → (∀ i, 2 ≤ g i) →
    ∀ c > (0 : ℝ), ∀ a, Distinguishes P (fun i => m i + m i) (fun i => scalePair (S i) (g i)) a (c * ·)) ∧
  (∀ m (S : Square m ℚ) g, S.PosDef → 2 ≤ g → SameInvariants (scalePair S g 0) (scalePair S g 1)) ∧
  ∀ a : ℕ, ∃ a' : ℕ, ∀ m ≥ 2, ∀ (S : Square m ℚ) g, S.PosDef → 2 ≤ g → g ≤ m ^ a → gap S ≤ m ^ a →
    ∀ b, gap (scalePair S g b) ≤ (m + m) ^ a'

open Filter in
/-- Section 31.4: the bound for search LIP fails for the Construction A lattices of uniformly random codes of even
length `n` and dimension `n/2` over `𝔽_p`, `p ≥ n`. With probability `1 - o(1)` the gap is of the order of `1`, and one
program, which is not given `p`, solves the problem within `2^(cn)` steps on inputs of at most `n^a` words. -/
def Statement_randomCodes : Prop := ∃ P, ∀ δ > (0 : ℝ), ∀ c > (0 : ℝ), ∀ a : ℕ, ∀ᶠ n : ℕ in atTop, Even n →
  ∀ p : ℕ, p.Prime → n ≤ p →
    let Codes := {C : Submodule (ZMod p) (Fin n → ZMod p) // Module.finrank (ZMod p) C = n / 2}
    (1 - δ) * Nat.card Codes ≤ Nat.card {C : Codes // ∀ Q, IsConstructionA C.1.toAddSubgroup Q →
      gap Q ∈ Set.Icc (1 / 2) 4 ∧ ∀ Q', EquivalentOver ℤ ℚ Q' Q → SolvesOnShort P (n ^ a) (Q, Q') (2 ^ (c * n))
        fun U : Square n => IsUnit U ∧ (rational U)ᵀ * Q * rational U = Q'}

/-- Section 31.4: to have the same arithmetic invariants is to be in the same genus. -/
def Statement_invariantsAreGenus : Prop :=
  ∀ r (S S' : Square r ℚ), S.PosDef → S'.PosDef → (SameInvariants S S' ↔ SameGenus S S')

/-- Section 31.4, the reason why the bound for distinguishing LIP fails: the least `s(P)` is computed, by one function
`least` in polynomial time, from the Gram matrix and the output of the algorithm of Theorem 31.1; its value for the
first lattice of a pair is `g²` times that for the second. -/
def Statement_leastScale : Prop :=
  (∃ least : ∀ {m}, Square m ℚ × Blocks m → ℚ, FP (fun x : Σ m, Square m ℚ × Blocks m => x.2) (least ·.2) ∧
    ∀ P C, Decomposes P C → ∀ m ≥ 1, ∀ (G : Square m ℚ) (ε : ℚ), G.PosDef → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
      Returns P κ (G, ε) (sharperTime C m m κ) (sharperTime C 1 m κ)
        (OneSided (AreBlocks G) (fun V => IsLeastScale G (least (G, V))) ε)) ∧
  ∀ m ≥ 1, ∀ (S : Square m ℚ) (g : ℕ), S.PosDef → 2 ≤ g →
    ∃ s, IsLeastScale (scalePair S g 0) (g ^ 2 * s) ∧ IsLeastScale (scalePair S g 1) s

/-! ## Stabilizers, class states, generators (Sections 32 to 37) -/

/-- Theorem 32.16: size, space and output. -/
def Theorem_32_16 : Prop := ∀ 𝒢 : GateSet, 𝒢.Elementary → ∃ P C,
  ∀ (p : StabilizerParameters 𝒢.Gate) (T : ℕ), p.Admissible T → FindsStabilizer P C p T

/-- Theorem 32.16: the circuit applies `Prep` at most `𝖲` times. As in Theorem 4.11, `Prep` is any unitary operator `V`
that keeps the data qubits, taken as one further gate; a gate is written as its number, so the program is given nothing
of `V`. -/
def Theorem_32_16_applications : Prop := ∀ 𝒢 : GateSet, 𝒢.Elementary → ∃ P C,
  ∀ (p₀ : StabilizerParameters 𝒢.Gate) V (T : ℕ),
    let p : StabilizerParameters (𝒢.adjoin V).Gate := { p₀ with circuits := givenWithGate V p₀.circuits.actGates }
    p.Admissible T → Nonempty (StabilizerInput p T) → FindsStabilizer P C p T ∧
      AppliesAtMost 𝒢 V P (UnaryNumber.mk p.n, UnaryNumber.mk T, p) ((T + 2) ^ C) p.copies

/-- Theorem 33.2, (a) to (d): the isometries `h` of `L` with `(h - 1) L ⊆ 2N` are the `1 - 2p`; the `p` form a finite
Boolean algebra; the `p L` are the orthogonal summands of `L` in `N`; decompositions into indecomposable lattices are
unique. -/
def Theorem_33_2 : Prop := ∀ r (G : Square r ℚ) (N L : Sublattice r), IsPair G N L →
  let 𝔅 := projectionsInto G L N
  (∀ h : GL (Fin r) ℚ, IsIsometry G L G L h.1 → h.1 - 1 ∈ (4 : ℤ) • homs L N → h = 1) ∧
  Set.BijOn (1 - 2 • ·) 𝔅 (Units.val '' isometryGroup G L [] ((2 : ℤ) • homs L N)) ∧
  ((∀ p ∈ 𝔅, ∀ p' ∈ 𝔅, p * p' = p' * p ∧ p * p' ∈ 𝔅 ∧ p - p * p' ∈ 𝔅 ∧ p + p' - p * p' ∈ 𝔅) ∧
    𝔅.Finite ∧ ∃ _ : BooleanAlgebra 𝔅, ∀ p p' : 𝔅, (p' ≤ p ↔ p.1 * p'.1 = p'.1) ∧
      (symmDiff p p').1 = p.1 + p'.1 - 2 • (p.1 * p'.1) ∧ (1 - 2 • p.1) * (1 - 2 • p'.1) = 1 - 2 • (symmDiff p p').1) ∧
  Set.BijOn (image · L) 𝔅 {P | G.toBilin'.IsSummand P L ∧ P ≤ N} ∧
  (∀ p ∈ 𝔅, (p ≠ 0 ∧ ∀ p' ∈ 𝔅, p * p' = p' → p' = 0 ∨ p' = p) ↔ G.toBilin'.IsIndecomposable (image p L)) ∧
  ∃! D : Set (Sublattice r), (∀ P ∈ D, G.toBilin'.IsIndecomposable P) ∧ D.Pairwise (Orthogonal G) ∧ sSup D = L

open Classical in
/-- Theorem 33.7: (a) class states are unit vectors, equal for isomorphic lattices with level structure and orthogonal
otherwise; (b) `U_γ Θ(L, ψ) = Θ(L, γ ψ)`; (c) an isometry `h` that keeps `ker ψ` induces an automorphism `h̄`, which
determines it, and `Θ(L, ψ)` hides the group of the `h̄` for the `h` that respect `Ω`. -/
def Theorem_33_7 : Prop := ∀ r ν (s sStar : ℝ) (V : Type) [AddCommGroup V] [Finite V] (G G' : Square r ℚ)
    (Ω Ω' : EndomorphismStructure r) (L L' : Sublattice r) (ψ : L →ₗ[ℤ] V) (ψ' : L' →ₗ[ℤ] V),
  r ≤ ν → 0 < s → 0 < sStar → IsLevelData G Ω sStar ψ → IsLevelData G' Ω' sStar ψ' →
  Ω.map Finset.card = Ω'.map Finset.card →
    let Θ := levelState G Ω s sStar ν ψ
    let Θ' := levelState G' Ω' s sStar ν ψ'
    let kernel := (LinearMap.ker ψ).map L.subtype
    let Induces (h : GL (Fin r) ℚ) (γ : V ≃ₗ[ℤ] V) := Carries h.1 (γ.toLinearMap ∘ₗ ψ) ψ
    (innerProduct Θ Θ = 1 ∧ innerProduct Θ' Θ' = 1 ∧
      if ∃ g, IsIsometry G L G' L' g ∧ Respects g Ω Ω' ∧ Carries g ψ ψ' then Θ = Θ' else innerProduct Θ Θ' = 0) ∧
    (∀ γ, moved γ Θ = levelState G Ω s sStar ν (γ ∘ ψ)) ∧
    (∀ h : GL (Fin r) ℚ, IsIsometry G L G L h.1 → image h.1 kernel = kernel → ∃! γ, Induces h γ) ∧
    (∀ h h' γ, IsIsometry G L G L h.1 → IsIsometry G L G L h'.1 → Induces h γ → Induces h' γ → h = h') ∧
    ∃ H : Subgroup (V ≃ₗ[ℤ] V),
      (∀ γ, γ ∈ H ↔ ∃ h, IsIsometry G L G L h.1 ∧ Respects h.1 Ω Ω ∧ image h.1 kernel = kernel ∧ Induces h γ) ∧
      ∀ γ, innerProduct Θ (moved γ Θ) = if γ ∈ H then 1 else 0

/-- Lemma A.1, for the function `basisOfFullRank` of its proof: it is computed in polynomial time, and its rows are the
coordinates of a size-reduced basis whose Gram-Schmidt vectors are no longer than those of the full-rank set and whose
Gram matrix has polynomially many bits. -/
def Lemma_A_1 : Prop :=
  FP (fun x : FullRank => (x.G, x.V)) (fun x => basisOfFullRank x.G x.V) ∧ ∃ C : ℕ, ∀ x : FullRank,
    let e := rational (basisOfFullRank x.G x.V)
    IsUnit (basisOfFullRank x.G x.V).det ∧ GramSchmidtNoLonger x.G e (rational x.V) ∧
      (∃ eGS, IsSizeReduced x.G e eGS) ∧ bitSize (e * x.G * eᵀ) ≤ (bitSize (x.G, x.V) + 2) ^ C

/-- Theorem 34.3: under (Smoothing) and (Samples) a program writes a unitary circuit that maps `|0⟩` to within `δ` of
`Θ ⊗ |0⟩`, where `Θ` is the class state of `L → L / M`. For unit vectors (Theorem 33.7 (a)), `1 - δ²/2 ≤ |⟨Θ, Ψ⟩|` says
that the distance is at most `δ` up to a global phase (Convention A.9). The bases for the encoding of the classes are
computed as in Lemma A.1, applied to the given basis of `L` and to the basis `(G Bᵀ)⁻¹` of `M♯` that is dual to the
given basis of `M`; so they are computed from the input in polynomial time, with Gram-Schmidt vectors no longer than
those of `(v_i)` and `(v'_i)`. The program is not told the type of `Ω`. -/
def Theorem_34_3 : Prop :=
  let e {r β R₁sq} (x : ClassInput r β R₁sq) := basisFromSet x.G 1 (of x.v)
  let e' {r β R₁sq} (x : ClassInput r β R₁sq) := basisFromSet x.G (x.G * (of x.B)ᵀ)⁻¹ (of x.v')
  FP (fun x : Σ r β R₁sq, ClassInput r β R₁sq => x.2.2.2.data) (fun x => (e x.2.2.2, e' x.2.2.2)) ∧
  (∀ {r β R₁sq} (x : ClassInput r β R₁sq), GramSchmidtNoLonger x.G (e x) x.v ∧ GramSchmidtNoLonger x.G (e' x) x.v') ∧
  ∀ 𝒢 : GateSet, 𝒢.Elementary → ∃ (P : Prog Empty Empty) (C : ℕ), ∀ (r β d ν : ℕ) (ε aSq R₁sq : ℚ),
    let s := √(aSq * R₁sq)
    let sStar := √(aSq * R₁sq * (r + 2 * d) / 3)
    let δ := √(8 * r * ν * exp (-d)) + ε
    1 ≤ r → 9 ≤ d → 0 < aSq → 0 < ε → ε ≤ 1 / 2 → bitSize ε ≤ β → bitSize aSq ≤ β → bitSize R₁sq ≤ β →
    64 / 15 * log (13 * r * √(r + 2 * d)) ≤ π * aSq → 8 * d * (r + 2 * d) * exp (π * aSq / 32) ≤ ν →
    Nonempty (ClassInput r β R₁sq) →
    DeterministicTime P (unary r, unary β, unary ν, d, ε, aSq, R₁sq) ((β + ν + 2) ^ C)
      fun 𝒞 : Common.QuantumCircuit 𝒢.Gate => 𝒞.WellFormed ∧ 𝒞.Unitary ∧
        ∀ x : ClassInput r β R₁sq, bitSize x.data ≤ 𝒞.inputQubits ∧ ∃ code : ℤ^r → Fin r → ℤ,
          EncodesClasses x.G _ (.span ℤ (.range x.B)) (e x) (e' x) code ∧
          1 - δ ^ 2 / 2 ≤ ‖innerProduct (levelState x.G x.Ω s sStar ν code)
            fun l => finalAmplitude 𝒞 (bitsOf x.data) (bitsOf l)‖

/-- Proposition 35.3, the assertions on `𝔯` and `O(L; 𝔮)`: the first sentences of (a) and (c), and (d), (e). -/
def Proposition_35_3 : Prop := ∀ r (G : Square r ℚ) (N L : Sublattice r) (Ω : EndomorphismStructure r), IsPair G N L →
  let 𝔯 := operatorRing L N Ω
  let 𝔅 := projectionsInto G L N ∩ 𝔯
  (1 ≤ Module.finrank ℤ 𝔯 ∧ Module.finrank ℤ 𝔯 ≤ r ^ 2 ∧ ∀ c : ℤ, 1 ≤ c → 𝔯 ⊓ c • homs L N = c • 𝔯) ∧
  (∀ 𝔮 j₀, IsAdmissibleChain 𝔯 𝔮 j₀ →
    IsFiniteTwoGroup (isometryGroup G L Ω (𝔮 0)) ∧ ∀ h ∈ isometryGroup G L Ω (𝔮 0), image h.1 N = N) ∧
  (∀ 𝔮 f, 𝔮 ≤ 𝔯 → (2 : ℤ) • 𝔯 ≤ 𝔮 → 𝔮 * 𝔮 ≤ 𝔮 → 1 ≤ f → 𝔮 ^ f ≤ (2 : ℤ) • 𝔯 → 𝔮 ^ (r + 1) ≤ (2 : ℤ) • 𝔯) ∧
  ((∀ A ∈ Ω, A.card = 1) → Set.BijOn (1 - 2 • ·) 𝔅 (Units.val '' isometryGroup G L Ω ((2 : ℤ) • 𝔯)) ∧
    ∀ p ∈ 𝔅, ∀ p' ∈ 𝔅, p * p' ∈ 𝔅 ∧ p - p * p' ∈ 𝔅 ∧ p + p' - p * p' ∈ 𝔅)

open Classical in
/-- Proposition 35.3, the assertions on `L / M` for `M = 2^κ N`. (a) The `X ∈ 𝔫` map `M` into itself, and induce zero
exactly for `X ∈ 2^κ 𝔫`; for `X ∈ 𝔯` exactly for `X ∈ 2^κ 𝔯`. (b) The automorphisms that the `1 + X` with `X ∈ 𝔮_j`
induce form normal subgroups `Γ_j` of the finite `2`-group `Γ_0`, with `Γ_ℓ = 1`; `X ↦ 1 + X` induces an injective
homomorphism of the `𝔽₂`-vector space `𝔮_j / 𝔮_(j+1)` into `Γ_j / Γ_(j+1)`, which is onto by the definition of `Γ_j`;
for `j₀ = 0` the series is central. (c) `h ↦ h̄` embeds `O(L; 𝔮)` in `Γ_0`, and class states hide the image. Here
`term j` is `𝔮_j`, continued by `𝔮_(j₀+i) = 2^(i+1) 𝔯`, and `ℓ = j₀ + κ - 1`. -/
def Proposition_35_3_automorphisms : Prop := ∀ r (G : Square r ℚ) (N L : Sublattice r) (Ω : EndomorphismStructure r)
    (𝔮 : ℕ → Submodule ℤ (Square r ℚ)) (j₀ κ : ℕ), IsPair G N L → IsAdmissibleChain (operatorRing L N Ω) 𝔮 j₀ → 2 ≤ κ →
  let 𝔯 := operatorRing L N Ω
  let M := (2 : ℤ) ^ κ • N
  let ψ := (M.submoduleOf L).mkQ
  let Induces (X : Square r ℚ) (γ : _ ≃ₗ[ℤ] _) := Carries X (γ.toLinearMap ∘ₗ ψ) ψ
  let term j := if j < j₀ then 𝔮 j else (2 : ℤ) ^ (j - j₀ + 1) • 𝔯
  (∀ X ∈ homs L N, X ∈ homs M M ∧ (X ∈ homs L M ↔ X ∈ (2 : ℤ) ^ κ • homs L N)) ∧
  (∀ X ∈ 𝔯, X ∈ homs L M ↔ X ∈ (2 : ℤ) ^ κ • 𝔯) ∧
  ∃ Γ : ℕ → Subgroup ((L ⧸ M.submoduleOf L) ≃ₗ[ℤ] (L ⧸ M.submoduleOf L)),
    (∀ X ∈ 𝔮 0, ∃ γ, Induces (1 + X) γ) ∧ (∀ j γ, γ ∈ Γ j ↔ ∃ X ∈ term j, Induces (1 + X) γ) ∧
    Finite (Γ 0) ∧ IsPGroup 2 (Γ 0) ∧ (∀ j, Γ j ≤ Γ 0 ∧ ((Γ j).subgroupOf (Γ 0)).Normal) ∧ Γ (j₀ + κ - 1) = ⊥ ∧
    (∀ j < j₀ + κ - 1, term (j + 1) ≤ term j ∧ (2 : ℤ) • term j ≤ term (j + 1) ∧ ∀ X ∈ term j, ∀ X' ∈ term j, ∀ γ γ',
      Induces (1 + X) γ → Induces (1 + X') γ' → (γ⁻¹ * γ' ∈ Γ (j + 1) ↔ X - X' ∈ term (j + 1)) ∧
        ∀ γ'', Induces (1 + (X + X')) γ'' → γ''⁻¹ * (γ * γ') ∈ Γ (j + 1)) ∧
    (j₀ = 0 → ∀ j, ∀ g ∈ Γ 0, ∀ γ ∈ Γ j, g * γ * g⁻¹ * γ⁻¹ ∈ Γ (j + 1)) ∧
    ∃ (O : Subgroup (GL (Fin r) ℚ)) (bar : O →* _), O = isometryGroup G L Ω (𝔮 0) ∧ Function.Injective bar ∧
      (∀ h, bar h ∈ Γ 0 ∧ Induces h.1.1 (bar h)) ∧
      ∀ ν s sStar, r ≤ ν → 0 < s → 0 < sStar → IsLevelData G Ω sStar ψ → ∀ γ ∈ Γ 0,
        let Θ := levelState G Ω s sStar ν ψ
        innerProduct Θ (moved γ Θ) = if γ ∈ bar.range then 1 else 0

/-- Theorem 36.3: a uniform circuit of size `𝖲 poly(β)` and space `poly(β)` for generators of `O(L; 𝔮₀)`. Beyond the
print, `L` may be given by any basis and the terms of the chain by generators, and at most `μ_Σ` elements are
returned. -/
def Theorem_36_3 : Prop := ∀ 𝒢 : GateSet, 𝒢.Elementary → ∃ P C, ∀ (r β : ℕ) (p : ChainParameters), p.Admissible r β →
  FindsIsometries 𝒢 P C r β p p (p.copies r) fun _ => True

/-- Corollary 36.5. Let all `Ω_i` be singletons and `j₀ = 0`, and let `𝒞` be a circuit that returns elements of
`O(L; 2𝔯)`, in `n` entries of `κ` bits, as in Theorem 36.3, on the inputs whose `L`, `N`, `Ω` have a property `ok`. The
program described by `d` lists `𝒞` from `told` in `T` steps an operation; `T` also bounds `r`, `κ` and the lengths of
`d`, `told`, `n` and the input register, and stands for `poly(β)`. Then the circuit of Construction 36.4 is a uniform
circuit of `poly(T)` times the size and the space of `𝒞`: it begins with the operations of `𝒞`, and its output has the
law of the list that the construction makes of the output of `𝒞`. It returns bases of sublattices `p L` for pairwise
orthogonal nonzero `p` in `𝔅(L, N) ∩ 𝔯`, which are orthogonal summands of `L` in `N`; with probability at least `3/4`
these `p` are all the atoms. For `Ω = ∅` the `p L` for the atoms `p` are the indecomposable summands of `L` in `N`.
The Hermite normal form is taken in the coordinates of `ℚ^r`; for the printed input, where the basis of `L` consists of
the unit vectors, these are the coordinates in the given basis, and the rows are integers. -/
def Corollary_36_5 : Prop := ∀ 𝒢 : GateSet, 𝒢.Elementary → ∃ (P : Prog Empty Empty) (C : ℕ),
  ∀ (r β n κ T : ℕ) (p : ChainParameters) (ok : Sublattice r → Sublattice r → EndomorphismStructure r → Prop)
    (α : Type) [Enc α] (told : α) (d : ProgramTable.Table × ℕ) (𝒞 : Common.QuantumCircuit 𝒢.Gate) (space : ℝ),
    let X := {x : ChainInput r // x.Valid p β ∧ (∀ A ∈ x.Ω, A.card = 1) ∧ ok x.L x.N x.Ω}
    let 𝔅 (x : X) := projectionsInto x.1.G x.1.L x.1.N ∩ x.1.ring
    let OfAtom (x : X) (Q : Sublattice r) :=
      ∃ a ∈ 𝔅 x, a ≠ 0 ∧ (∀ b ∈ 𝔅 x, a * b = b → b = 0 ∨ b = a) ∧ image a x.1.L = Q
    let parameters :=
      (UnaryNumber.mk r, UnaryNumber.mk T, d, told, n, UnaryNumber.mk 𝒞.inputQubits, UnaryNumber.mk κ)
    p.Admissible r β → p.μ = [] → 𝒞.WellFormed → (∃ P₀, IsDescriptionOf d P₀ ∧ 𝒞.IsUniform P₀ told T) →
    bitSize (d, told, n) ≤ T → r ≤ T → 𝒞.inputQubits ≤ T → 0 < κ → κ ≤ T → 𝒞.outputQubits = n * κ →
      𝒞.SpaceAtMost space →
    (∀ x : X, bitSize x ≤ 𝒞.inputQubits ∧ GeneratorsOf (isometryGroup x.1.G x.1.L x.1.Ω ((2 : ℤ) • x.1.ring)) (1 / 4)
      fun S => circuitProbability 𝒞 (bitsOf x) {s | ∃ l ∈ S, HoldsList n κ l s}) →
    (Nonempty X → ∀ 𝒟, 𝒟.IsUniform P parameters ((T + 2) ^ C) → 𝒟 ∈ 𝒞.extensions) ∧
    ReturnsList 𝒢 P parameters ((T + 2) ^ C) (𝒞.size * (T + 2) ^ C) (space * (T + 2) ^ C) r
      (fun (x : X) probability => (∀ S, probability S = circuitProbability 𝒞 (bitsOf x)
          {s | ∃ h, HoldsList n κ h s ∧ ∃ l ∈ S, IsDecomposition x.1.L h l}) ∧
        OneSided (ε := 1 / 4) (probability := probability)
          (fun l => (∃ ps : List (Square r ℚ), (∀ a ∈ ps, a ∈ 𝔅 x ∧ a ≠ 0) ∧ ps.Pairwise (· * · = 0) ∧
            spans l = ps.map (image · x.1.L)) ∧ (∀ Q ∈ spans l, x.1.G.toBilin'.IsSummand Q x.1.L ∧ Q ≤ x.1.N) ∧
            (∀ basis ∈ l, IsRationalHermiteForm basis) ∧ l.Pairwise (bitsOf · ≤ bitsOf ·))
          fun l => ∀ Q, Q ∈ spans l ↔ OfAtom x Q) ∧
    ∀ x : X, x.1.Ω = [] → ∀ Q, OfAtom x Q ↔
      x.1.G.toBilin'.IsSummand Q x.1.L ∧ x.1.G.toBilin'.IsIndecomposable Q ∧ Q ≤ x.1.N

/-- Theorem 37.13: size, space and output, as in Theorem 32.16. -/
def Theorem_37_13 : Prop := ∀ 𝒢 : GateSet, 𝒢.Elementary → ∃ P C,
  ∀ (p : LevelTwoParameters 𝒢.Gate) (T : ℕ), p.Admissible T → FindsLevelTwoStabilizer P C p T

/-- Theorem 37.13: the circuit applies `Prep` at most `𝖲` times; `Prep` is one further gate `V`, as in 32.16. -/
def Theorem_37_13_applications : Prop := ∀ 𝒢 : GateSet, 𝒢.Elementary → ∃ P C,
  ∀ (p₀ : LevelTwoParameters 𝒢.Gate) V (T : ℕ),
    let p : LevelTwoParameters (𝒢.adjoin V).Gate := { p₀ with circuits := givenWithGate V p₀.circuits.actGates }
    p.Admissible T → Nonempty (LevelTwoInput p T) → FindsLevelTwoStabilizer P C p T ∧
      AppliesAtMost 𝒢 V P (UnaryNumber.mk (p.κ * (p.c + p.b) - (p.c + p.b)), UnaryNumber.mk T, p) ((T + 2) ^ C) p.copies

/-- Theorem 37.14: if all `Ω_i` are singletons, `j₀ = 0` and `dim 𝔯/𝔠̃ ≤ 2 k r`, there is such a circuit, with `k` as a
further parameter, of size `𝖲_k(r, R) poly(β)`, where `𝖲_k(r, R) = min(r² + 1, C₄ (k r + (k r)^(1/2) λ))^(κ + C₄)`. -/
def Theorem_37_14 : Prop := ∃ C₄ : ℕ, ∀ 𝒢 : GateSet, 𝒢.Elementary → ∃ P C, ∀ (r β k : ℕ) (p : ChainParameters),
  p.Admissible r β → 1 ≤ k → k ≤ r → p.μ = [] → FindsIsometries 𝒢 P C r β p (UnaryNumber.mk k, p)
    (min ((r : ℝ) ^ 2 + 1) (C₄ * (k * r + √(k * r) * p.logRadius r)) ^ (p.level + C₄))
    fun x => (∀ A ∈ x.Ω, A.card = 1) ∧ dimensionModTwo x.ring (annihilatorModTwo x.ring) ≤ 2 * k * r

/-! ## Decoding, samples, short vectors (Sections 38 and 39) -/

/-- Proposition 38.1 (a): list decoding up to distance `1 - τ` by a uniform circuit of size `q 𝖲_k'(m + 1, R) poly(β)`
and space `q poly(β)`; the ball has at most `(m + 1) q` points. -/
def Proposition_38_1a : Prop := ∃ C₄ : ℕ, ∀ 𝒢 : GateSet, 𝒢.Elementary → ∃ P C, ∀ (m β k q : ℕ) (ε τ R₁sq : ℚ),
  AreDecoderParameters m β k q ε τ R₁sq → bitSize τ ≤ β →
    ListsBall 𝒢 P C m β k q (decoderEntries m q ε) (UnaryNumber.mk k, ε, τ, R₁sq) (q * decoderSize C₄ m k τ R₁sq)
      ε R₁sq (1 - τ) ∧
    ∀ x, IsDecoderInput (m := m) β k R₁sq x → (cosetBall x.1 (1 - τ) x.2.2).encard ≤ ((m + 1) * q : ℕ)

/-- Proposition 38.1 (b): list decoding up to distance `1`, with `τ = 1/(10 m)` in `q` and `R`, by a uniform circuit of
size `(2 m + 1) q 𝖲_k'(m + 1, R) poly(β)` and space `q poly(β)`. The output register has room for `2 m + 1`
executions of (a) with `ε / (2 m + 1)` in place of `ε` (proof of Corollary 27.2). -/
def Proposition_38_1b : Prop := ∃ C₄ : ℕ, ∀ 𝒢 : GateSet, 𝒢.Elementary → ∃ P C, ∀ (m β k q : ℕ) (ε R₁sq : ℚ),
  AreDecoderParameters m β k q ε (1 / (10 * m)) R₁sq →
    ListsBall 𝒢 P C m β k q ((2 * m + 1) * decoderEntries m q (ε / (2 * m + 1))) (UnaryNumber.mk k, ε, R₁sq)
      ((2 * m + 1) * q * decoderSize C₄ m k (1 / (10 * m)) R₁sq) ε R₁sq 1

/-- Proposition 38.2 (a): Proposition 7.3 with the bound `(k m)^(2 log m) poly(β)`, if `1 ≤ k ≤ m + 1` and the rank of
`G` modulo `2` is at most `k - 1`. The programs are not given `k`. -/
def Proposition_38_2a : Prop :=
  SamplesWithWidth (fun {m} G (k : ℕ) => 1 ≤ k ∧ k ≤ m + 1 ∧ rankModTwo G ≤ k - 1)
    fun m k => ((k * m : ℕ) : ℝ) ^ (2 * logb 2 m)

/-- Proposition 38.2 (b): short dual vectors of polynomial length, as in Proposition 7.5; `none` is «failure». -/
def Proposition_38_2b : Prop := ∃ P C e, ∀ m ≥ 1, ∀ (G : Square m) (ε : ℚ), IsGramMatrix G → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
  Returns P κ (G, ε) (sharperTime C 1 m κ) (sharperTime C 1 m κ) <| OneSided (ε := ε) (good := (· ≠ none))
    fun o : Option (Square m) => ∀ X ∈ o, IsShortDualSet G X ∧ bitSize X ≤ (bitSize G + 2) ^ e

/-- Proposition 38.2 (c): for `G ≡ 0` modulo `2`, independent vectors of `Λ*` of norm at most `s √(2m)`, as in
Proposition 30.1. -/
def Proposition_38_2c : Prop := ∃ P C, ∀ m ≥ 1, ∀ (G X : Square m) (H : Square m ℚ) (sSq ε : ℚ),
  let A : Square m ℝ := (H⁻¹ * G.map (↑) : Square m ℚ).map (↑)
  IsGramMatrix G → rankModTwo G = 0 → IsShortDualSet G X → H.PosDef → 0 < ε → ε ≤ 1 / 2 →
  √A.trace + √(17 * sSup (spectrum ℝ A)) ≤ √(π / 2) * √sSq → ∀ κ,
    Returns P κ (unary m, G, X, H, sSq, ε) (sharperTime C 1 m κ) (sharperTime C 1 m κ) <|
      OneSided (ε := ε) (good := (· ≠ none)) fun o : Option (Square m) => ∀ Y ∈ o,
        Y.det ≠ 0 ∧ ∀ i, rational Y i ⬝ᵥ H⁻¹ *ᵥ rational Y i ≤ 2 * m * sSq

/-- Proposition 39.3: for a pair `N ⊆ L` with `b(L, N) ⊆ ℤ`, a matrix `Q` with `Q Qᵀ ≡ -1` modulo `det N`, a basis `e`
of `J = J(L, N)` and a full-rank set `v` in `J♯` of norm at most `96 r`; `none` is «failure». -/
def Proposition_39_3 : Prop := ∃ P C, ∀ r ≥ 1, ∀ (G : Square r ℚ) (B : Square r) (ε : ℚ),
  let N := generated (.range B)
  G.PosDef → B.det ≠ 0 → ℤ^r ≤ G.toBilin'.dualSubmodule N → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
    Returns P κ (unary r, G, B, ε) (sharperTime C 1 r κ) (sharperTime C 1 r κ) <| OneSided (ε := ε) (good := (· ≠ none))
      fun o : Option (Square 4 × (Fin (8 * r) → EightVectors r) × (Fin (8 * r) → EightVectors r)) =>
        ∀ Q e v, o = some (Q, e, v) →
          (∀ i j, ∃ z : ℤ, (Q * Qᵀ + 1) i j = (rational B * G * (rational B)ᵀ).det * z) ∧ LinearIndependent ℚ e ∧
          (∀ y, y ∈ Submodule.span ℤ (.range e) ↔ InEightfold G N Q y) ∧ LinearIndependent ℚ v ∧ ∀ i,
            (∀ y, InEightfold G N Q y → ∃ z : ℤ, eightfoldForm G (v i) y = z) ∧
              eightfoldForm G (v i) (v i) ≤ (96 * r) ^ 2

/-- Theorem 39.6: generators of `O(Λ; 𝔮_0)`, given lists for the `Ω_i`, generators of the members `𝔮_j` of an admissible
chain, a matrix `Q` with `Q Qᵀ ≡ -1` modulo `det Λ` and a full-rank set in `Λ♮` of Gram-Schmidt norm at most `96 m`.
`D` is the rank of `𝔯`, and `μ_j = dim 𝔮_j/𝔮_(j+1)`. -/
def Theorem_39_6 : Prop := ∃ P, ∃ C : ℕ, ∀ m ≥ 1, ∀ (G : Square m) (Ω generators : List (List (Square m ℚ)))
  (Q : Square 4) (v : Fin (8 * m) → EightVectors m) (ε : ℚ) (j₀ : ℕ),
  let 𝔯 := operatorRing ℤ^m ℤ^m (Ω.map List.toFinset)
  let 𝔮 (j : ℕ) := Submodule.span ℤ {X | X ∈ generators.getD j []}
  let D := Module.finrank ℤ 𝔯
  let d := if j₀ = 0 then 0 else ⌈C * logb 2 (4 * m) ^ 2⌉₊
  IsGramMatrix G → [] ∉ Ω → generators.length = j₀ + 1 → IsAdmissibleChain 𝔯 𝔮 j₀ → 2 ^ j₀ ≤ 4 * m ^ 2 →
  (∀ i j, G.det ∣ (Q * Qᵀ + 1) i j) → (∀ i, InEightfold (rational G) ℤ^m Q (v i)) → LinearIndependent ℚ v →
  GramSchmidtAtMost (eightfoldForm (rational G)) v ((96 * m) ^ 2) → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
    Returns P κ (unary m, G, Ω, generators, Q, v, ε)
      (((D + d : ℕ) : ℝ) ^ (2 * logb 2 m) *
        (∏ j ∈ Finset.range j₀, (min D (2 * dimensionModTwo (𝔮 j) (𝔮 (j + 1))) + d) : ℕ) * (64 * κ : ℕ) ^ C)
      ((64 * κ : ℕ) ^ C) (GeneratorsOf (isometryGroup (rational G) ℤ^m (Ω.map List.toFinset) (𝔮 0)) ε)

/-! ## The groups `P(L, X)`, Barnes-Wall lattices; isometries given modulo `c`; random codes (Sections 41 and 42) -/

/-- Theorem 41.3 (a): generators of `P(L, X)`. -/
def Theorem_41_3a : Prop := ∃ P C, ∀ n ≥ 2, ∀ (G : Square n) (B : Square n ℚ) (ε : ℚ), ContainsDual G B →
  0 < ε → ε ≤ 1 / 2 → ∀ κ, Returns P κ ((unary n, G, ε), B) (sharperTime C n n κ) (sharperTime C 1 n κ)
    (GeneratorsOf (twoStepGroup (rational G) (.span ℤ (.range B)) ℤ^n) ε)

/-- Theorem 41.3 (b): if `P(L, X)` acts absolutely irreducibly, that is, spans all matrices, all isometries
`φ : X → X'` with `φ L = L'`. -/
def Theorem_41_3b : Prop := ∃ P C, ∀ n ≥ 2, ∀ (G G' : Square n) (B B' : Square n ℚ) (ε : ℚ),
  let L : Sublattice n := .span ℤ (.range B)
  let L' : Sublattice n := .span ℤ (.range B')
  ContainsDual G B → ContainsDual G' B' → 0 < ε → ε ≤ 1 / 2 →
  SpansMatrices (twoStepGroup (rational G) L ℤ^n) → ∀ κ,
    Returns P κ ((unary n, G, ε), B, G', B') (sharperTime C n n κ) (sharperTime C 1 n κ) <| AllOf (ε := ε)
      fun φ => IsIsometry (rational G) ℤ^n (rational G') ℤ^n φ ∧
        image φ L = L'

/-- Corollary 41.6: for `X = L_l` with the form `2^(-⌈l/2⌉) ⟨·,·⟩` and `J = σ_x σ_z ⊗ 1 ⊗ ⋯ ⊗ 1`, the group `P(L'_l, X)`
is `E`, it spans all matrices, and `L'_l = ½ (1 + J) X ⊇ X♯`; for even `l`, `L'_l = X♯`, so that `P(X♯, X) = E`, and `X`
is indecomposable. -/
def Corollary_41_6 : Prop := ∀ l ≥ 2,
  let lattice (s : ℤ√2) := Submodule.span ℤ ((fun z u => (z u : ℚ)) '' barnesWall l s)
  let X := lattice 1
  let L := lattice .sqrtd
  let G : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℚ := (1 / 2 ^ ((l + 1) / 2) : ℚ) • 1
  let J := tensorMatrixOfFamily fun i : Fin l => if (i : ℕ) = 0 then !![0, -1; 1, 0] else 1
  twoStepGroup G L X = pauliGroup l ∧ SpansMatrices (twoStepGroup G L X) ∧
    L = image ((1 / 2 : ℚ) • (1 + J)) X ∧ G.toBilin'.dualSubmodule X ≤ L ∧
    (Even l → L = G.toBilin'.dualSubmodule X ∧ G.toBilin'.IsIndecomposable X)

/-- Remark 42.2, which Section 31 presents with Proposition 42.1. The algorithm of Theorem 31.1, in rank `2 m`, computes
the indecomposable summands of `𝖬` with probability at least `1 - ε`, and then the map that is read off its output is
`U`. The Gram matrix and this map are computed in polynomial time. Beyond the print: some program finds `U`, written as
a rational matrix, from `G₁`, `G₂`, `c`, `R` and `ε` with probability at least `1 - ε`, within the bounds of Theorem
31.1 for the rank `2 m`. -/
def Remark_42_2 : Prop :=
  (∀ q U, IsResidueOf q U → SplitsAlongGraph q U ∧ ∀ P C, Decomposes P C → ∀ κ,
    let r := q.m + q.m
    Returns P κ (q.gram, q.ε) (sharperTime C r r κ) (sharperTime C 1 r κ) <| OneSided (ε := q.ε)
      (AreBlocks q.gram) fun V => AreIndecomposableBlocks q.gram V ∧ q.recovered V = rational U) ∧
  FP (fun q : Pair.ResidueQuery => q) (·.gram) ∧
  FP (fun x : Σ q : Pair.ResidueQuery, Blocks (q.m + q.m) => x) (fun x => x.1.recovered x.2) ∧
  ∃ P C, ∀ q U, IsResidueOf q U → ∀ κ,
    Returns P κ q (sharperTime C (2 * q.m) (2 * q.m) κ) (sharperTime C 1 (2 * q.m) κ)
      (OneSided (fun _ => True) (· = rational U) q.ε)

/-- Corollary 42.6 (b): for even `m` and a prime `p ≥ max(m, 71)`, a uniformly random subspace of dimension `m/2` of
`𝔽_p^m` has trivial hull and gap below `4` with probability at least `1 - 3/p - 2^(1-m)`. -/
def Corollary_42_6b : Prop := ∀ m ≥ 2, Even m → ∀ (p : ℕ) [Fact p.Prime], max m 71 ≤ p →
  let Codes := {C : Submodule (ZMod p) (Fin m → ZMod p) // Module.finrank (ZMod p) C = m / 2}
  (1 - 3 / p - 2 ^ (1 - m : ℤ) : ℝ) * Nat.card Codes ≤ Nat.card {C : Codes //
    HasTrivialHull C.1.toAddSubgroup ∧ ∀ S, IsConstructionA C.1.toAddSubgroup S → gap S < 4}

end QL.P01
