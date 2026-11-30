/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.Chains

/-! # Paper 1, Sections 32 and 37: what the circuits for stabilizers in `2`-groups are given, and what they return -/

@[expose] public section

namespace QL.P01

open Crypto Matrix Real

/-! ## Stabilizers in `2`-groups (Theorem 32.16) -/

section

/-- The strings of `n` bits, as the elements of the group with this law. The circuit for the action reads the `n` bits;
programs and output registers hold a string as a vector over `ZMod 2`, written entry by entry. -/
def GroupOn {n : ℕ} (_ : Group (Fin n → ZMod 2)) : Type := Fin n → ZMod 2

instance {n : ℕ} (law : Group (Fin n → ZMod 2)) : Group (GroupOn law) := law

instance {n : ℕ} (law : Group (Fin n → ZMod 2)) : Enc (GroupOn law) := inferInstanceAs (Enc (Fin n → ZMod 2))

/-- Definition 32.7: `A / A'` is an elementary abelian subquotient of `Γ`, and `φ` induces a homomorphism onto it. -/
def IsElementaryAbelian {Γ : Type} [Group Γ] {μ : ℕ} (A A' : Subgroup Γ) (φ : (Fin μ → ZMod 2) → Γ) : Prop :=
  A.Normal ∧ A'.Normal ∧ A' ≤ A ∧ (∀ z, φ z ∈ A) ∧ (∀ z z', (φ (z + z'))⁻¹ * (φ z * φ z') ∈ A') ∧
    ∀ a ∈ A, ∃ z, (φ z)⁻¹ * a ∈ A'

/-- With probability at least `1 - error` the strings that are returned lie in `H` and generate it. -/
def FindsGenerators {n : ℕ} {law : Group (Fin n → ZMod 2)} (H : Subgroup (GroupOn law)) (error : ℝ)
    (probability : Set (List (Fin n → ZMod 2)) → ℝ) : Prop :=
  probability .univ = 1 ∧ 1 - error ≤ probability {l | Subgroup.closure {g : GroupOn law | g ∈ l} = H}

/-- What the program of Theorem 32.16 is given: the length `n` of the strings; the numbers `μ_1, …, μ_ℓ`;
descriptions of programs for products, inverses and the maps `φ_i`; the case; the number `d`, which is `1` in the
case (Central); and the two circuits. -/
structure StabilizerParameters (G : Type) [Gates G] : Type where
  n : ℕ
  μ : List ℕ
  (product inverse : ProgramTable.Table × ℕ)
  maps : List (ProgramTable.Table × ℕ)
  central : Bool
  d : ℕ
  circuits : GivenCircuits n G

variable {G : Type} [Gates G]

instance [Enc G] : Enc (StabilizerParameters G) :=
  ⟨fun p => enc ((p.n, p.μ, p.product, p.inverse, p.maps), p.central, p.d, p.circuits)⟩

/-- `𝖲 = μ̄ ℓ (1 + μ_Σ) w_2 ⋯ w_ℓ`, with `μ̄ = max μ_i + ⌈log (16 ℓ (1 + μ_Σ))⌉` and `w_i = μ_i + d`. -/
def StabilizerParameters.copies (p : StabilizerParameters G) : ℕ :=
  (p.μ.foldr max 0 + Nat.clog 2 (16 * p.μ.length * (1 + p.μ.sum))) * p.μ.length * (1 + p.μ.sum) *
    (p.μ.tail.map (· + p.d)).prod

/-- The further objects `x`, and what the programs and circuits compute when they read them: a group `Γ` with an
elementary abelian series `Γ = Γ_0 ⊇ ⋯ ⊇ Γ_ℓ = 1` that is computable in time `T` (Definition 32.13), a representation
`U`, and a state within `ε₁` of a state that hides `H`. Here `φ i` is `φ_(i+1)`. -/
structure StabilizerInput [Gates.Matrices G] (p : StabilizerParameters G) (T : ℕ) : Type where
  x : Fin p.circuits.dataQubits → Bool
  law : Group (Fin p.n → ZMod 2)
  Γ : ℕ → Subgroup (GroupOn law)
  φ : ∀ i, (Fin (p.μ.getD i 0) → ZMod 2) → GroupOn law
  top : Γ 0 = ⊤
  bottom : Γ p.μ.length = ⊥
  layers : ∀ i < p.μ.length, IsElementaryAbelian (Γ i) (Γ (i + 1)) (φ i)
  central : p.central → ∀ i < p.μ.length, ∀ g, ∀ a ∈ Γ i, g * a * g⁻¹ * a⁻¹ ∈ Γ (i + 1)
  product : Describes p.product T (fun a : GroupOn law × GroupOn law => (x, a)) fun a => a.1 * a.2
  inverse : Describes p.inverse T (fun a : GroupOn law => (x, a)) fun a => a⁻¹
  maps : ∀ i : Fin p.maps.length, Describes p.maps[i] T (fun z => (x, z)) (φ i)
  U : Sieve.Representation (GroupOn law) (Fin p.circuits.registerQubits → Bool)
  H : Subgroup (GroupOn law)
  ε₁ : ℝ
  hides : p.circuits.Hide x (fun g i => (g : Fin p.n → ZMod 2) i = 1) U H ε₁

instance [Gates.Matrices G] {p : StabilizerParameters G} {T : ℕ} : Enc (StabilizerInput p T) := ⟨fun y => enc y.x⟩

/-- The hypotheses of Theorem 32.16 on the parameters and on `T`. The register consists of all qubits of `Prep`. -/
def StabilizerParameters.Admissible (p : StabilizerParameters G) (T : ℕ) : Prop :=
  p.μ ≠ [] ∧ (∀ m ∈ p.μ, 1 ≤ m) ∧ p.maps.length = p.μ.length ∧ p.n ≤ T ∧ p.μ.length + p.μ.sum ≤ T ∧
    (∀ d ∈ p.product :: p.inverse :: p.maps, bitSize d ≤ T) ∧ 1 ≤ p.d ∧ p.d ≤ T ∧ (p.central → p.d = 1) ∧
    p.circuits.prep.WellFormed ∧ p.circuits.action.WellFormed ∧ p.circuits.prep.size ≤ T ∧ p.circuits.action.size ≤ T

/-- The circuit that `P` lists has size `𝖲 poly(T)` and space `poly(T)`. On each input it returns at most `μ_Σ`
elements, which generate `H` with probability at least `1 - 2⁻⁴ - 𝖲 (ε₁ + δ)`, where `δ = 0` in the case (Central) and
`δ = 2^((1 - d) / 2)` in the case (General). -/
def FindsStabilizer {𝒢 : GateSet} (P : Prog Empty Empty) (C : ℕ) (p : StabilizerParameters 𝒢.Gate) (T : ℕ) : Prop :=
  ReturnsList 𝒢 P (UnaryNumber.mk p.n, UnaryNumber.mk T, p) ((T + 2) ^ C) (p.copies * (T + 2) ^ C) ((T + 2) ^ C) p.μ.sum
    fun y : StabilizerInput p T =>
      FindsGenerators y.H (1 / 16 + p.copies * (y.ε₁ + if p.central then 0 else (2 : ℝ) ^ ((1 - p.d : ℝ) / 2)))

/-- The circuit that `P` lists from the parameters applies the gate `V` at most `N` times, and never its inverse. -/
def AppliesAtMost {α : Type} [Enc α] (𝒢 : GateSet) {l : ℕ} (V : unitaryGroup (BitVec l) ℂ) (P : Prog Empty Empty)
    (parameters : α) (T : ℝ) (N : ℕ) : Prop :=
  ∀ 𝒞 : Common.QuantumCircuit (𝒢.adjoin V).Gate, 𝒞.IsUniform P parameters T →
    𝒞.gates.countP (·.gate.1 = 0) ≤ N ∧ 𝒞.gates.countP (·.gate.1 = 1) = 0

end

/-! ## Stabilizers in `Γ(2𝔯)` (Theorem 37.13) -/

open scoped Pointwise

/-- Definition 35.4 for `𝔮 = 2𝔯`: the string `s` of `(κ - 1) D` bits holds numbers `a_t`, in `κ - 1` binary digits each,
lowest first; it represents the element `1 + X` of `Γ(2𝔯) = 1 + 2𝔯 / 2^κ 𝔯` for this matrix `X = ∑ 2 a_t x_t`. -/
def representedBy {r D n : ℕ} (κ : ℕ) (basis : Fin D → Square r ℚ) (s : Fin n → ZMod 2) : Square r ℚ :=
  ∑ t : Fin D, ((∑ k : Fin n with k.1 / (κ - 1) = t, (s k).val * 2 ^ (k.1 % (κ - 1))) * 2) • basis t

/-- What the program of Theorem 37.13 is given: `μ_c`, `μ_b`, `κ`, `d`, descriptions of programs for products and
inverses, and the two circuits. The strings have `κ D - D` bits, where `D = μ_c + μ_b`. -/
structure LevelTwoParameters (G : Type) [Gates G] : Type where
  (c b κ d : ℕ)
  (product inverse : ProgramTable.Table × ℕ)
  circuits : GivenCircuits (κ * (c + b) - (c + b)) G

variable {G : Type} [Gates G]

instance [Enc G] : Enc (LevelTwoParameters G) := ⟨fun p => enc (p.c, p.b, p.κ, p.d, p.product, p.inverse, p.circuits)⟩

/-- `𝖲 = μ̄ ℓ (1 + ℓ D) h` for `ℓ = κ - 1`, with `μ̄ = D + ⌈log (16 ℓ (1 + ℓ D))⌉`, `h = 2 (D + 1)^8 w^⌊(κ - 5) / 2⌋`
and `w = 6 μ_c + 2 μ_b² + (2 d + 4) μ_b + 6 d`. -/
def LevelTwoParameters.copies (p : LevelTwoParameters G) : ℕ :=
  let D := p.c + p.b
  let ℓ := p.κ - 1
  let w := 6 * p.c + 2 * p.b ^ 2 + (2 * p.d + 4) * p.b + 6 * p.d
  (D + Nat.clog 2 (16 * ℓ * (1 + ℓ * D))) * ℓ * (1 + ℓ * D) * (2 * (D + 1) ^ 8 * w ^ ((p.κ - 5) / 2))

/-- The further objects `x`; a pair `N ⊆ L` with an endomorphism structure of singletons and a basis of `𝔯` whose first
`μ_c` members lie in `𝔠̃` (Definition 37.1; so `dim 𝔯/𝔠̃ ≤ μ_b`); the group `Γ(2𝔯)` on the strings, with the image `H`
of `O(L; 2𝔯)`; a representation `U`, and a state within `ε₁` of a state that hides `H`. -/
structure LevelTwoInput [Gates.Matrices G] (p : LevelTwoParameters G) (T : ℕ) : Type where
  x : Fin p.circuits.dataQubits → Bool
  r : ℕ
  form : Square r ℚ
  (L N : Sublattice r)
  Ω : EndomorphismStructure r
  first : Fin p.c → Square r ℚ
  second : Fin p.b → Square r ℚ
  pair : IsPair form N L
  singletons : ∀ A ∈ Ω, A.card = 1
  independent : LinearIndependent ℤ (Fin.append first second)
  spans : .span ℤ (.range (Fin.append first second)) = operatorRing L N Ω
  annihilates : ∀ t, first t ∈ annihilatorModTwo (operatorRing L N Ω)
  law : Group (Fin (p.κ * (p.c + p.b) - (p.c + p.b)) → ZMod 2)
  multiplies : ∀ g g' : GroupOn law, let X := representedBy p.κ (Fin.append first second)
    (1 + X g) * (1 + X g') - (1 + X (g * g')) ∈ (2 : ℤ) ^ p.κ • operatorRing L N Ω
  product : Describes p.product T (fun a : GroupOn law × GroupOn law => (x, a)) fun a => a.1 * a.2
  inverse : Describes p.inverse T (fun a : GroupOn law => (x, a)) fun a => a⁻¹
  U : Sieve.Representation (GroupOn law) (Fin p.circuits.registerQubits → Bool)
  H : Subgroup (GroupOn law)
  image : ∀ g, g ∈ H ↔ ∃ h ∈ isometryGroup form L Ω ((2 : ℤ) • operatorRing L N Ω),
    h.1 - (1 + representedBy p.κ (Fin.append first second) g) ∈ (2 : ℤ) ^ p.κ • operatorRing L N Ω
  ε₁ : ℝ
  hides : p.circuits.Hide x (fun g i => (g : Fin _ → ZMod 2) i = 1) U H ε₁

instance [Gates.Matrices G] {p : LevelTwoParameters G} {T : ℕ} : Enc (LevelTwoInput p T) := ⟨fun y => enc y.x⟩

/-- The hypotheses of Theorem 37.13 on the parameters and on `T`, as in Theorem 32.16. No programs for the maps `φ_i` of
the series are needed. -/
def LevelTwoParameters.Admissible (p : LevelTwoParameters G) (T : ℕ) : Prop :=
  1 ≤ p.c ∧ 1 ≤ p.b ∧ 7 ≤ p.κ ∧ (p.κ - 1) * (1 + (p.c + p.b)) ≤ T ∧ bitSize p.product ≤ T ∧ bitSize p.inverse ≤ T ∧
    1 ≤ p.d ∧ p.d ≤ T ∧ p.circuits.prep.WellFormed ∧ p.circuits.action.WellFormed ∧ p.circuits.prep.size ≤ T ∧
    p.circuits.action.size ≤ T

/-- The assertions of Theorem 32.16 on size, space and output, for `μ_Σ = (κ - 1) D`, `δ = 4 · 2^(-d/2)` and this number
`𝖲`. -/
def FindsLevelTwoStabilizer {𝒢 : GateSet} (P : Prog Empty Empty) (C : ℕ) (p : LevelTwoParameters 𝒢.Gate) (T : ℕ) :
    Prop :=
  ReturnsList 𝒢 P (UnaryNumber.mk (p.κ * (p.c + p.b) - (p.c + p.b)), UnaryNumber.mk T, p) ((T + 2) ^ C)
    (p.copies * (T + 2) ^ C) ((T + 2) ^ C) ((p.κ - 1) * (p.c + p.b)) fun y : LevelTwoInput p T =>
      FindsGenerators y.H (1 / 16 + p.copies * (y.ε₁ + 4 * (2 : ℝ) ^ (-(p.d : ℝ) / 2)))

end QL.P01
