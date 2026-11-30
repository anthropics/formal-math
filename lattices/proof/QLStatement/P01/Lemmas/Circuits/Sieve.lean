/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Several
public import QLStatement.Base.Tie.Circuit.Counted
public import QLStatement.P01.Lemmas.Circuits.GivenPair
public import QLStatement.P01.Lemmas.Circuits.Reversible
public import QLStatement.P01.Lemmas.Groups.Series
public import QLStatement.Base.Tie.Given.Templates
public import QLStatement.P01.Text.Five.Strings
public import QLStatement.P01.Text.Five.Four
public import QLStatement.P01.Circuits.Lists
public import QLStatement.Base.Tie.Given.Inserted
public import QLStatement.Base.Model.Lawful

/-! TRUSTED. Paper 1: the circuits of Proposition 32.15 and of Theorems 32.16 and 37.13 for algorithms and circuits that
are given as data. Nothing is assumed. -/

public section

namespace QL

open Crypto Matrix Staged Sieve F2 Common

variable {G : Type} [Gates G]

/-- This holds if `T` bounds the numbers of gates and of qubits of both printed circuits: `size` is their sum, and the
ancillas of `Prep`, at most `T`, are added to the register of the action (`Circuits.Printed.within`). -/
@[expose] def Sieve.Circuits.Within {n : ℕ} (D : Sieve.Circuits n G) (T : ℕ) : Prop :=
  D.prepCircuit.size ≤ 2 * T ∧ D.actCircuit.size ≤ 3 * T

namespace Stab

/-! ## Computable series -/

/-- The strings of `n` bits, as the elements of the group with this law. -/
@[expose] def Elt {n : ℕ} (_ : Group (V n)) : Type := V n

instance {n : ℕ} (law : Group (V n)) : Group (Elt law) := law

instance {n : ℕ} (law : Group (V n)) : Enc (Elt law) := inferInstanceAs (Enc (V n))

/-- The string that represents an element. -/
@[expose] def Elt.code {n : ℕ} (law : Group (V n)) : Elt law ≃ V n := .refl _

/-- The length `n` of the strings, the `μ_i`, and the programs for products, for inverses and for each map `φ_i`. -/
structure SeriesPar : Type where
  n : ℕ
  gens : List ℕ
  (mul inv : ProgramTable.Table × ℕ)
  φ : List (ProgramTable.Table × ℕ)

namespace SeriesPar

variable (p : SeriesPar)

instance : Enc SeriesPar := ⟨fun p => enc (p.n, p.gens, p.mul, p.inv, p.φ)⟩

/-- `ℓ` -/
abbrev ℓ : ℕ := p.gens.length

/-- `μ_(j+1)` -/
@[expose] def μ (j : ℕ) : ℕ := p.gens.getD j 0

/-- A group with an elementary abelian series that is computable in time `T` (Definition 32.13), by programs that also
read `x` and have descriptions of at most `T` bits. -/
structure Series {X : Type} [Enc X] (T : ℕ) (x : X) : Type where
  law : Group (V p.n)
  S : ℕ → Subgroup (Elt law)
  φ : ∀ j, V (p.μ j) → Elt law
  series : IsSeries p.ℓ p.μ S φ
  le : p.n ≤ T ∧ p.ℓ + muBelow p.μ p.ℓ ≤ T
  length : p.φ.length = p.ℓ
  short : leafCount p.mul ≤ T ∧ leafCount p.inv ≤ T ∧ ∀ d ∈ p.φ, leafCount d ≤ T
  mul : Computes p.mul T (fun a : Elt law × Elt law => (x, a)) fun a => a.1 * a.2
  inv : Computes p.inv T (fun a : Elt law => (x, a)) fun a => a⁻¹
  maps : ∀ j : Fin p.φ.length, Computes p.φ[j] T (fun z : V (p.μ j) => (x, z)) (φ j)

end SeriesPar

/-! ## Proposition 32.15 -/

/-- The parameters: the series, and the number of qubits from which algorithms and circuits read further objects. -/
structure FindPar extends SeriesPar where
  a : ℕ

instance : Enc FindPar := ⟨fun p => enc (p.toSeriesPar, UnaryNumber.mk p.a)⟩

/-- `μ̄ (1 + μ_(<j+1))` -/
@[expose] def FindPar.times (p : FindPar) (j : ℕ) : ℕ := muBar p.ℓ p.μ * (1 + muBelow p.μ j)

section
variable [Gates.Matrices G] {p : FindPar} {T : ℕ}

/-- `𝒰_(j+1)` on fresh qubits; the output register is the group register. -/
@[expose] noncomputable def FindPar.prep (𝒰 : Several p.a p.n G) (x : Fin p.a → Bool) (j : ℕ) : Preparation (V p.n) :=
  ⟨BitVec 𝒰.w, map (fun _ => (fun _ => false, 0)) ⨾
    step (A := _ × BitVec 𝒰.w) (B := _ × BitVec 𝒰.w) ((𝒰.circuit j).socket.circuit x).mat ⨾
      map (Prod.map Bits.ofBools id),
    enc⟩

/-- The further objects `x`; the circuits are preparation circuits for the `H Γ_i` with errors `δ_i`
(Definition 32.13), where `Δ` is `ϱ ⊗ 1`. -/
structure FindData (𝒰 : Several p.a p.n G) (T : ℕ) : Type where
  x : Fin p.a → Bool
  Γ : p.Series T x
  H : Subgroup (Elt Γ.law)
  δ : ℕ → ℝ
  Δ : Representation (Elt Γ.law) (V p.n × BitVec 𝒰.w)
  regular : ∀ g, Δ.act g = ((Strings.of (Elt.code Γ.law)).regular.beside _ (Elt.code _ g)).mat
  near : ∀ j < p.ℓ, ∃ Ψ, Hides Δ (H ⊔ Γ.S (j + 1)) Ψ ∧
    stateDistance (fun y : _ × BitVec 𝒰.w => (p.prep 𝒰 x j).circuit.mat y ()) Ψ ≤ δ j

/-- Algorithm 32.14 with the given circuits. -/
@[expose] noncomputable def FindData.trial {𝒰 : Several p.a p.n G} (x : FindData 𝒰 T) : Trial (List (V p.n)) :=
  (Strings.of (Elt.code x.Γ.law)).find p.ℓ (fun j z => Elt.code _ (x.Γ.φ j z)) (p.prep 𝒰 x.x)

end

/-- Proposition 32.15, for all circuits `𝒰_i` over any gates. `T` also bounds the length of the further objects, if
there are any. A copy on the register `k` is one of `𝒰_(which k + 1)`, and one circuit serves every set `X` of inputs.
Its output has `μ_Σ` entries of `κ` bits. `serves`: the numbers of copies, of further operations and of further qubits
are as printed. The program, which is not given the `𝒰_i`, writes a circuit `𝒯` that serves and defers the measurements.
`measured`: with the measurements put among the steps of `𝒯`, on further qubits, the list `l` of steps is the circuit of
the algorithm. -/
@[expose] def FindCircuit (𝒢 : GateSet) (P : Prog Empty Empty) (C : ℕ) : Prop :=
  ∀ (G : Type) [Gates G] [Gates.Matrices G] [Gates.Lawful G] (p : FindPar) (T : ℕ) (𝒰 : Several p.a p.n G), p.a ≤ T →
    (∀ j, (𝒰.circuit j).WellFormed) →
    let N := (T + 2) ^ C
    let size := (∑ j ∈ Finset.range p.ℓ, p.times j) * N
    let which {r : ℕ} (k : Fin r) := k / p.times p.ℓ
    (∀ X : Set (FindData 𝒰 T), X.InjOn (·.x) → X.Nonempty → ∃ κ, (∀ v : V p.n, (bitsOf v).length < κ) ∧
      let output (l : List (V p.n)) := inCells κ (IntLat.slots (muBelow p.μ p.ℓ) l)
      let serves (𝒯 : Template 𝒢.Gate) : Prop :=
        (∀ j, 𝒯.registers.countP (which · = j) ≤ if j < p.ℓ then p.times j else 0) ∧ 𝒯.size ≤ size ∧ 𝒯.qubits ≤ N ∧
        𝒯.CarriesOut 𝒰 which (fun x : X => x.1.x) (·.1.trial) output
      let measured (𝒯 : Template 𝒢.Gate) : Prop :=
        ∃ w blocks l le, Template.Inserted le 𝒯.steps l ∧ l.length ≤ size ∧ serves ⟨w, 𝒯.registerCount, blocks⟩ ∧
          Template.Measures 𝒰 ⟨w, 𝒯.registerCount, blocks⟩ which (fun x : X => x.1.x) (·.1.trial) output l
      DeterministicTime P (UnaryNumber.mk T, p) N fun 𝒯 => serves 𝒯 ∧ measured 𝒯) ∧
    ∀ x : FindData 𝒰 T, ∃ K, x.trial.HasLaw K ∧
      FindsGenerators (Elt.code _) K x.H (muBelow p.μ p.ℓ) (1 / 16 + ∑ j ∈ Finset.range p.ℓ, p.times j * x.δ j)

/-! ## Theorem 32.16 -/

/-- The parameters: the series, the case, `d` (which is `1` in the case (Central)), and the two circuits. -/
structure SievePar (G : Type := Gate) [Gates G] extends SeriesPar where
  central : Bool
  d : ℕ
  given : Sieve.Circuits n G

instance [Enc G] : Enc (SievePar G) := ⟨fun p => enc (p.toSeriesPar, p.central, p.d, p.given)⟩

section
variable [Gates.Matrices G] {p : SievePar G} {T : ℕ}

/-- The further objects `x`, and what the algorithms and circuits compute when they read them. -/
structure SieveData (p : SievePar G) (T : ℕ) : Type where
  x : Fin p.given.a → Bool
  Γ : p.Series T x
  case : Case p.central p.d p.ℓ Γ.S
  U : Representation (Elt Γ.law) (Fin p.given.m → Bool)
  H : Subgroup (Elt Γ.law)
  ε₁ : ℝ
  source : p.given.Source x (fun g => Bits.toBools (Elt.code _ g)) U H ε₁

instance : Enc (SieveData p T) := ⟨fun x => enc x.x⟩

/-- The circuit of Theorem 32.16. -/
@[expose] noncomputable def SieveData.trial (x : SieveData p T) : Trial (List (V p.n)) :=
  (Strings.of (Elt.code x.Γ.law)).stabilizer p.ℓ (fun j z => Elt.code _ (x.Γ.φ j z)) p.central p.d
    (p.given.action x.x Bits.toBools) (p.given.prep x.x)

end

/-- Theorem 32.16. One circuit serves every set `X` of inputs. -/
@[expose] def StabilizerCircuit (𝒢 : GateSet) (P : Prog Empty Empty) (C : ℕ) : Prop :=
  ∀ (p : SievePar 𝒢.Gate) (T : ℕ), p.given.Within T → p.d ≤ T → p.given.WF →
    (∀ X : Set (SieveData p T), X.InjOn (·.x) →
      IntLat.UniformList 𝒢 P C p.n T p (copies p.ℓ p.μ p.d * (T + 2) ^ C) ((T + 2) ^ C) (muBelow p.μ p.ℓ)
        fun x : X => x.1.trial) ∧
    Placed.Contain 𝒢.Gate (fun x : SieveData p T => x.trial.circuit) prepName (· ≤ copies p.ℓ p.μ p.d) ∧
    ∀ x : SieveData p T, x.trial.circuit.count prepName ≤ copies p.ℓ p.μ p.d ∧ ∃ K, x.trial.HasLaw K ∧
      FindsGenerators (Elt.code _) K x.H (muBelow p.μ p.ℓ)
        (1 / 16 + copies p.ℓ p.μ p.d * (x.ε₁ + stepError p.central p.d))

end Stab

/-! ## Theorem 37.13 -/

namespace Four

open Stab Pair
open scoped Pointwise

/-- The parameters: `μ_c`, `μ_b`, `κ`, `d`, the programs for products and inverses, and the two circuits. -/
structure SecondPar (G : Type := Gate) [Gates G] : Type where
  (c b κ d : ℕ)
  (mul inv : ProgramTable.Table × ℕ)
  given : Sieve.Circuits (κ * (c + b) - (c + b)) G

instance [Enc G] : Enc (SecondPar G) := ⟨fun p => enc (p.c, p.b, p.κ, p.d, p.mul, p.inv, p.given)⟩

/-- The length of the strings of Definition 35.4. -/
abbrev SecondPar.n (p : SecondPar G) : ℕ := p.κ * (p.c + p.b) - (p.c + p.b)

section
variable [Gates.Matrices G] {p : SecondPar G} {T : ℕ}

/-- The further objects `x`; a pair with the basis of Definition 37.1; `Γ(2𝔯)` on the strings of Definition 35.4, and
the image `H` of `O(L; 2𝔯)`. -/
structure SecondData (p : SecondPar G) (T : ℕ) : Type where
  x : Fin p.given.a → Bool
  r : ℕ
  S : Matrix (Fin r) (Fin r) ℚ
  (L N : Submodule ℤ (Fin r → ℚ))
  Ω : EndStr (Fin r)
  first : Fin p.c → Matrix (Fin r) (Fin r) ℚ
  second : Fin p.b → Matrix (Fin r) (Fin r) ℚ
  pair : IsPair S N L
  single : Ω.Single
  core : IsCore (rr L N Ω) first second
  law : Group (V p.n)
  strings : Strings.of (Elt.code law) = strings p.κ (Fin.append first second) (fun _ => 2) p.n
  short : leafCount p.mul ≤ T ∧ leafCount p.inv ≤ T
  mul : Computes p.mul T (fun a : Elt law × Elt law => (x, a)) fun a => a.1 * a.2
  inv : Computes p.inv T (fun a : Elt law => (x, a)) fun a => a⁻¹
  U : Representation (Elt law) (Fin p.given.m → Bool)
  H : Subgroup (Elt law)
  image : ∀ a, a ∈ H ↔ ∃ h, Retains S L Ω ((2 : ℤ) • rr L N Ω) h ∧
    Elt.code law a = toBits p.κ (Fin.append first second) (fun _ => 2) p.n (h - 1)
  ε₁ : ℝ
  source : p.given.Source x (fun g => Bits.toBools (Elt.code _ g)) U H ε₁

instance : Enc (SecondData p T) := ⟨fun x => enc x.x⟩

/-- The circuit of Theorem 37.13, with the gate of order `16` or with what stands for it. -/
@[expose] noncomputable def SecondData.trial [Sixteenth] (x : SecondData p T) : Trial (List (V p.n)) :=
  stabilizer (Sixteenth.gate (gateBits p.c p.b p.d p.κ)) (.of (Elt.code x.law))
    (fun a : Fin (p.c + p.b) → ℕ => coordBits p.κ (fun _ => 2) _ fun t => a t) p.d p.κ (p.given.action x.x Bits.toBools)
    (p.given.prep x.x)

end

/-- Theorem 37.13 for `Sixteenth.printed`; the paragraph after its proof for `Sixteenth.compiled`. -/
@[expose] def StabilizerCircuit [Means] [Sixteenth] (𝒢 : GateSet) (P : Prog Empty Empty) (C : ℕ) : Prop :=
  ∀ (p : SecondPar 𝒢.Gate) (T : ℕ), p.given.Within T → 7 ≤ p.κ → (p.κ - 1) * (1 + (p.c + p.b)) ≤ T → 1 ≤ p.d →
    p.d ≤ T → p.given.WF →
    (∀ X : Set (SecondData p T), X.InjOn (·.x) →
      IntLat.UniformList 𝒢 P C p.n T p (sz₂ p.c p.b p.d p.κ * (T + 2) ^ C) ((T + 2) ^ C) ((p.κ - 1) * (p.c + p.b))
        fun x : X => x.1.trial) ∧
    Placed.Contain 𝒢.Gate (fun x : SecondData p T => x.trial.circuit) prepName (· ≤ sz₂ p.c p.b p.d p.κ) ∧
    ∀ x : SecondData p T, x.trial.circuit.count prepName ≤ sz₂ p.c p.b p.d p.κ ∧ ∃ K, x.trial.HasLaw K ∧
      FindsGenerators (Elt.code _) K x.H ((p.κ - 1) * (p.c + p.b))
        (1 / 16 + sz₂ p.c p.b p.d p.κ * (x.ε₁ + 4 * 2 ^ (-(p.d : ℝ) / 2)))

end Four

end QL
