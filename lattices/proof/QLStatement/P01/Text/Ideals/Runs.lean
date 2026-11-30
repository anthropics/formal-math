/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Data.Formats
public import QLStatement.P01.Text.Ideals.Ideals
public import QLStatement.P01.Text.Apply.Five

/-! TRUSTED. The programs of Theorem 26.3 and of Propositions 30.5 and 30.6 of paper 1 execute the algorithms of
Section 30; so do those of Theorem 38.5. Nothing is assumed. -/

public section

namespace QL.NumberFields

open Crypto Matrix NumberField Module Sampler

/-- The auxiliary data of Proposition 30.6, the families `θ` and `ω̃` in coordinates. -/
abbrev AuxCoords (n k : ℕ) : Type := (ℚ × (Fin k → Fin n → ℚ)) × Matrix (Fin n) (Fin n) ℤ × (Fin k → Fin n → ℚ)

/-- How the elements of a field are written inside the algorithms: by their coordinates in the given basis. -/
class Presents where
  based : ∀ {K : Type} [Field K] [NumberField K], Basis (Fin (finrank ℚ K)) ℤ (𝓞 K) → Based K
  basis : ∀ {K : Type} [Field K] [NumberField K] (o : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)), (based o).given.o = o

/-- A number field with its tables. It is a subfield of `ℂ`: every number field is isomorphic to one. -/
structure FieldInp : Type where
  K : Subfield ℂ
  [number : NumberField K]
  [real : GaloisOverReal K]
  k : ℕ
  o : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)
  c : Fin k ≃ Conjugation K
  x : Tables (finrank ℚ K) k
  gives : x.Gives o c

/-- The tables that give a number field with `GaloisOverReal` also give an isomorphic subfield of `ℂ`,
with the images of the basis and of the conjugations; so what is said of all `FieldInp` is said of all inputs. -/
@[expose] def FieldsCovered : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [GaloisOverReal K] (n k : ℕ) (o : Basis (Fin n) ℤ (𝓞 K))
    (c : Fin k ≃ Conjugation K)
    (x : Tables n k), x.Gives o c → ∃ (F : FieldInp) (φ : K ≃+* F.K), enc F.x = enc x ∧
      List.ofFn (fun i => (F.o i : F.K)) = List.ofFn (fun i => φ (o i)) ∧
      List.ofFn (fun a y => (F.c a).1 (φ y)) = List.ofFn fun a y => φ ((c a).1 y)

namespace FieldInp

attribute [instance] number real

noncomputable instance [Presents] (F : FieldInp) : Based F.K := Presents.based F.o

noncomputable instance (F : FieldInp) : Enumeration (Conjugation F.K) := .ofEquiv _ F.c

variable (F : FieldInp)

/-- The degree. -/
noncomputable abbrev n : ℕ := finrank ℚ F.K

/-- The elements with the rows of `B` as coordinates. -/
@[expose] noncomputable def rows {m : ℕ} (B : Matrix (Fin m) (Fin F.n) ℚ) (i : Fin m) : F.K := element F.o (B i)

/-- The family with the given coordinates. -/
@[expose] noncomputable def family (v : Fin F.k → Fin F.n → ℚ) (c : Conjugation F.K) : F.K :=
  element F.o (v (F.c.symm c))

/-- The auxiliary data that `𝓘₁` reads. -/
@[expose] noncomputable def aux (χ : AuxCoords F.n F.k) : Aux F.K := ((χ.1.1, F.family χ.1.2), χ.2.1, F.family χ.2.2)

variable [Presents]

/-- The coordinates of the members of a family. -/
@[expose] noncomputable def coords (θ : Conjugation F.K → F.K) (a : Fin F.k) : Fin F.n → ℚ := coordQ (θ (F.c a))

/-- The output in Theorem 26.3(a). -/
@[expose] noncomputable def formCoords (r : (Conjugation F.K → F.K) × ℚ) := (F.coords r.1, r.2)

/-- The output of `𝓘₀`. -/
@[expose] noncomputable def auxCoords (x : Aux F.K) : AuxCoords F.n F.k :=
  ((x.1.1, F.coords x.1.2), x.2.1, F.coords x.2.2)

end FieldInp

/-! ## The executions -/

/-- The constant `C₂` of Lemma 29.11; whether the variant of Proposition 7.5 in Section 38 is used; the circuits that
answer a call of Proposition 7.3. -/
structure Setting : Type 1 where
  C₂ : ℕ
  even : Bool
  circuits : ∀ q : Draw, Set (InputTrial (Fin q.m → ℤ))

variable [Presents] [∀ d, (Roots.task d).Method] (𝓢 : Setting) (𝒦 : Fields) (P : Prog Empty Empty) (C : ℝ)
  (Q : ℕ → ℕ → ℕ → ℝ)

open Program in
/-- Given the field `F` and `rest` in `β` bits, the program executes `t`, and with it the algorithms and circuits that
`t` calls, by the plans in the book for `β` and the degree. Its number of qubits in the sense of Definition A.8 is
at most `Q n k β`. -/
@[expose] def Setting.Executes (books : Books) (F : FieldInp) {ρ γ : Type} [Enc ρ] [Enc γ] (rest : ρ)
    (t : Alg Part1 γ) : Prop :=
  OnWritten (F.x, rest) γ fun β s =>
    RunsCircuits s P 𝓢.circuits (t.subst (Part1.texts 𝓢.even)) (books s.told (enc F.n)).1 ∧
      CircuitQubits P s.told s.input (Q F.n F.k β)

/-- Theorem 26.3 (a): the program executes the algorithm of the proof. -/
@[expose] def ExecutesForms : Prop := ∃ books,
  ∀ F : FieldInp, 𝒦 F.K → ∀ (B : Matrix (Fin F.n) (Fin F.n) ℚ) (𝔪 : FractionalIdealOf F.K), IsIdealBasis 𝔪 (F.rows B) →
    𝓢.Executes P Q books F B (F.formCoords <$> integralForm 𝓢.C₂ 𝔪)

/-- Theorem 26.3 (b): the same. -/
@[expose] def ExecutesVectors : Prop := ∃ books,
  ∀ F : FieldInp, 𝒦 F.K → ∀ (B : Matrix (Fin F.n) (Fin F.n) ℚ) (I : FractionalIdealOf F.K), IsIdealBasis I (F.rows B) →
    𝓢.Executes P Q books F B (shortVectors 𝓢.C₂ (F.rows B))

/-- Proposition 30.5: the same. -/
@[expose] def ExecutesSubfields : Prop := ∃ books,
  ∀ F : FieldInp,
  𝒦 F.K → ∀ (E : IntermediateField ℚ F.K) (A B : Matrix (Fin (finrank ℚ E)) (Fin F.n) ℚ) (I : FractionalIdealOf E),
    Submodule.span ℚ (Set.range (F.rows A)) = E.toSubmodule → IsIdealBasisIn I (F.rows B) →
    𝓢.Executes P Q books F (A, B) (shortVectors 𝓢.C₂ (F.rows B))

open Program in
/-- Proposition 30.6: `P₀` executes `𝓘₀`, and `P₁` executes `𝓘₁` on data `χ` that `𝓘₀` may return; the steps and the
qubits of `P₁`, which runs one circuit, are bounded in `SamplesInIdeals`. -/
@[expose] def ExecutesSamples (P₀ P₁ : Prog Empty Empty) : Prop := ∃ books₀, ∃ books₁ : Books,
  ∀ F : FieldInp, 𝒦 F.K → ∀ (B : Matrix (Fin F.n) (Fin F.n) ℚ) (ε : ℚ) (I : FractionalIdealOf F.K),
    IsIdealBasis I (F.rows B) → 0 < ε → ε ≤ 1 / 2 →
    let first := idealAux 𝓢.C₂ (F.rows B) ε
    𝓢.Executes P₀ Q books₀ F (B, ε) (F.auxCoords <$> first) ∧
      ∀ (σ : ℚ) (u : Fin F.n → ℚ) χ, WideEnough C I ε σ → (first.subst (Part1.texts 𝓢.even)).Out ⊤ (F.aux χ) →
        OnWritten (F.x, B, ε, σ, u, χ) _ fun _ s => RunsCircuits s P₁ 𝓢.circuits
          ((idealSample (F.rows B) ε (element F.o u) σ (F.aux χ)).subst (Part1.texts 𝓢.even))
            (books₁ s.told (enc F.n)).1

/-- The five programs execute the printed algorithms. -/
structure Setting.Executed (forms vectors subfields aux sample : Prog Empty Empty) : Prop where
  forms : ExecutesForms 𝓢 𝒦 forms Q
  vectors : ExecutesVectors 𝓢 𝒦 vectors Q
  subfields : ExecutesSubfields 𝓢 𝒦 subfields Q
  samples : ExecutesSamples 𝓢 𝒦 C Q aux sample

variable [Means] [Elimination]

/-- Section 30: the algorithm of Proposition 7.5 and the circuit of Proposition 7.3. -/
@[expose] def Setting.printed (C₂ : ℕ) : Setting := ⟨C₂, false, Draw.runs⟩

/-- Theorem 38.5: the algorithms of Proposition 38.2 in their place. -/
@[expose] def Setting.sharp [Pair.Sines] [∀ r ν, (smithTask r ν).Method] (C₂ : ℕ) : Setting :=
  ⟨C₂, true, Five.drawTrials⟩

end QL.NumberFields
