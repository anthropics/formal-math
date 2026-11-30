/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Applications
public import QLStatement.P01.Text.Apply.RankOne

/-! TRUSTED. Paper 1: modules of rank one in classical polynomial time, the case `u = 1` of Theorem 31.5 and of
Corollary 39.8; the input of Remark 39.9. -/

public section

namespace QL.RankOne

open Matrix QL.Pair

variable {a : ℕ}

/-- The output that Theorem 31.5 asks for: linear isometries `φ_i : Λ → Λ'` and `α_j : Λ → Λ`; the `α_j` generate a
`2`-group `P`, and every linear isometry is `φ_i α` for exactly one pair `(i, α)` with `α ∈ P`. -/
@[expose] def Solves (G G' Z Z' : Square a ℤ) (y : Exchange.All (2 ^ a)) : Prop :=
  let isom := Exchange.IsomPi (ratM G) (integerVectors _) (ratM Z) (ratM G') (integerVectors _) (ratM Z')
  let aut := Exchange.IsomPi (ratM G) (integerVectors _) (ratM Z) (ratM G) (integerVectors _) (ratM Z)
  (∀ φ ∈ y.1, φ ∈ isom) ∧ (∀ α ∈ y.2, α ∈ aut) ∧ ∃ H, Generates y.2 H ∧ Iso.IsTwoGroup H ∧ Iso.Cosets isom H y.1

/-- An integral lattice that is a module over `ℤ[ζ]` of rank one, on which `ζ` acts as an isometry. -/
structure Valid (G Z : Square a ℤ) : Prop where
  form : Matrix.PosDef G
  module : Z ^ 2 ^ a = -1
  isometry : Zᵀ * G * Z = G

open LS in
/-- `χ` is an isomorphism of `L = L_(I,w)`, the fractional ideal `I` with the form `Tr(x ȳ/w)`, onto the lattice; `B` is
its matrix. -/
structure Models [Cyclotomic.Facts] (G Z : Square a ℤ) (B : Square a ℚ) (L : IdealLattice (Cyclotomic a))
    (χ : Cyclotomic a ≃ₗ[ℚ] Fin (2 ^ a) → ℚ) : Prop where
  coords : ∀ x, B *ᵥ coordQ x = χ x
  root : ∀ (k : ℕ) x, χ (Cyclotomic.root a ^ k * x) = ratM Z ^ k *ᵥ χ x
  mem : ∀ x, x ∈ L.ideal ↔ χ x ∈ integerVectors _
  form : ∀ x y, (ratM G).bilin (χ x) (χ y) = L.inner x y
  pos : TotallyPositive L.weight
  fg : L.ideal.FG

/-- The inputs: the Gram matrices and the matrices of `ζ`. The number `ε` of Theorem 31.5 is not needed. -/
structure Instance : Type where
  /-- the rank is `2^a` -/
  a : ℕ
  (G G' Z Z' : Square a ℤ)
  valid : Valid G Z
  valid' : Valid G' Z'

/-- Section 31.1, after Theorem 31.5, and Section 31.6: for `u = 1`, if `ζ` acts as an isometry on both lattices, the
classical program `P` solves the problem of Theorem 31.5 in polynomial time, by the reduction to LS19, Theorem 1.3. -/
@[expose] def SolvedBy [LS.Routines] [Cyclotomic.Facts] (P : Crypto.Prog Empty Empty) (C : ℕ) : Prop :=
  ∃ out, FPByText P C (fun x : Instance => (x.G, x.G', x.Z, x.Z')) (fun x => text x.G x.G' x.Z x.Z') out ∧
    ∀ x, Solves x.G x.G' x.Z x.Z' (out x)

end QL.RankOne

namespace QL.Iso

open Matrix Eight

/-- Section 31.1, Further results, and after Corollary 39.8: for `u = 1` the classical program `P` computes an
`A`-linear isometry of `Λ` onto `A` in polynomial time, or decides that there is none, by the algorithm of LS19, Theorem
1.5 (for which `A` need not be connected). The output is the matrix of the map in the given bases. -/
@[expose] def StandardRankOne [LS.Routines] (P : Crypto.Prog Empty Empty) (C : ℕ) : Prop :=
  ∃ out, FPByText P C (fun x : {x : CMData // x.Valid} => x.1) (fun x => LS.isomorphism x.1) out ∧
    ∀ x (A : Type) [CommRing A] (bar : A ≃+* A) b (ρ : A →+* Matrix (Fin x.1.m) (Fin x.1.m) ℤ),
      x.1.Gives bar b (ratHom ρ) →
      (∀ φ ∈ out x, ∃ Φ, φ = ratM Φ ∧ IsStandardIsometry bar x.1.G ρ fun y (_ : Fin 1) => ∑ k, (Φ *ᵥ y) k • b k) ∧
      (out x = none → ∀ φ : _ → Fin 1 → A, ¬IsStandardIsometry bar x.1.G ρ φ)

open NumberField in
/-- Remark 39.9, last sentence, for ideals `𝔞_i` as in a pseudo-Gram matrix: the classical program `P` computes in
polynomial time generators of `∑ 𝔞_i e_i`, the input of `ModuleLatticeIsometries`. -/
@[expose] def PseudoGenerators (P : Crypto.Prog Empty Empty) (C : ℕ) : Prop :=
  ∃ out, FPByText P C (fun x : PseudoBasis => x) (fun x => .step [39, 9, 0] (pseudoGens x.table x.a x.e)) out ∧
    ∀ x (K : Type) [Field K] [NumberField K] (b : Module.Basis (Fin x.n) ℤ (𝓞 K)),
      let elem (c : Fin x.n → ℚ) : K := ∑ l, c l • (b l : K)
      let vec (y : Fin x.u × Fin x.n → ℚ) (i : Fin x.u) : K := elem fun l => y (i, l)
      (∀ s t, b s * b t = ∑ i, x.table s i t • b i) → ∀ y, y ∈ Submodule.span (𝓞 K) (Set.range fun p => vec (out x p)) ↔
        ∃ c : Fin x.u → K, (∀ i, c i ∈ Submodule.span (𝓞 K) (Set.range fun j => elem (x.a i j))) ∧
          y = ∑ i, c i • vec (x.e i)

open NumberField in
/-- Remark 39.9, last sentence: from generators and the matrix of `h` the classical program `P` computes in polynomial
time the Gram matrix over `ℤ` of `Tr h` and the matrices of the action of `A`, in coordinates `c` in which `Λ` is the
standard lattice. `Λ` has full rank, and `Tr h` is assumed to be integral on it. -/
@[expose] def ConvertsModules (P : Crypto.Prog Empty Empty) (C : ℕ) : Prop :=
  FPByText P C (fun q : ModuleQuery => q) ModuleQuery.convert ModuleQuery.call ∧
    ∀ (q : ModuleQuery) (K : Type) [Field K] [NumberField K] [IsCMField K] (b : Module.Basis (Fin q.n) ℤ (𝓞 K)),
      q.Describes b → (∀ x ∈ q.module b, ∀ y ∈ q.module b, ∃ z : ℤ, Algebra.trace ℚ K (q.form b x y) = z) →
      ∃ c : q.module b →+ Fin q.call.m → ℚ, Function.Injective c ∧ (∀ y, y ∈ integerVectors _ ↔ ∃ x, c x = y) ∧
        (∀ x y, (ratM q.call.G).bilin (c x) (c y) = Algebra.trace ℚ K (q.form b x y)) ∧
        ∀ k x, ratM (q.call.mul k) *ᵥ c x = c (b k • x)

end QL.Iso
