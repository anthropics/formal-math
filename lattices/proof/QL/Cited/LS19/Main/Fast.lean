/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.LS19.Main.Smooth
public import QL.Cited.LS19.Order.Order

/-! # Routines that run in polynomial time and keep their results small -/

public section

namespace QL.LS

/-- The routines take polynomial time, and the representatives that they choose are reduced. -/
class Routines.Fast [Routines] : Prop where
  represent {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
    [∀ i, CMOrder (K i)] {b : ∀ i, Fin (rank (K i)) → K i} {X : ∀ i, Submodule (order (K i)) (K i)} {x : ∀ i, K i} :
    Poly Γ b → Poly Γ X → Poly Γ x → (∀ i, (X i).FG) → Poly Γ fun i => represent (b i) (X i) (x i)
  divide {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
    [∀ i, CMOrder (K i)] {X : ∀ i, Submodule (order (K i)) (K i)} {e y : ∀ i, K i} :
    Poly Γ X → Poly Γ e → Poly Γ y → (∀ i, (X i).FG) → Poly Γ fun i => divide (X i) (e i) (y i)
  divide_lt {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] {X : Submodule (order K) K} {e : K} (y : K)
    {N : ℕ} : X.FG → 0 < N → N • e ∈ X → ∀ i, |(basisZ K).repr (Routines.divide X e y) i| < N
  prodPow {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
    [∀ i, CMOrder (K i)] {𝔞 : ∀ i, Ideal (order (K i))} {l : ∀ i, List (order (K i) × ℕ)} :
    Poly Γ 𝔞 → Poly Γ l → (∀ i, (𝔞 i).cardQuot ≠ 0) → Poly Γ fun i => prodPow (𝔞 i) (l i)
  prodPow_lt {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] {𝔞 : Ideal (order K)}
    (l : List (order K × ℕ)) {N : ℕ} : 0 < N → (N : order K) ∈ 𝔞 → ∀ i, |(basisZ K).repr (Routines.prodPow 𝔞 l) i| < N
  generator {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
    [∀ i, CMOrder (K i)] {𝔞 : ∀ i, Ideal (order (K i))} {X : ∀ i, Submodule (order (K i)) (K i)} :
    Poly Γ 𝔞 → Poly Γ X → (Poly Γ fun i => 𝔞 i • X i) → (∀ i, (X i).FG) → (∀ i, (𝔞 i).cardQuot ≠ 0) →
      Poly Γ fun i => generator (𝔞 i) (X i)
  generator_eq {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] {𝔞 : Ideal (order K)}
    {X : Submodule (order K) K} : 𝔞.cardQuot ≠ 0 → X.FG → ∀ e ∈ Routines.generator 𝔞 X,
      ∃ c, (∀ j, |c j| ≤ (𝔞.cardQuot : ℤ)) ∧ e = latticePoint (zgen (X.restrictScalars ℤ)) c
  unity {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
    [∀ i, CMOrder (K i)] : (Poly Γ fun i => (1 : K i)) → Poly Γ fun i => unity (K i)
  idempotents {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
    [∀ i, CMOrder (K i)] : (Poly Γ fun i => (1 : K i)) → Poly Γ fun i => idempotents (K i)
  minSpec {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
    [∀ i, CMOrder (K i)] : (Poly Γ fun i => (1 : K i)) → Poly Γ fun i => minSpec (K i)
  maximalOver {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
    [∀ i, CMOrder (K i)] {p : Γ.ι → ℕ} :
    (Poly Γ fun i => (1 : K i)) → PolyU Γ p → (∀ i, (p i).Prime) → Poly Γ fun i => maximalOver (K i) (p i)
  nearBound {Γ : Ctx} {l : Γ.ι → List ℕ} {m : Γ.ι → ℕ} :
    Poly Γ l → PolyU Γ m → (∀ i, ∀ d ∈ l i, 0 < d ∧ d ≤ m i) → PolyU Γ fun i => nearBound (l i)
  coprimeBase {Γ : Ctx} {l : Γ.ι → List ℕ} : Poly Γ l → Poly Γ fun i => coprimeBase (l i)
  graded_one {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
    [∀ i, CMOrder (K i)] {r : Γ.ι → ℕ} {L : ∀ i, IdealLattice (K i)} {ν : ∀ i, K i}
    {J : ∀ i, Fin (r i + 1) → Submodule (order (K i)) (K i)} {b : Γ.ι → ℕ} : (Poly Γ fun i => (1 : K i)) →
      (PBd Γ fun i => rank (K i) ^ 3) → PolyU Γ r → Poly Γ J → (Poly Γ fun i => Ring.inverse (L i).weight) →
      Poly Γ ν → PBd Γ b →
      (∀ i, 1 ∈ (L i).ideal ∧ (L i).inner 1 1 ≤ (2 ^ b i : ℕ)) →
      (∀ i, 0 < r i ∧ (L i).Invertible ∧ (L i ^ r i).Short (ν i) ∧ ∀ j, J i j = (L i).ideal ^ (j : ℕ)) →
        Poly Γ fun i => (1 : (graded (J i) (L i).weight (ν i)).carrier)
  graded_coeff {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
    [∀ i, CMOrder (K i)] {r : Γ.ι → ℕ} {L : ∀ i, IdealLattice (K i)} {ν : ∀ i, K i}
    {J : ∀ i, Fin (r i + 1) → Submodule (order (K i)) (K i)} {β : ∀ i, (graded (J i) (L i).weight (ν i)).carrier} :
    Poly Γ J → Poly Γ β →
      (∀ i, 0 < r i ∧ (L i).Invertible ∧ (L i ^ r i).Short (ν i) ∧ ∀ j, J i j = (L i).ideal ^ (j : ℕ)) →
        Poly Γ fun i => (graded (J i) (L i).weight (ν i)).coeff (β i)
  factor_maps {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
    [∀ i, CMOrder (K i)] {e : ∀ i, order (K i)} : (Poly Γ fun i => (1 : K i)) → Poly Γ e → (∀ i, e i * e i = e i) →
      Poly Γ fun i => ((1 : (factor (e i)).carrier), (fun k => (factor (e i)).proj (basisQ (K i) k)),
        fun j => (factor (e i)).incl (basisQ (factor (e i)).carrier j))
  bd_proj {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
    [∀ i, CMOrder (K i)] {e : ∀ i, order (K i)} {x : ∀ i, K i} :
    (Poly Γ fun i => (1 : K i)) → Poly Γ e → Poly Γ x → (∀ i, e i * e i = e i) →
      PBd Γ fun i => leafCount ((factor (e i)).proj (x i))
  input_basis {Γ : Ctx} {x : Γ.ι → Eight.CMData} {U : ∀ i, Matrix (Fin (x i).n) (Fin (x i).n) ℤ} :
    Poly Γ x → Poly Γ U → (∀ i, U i = lllBasis (gramOf (x i).table (x i).bar)) → (∀ i, (x i).Valid) →
      Poly Γ fun i => ((1 : (input (x i) (U i)).carrier), (input (x i) (U i)).basis,
        (Algebra.traceMatrix ℚ (basisQ (input (x i) (U i)).carrier))⁻¹)
  input_change {Γ : Ctx} {x : Γ.ι → Eight.CMData} {U : ∀ i, Matrix (Fin (x i).n) (Fin (x i).n) ℤ} :
    Poly Γ x → Poly Γ U → (∀ i, U i = lllBasis (gramOf (x i).table (x i).bar)) → (∀ i, (x i).Valid) →
      Poly Γ fun i => pinv (Matrix.of fun j k => coordQ ((input (x i) (U i)).basis k) j)
  input_generator {Γ : Ctx} {x : Γ.ι → Eight.CMData} {X : ∀ i, Input (x i)} : Poly Γ x → (∀ i, (X i).Is) →
    (Poly Γ fun i => (1 : (X i).carrier)) → (Poly Γ fun i => (X i).basis) →
    (Poly Γ fun i => pinv (Matrix.of fun j k => coordQ ((X i).basis k) j)) →
    (Poly Γ fun i => letI := (X i).action; (X i).lattice) → Poly Γ fun i => letI := (X i).action
      Routines.generator (.span {(2 : order (X i).carrier)}) (X i).lattice

end QL.LS
