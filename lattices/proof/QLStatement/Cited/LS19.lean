/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tasks.Gram
public import QLStatement.Base.Tasks.Linear
public import QLStatement.Base.Lattice.Rational
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.Algebra.Module.Lattice

/-! TRUSTED; no machine here. Lattices over CM-orders as in Lenstra and Silverberg, Testing isomorphism of lattices over
CM-orders (LS19): the objects, the inputs, and the routines that its algorithms cite. -/

public section

/-! ## The input -/

namespace QL.Eight

open Matrix QL.Pair Module
open scoped ComplexConjugate

section
variable {A : Type} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Definition 39.7: a CM-order of rank `n`, with the automorphism `bar`. -/
structure IsCMOrder (n : ℕ) (bar : A ≃+* A) : Prop where
  reduced : IsReduced A
  free : Nonempty (A ≃+ (Fin n → ℤ))
  map_bar : ∀ (ψ : A →+* ℂ) (x : A), ψ (bar x) = conj (ψ x)

/-- An `A`-lattice. -/
structure IsALattice (bar : A ≃+* A) (S : Matrix ι ι ℚ) (Λ : Submodule ℤ (ι → ℚ)) (ρ : A →+* Matrix ι ι ℚ) : Prop where
  posDef : S.PosDef
  lat : Λ.IsLattice ℚ
  integral : Λ ≤ sharp S Λ
  maps : ∀ a, ρ a ∈ nn Λ Λ
  adjoint : ∀ a x y, S.bilin (ρ a *ᵥ x) y = S.bilin x (ρ (bar a) *ᵥ y)

end

/-- These are the data of the CM-order `A` with the basis `b` and of the `A`-lattice `ℤ^m` with the action `ρ`. -/
structure CMData.Gives (x : CMData) {A : Type} [CommRing A] (bar : A ≃+* A) (b : Basis (Fin x.n) ℤ A)
    (ρ : A →+* Matrix (Fin x.m) (Fin x.m) ℚ) : Prop where
  order : IsCMOrder x.n bar
  table : ∀ k, x.table k = Algebra.leftMulMatrix b (b k)
  map_bar : ∀ k, bar (b k) = ∑ l, x.bar l k • b l
  mul : ∀ k, ρ (b k) = ratM (x.mul k)
  lattice : IsALattice bar (ratM x.G) (integerVectors _) ρ

/-- The data describe a CM-order and a lattice over it. -/
@[expose]
def CMData.Valid (x : CMData) : Prop := ∃ (A : Type) (_ : CommRing A) (bar : A ≃+* A) (b : _) (ρ : _), x.Gives bar b ρ

end QL.Eight

namespace QL.LS

open Module Matrix
open scoped ComplexConjugate Pointwise

/-! ## Orders, ideals and lattices -/

section
/-- `K = A_ℚ` for a CM-order `A` that is given by a `ℤ`-basis; `star` is `x ↦ x̄`. -/
class CMOrder (K : Type) [CommRing K] [StarRing K] [Algebra ℚ K] where
  /-- The rank `n` of `A`. -/
  rank : ℕ
  /-- The order `A`. -/
  order : Subring K
  /-- The given basis of `A`. -/
  basis : Basis (Fin rank) ℚ K
  mem_order : ∀ x, x ∈ order ↔ x ∈ Submodule.span ℤ (Set.range basis)
  star_mem : ∀ x ∈ order, star x ∈ order
  reduced : IsReduced K
  map_star : ∀ (ψ : K →+* ℂ) (x : K), ψ (star x) = conj (ψ x)

variable (K : Type) [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K]

/-- The rank `n` of `A`. -/
abbrev rank : ℕ := CMOrder.rank K

/-- The order `A`. -/
abbrev order : Subring K := CMOrder.order

/-- The given basis of `A`, as a basis of `K` over `ℚ`. -/
abbrev basisQ : Basis (Fin (rank K)) ℚ K := CMOrder.basis

/-- The lattice `L_(I,w)`: the fractional ideal `I` with the form `Tr(x ȳ / w)` (LS19, Notation 9.2). -/
@[expose] def IdealLattice : Type := Submodule (order K) K × K

noncomputable instance : CommMonoid (IdealLattice K) := inferInstanceAs (CommMonoid (Submodule (order K) K × K))

variable {K}

/-- The fractional ideal `Ī`. -/
@[expose] def conjugate (I : Submodule (order K) K) : Submodule (order K) K := .span _ (star '' (I : Set K))

/-- `w ∈ (A_ℚ⁺)_(≫0)` (LS19, Definition 3.6). -/
@[expose] def TotallyPositive (w : K) : Prop := ∀ ψ : K →+* ℂ, ∃ t : ℝ, 0 < t ∧ ψ w = t

/-- The class of `e` generates `X / 𝔞 X` over `A / 𝔞`. -/
structure Generates {A V : Type} [CommRing A] [AddCommGroup V] [Module A V] (𝔞 : Ideal A) (X : Submodule A V) (e : V) :
    Prop where
  mem : e ∈ X
  le : X ≤ .span A {e} ⊔ 𝔞 • X

namespace IdealLattice

variable (L : IdealLattice K)

/-- The fractional ideal `I`. -/
abbrev ideal : Submodule (order K) K := L.1

/-- The element `w`. -/
abbrev weight : K := L.2

/-- `L` is an invertible `A`-lattice (LS19, Theorem 10.3). -/
structure Invertible : Prop where
  fg : L.ideal.FG
  pos : TotallyPositive L.weight
  mul_conjugate : L.ideal * conjugate L.ideal = .span _ {L.weight}

/-- `x` is a short vector of `L`: `φ(x ⊗ x̄) = x x̄ / w = 1` (LS19, Definition 6.1). -/
structure Short (x : K) : Prop where
  mem : x ∈ L.ideal
  mul_star : x * star x = L.weight

end IdealLattice

end

/-! ## The routines -/

/-- The number `b(n)` of LS19, Definition 15.1. -/
@[expose] noncomputable def logBound (n : ℕ) : ℝ := if n = 1 then 2 else if n = 2 then 3 else 4 * Real.log n ^ 2

/-- A CM-order in its `ℚ`-algebra, as a value. -/
structure Order : Type 1 where
  /-- the algebra -/
  carrier : Type
  [ring : CommRing carrier]
  [star : StarRing carrier]
  [algebra : Algebra ℚ carrier]
  [cm : CMOrder carrier]

attribute [instance] Order.ring Order.star Order.algebra Order.cm

section
variable (K : Type) [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K]

/-- An order `B` whose algebra has a basis of `r` elements over `K`. -/
structure Graded (r : ℕ) extends Order where
  [over : Algebra K carrier]
  /-- the basis -/
  monomial : Fin r → carrier
  /-- the coordinates in this basis -/
  coeff : carrier → Fin r → K

attribute [instance] Graded.over

/-- An order `A'` with a projection from `A` and an inclusion into `A`. -/
structure Factor extends Order where
  /-- the projection -/
  proj : K →+* carrier
  /-- the inclusion -/
  incl : carrier → K

variable {K}

/-- `B = ⨁ I ^ i`, `i < r`, with the product `x y` if `i + j < r` and `x y / ν` otherwise, and the involution of `Λ`
(LS19, Proposition 14.3 and Algorithm 14.5 (iii)). -/
structure Graded.Is {r : ℕ} (B : Graded K r) (L : IdealLattice K) (ν : K) : Prop where
  sum_coeff : ∀ β, ∑ i, B.coeff β i • B.monomial i = β
  coeff_sum : ∀ c : Fin r → K, B.coeff (∑ i, c i • B.monomial i) = c
  mul : ∀ i j, B.monomial i * B.monomial j =
    if h : i + j < r then B.monomial ⟨i + j, h⟩ else Ring.inverse ν • B.monomial ⟨i + j - r, by omega⟩
  star_smul : ∀ (x : K) (β : B.carrier), star (x • β) = star x • star β
  mul_star : ∀ i : Fin r, L.weight ^ (i : ℕ) • (B.monomial i * star (B.monomial i)) = 1
  mem : ∀ β, β ∈ order B.carrier ↔ ∀ i : Fin r, B.coeff β i ∈ L.ideal ^ (i : ℕ)

/-- `A' = e A` (LS19, Lemma 4.10). -/
structure Factor.Is (F : Factor K) (e : K) : Prop where
  proj_incl : ∀ y, F.proj (F.incl y) = y
  incl_proj : ∀ x, F.incl (F.proj x) = e * x
  proj_star : ∀ x, F.proj (star x) = star (F.proj x)
  mem : ∀ y, y ∈ order F.carrier ↔ ∃ x ∈ order K, F.proj x = y

end

/-- The order and the lattice `ℤ ^ m` of the input. -/
structure Input (x : Eight.CMData) extends Order where
  /-- the basis of `A` to which the input refers -/
  basis : Fin x.n → carrier
  [action : Module carrier (Fin x.m → ℚ)]
  /-- the lattice as an `A`-module -/
  lattice : Submodule (order carrier) (Fin x.m → ℚ)

attribute [local instance] Input.action

/-- The data describe this order and this lattice. -/
structure Input.Is {x : Eight.CMData} (X : Input x) : Prop where
  indep : LinearIndependent ℚ X.basis
  mem : ∀ a, a ∈ order X.carrier ↔ a ∈ Submodule.span ℤ (Set.range X.basis)
  mul : ∀ k l, X.basis k * X.basis l = ∑ j, x.table k j l • X.basis j
  star_basis : ∀ k, star (X.basis k) = ∑ j, x.bar j k • X.basis j
  smul : ∀ k (v : Fin x.m → ℚ), letI := X.action; X.basis k • v = ratM (x.mul k) *ᵥ v
  lattice : ∀ v, letI := X.action; v ∈ X.lattice ↔ ∀ i, ∃ z : ℤ, v i = z

/-- The tasks that LS19 takes from other papers or leaves to linear algebra over `ℤ`, each with its specification. -/
class Routines where
  /-- The representative of the coset `x + X` that is stored, given a basis `b` in which vectors are written. -/
  represent {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] (b : Fin (rank K) → K)
    (X : Submodule (order K) K) (x : K) : K
  represent_spec {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] (b : Fin (rank K) → K)
    (X : Submodule (order K) K) (x : K) : represent b X x - x ∈ X
  /-- Its coefficients are reduced modulo every `N` with `N b ⊆ X`; so it is determined if `N b` spans `X`. -/
  represent_eq {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] {b : Fin (rank K) → K}
    {X : Submodule (order K) K} {x : K} {N : ℕ} : 0 < N → (∀ i, N • b i ∈ X) → x ∈ Submodule.span ℤ (Set.range b) →
      ∃ c : Fin (rank K) → ℤ, (∀ i, 0 ≤ c i ∧ c i < N) ∧ represent b X x = ∑ i, c i • b i
  /-- An `a ∈ A` with `a e ≡ y` modulo `X`. -/
  divide {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] (X : Submodule (order K) K) (e y : K) : order K
  divide_spec {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] {X : Submodule (order K) K} {e y : K} :
    X.FG → (∃ a : order K, a * e - y ∈ X) → divide X e y * e - y ∈ X
  /-- A product of powers in `A / 𝔞`. -/
  prodPow {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] (𝔞 : Ideal (order K))
    (l : List (order K × ℕ)) : order K
  prodPow_spec {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] (𝔞 : Ideal (order K))
    (l : List (order K × ℕ)) : prodPow 𝔞 l - (l.map fun p => p.1 ^ p.2).prod ∈ 𝔞
  /-- A generator of `X / 𝔞 X`, if it is cyclic (10.5). -/
  generator {K V : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] [AddCommGroup V] [Module ℚ V] [Module K V]
    [QCoord V] (𝔞 : Ideal (order K)) (X : Submodule (order K) V) : Option V
  generator_spec {K V : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] [AddCommGroup V] [Module ℚ V]
    [Module K V] [QCoord V] {𝔞 : Ideal (order K)} {X : Submodule (order K) V} : X.FG → 𝔞.cardQuot ≠ 0 →
      (∀ e ∈ generator 𝔞 X, Generates 𝔞 X e) ∧ ((∃ e, Generates 𝔞 X e) → (generator 𝔞 X).isSome)
  /-- Generators of the group of roots of unity (14.4). -/
  unity (K : Type) [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] : List (order K)
  unity_spec (K : Type) [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] (ζ : order K) :
    IsOfFinOrder ζ ↔ ζ ∈ Submonoid.closure {x | x ∈ unity K}
  /-- The primitive idempotents (18.5). -/
  idempotents (K : Type) [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] : List (order K)
  idempotents_nodup (K : Type) [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] : (idempotents K).Nodup
  mem_idempotents (K : Type) [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] (e : order K) :
    e ∈ idempotents K ↔ e ≠ 0 ∧ e * e = e ∧ ∀ f, f * f = f → e * f = 0 ∨ e * f = e
  /-- The minimal prime ideals (16.3 (i)). -/
  minSpec (K : Type) [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] : List (Ideal (order K))
  mem_minSpec (K : Type) [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] (𝔯 : Ideal (order K)) :
    𝔯 ∈ minSpec K ↔ 𝔯 ∈ minimalPrimes (order K)
  /-- The maximal ideals that contain the prime number `p` (16.1). -/
  maximalOver (K : Type) [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] (p : ℕ) : List (Ideal (order K))
  maximalOver_spec (K : Type) [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] {p : ℕ} : p.Prime →
    (maximalOver K p).Nodup ∧ ∀ 𝔭, 𝔭 ∈ maximalOver K p ↔ 𝔭.IsMaximal ∧ (p : order K) ∈ 𝔭
  /-- An integer within one of `max b(d)` (16.3 (ii)). -/
  nearBound (l : List ℕ) : ℕ
  nearBound_spec {l : List ℕ} : l ≠ [] → (∀ d ∈ l, 0 < d) → |nearBound l - (l.map logBound).foldr max 0| < 1
  /-- A coprime base (16.3 (iv)). -/
  coprimeBase (l : List ℕ) : List ℕ
  coprimeBase_spec {l : List ℕ} : (∀ s ∈ l, 0 < s) → (∀ t ∈ coprimeBase l, 1 < t) ∧
    (coprimeBase l).Pairwise Nat.Coprime ∧ ∀ s ∈ l, s = ((coprimeBase l).map fun t => t ^ padicValNat t s).prod
  /-- The order `B` of 14.5 (iii), from the ideals `I ^ i`. -/
  graded {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] {r : ℕ}
    (J : Fin (r + 1) → Submodule (order K) K) (w ν : K) : Graded K r
  graded_spec {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] {r : ℕ} {L : IdealLattice K} {ν : K} :
    0 < r → L.Invertible → (L ^ r).Short ν → (graded (fun i : Fin (r + 1) => L.ideal ^ (i : ℕ)) L.weight ν).Is L ν
  /-- The order `e A` of 4.10. -/
  factor {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] (e : order K) : Factor K
  factor_spec {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] {e : order K} :
    e * e = e → (factor e).Is e
  /-- The order and the lattice that the data describe; the order is held in the basis that the rows of `U` give. -/
  input (x : Eight.CMData) (U : Matrix (Fin x.n) (Fin x.n) ℤ) : Input x
  input_spec {x : Eight.CMData} {U : Matrix (Fin x.n) (Fin x.n) ℤ} : x.Valid → IsUnit U.det → (input x U).Is
  basisQ_input {x : Eight.CMData} {U : Matrix (Fin x.n) (Fin x.n) ℤ} : x.Valid → IsUnit U.det →
    List.ofFn (basisQ (input x U).carrier) = List.ofFn fun i => ∑ k, U i k • (input x U).basis k
  /-- Order and module are made without the Gram matrix, so that the other routines learn nothing of it from them. -/
  input_gram (x : Eight.CMData) (U : Matrix (Fin x.n) (Fin x.n) ℤ) (G : Matrix (Fin x.m) (Fin x.m) ℤ) :
    input { x with G } U = { input x U with }

end QL.LS
