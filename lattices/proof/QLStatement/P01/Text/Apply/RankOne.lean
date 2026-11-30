/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.Lattice.LS19
public import QLStatement.P01.Text.Apply.Exchange
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-! TRUSTED. Paper 1, Section 31.6: the reduction of the problem of Theorem 31.5 for `u = 1`, if `ζ` acts as an
isometry, to Theorem 1.3 of LS19, and the algorithm of that theorem. -/

public section

namespace QL.LS

open Matrix Alg

variable {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K]

variable (K) in
/-- The data of the order of `K` and of a lattice of the same rank. -/
noncomputable abbrev dataOver (G : Matrix (Fin (rank K)) (Fin (rank K)) ℤ)
    (M : Fin (rank K) → Matrix (Fin (rank K)) (Fin (rank K)) ℤ) : Eight.CMData :=
  ⟨rank K, table K, starMat K, rank K, G, M⟩

/-- LS19, Theorem 1.3. The lattice `L_(I,w)` (Notation 9.2) is written in a `ℤ`-basis `b` of `I`, whose coordinates are
the columns of `P`; the algorithm of Theorem 1.5 is applied to it; `v` is the image of `1` under the isomorphism from
`A` (Theorem 9.3). -/
@[expose] noncomputable def principal [Routines] {S : Interface} (L : IdealLattice K) : Alg S (Option K) := do
  let b : Fin (rank K) → K ← .step [9, 2, 1] (rankBasis _ (L.ideal.restrictScalars ℤ))
  let G ← .step [9, 2, 2] (of fun i j => (L.inner (b i) (b j)).num)
  let P ← .step [9, 2, 3] (of fun i j => coordQ (b j) i)
  let P' ← .step [9, 2, 4] P⁻¹
  let M ← .step [9, 2, 5] fun k => (P' * ratM (table K k) * P).map Rat.num
  let φ ← isomorphism (dataOver K G M)
  .step [9, 3] (φ.map fun φ => (basisQ K).equivFun.symm (P *ᵥ φ⁻¹ *ᵥ coordQ (1 : K)))

end QL.LS

namespace QL.RankOne

open Matrix Module NumberField QL.LS Alg
open scoped nonZeroDivisors

/-! ## `ℤ[ζ]` as a CM-order -/

/-- The field `ℚ(ζ)`, for a root of unity `ζ` of order `2e`, `e = 2^a`. The fractional ideals of LS19 lie in this field;
statements that need the ring `ℤ[ζ]` alone write it as `Cyc ℤ e = ℤ[x]/(x^e + 1)`. -/
@[expose] def Cyclotomic (a : ℕ) : Type := CyclotomicField (2 ^ (a + 1)) ℚ

namespace Cyclotomic

variable (a : ℕ)

noncomputable instance : Field (Cyclotomic a) := inferInstanceAs (Field (CyclotomicField ..))

instance : NumberField (Cyclotomic a) := inferInstanceAs (NumberField (CyclotomicField ..))

instance : IsCyclotomicExtension {2 ^ (a + 1)} ℚ (Cyclotomic a) := CyclotomicField.isCyclotomicExtension ..

/-- The root of unity `ζ`. -/
@[expose] noncomputable def root : Cyclotomic a := IsCyclotomicExtension.zeta (2 ^ (a + 1)) ℚ _

theorem primitive : IsPrimitiveRoot (root a) (2 ^ (a + 1)) := IsCyclotomicExtension.zeta_spec ..

/-- The automorphism `ζ ↦ ζ⁻¹`. -/
@[expose] noncomputable def conj : Cyclotomic a ≃ₐ[ℚ] Cyclotomic a :=
  IsCyclotomicExtension.fromZetaAut (primitive a).inv (Polynomial.cyclotomic.irreducible_rat (by positivity))

/-- What makes `ℤ[ζ]` a CM-order. -/
class Facts : Prop where
  map_conj (a : ℕ) (ψ : Cyclotomic a →+* ℂ) (x) : ψ (conj a x) = starRingEnd ℂ (ψ x)

noncomputable instance [Facts] : StarRing (Cyclotomic a) where
  star := conj a
  star_involutive x := (Classical.arbitrary (_ →+* ℂ)).injective (by simp [Facts.map_conj])
  star_mul x y := (map_mul ..).trans (mul_comm ..)
  star_add := map_add _

/-- The basis `1, ζ, …, ζ^(e-1)` of the ring of integers. -/
@[expose] noncomputable def powers : Basis (Fin (2 ^ a)) ℤ (𝓞 (Cyclotomic a)) :=
  (primitive a).integralPowerBasis.basis.reindex
    (finCongr ((primitive a).integralPowerBasis_dim.trans (by simp [Nat.totient_prime_pow_succ Nat.prime_two])))

noncomputable instance [Facts] : CMOrder (Cyclotomic a) where
  rank := 2 ^ a
  order := (integralClosure ℤ _).toSubring
  basis := (powers a).localizationLocalization ℚ ℤ⁰ _
  mem_order x := by
    rw [Basis.localizationLocalization_span]
    exact ⟨fun integral => ⟨⟨x, integral⟩, rfl⟩, fun ⟨y, e⟩ => e ▸ y.2⟩
  star_mem _ integral := IsIntegral.map (conj a).toRingHom.toIntAlgHom integral
  reduced := inferInstance
  map_star := Facts.map_conj a

end Cyclotomic

open RankOne.Cyclotomic

/-! ## The algorithm -/

/-- The matrices of maps between lattices of rank `e = 2^a`. -/
abbrev Square (a : ℕ) (R : Type) : Type := Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) R

variable [Facts] {a : ℕ} {S : Interface}

local notation "K" => Cyclotomic a

/-- The fractional ideal `I` with the form `Tr(x ȳ/w)` to which the lattice is isomorphic. The isomorphism sends `x` to
`x b`, where `b` is the first vector of the basis of the lattice; its matrix `B` has the columns `ζ^k b`, and is
returned with its inverse. `T` is the inverse of the matrix of the trace form. -/
@[expose] noncomputable def ideal (T : Square a ℚ) (G Z : Square a ℤ) :
    Alg S ((Square a ℚ × Square a ℚ) × IdealLattice K) := do
  let B : Square a ℚ ← .step [31, 6, 1, 1] (of fun k : Fin (2 ^ a) => (ratM Z ^ (k : ℕ))ᵀ 0)ᵀ
  let B' ← .step [31, 6, 1, 2] B⁻¹
  let I ← .step [31, 6, 1, 3] (Submodule.span (order K) (Set.range fun j => (basisQ K).equivFun.symm (B'ᵀ j)))
  let z ← .step [31, 6, 1, 4] ((basisQ K).equivFun.symm (T *ᵥ (Bᵀ * ratM G * B)ᵀ 0))
  .step [31, 6, 1, 5] ((B, B'), I, Ring.inverse z)

/-- The element `v` with `v I = I'` and `v v̄ = w'/w`, if there is one. (A lattice `L_(I,w)` is written with `w` and
`1/w`.) -/
@[expose] noncomputable def relative [Routines] (L L' : IdealLattice K) : Alg S (Option K) := do
  let I'' ← .step [31, 6, 2, 1] (L'.ideal * (1 / L.ideal))
  let w'' ← .step [31, 6, 2, 2] (L'.weight * Ring.inverse L.weight)
  if ← .step [31, 6, 3] (decide (I'' * conjugate I'' ≠ .span _ {w''})) then return none
  principal (I'', w'')

/-- Section 31.6, Modules, for the lattices with the Gram matrices `G`, `G'` and the matrices `Z`, `Z'` of `ζ`: the list
of the `φ_i` consists of the multiplication by `v`, if there is such a `v`; the list of the `α_j` consists of `ζ`. -/
@[expose] noncomputable def text [Routines] (G G' Z Z' : Square a ℤ) : Alg S (Exchange.All (2 ^ a)) := do
  let _ ← .step [31, 6, 0, 1] (1 : K)
  let T ← .step [31, 6, 0, 2] (Algebra.traceMatrix ℚ (basisQ K))⁻¹
  let p ← ideal T G Z
  let p' ← ideal T G' Z'
  let v ← relative p.2 p'.2
  .step [31, 6, 4] ((v.map fun v => p'.1.1 * Algebra.leftMulMatrix (basisQ K) v * p.1.2).toList, [ratM Z])

end QL.RankOne
