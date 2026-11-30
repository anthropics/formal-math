/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Socket
public import QLStatement.P01.Data.Groups
public import QLStatement.P01.Lemmas.Groups.SignGroup
public import QLStatement.P01.Lemmas.States.Prep

/-! TRUSTED. Paper 1: Proposition 2.3 and Lemmas 2.5, 3.3 and 4.9. The lattice `J` is `ℤ^r` with the Gram
matrix `G`, an isometry of `J` is an integer matrix `h` with `hᵀ G h = G`, and `k = κ - 1`. Nothing is assumed. -/

public section

namespace QL.Sieve

open F2 Crypto Matrix Staged Stab Gamma IntLat Ket
open Pair (ofDual dualLat act atoms pairs comb vecs label len Str IsIsometry)
open Module (finrank)
open scoped Pointwise

variable {r : ℕ} (G : Matrix (Fin r) (Fin r) ℤ) (k : ℕ)

/-- Proposition 2.3. -/
structure SignsOf : Prop where
  four : ∀ h, hᵀ * G * h = G → (∃ X ∈ nn G, h - 1 = 4 • X) → h = 1
  bijection : Set.BijOn (1 - 2 • ·) (BB G) {h | hᵀ * G * h = G ∧ ∃ X ∈ nn G, h - 1 = 2 • X}
  closed : ∀ p ∈ BB G, ∀ p' ∈ BB G, p * p' = p' * p ∧ p * p' ∈ BB G ∧ p - p * p' ∈ BB G ∧ p + p' - p * p' ∈ BB G
  boolean : (BB G).Finite ∧ ∃ _ : BooleanAlgebra (BB G), (∀ p p' : BB G, p' ≤ p ↔ p.1 * p'.1 = p'.1) ∧
    (⊥ : BB G).1 = 0 ∧ ∀ p p' : BB G, (symmDiff p p').1 = p.1 + p'.1 - 2 • (p.1 * p'.1)
  product : ∀ p ∈ BB G, ∀ p' ∈ BB G, (1 - 2 • p) * (1 - 2 • p') = 1 - 2 • (p + p' - 2 • (p * p'))
  sum : (atoms (BB G)).ncard ≤ r ∧ ∀ p ∈ BB G, p = ∑ᶠ p' ∈ {p' ∈ atoms (BB G) | p * p' = p'}, p'
  /-- `image p` is `p J^♯` -/
  image : ∀ p ∈ BB G, (act (ratM p) (dualLat G) : Set (Fin r → ℚ)) = ratV '' image p
  summands : Set.BijOn Sieve.image (BB G) {P | IsUnimodularSummand G P} ∧
    ∀ p ∈ BB G, p ∈ atoms (BB G) ↔ G.bilin.IsIndecomposable (Sieve.image p)
  /-- `b(·, u) u` is `vecMulVec u u * G` (`GroupOf.projection`) -/
  unit : ∀ u, quad (ratM G) (ratV u) = 1 → vecMulVec u u * G ∈ atoms (BB G) ∧ Sieve.image (vecMulVec u u * G) = ℤ ∙ u

/-- Lemma 2.5, but for the group laws, and the bit strings of the sentence after it. The map `X` with the matrix `x` is
`x * G`. -/
structure GroupOf : Prop where
  matrix : ∃ X : Matrix (Fin r) (Fin r) ℤ ≃+ nn G, (∀ x, X x = x * G) ∧
    (∀ x j, ratM (X x).1 *ᵥ ofDual G (Pi.single j 1) = ratV (x.col j)) ∧ ∀ x y, (X (x * G * y)).1 = (X x).1 * (X y).1
  projection : ∀ u y, ratM (vecMulVec u u * G) *ᵥ y = (ratM G).bilin y (ratV u) • ratV u
  action : ∃ ρ : Gamma G k →* Classes G (k + 1) ≃ₗ[ℤ] Classes G (k + 1), Function.Injective ρ ∧
    (∀ x, InducedBy (ρ (ofInt G k x)) (1 + 2 • (x * G))) ∧ ∀ g, g ∈ signs G k ↔ IsInduced (ρ g)
  normal : ∀ i, ∃ N : Subgroup (Gamma G k), N = multiples G k i ∧ N.Normal ∧ ∀ x y,
    (x⁻¹ * y ∈ N ↔ ∃ e, y.mat = x.mat + 2 ^ i • e) ∧ (y * x⁻¹ ∈ N ↔ ∃ e, y.mat = x.mat + 2 ^ i • e)
  layers : ∀ i < k, ∀ N N' : Subgroup (Gamma G k), N = multiples G k i → N' = multiples G k (i + 1) → ∀ _ : N'.Normal,
    (∃ φ : Multiplicative (V (r * r)) ≃* N ⧸ N'.subgroupOf N,
      ∀ z, ∃ mem, φ (.ofAdd z) = QuotientGroup.mk ⟨digit G k i z, mem⟩) ∧
    N.map (QuotientGroup.mk' N') ≤ .center _
  hidden : ∃ H : Subgroup (Gamma G k), H = signs G k ∧ (∀ g ∈ H, g * g = 1 ∧ ∀ g' ∈ H, g * g' = g' * g) ∧
    (∃ F : Subgroup (Matrix (Fin r) (Fin r) ℤ)ˣ, Nonempty (F ≃* H) ∧
      ∀ h, h ∈ F ↔ h.1ᵀ * G * h.1 = G ∧ ∀ y ∈ dualLat G, (ratM h.1 - 1) *ᵥ y ∈ (2 : ℤ) • ℤ^r) ∧
    (∃ s : Finset (Gamma G k), s.card ≤ r ∧ .closure s = H) ∧ ∀ g ∈ H, g ∈ multiples G k 1 → g = 1
  strings : (Gamma.bits (G := G) (k := k)).Bijective

/-- After Lemma 2.5: products and inverses in `Γ` are computed in polynomial time. -/
@[expose] def GammaProducts (P : Prog Empty Empty) (C : ℕ) : Prop :=
  FPBy P C (ι := Σ (r k : ℕ) (G : Matrix (Fin r) (Fin r) ℤ), Gamma G k × Gamma G k)
    (fun x => (x.2.2.1, UnaryNumber.mk x.2.1, x.2.2.2)) fun x => (x.2.2.2.1 * x.2.2.2.2, x.2.2.2.1⁻¹)

/-- A tuple in `J^♯` that spans `J_ℚ`. -/
structure SpanningTuple : Type where
  (r ν : ℕ)
  G : Matrix (Fin r) (Fin r) ℤ
  Y : Fin ν → dualLat G
  form : Matrix.PosDef G
  spans : Submodule.span ℚ (Set.range (vecs Y)) = ⊤

/-- Proof of Lemma 3.3; tuples are the columns of matrices. `E` is the dual basis; `Y = E M`; `T` is the Hermite normal
form of `M`, and `U` the matrix with `M = U T`; `B = E U`. -/
@[expose] noncomputable def SpanningTuple.text (x : SpanningTuple) :
    Alg noInterface ((Fin x.r → Fin x.r → ℚ) × Matrix (Fin x.r) (Fin x.ν) ℤ) := do
  let E ← .step [3, 3, 1] (ratM x.G)⁻¹
  let M ← .step [3, 3, 2] (of fun i j => ((ratM x.G *ᵥ vecs x.Y j) i).num)
  let T ← .step [3, 3, 3] (hnf M)
  let U ← .step [3, 3, 4] (hnfTransform M)
  let B ← .step [3, 3, 5] (E * ratM U)
  return (B.col, T)

/-- Lemma 3.3; the program computes `(B_Y, T_Y)`. -/
@[expose] def TupleForm (P : Prog Empty Empty) (C : ℕ) : Prop :=
  (∀ (r ν : ℕ) (G : Matrix (Fin r) (Fin r) ℤ), Matrix.PosDef G → Set.BijOn (fun p => comb p.1 p.2)
    (pairs (dualLat G) r ν) {Y | Submodule.span ℚ (Set.range (vecs Y)) = ⊤}) ∧
  ∃ p : ∀ x : SpanningTuple, pairs (dualLat x.G) x.r x.ν, (∀ x, comb (p x).1.1 (p x).1.2 = x.Y) ∧
    FPByText P C (fun x : SpanningTuple => (x.G, vecs x.Y)) (·.text) fun x => (vecs (p x).1.1, (p x).1.2)

/-- `H Γ_i` -/
abbrev signsUpTo (i : ℕ) : Subgroup (Gamma G k) := .closure (signs G k ∪ multiples G k i)

/-- Lemma 4.9. -/
structure LiftingMaps : Prop where
  first : ∃ S : Submodule (ZMod 2) (V (r * r)),
    (∀ z, z ∈ S ↔ ∃ g ∈ signs G k, ∀ a b, z (finProdFinEquiv (a, b)) = (g.mat a b).val) ∧
    (∀ z z', (digit G k 0 z)⁻¹ * digit G k 0 z' ∈ signsUpTo G k 1 ↔ z + z' ∈ S) ∧
    finrank (ZMod 2) S ≤ r ∧ finrank (ZMod 2) (V (r * r) ⧸ S) ≤ r ^ 2
  next : ∀ i, 2 ≤ i → i ≤ k → ∀ g ∈ signsUpTo G k (i - 1), (∃! z, g * digit G k (i - 1) z ∈ signsUpTo G k i) ∧
    ∀ z, g * digit G k (i - 1) z ∈ signsUpTo G k i → ∃ S : Submodule (ZMod 2) (V (r * r + 1)),
      (S : Set (V (r * r + 1))) = {0, Fin.cons 1 z} ∧ finrank (ZMod 2) (V (r * r + 1) ⧸ S) = r ^ 2 ∧
      ∀ v v', (liftMap g (i - 1) v)⁻¹ * liftMap g (i - 1) v' ∈ signsUpTo G k i ↔ v + v' ∈ S

end QL.Sieve
