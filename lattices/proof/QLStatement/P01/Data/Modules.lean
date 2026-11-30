/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Modules
public import QLStatement.Base.Number.Divisors

/-! TRUSTED; no machine here. The lattices `Λ_A^ω` and `M_h` of paper 1. -/

public section

/-! ## The lattices `Λ_A^ω` (Definitions 12.1 and 12.5) -/

namespace QL.MLWE

open Matrix Negacyclic Euclid

variable {n q d m : ℕ}

/-- Definition 12.1: `Λ_A = {(x, y) ∈ R^d × R^m : y ≡ A x mod q}`, as a module over `R`. -/
@[expose]
noncomputable def qary (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) :
    Submodule (Negacyclic ℤ n) (Fin d ⊕ Fin m → Negacyclic ℤ n) where
  carrier := {z | reduceVector q (z ∘ Sum.inr) = A *ᵥ reduceVector q (z ∘ Sum.inl)}
  add_mem' {x y} hx hy :=
    have add {κ : Type} (u v : κ → Negacyclic ℤ n) : reduceVector q (u + v) = reduceVector q u + reduceVector q v :=
      funext fun _ => map_add ..
    by rw [Set.mem_ofPred_eq, Pi.add_comp, Pi.add_comp, add, add, mulVec_add, ← hx, ← hy]
  zero_mem' := funext fun i => by simp [mulVec, dotProduct, reduceVector]
  smul_mem' c x hx :=
    have smul {κ : Type} (u : κ → Negacyclic ℤ n) :
        reduceVector q (c • u) = reduceCoefficients q c • reduceVector q u := funext fun _ => map_mul ..
    by rw [Set.mem_ofPred_eq, Pi.smul_comp, Pi.smul_comp, smul, smul, mulVec_smul, ← hx]

/-- Definition 12.1: a scaling factor is a number `ω ≥ 1` with `ω² ∈ ℚ`. -/
structure IsScaling (ω : ℝ) : Prop where
  one_le : 1 ≤ ω
  sq_rat : ∃ r : ℚ, ω ^ 2 = r

/-- The first `d` entries are multiplied by `ω`. -/
@[expose] def weight (d m : ℕ) (ω : ℝ) : Fin d ⊕ Fin m → ℝ := Sum.elim (fun _ => ω) fun _ => 1

/-- `λ_q = ω^(d/k) q^(m/k)`, `k = d + m`. -/
@[expose] noncomputable def lamq (d m q : ℕ) (ω : ℝ) : ℝ := ω ^ ((d : ℝ) / (d + m)) * (q : ℝ) ^ ((m : ℝ) / (d + m))

/-- Definition 12.1: `Λ_A^ω`, the lattice `Λ_A` with the norm `‖·‖_ω`. -/
@[expose] noncomputable def latA [NeZero n] (ω : ℝ) (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) :
    Submodule ℤ (EuclideanSpace ℝ ((Fin d ⊕ Fin m) × Fin n)) := modLat (weight d m ω) (qary A)

/-- Definition 12.5: the number `Nm(𝔞)^(1/n)`, where `Nm(𝔞)` is the number of elements of `R/𝔞`. -/
@[expose] noncomputable def normRoot {a : ℕ} (𝔞 : Ideal (Negacyclic ℤ (2 ^ a))) : ℝ :=
  (𝔞.cardQuot : ℝ) ^ ((2 ^ a : ℕ) : ℝ)⁻¹

/-- Definition 12.5: `t₀ ≥ 1` satisfies (12.2). -/
structure IsT0 (a q : ℕ) (t₀ : ℝ) : Prop where
  one_le : 1 ≤ t₀
  ideal : ∀ 𝔞 ∈ idealDivisors (2 ^ a) q, gaussianMass (normRoot 𝔞 / t₀) (SetLike.coe (idealLat 𝔞)) ≤ 3 / 2
  dual : ∀ 𝔞 ∈ idealDivisors (2 ^ a) q, gaussianMass (1 / (normRoot 𝔞 * t₀)) (SetLike.coe (dual (idealLat 𝔞))) ≤ 3 / 2

/-- `t₀ = 10 (log n + 2)`. -/
@[expose] noncomputable def tZero (n : ℕ) : ℝ := 10 * (Real.log n + 2)

/-- `(q/ω)^(dm/k) ≥ θ_q t₀^k`; for `t₀ = 10 (log n + 2)` this is (Large modulus). -/
@[expose] def LargeModulus (n q d m : ℕ) (ω t₀ : ℝ) : Prop :=
  thetaQ n q * t₀ ^ (d + m) ≤ (q / ω) ^ ((d * m : ℝ) / (d + m))

end QL.MLWE

/-! ## NTRU lattices -/

namespace QL.NTRU

variable {n q : ℕ}

/-- Definition 13.7: `M_h = {(u, v) ∈ R² : v ≡ u h mod q}`; a pair is a function on `Fin 1 ⊕ Fin 1`. -/
@[expose] noncomputable def ntru (h : NegacyclicMod n q) :
    Submodule (Negacyclic ℤ n) (Fin 1 ⊕ Fin 1 → Negacyclic ℤ n) where
  carrier := {z | Negacyclic.reduceCoefficients q (z (.inr 0)) = Negacyclic.reduceCoefficients q (z (.inl 0)) * h}
  add_mem' {x y} hx hy := by simp_all [add_mul]
  zero_mem' := by simp
  smul_mem' c x hx := by simp_all [mul_assoc]

/-- The pair `(f, g)`. -/
@[expose] def pair (f g : Negacyclic ℤ n) : Fin 1 ⊕ Fin 1 → Negacyclic ℤ n := Sum.elim (fun _ => f) fun _ => g

variable [NeZero n]

/-- The pair `(f, g)` as a point of Euclidean space, by coefficients. -/
@[expose] noncomputable def vec (f g : Negacyclic ℤ n) : EuclideanSpace ℝ ((Fin 1 ⊕ Fin 1) × Fin n) :=
  embedVec 1 (pair f g)

/-- `M_h` with the Euclidean norm of the vector of coefficients. -/
@[expose]
noncomputable def lat (h : NegacyclicMod n q) : Submodule ℤ (EuclideanSpace ℝ ((Fin 1 ⊕ Fin 1) × Fin n)) :=
  modLat 1 (ntru h)

end QL.NTRU
